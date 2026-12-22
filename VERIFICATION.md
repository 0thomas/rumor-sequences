# Verification guide

## Rebuild on Linux

The checks use Lean 4.33.1 (via Elan, standard library only), GNU Make, GCC
with C++20 and OpenMP, Bash, Python 3, gzip and GNU coreutils. No Python
packages or prebuilt Lean objects are required. The verification runs
used GCC 14.2 on x86-64. Run from the repository root. Do not define
`NDEBUG` or run Python with `-O`, which would suppress tests.

```sh
make check
make reproduce
make crosscheck
```

The first command is intended for a routine build. The next two are
**large computations**. Allow hours on a multicore machine. Use 64-bit
Linux. The two binary sweeps can use several GiB each. Plan for 16 GiB
of RAM and run the make targets sequentially. The default is four
OpenMP threads. To constrain memory, try `OMP_NUM_THREADS=1 make words`.
For vector hardware on which GCC supports it, a fresh build with
`CXXFLAGS="-O3 -march=native -mprefer-vector-width=512"` can speed up
the binary arithmetic. This flag is optional. Rebuild with `make -B`
after changing compiler flags.

| Target | Calculation |
| --- | --- |
| `lean` | Rebuild all five modules and compare the axiom reports. |
| `smoke` | Compile seven C++ programs, exercise both binary implementations and all-base code, compare all small records through 96 with direct enumeration. |
| `test` | Run smoke tests and small independent tests of the structural results. |
| `artifacts` | Check digests, table coverage, candidate intervals, initial witness blocks, binary joins and terminal step. |
| `check` | Run lean, test and artifacts. No large sweep is performed. |
| `bases` | Recompute the initial all-base bounds in complementary coordinates. |
| `direct` | Recompute the same bounds by direct modular multiplication. |
| `records` | Rediscover the record intervals and compare every line including the witnesses. |
| `bounds` | Check interval upper bounds and replay each witness, given the initial bound table. |
| `binary` | Propagate the full binary covering set up to the first saved list of 31 states. |
| `bridge` | Verify the binary witness, both saved lists, and the transition to the sole remaining positive state. |
| `tail` | Check all 101 continuation intervals and the final zero. |
| `words` | Recompute the binary sweep using a word counter, half-states and private bitmaps. |
| `single` | Verify the binary continuation by single-step arithmetic throughout. |
| `reproduce` | Run check, bases, records, bounds, binary, bridge and tail. |
| `crosscheck` | Run check, direct, bounds, words and single. |

The full targets verify their own results against the included files.
Use both the all-base sweep and interval checker to justify the all-base
upper bound. Use the complete covering sweep, bridge **and** tail to justify
the binary bound. An output checksum alone cannot certify a numerical claim.

## All bases

Let `F(b,n,z)` be the first physical row of a zero when the seed at row `n`
is `z`, or infinity if none occurs. For a cutoff `N`, let `C_N` be the
least nonnegative integer for which `F(b,n,z) <= max(b,C_N)` for every
base at least 2, every integer seed and every launch from row 1 to N.
We take the value infinity if no such constant exists.

If `b>N`, every launch is zero by row b. For the other bases it suffices to
start all residues `0,...,N` at row N. Indeed every earlier launch is
either already zero or has reached a residue at that row. A new arbitrary
integer seed is equivalent from the next row onward to its least
nonnegative residue modulo N+1. A nonzero seed reducing to zero first
vanishes on the next row. All proposed bounds exceed N.

For an upper bound it suffices to start all positive multiples of b
below `S=b*(1+floor(N/b))` at row S. At every update the two calculations
from row m use

```text
x' = b*x mod (m+1)
y' = b*(y+1) mod (m+1)      where y = m-x
```

The two new residues are either both zero or sum to m+1. The complementary
pass must stop at its first zero. When positive paths coincide at a row,
their futures agree. Each program merges such paths in blocks and retains
the smallest seed label. The optional fourth column printed by the program is an attaining
state at the cut. For a composite base it can be unreachable from the
original launch row. For prime bases attainability is guaranteed.

The file `results/base-bounds.txt.gz` has 262,143 lines in increasing base
order at N = 262,144. The three space-separated integers are the base, S,
and last first-zero row. The comparison omits the optional seed label
because different seeds can have the same first-zero row. Work can be split
into disjoint ranges using `build/base_sweep mirror 262144 lo hi` with
inclusive endpoints. Keep the first three columns, concatenate and sort numerically
by the first column. No randomness is used.

Each line of `results/records.txt` gives `lo hi deadline base seed` with
both endpoints included and the seed at **lo**. The first line is the
highest interval. The search in `src/records.cpp` uses upper bounds, a
survival checkpoint, binary searches over multiples and launch rows, and
modular inverses where available. To certify this output there is no need
to rely on the discovery code. The verifier in `src/check_records.cpp`

1. checks that the intervals partition the requested cutoffs and have
   strictly increasing deadlines with increasing N,
2. advances each actual witness with ordinary remainders to its first
   zero and checks the exact row,
3. for every base through hi, reuses a sufficient earlier bound or
   recomputes from the first multiple after hi, falling back to all
   positive seeds at hi when necessary.

A witness at lo and an upper bound at hi prove every entry in between
by monotonicity. The checker output `results/record-checks.txt` gives
`lo hi deadline bases_recomputed fallbacks`. The latter two columns
describe this verifier, not the discovery procedure. The record search
and the certificate checker can choose different lists of bases to revisit.

All bases in a sweep are below 2^20. All-base trajectories have a fail-closed
row limit of 2^43. Before each multiplication, the previous state or
complement plus one is at most that row. The product is below 2^63.
The search also bounds its inverse calculations by using only moduli
below twice the initial cutoff.

## Binary calculation

Set T = 137,506,062,336 and h = 26. Cover every launch through T-h.
For each of the last h updates, the quotient bit at row T-j is e_j.
Unrolling shows that the state at T is congruent modulo 2^h to

```text
sum_{j=0}^{h-1} (j-T) 2^j e_j .
```

Take every positive state below T with such a residue. The filter can
overcount. It includes every genuine positive trajectory. The support
has 5,046,784 elements including zero. Since T = 2049 times 2^26, the
initial positive count is 10,340,860,415. A flat brute-force comparison
at small sizes tests the image formation as well as the paired updates.

- `src/binary_sweep.cpp` forms the support by successive cyclic translates.
  It stores full states in a shared atomic bitmap indexed by allowed low
  bits, then switches to sorted lists. At row r, from state x, subtract
  from 4x the largest affordable amount among 0, r+2, 2r+2, 3r+4.
- `src/word_sweep.cpp` enumerates words. Incrementing a word with j trailing
  ones changes its residue by 2^(j+1)-2-T. It stores half-states in
  thread-private bitmaps, combines them by bitwise OR, and later sorts
  lists. From state 2x at row 2k the next half-state two rows later is
  `(4*x mod (2*k+1)) mod (k+1)`.

When storing a dense image, each implementation indexes low-bit residues
using at most the number of previous bits actually traversed. A state
outside that support is an error. Both implementations count their inputs
at every block. The subtract-and-min arithmetic intentionally wraps
unsigned underflows to values larger than every legitimate state. The
word sums use the low bits of unsigned arithmetic. All positive states
are below 2^42 and even four times a state is below 2^44.

The file `results/binary-sweep.txt` gives the initial row, 27 block ends
and positive counts. When at most 32 states remain it lists them all.
At row 154,685,931,392 the full list must match the first line of
`results/binary-cuts.txt` after removing the count. The second line
is the proposed complete list at row 171,865,800,576.

The continuation tracks the actual seed 19 from 2^37 as well as every
positive state at both cuts. At row 353,617,531,486 the sole remaining
positive value is 2, also attained by the witness. The four columns of
`results/binary-links.txt` are input row, input value, output row, output
value. All joins must match. Every interval is replayed. A positive
state at row 2,071,605,984,629 rules out any earlier zero, and one last
doubling gives zero. The primary replay uses paired updates and the
alternative program uses ordinary single-row arithmetic.
