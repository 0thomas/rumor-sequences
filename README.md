# First-zero records for running modulus recursions

Lean 4 proofs and computational companion to research by Thomas Koruga on the
rumor sequence conjecture, [OEIS A177356](https://oeis.org/A177356).
The general termination question remains open.

The state at launch row `n` is `z`. Each subsequent row `m` replaces
`x` by `(b*x) mod m`. Reported first-zero rows count the launch row as row
`n`. Subtract `n` to obtain the number of steps.

## First-zero records

For each cutoff N, let C(N) be the least nonnegative integer for which every
base b ≥ 2, integer seed and launch 1 ≤ n ≤ N reaches zero by row max(b,C(N)).
The [record table](results/records.txt) gives all 27 constant intervals from
2 through 262,144. C(1) is zero.

| Range | Sharp last row | Attaining base, launch, seed |
| --- | ---: | --- |
| All bases through launch 262,144 | 47,292,921,320 | 179,167 · 179,167 · 63,387 |
| Binary through launch 137,506,062,310 | 2,071,605,984,630 | 2 · 137,438,953,472 · 19 |

These are finite computational results. OEIS A177356 itself fixes the
seed at 1 and reports elapsed steps.

## Reproduce

Run `make check` for Lean, small tests and data integrity. The much longer
`make reproduce` regenerates the evidence. Use `make crosscheck` for
alternative arithmetic. See the [verification guide](VERIFICATION.md)
for the data formats, individual targets and resource estimates.

The original all-base and binary computations completed. A separate checker
verified all 27 intervals and their first-zero witnesses using the original
per-base bounds. A complementary sweep agreed on the last row for all
243,140 bases it completed out of 262,143. The second binary sweep agreed
on the initial population and the first block of 27. The continuation
from the 31-state list to row 353,617,531,486 was checked independently,
including the witness. The final 101 intervals were verified by single
steps. These are partial repeat runs. The repository provides commands
for full reruns.

## When is the first multiple exact?

Let `S` be the first multiple of the base `b` strictly after row `n`. All
states at `S` must be multiples of `b`. Every such state below `S` is
reachable for every positive launch row **if and only if the base is prime**.

For a composite base let `d` be its smallest prime factor. For any positive
integer `u`, set `S = d b^d u` and `n = S - d - 1`. Among the states
`b^d v` with `0 < v < d u`, exactly those with `d` dividing `v` are reachable.
For example, with `b=4, u=2` at row 64, launches from row 61 reach 32 and
miss both 16 and 48.

## Lean proofs

With Elan installed, run the following in the repository root. Lean 4.33.1
and its standard library suffice.

```sh
mkdir -p build
cd lean
export LEAN_PATH=../build
lean -o ../build/Translation.olean Translation.lean
lean -o ../build/Prime.olean Prime.lean
lean -o ../build/Filters.olean Filters.lean
lean -o ../build/Characterization.olean Characterization.lean
lean -o ../build/Intervals.olean Intervals.lean
```

- [Translation](lean/Translation.lean) proves an exact boundary correction
  for reverse histories, monotonicity of preimage counts at spacing
  `b^h` and the one-launch difference at the sharp edge. Its counts
  range over seeds `0 <= z < n`.
- [Prime](lean/Prime.lean) proves coverage at the next multiple of the
  base, exactness for a prime base using `0 <= z <= n`, and the failure of
  that exactness for base 4, row 16.
- [Filters](lean/Filters.lean) proves zero absorption, residue reduction,
  the complement recurrence, the binary digit filter and two ways to combine
  consecutive binary updates.
- [Characterization](lean/Characterization.lean) proves the converse, the
  exact image in the stated class and the characterization of prime bases.
- [Intervals](lean/Intervals.lean) defines the signed-seed recurrence,
  reduces it to natural seeds after one step, and proves that a family of
  upper tests and a single lower witness certify an entire interval.
  The numerical hypotheses of this last theorem are checked by programs
  outside Lean.

The [axiom reports](results/lean.txt) are generated with `#print axioms`.
Run `python3 tests/theorems.py` from the repository root for independent
small tests by enumeration and modular inversion.

The natural-number recurrence follows the indexing in the
[Left to Solve problem](https://lefttosolve.com/p/oeis-a177356/agent.txt).
The proofs cover mathematical reductions. The large finite computations
are separate from Lean kernel checking.

## Prior work

The multiple-of-base restart appears in [earlier project work](https://github.com/lefttosolve2/open-math-agents/pull/321787).
[Henry He](https://doi.org/10.5281/zenodo.25295580) studies binary
reverse congruences and reachability. [Project notes by Kaylar469](https://lefttosolve.com/p/oeis-a177356/agent.txt)
on 22 December 2026 report all-base coverage to one million, a binary
calculation through 100 billion and related arithmetic shortcuts.
The all-base contribution here is the exact step function for the
specified range. Earlier results from this investigation appear in the
[project log](https://wiki.lefttosolve.com/api/failures?target=oeis-a177356).
No priority claim is intended.

## Authorship and license

Thomas Koruga. OpenAI Codex (GPT-6) contributed to the mathematics, formal
proofs, implementation, verification runs and writing. No external review
is implied. Original software and documentation are under the [MIT license](LICENSE).
