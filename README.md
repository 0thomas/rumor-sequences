# First-zero records for running modulus recursions

Lean 4 proofs and computational companion to research by Thomas Koruga on the
rumor sequence conjecture, [OEIS A177356](https://oeis.org/A177356).
The general termination question remains open.

The state at launch row `n` is `z`. Each subsequent row `m` replaces
`x` by `(b*x) mod m`. Reported first-zero rows count the launch row as row
`n`. Subtract `n` to obtain the number of steps.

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

## Authorship and license

Thomas Koruga. OpenAI Codex (GPT-6) contributed to the mathematics, formal
proofs, implementation, verification runs and writing. No external review
is implied. Original software and documentation are under the [MIT license](LICENSE).
