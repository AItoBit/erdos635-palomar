# Erdős Problem 635: exact maximum for t = 1

For every natural number N, the largest subset of {1, …, N} in which no positive difference divides its larger endpoint has size ⌊(N+1)/2⌋. Map each element to its consecutive-pair index for the upper bound. The set of odd numbers attains the bound.

This project ports only the already-proved threshold-one case of [Formal Conjectures PR #7346](https://github.com/google-deepmind/formal-conjectures/pull/7346), using [the original proof at a9ded62](https://github.com/AItoBit/formal-conjectures/blob/a9ded62fc9373c31f9253de53fe617219ed31c73/FormalConjectures/ErdosProblems/635.lean). It does not settle [Erdős Problem 635](https://www.erdosproblems.com/635) in general.

`Solution.lean` contains the proof. `Challenge.lean` contains the independently stated theorem with the deliberate statement-only placeholder. The comparator checks the theorem and both definitions. Run:

```sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Powerset Mathlib.Order.Interval.Finset.Nat
lake build Challenge Solution
bash scripts/verify-comparator.sh
```

For registry intake, run the **Palomar mechanical preflight** workflow at the
exact public commit. A local build and comparator run are useful checks but do
not replace the official workflow report or a permanent registry entry.
