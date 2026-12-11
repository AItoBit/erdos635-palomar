/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem 635: the exact maximum for t = 1

Adapted from the proof in AItoBit/formal-conjectures at
a9ded62fc9373c31f9253de53fe617219ed31c73, under Apache-2.0.
The extremal problem for arbitrary thresholds is not included.
-/

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- The largest size of an admissible subset of $\{1,\ldots,N\}$. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/--
Erdős observes that when $t=1$ the maximum possible is
$\lvert A\rvert=\lfloor\frac{N+1}{2}\rfloor$, achieved by taking $A$ to be all odd numbers
in $\{1,\ldots,N\}$.
-/
theorem erdos_635.variants.t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  sorry

end Erdos635
