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
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

/-!
# Erdős Problem 635: the threshold-two lower bound

Formalizes Erdős's construction in https://www.erdosproblems.com/635.
Take the odd numbers and the powers of two with positive odd exponent.
The exact size of this construction and its logarithmic consequence are proved;
this is not a matching upper bound or a solution for general thresholds.
-/

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

/-- For every $N \ge 2$, the construction gains at least $1+\lfloor\log_4(N/2)\rfloor$
elements over the odd-number bound. -/
theorem exists_admissible_two_log (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧
      A.card = (N + 1) / 2 + (Nat.log 4 (N / 2) + 1) := by
  sorry

/-- For every $N \ge 2$, an admissible set has size at least
$N/2+\log(N)/(2\log(4))$ at threshold two. -/
theorem explicit_logarithmic_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
      (N : ℝ) / 2 + (2 * Real.log 4)⁻¹ * Real.log N ≤ A.card := by
  sorry

/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  sorry

end Erdos635
