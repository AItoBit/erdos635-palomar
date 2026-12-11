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

/-- Every admissible subset has size at most `maxCard`. -/
theorem card_le_maxCard {t N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (h : IsAdmissible t A) : A.card ≤ maxCard t N := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA, h⟩)

/-- An admissible set for $t=1$ contains at most $\lfloor(N+1)/2\rfloor$ elements. -/
theorem card_le_half {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (h : IsAdmissible 1 A) : A.card ≤ (N + 1) / 2 := by
  have hinj : Set.InjOn (fun a : ℕ ↦ (a + 1) / 2) A := by
    intro a ha b hb hab
    dsimp only at hab
    have hab' : a = b ∨ a + 1 = b ∨ b + 1 = a := by omega
    rcases hab' with rfl | hab' | hab'
    · rfl
    · have hh := h a ha b hb (by omega)
      have hdiff : b - a = 1 := by omega
      simp [hdiff] at hh
    · have hh := h b hb a ha (by omega)
      have hdiff : a - b = 1 := by omega
      simp [hdiff] at hh
  have hsub : A.image (fun a ↦ (a + 1) / 2) ⊆ Icc 1 ((N + 1) / 2) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have haN := mem_Icc.mp (hA ha)
    simp only [mem_Icc]
    omega
  calc
    A.card = (A.image (fun a ↦ (a + 1) / 2)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc 1 ((N + 1) / 2)).card := card_le_card hsub
    _ = (N + 1) / 2 := by simp

/-- The odd numbers give an admissible set of size $\lfloor(N+1)/2\rfloor$. -/
theorem exists_admissible_card_half (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 1 A ∧ A.card = (N + 1) / 2 := by
  refine ⟨(range ((N + 1) / 2)).image (fun k ↦ 2 * k + 1), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hk' := mem_range.mp hk
    simp only [mem_Icc]
    omega
  · intro a ha b hb hpos hdiv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hdiff : (2 * j + 1) - (2 * i + 1) = 2 * (j - i) := by omega
    have heven : 2 ∣ (2 * j + 1) := dvd_trans (by rw [hdiff]; exact dvd_mul_right _ _) hdiv
    obtain ⟨k, hk⟩ := heven
    omega
  · rw [card_image_of_injective _ (by intro a b hab; dsimp only at hab; omega), card_range]

/--
Erdős observes that when $t=1$ the maximum possible is
$\lvert A\rvert=\lfloor\frac{N+1}{2}\rfloor$, achieved by taking $A$ to be all odd numbers
in $\{1,\ldots,N\}$.
-/
theorem erdos_635.variants.t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hA, h⟩ := Finset.mem_filter.mp hA
    exact card_le_half (Finset.mem_powerset.mp hA) h
  · obtain ⟨A, hA, h, hcard⟩ := exists_admissible_card_half N
    exact hcard ▸ card_le_maxCard hA h

end Erdos635
