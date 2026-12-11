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

/-- The powers of two with positive odd exponent increase strictly. -/
private theorem strictMono_oddExponent : StrictMono (fun k : ℕ => 2 * 4 ^ k) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hij) (by decide)

/-- An odd number greater than one cannot divide a power of two. -/
private theorem odd_not_dvd_oddExponent {k d : ℕ} (hd : 2 ≤ d) (ho : d % 2 = 1) :
    ¬ d ∣ 2 * 4 ^ k := by
  have he : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
    rw [pow_succ', pow_mul]
    rfl
  intro h
  rw [he] at h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    rw [pow_succ'] at hj
    omega

/-- Differences between two distinct powers with odd exponents do not divide the larger one. -/
private theorem oddExponent_diff_not_dvd {i j : ℕ} (h : 2 ≤ 2 * 4 ^ j - 2 * 4 ^ i) :
    ¬ (2 * 4 ^ j - 2 * 4 ^ i) ∣ 2 * 4 ^ j := by
  have hij : i < j := strictMono_oddExponent.lt_iff_lt.mp (by omega)
  have hpow : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hij
  rw [pow_succ'] at hpow
  have hpos : 0 < 4 ^ i := by positivity
  intro hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hq2 : 2 ≤ q := by
    by_contra! hsmall
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · simp at hq
    · simp only [mul_one] at hq
      omega
  have hmul := Nat.mul_le_mul_left (2 * 4 ^ j - 2 * 4 ^ i) hq2
  omega

/-- Odd integers together with odd powers of two give an admissible set at threshold two. -/
theorem exists_admissible_two_extra (N M : ℕ)
    (hM : ∀ k < M, 2 * 4 ^ k ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧ A.card = (N + 1) / 2 + M := by
  let O := (range ((N + 1) / 2)).image (fun k => 2 * k + 1)
  let P := (range M).image (fun k => 2 * 4 ^ k)
  have hO : ∀ a ∈ O, ∃ k < (N + 1) / 2, a = 2 * k + 1 := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact ⟨k, mem_range.mp hk, rfl⟩
  have hP : ∀ a ∈ P, ∃ k < M, a = 2 * 4 ^ k := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact ⟨k, mem_range.mp hk, rfl⟩
  refine ⟨O ∪ P, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with ho | hp
    · obtain ⟨k, hk, rfl⟩ := hO a ho
      simp only [mem_Icc]
      omega
    · obtain ⟨k, hk, rfl⟩ := hP a hp
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hM k hk⟩
  · intro a ha b hb hd hdiv
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := hO a ha
      obtain ⟨j, _, rfl⟩ := hO b hb
      have he : 2 ∣ (2 * j + 1) - (2 * i + 1) := ⟨j - i, by omega⟩
      obtain ⟨q, hq⟩ := dvd_trans he hdiv
      omega
    · obtain ⟨i, _, rfl⟩ := hO a ha
      obtain ⟨j, _, rfl⟩ := hP b hb
      exact odd_not_dvd_oddExponent hd (by omega) hdiv
    · obtain ⟨i, _, rfl⟩ := hP a ha
      obtain ⟨j, _, rfl⟩ := hO b hb
      have ha' : (2 * j + 1 - 2 * 4 ^ i) ∣ 2*4^i := by
        have hdiv' := Nat.dvd_sub hdiv (dvd_refl (2 * j + 1 - 2 * 4 ^ i))
        simpa only [show 2 * j + 1 - (2 * j + 1 - 2 * 4 ^ i) = 2 * 4 ^ i by omega] using hdiv'
      exact odd_not_dvd_oddExponent hd (by omega) ha'
    · obtain ⟨i, _, rfl⟩ := hP a ha
      obtain ⟨j, _, rfl⟩ := hP b hb
      exact oddExponent_diff_not_dvd hd hdiv
  · have hdis : Disjoint O P := Finset.disjoint_left.mpr fun x hx hy => by
      obtain ⟨i, _, hi⟩ := hO x hx
      obtain ⟨j, _, hj⟩ := hP x hy
      omega
    rw [card_union_of_disjoint hdis]
    have ho : O.card = (N + 1) / 2 := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
        intro a b hab
        dsimp only at hab
        omega
      simp only [O, card_image_of_injective _ hinj, card_range]
    have hp : P.card = M := by simp [P, card_image_of_injective _ strictMono_oddExponent.injective]
    rw [ho, hp]

/-- For every $N \ge 2$, the construction gains at least $1+\lfloor\log_4(N/2)\rfloor$
elements over the odd-number bound. -/
theorem exists_admissible_two_log (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsAdmissible 2 A ∧
      A.card = (N + 1) / 2 + (Nat.log 4 (N / 2) + 1) := by
  apply exists_admissible_two_extra
  intro k hk
  have hpow : 4 ^ k ≤ 4 ^ Nat.log 4 (N / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog := Nat.pow_log_le_self 4 (show N / 2 ≠ 0 by omega)
  omega

/-- For every $N \ge 2$, an admissible set has size at least
$N/2+\log(N)/(2\log(4))$ at threshold two. -/
theorem explicit_logarithmic_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
      (N : ℝ) / 2 + (2 * Real.log 4)⁻¹ * Real.log N ≤ A.card := by
  obtain ⟨A, hA, hadm, hcard⟩ := exists_admissible_two_log N hN
  refine ⟨A, hA, hadm, ?_⟩
  let m := Nat.log 4 (N / 2) + 1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by simp [m])
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₂₄ : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hNm : N < 2 * 4 ^ m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (N / 2)
    change N / 2 < 4 ^ m at h
    omega
  have hlog : Real.log (N : ℝ) ≤ Real.log 2 + (m : ℝ) * Real.log 4 := by
    calc
      _ ≤ Real.log (2 * (4 : ℝ)^m) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hNm.le
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hmul : Real.log 4 ≤ (m : ℝ) * Real.log 4 := by
    simpa using mul_le_mul_of_nonneg_right hm h₄.le
  have hgain : (2 * Real.log 4)⁻¹ * Real.log (N : ℝ) ≤ (m : ℝ) := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hhalf : (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    have h : N ≤ ((N + 1) / 2) * 2 := by omega
    exact_mod_cast h
  change A.card = (N + 1) / 2 + m at hcard
  rw [hcard, Nat.cast_add]
  linarith

/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  exact ⟨(2 * Real.log 4)⁻¹, by positivity, 2, explicit_logarithmic_lower_bound⟩

end Erdos635
