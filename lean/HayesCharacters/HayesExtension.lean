/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.RootRadius

@[expose] public section

open scoped BigOperators

namespace HayesCharacters

/-- Passing to a fixed arithmetic progression of moments preserves the radius bound. -/
theorem norm_le_of_extension_power_sum (roots : List ℂ)
    {R : ℝ} (hR : 0 < R) {s : ℕ} (hs : s ≠ 0) {C : ℝ} {N : ℕ}
    (h : ∀ r ≥ N,
      ‖∑ z ∈ (roots.map (· ^ s)).toFinset,
        ((roots.map (· ^ s)).count z : ℂ) * z ^ r‖ ≤ C * (R ^ s) ^ r)
    {a : ℂ} (ha : a ∈ roots) : ‖a‖ ≤ R := by
  classical
  have hpow : ‖a ^ s‖ ≤ R ^ s :=
    norm_le_of_list_power_sum_bound (roots.map (· ^ s)) (pow_pos hR _) h
      (List.mem_map_of_mem ha)
  rw [norm_pow] at hpow
  by_contra! hlt
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hlt hR.le hs)

/-- An even exponent clearing every local degree and every prime-to-three order. -/
theorem exists_even_splitting_exponent {ι : Type*} [Fintype ι]
    (degree : ι → ℕ) (hdegree : ∀ i, 0 < degree i) {period : ℕ}
    (hperiod : 0 < period) :
    ∃ s : ℕ, 0 < s ∧ 2 ∣ s ∧ period ∣ s ∧ ∀ i, degree i ∣ s := by
  classical
  refine ⟨2 * period * ∏ i, degree i, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hperiod)
      (Finset.prod_pos fun i _ => hdegree i)
  · exact dvd_mul_of_dvd_left (dvd_mul_right 2 period) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left period 2) _
  · intro i
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem degree (Finset.mem_univ i)) _

/-- Collapse all intermediate norm powers before applying the common tame character. -/
theorem tame_product_power {ι : Type*} [Fintype ι] {G : Type*} [CommMonoid G]
    (u : ι → G) (a b : ι → ℕ) (n : ℕ) :
    (∏ i, (u i ^ a i) ^ b i) ^ n =
      ∏ i, (u i ^ n) ^ (a i * b i) := by
  rw [← Finset.prod_pow]
  simp only [← pow_mul]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.mul_comm n]

end HayesCharacters

#print axioms HayesCharacters.norm_le_of_extension_power_sum
#print axioms HayesCharacters.exists_even_splitting_exponent
#print axioms HayesCharacters.tame_product_power
