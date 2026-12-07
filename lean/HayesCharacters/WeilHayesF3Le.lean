/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.BoxEuler
public import HayesCharacters.WeilHayesF3

@[expose] public section

open Polynomial
open scoped BigOperators
open HayesCharacters.FormalEuler HayesCharacters.ArithmeticEuler

namespace HayesCharacters

/-- A list of inverse roots contributes at most its length times the Weil scale. -/
theorem inverseRootSum_norm_le_univ (q : ℝ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt q) :
    ‖(roots.map (fun a => a ^ j)).sum‖ ≤ (k : ℝ) * (Real.sqrt q)^j := by
  have length_bound (rs : List ℂ)
      (hrs : ∀ a ∈ rs, ‖a‖ ≤ Real.sqrt q) :
      ‖(rs.map (fun a => a ^ j)).sum‖ ≤ (rs.length : ℝ) * (Real.sqrt q)^j := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have ha : ‖a ^ j‖ ≤ (Real.sqrt q)^j := by
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact hrs a (by simp)
      have htail := ih (fun b hb => hrs b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ ‖a^j‖ + ‖(rs.map (fun b => b^j)).sum‖ := norm_add_le _ _
        _ ≤ (Real.sqrt q)^j + (rs.length : ℝ) * (Real.sqrt q)^j :=
          add_le_add ha htail
        _ = ((rs.length : ℝ) + 1) * (Real.sqrt q)^j := by ring
  exact (length_bound roots hroots).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength) (by positivity))

/-- Removing the proper prime powers costs at most twice of the Weil scale. -/
theorem primeSum_norm_of_inverseRoots_le_univ (q : ℝ) (primeSum error : ℂ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt q)
    (hformula : primeSum + error = -(roots.map (fun a => a^j)).sum)
    (herror : ‖error‖ ≤ (2 : ℝ) * (Real.sqrt q)^j) :
    ‖primeSum‖ ≤ ((k : ℝ) + 2) * (Real.sqrt q)^j := by
  have h := inverseRootSum_norm_le_univ q roots j k hlength hroots
  have hp : primeSum = -(roots.map (fun a => a^j)).sum - error :=
    eq_sub_of_add_eq hformula
  calc
    ‖primeSum‖ ≤ ‖(roots.map (fun a => a^j)).sum‖ + ‖error‖ := by
      rw [hp]
      simpa only [norm_neg] using (norm_sub_le (-(roots.map (fun a => a^j)).sum) error)
    _ ≤ (k : ℝ) * (Real.sqrt q)^j + (2 : ℝ) * (Real.sqrt q)^j := add_le_add h herror
    _ = _ := by ring

end HayesCharacters

namespace HayesCharacters.MomentBounds

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {M : Poly K} {ell : ℕ}

def FullBoxHayesWeilLe (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (M : Poly K), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar K M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell ∧
      (∀ α ∈ roots, ‖α‖ ≤ Real.sqrt (Fintype.card K)) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics K n, fullBoxValue K χ P

def WeilHayesF3Le : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell - 1 ∧
      (∀ α ∈ roots, ‖α‖ ≤ Real.sqrt 3) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P

theorem WeilHayesF3.toLe (h : WeilHayesF3) : WeilHayesF3Le := by
  intro M hM ell χ hχ
  obtain ⟨roots, hlength, hradius, hcoeff⟩ := h M hM ell χ hχ
  refine ⟨roots, hlength, ?_, hcoeff⟩
  intro α hα
  rcases hradius α hα with hα' | hα'
  · exact hα'.le
  · rw [hα']
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3)

theorem weighted_fullBoxPrime_bound_le (weil : FullBoxHayesWeilLe K)
    (hM : M.Monic) {j : ℕ} (hj : 0 < j) (χ : FullBoxChar K M ell) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, fullBoxValue K χ P‖ ≤
      (((M.natDegree + ell : ℕ) : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j := by
  classical
  obtain ⟨rs, hlen, habs, hcoeff⟩ := weil M hM ell χ hχ
  let w := fullBoxValue K χ
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  have he := norm_primePowerCoeff_sub_weighted_primes_le_univ w j hj
    (fun _ P _ => fullBoxValue_norm_le_one hM χ P)
  apply primeSum_norm_of_inverseRoots_le_univ _ p (primePowerCoeff w j - p) rs j _ hlen habs _ he
  have heq : p + (primePowerCoeff w j - p) = primePowerCoeff w j := by abel
  rw [heq]
  exact fullBox_log_derivative χ rs hcoeff j hj

#print axioms WeilHayesF3.toLe
#print axioms weighted_fullBoxPrime_bound_le
end
end HayesCharacters.MomentBounds
