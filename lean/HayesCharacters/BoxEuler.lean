/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel
public import HayesCharacters.Core.UniversalMean

@[expose] public section

open Polynomial PowerSeries
open scoped BigOperators
open HayesCharacters.FormalEuler HayesCharacters.ArithmeticEuler

namespace HayesCharacters.MomentBounds
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {M : Poly K} {ell : ℕ}

theorem fullBoxValue_mul_monic (χ : FullBoxChar K M ell) {A B : Poly K}
    (hA : A.Monic) (hB : B.Monic) :
    fullBoxValue K χ (A * B) = fullBoxValue K χ A * fullBoxValue K χ B := by
  classical
  unfold fullBoxValue
  dsimp only
  rw [dite_eq_left (hA.mul hB), dite_eq_left hA, dite_eq_left hB, map_mul, topClass_mul K ell A B hA hB]
  let a := Ideal.Quotient.mk (Ideal.span {M}) A
  let b := Ideal.Quotient.mk (Ideal.span {M}) B
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left (ha.mul hb)]
      have hu : (ha.mul hb).unit = ha.unit * hb.unit := Units.ext (by simp [IsUnit.unit_spec])
      rw [hu]
      exact χ.map_add_eq_mul (Additive.ofMul (ha.unit, topClass K ell A hA))
        (Additive.ofMul (hb.unit, topClass K ell B hB))
    · rw [dite_eq_right hb, dite_eq_right (fun (h : IsUnit (a * b)) => hb (IsUnit.mul_iff.mp h).2), mul_zero]
  · rw [dite_eq_right ha, dite_eq_right (fun (h : IsUnit (a * b)) => ha (IsUnit.mul_iff.mp h).1), zero_mul]

theorem fullBoxValue_one (χ : FullBoxChar K M ell) : fullBoxValue K χ 1 = 1 := by
  classical
  unfold fullBoxValue
  dsimp only
  rw [dite_eq_left monic_one, map_one, dite_eq_left isUnit_one]
  have hu : (isUnit_one : IsUnit (1 : Residue K M)).unit = 1 := Units.ext (by simp)
  have ht : topClass K ell 1 monic_one = 1 := by
    have h := topClass_mul K ell 1 1 monic_one monic_one
    simp only [mul_one] at h
    exact (mul_left_cancel (show topClass K ell 1 monic_one * 1 =
      topClass K ell 1 monic_one * topClass K ell 1 monic_one by simpa using h)).symm
  rw [hu, ht]
  exact χ.map_zero_eq_one

theorem fullBoxValue_norm_le_one (hM : M.Monic)
    (χ : FullBoxChar K M ell) (P : Poly K) : ‖fullBoxValue K χ P‖ ≤ 1 := by
  classical
  letI : Finite (Residue K M) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hM).equivFun
      (AdjoinRoot.powerBasisAux' hM).equivFun.injective
  letI : Finite (Truncated K ell) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' (monic_X_pow (ell + 1) : ((X : Poly K) ^ (ell + 1)).Monic)).equivFun
      (AdjoinRoot.powerBasisAux' (monic_X_pow (ell + 1) : ((X : Poly K) ^ (ell + 1)).Monic)).equivFun.injective
  unfold fullBoxValue
  dsimp only
  split
  · split
    · exact (χ.norm_apply _).le
    · simp
  · simp

theorem fullBox_log_derivative (χ : FullBoxChar K M ell) (roots : List ℂ)
    (hr : ∀ n, (inverseRootPolynomial roots).coeff n = ∑ P ∈ monics K n, fullBoxValue K χ P)
    (j : ℕ) (hj : 0 < j) :
    primePowerCoeff (fullBoxValue K χ) j = -((roots.map (fun α => α ^ j)).sum) := by
  have hs : monicSeries (fullBoxValue K χ) = (roots.map lin).prod := by
    rw [← root_product_series]
    ext n
    rw [monicSeries, coeff_mk, Polynomial.coeff_coe, hr]
    rfl
  rw [← coeff_ld_monicSeries (fullBoxValue K χ)
    (by rw [fullBoxValue_one]; exact one_ne_zero)
    (fun _ _ => fullBoxValue_mul_monic χ), hs]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact coeff_ld_roots _ _

theorem weighted_fullBoxPrime_bound (weil : FullBoxHayesWeil K)
    (hM : M.Monic) {j : ℕ} (hj : 0 < j) (χ : FullBoxChar K M ell) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, fullBoxValue K χ P‖ ≤
      (((M.natDegree + ell : ℕ) : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j := by
  classical
  obtain ⟨rs, hlen, habs, hcoeff⟩ := weil M hM ell χ hχ
  let w := fullBoxValue K χ
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  have hq : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := K))
  have he := norm_primePowerCoeff_sub_weighted_primes_le_univ w j hj
    (fun _ P _ => fullBoxValue_norm_le_one hM χ P)
  apply primeSum_norm_of_inverseRoots_univ _ hq p (primePowerCoeff w j - p) rs j _ hlen habs _ he
  have heq : p + (primePowerCoeff w j - p) = primePowerCoeff w j := by abel
  rw [heq]
  exact fullBox_log_derivative χ rs hcoeff j hj

#print axioms weighted_fullBoxPrime_bound
end
end HayesCharacters.MomentBounds
