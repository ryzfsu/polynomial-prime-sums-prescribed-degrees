/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.RootMoments
public import HayesCharacters.Core.ArithmeticEuler

@[expose] public section

open scoped BigOperators
open PowerSeries HayesCharacters.FormalEuler HayesCharacters.ArithmeticEuler
namespace HayesCharacters
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {M : Poly K}

theorem nextCoeff_mul_monic {A B : Poly K} (hA : A.Monic) (hB : B.Monic) :
    nextCoeff K (A * B) = nextCoeff K A + nextCoeff K B := by
  simpa [nextCoeff, Polynomial.nextCoeff] using Polynomial.Monic.nextCoeff_mul hA hB

theorem hayesValue_mul_monic (χ : HayesChar K M) {A B : Poly K}
    (hA : A.Monic) (hB : B.Monic) :
    hayesValue K χ (A * B) = hayesValue K χ A * hayesValue K χ B := by
  classical
  unfold hayesValue
  dsimp only
  rw [map_mul, nextCoeff_mul_monic hA hB]
  let a := Ideal.Quotient.mk (Ideal.span {M}) A
  let b := Ideal.Quotient.mk (Ideal.span {M}) B
  change (if h : IsUnit (a * b) then χ (Additive.ofMul h.unit, nextCoeff K A + nextCoeff K B) else 0) =
    (if h : IsUnit a then χ (Additive.ofMul h.unit, nextCoeff K A) else 0) *
    (if h : IsUnit b then χ (Additive.ofMul h.unit, nextCoeff K B) else 0)
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left (ha.mul hb)]
      have hu : (ha.mul hb).unit = ha.unit * hb.unit := by
        apply Units.ext
        simp
      rw [hu]
      exact χ.map_add_eq_mul (Additive.ofMul ha.unit, nextCoeff K A)
        (Additive.ofMul hb.unit, nextCoeff K B)
    · rw [dite_eq_right hb, dite_eq_right (fun (h : IsUnit (a * b)) => hb (IsUnit.mul_iff.mp h).2), mul_zero]
  · rw [dite_eq_right ha, dite_eq_right (fun (h : IsUnit (a * b)) => ha (IsUnit.mul_iff.mp h).1), zero_mul]

theorem hayesValue_one (χ : HayesChar K M) : hayesValue K χ 1 = 1 := by
  classical
  unfold hayesValue
  dsimp only
  rw [map_one, dite_eq_left isUnit_one]
  have hu : (isUnit_one : IsUnit (1 : Residue K M)).unit = 1 := by
    apply Units.ext
    simp
  rw [hu]
  have hz : nextCoeff K (1 : Poly K) = 0 := by simp [nextCoeff]
  rw [hz]
  exact χ.map_zero_eq_one

theorem hayes_log_derivative (χ : HayesChar K M) (roots : List ℂ)
    (hr : ∀ n, (inverseRootPolynomial roots).coeff n = dirichletLCoeff K χ n)
    (j : ℕ) (hj : 0 < j) :
    primePowerCoeff (hayesValue K χ) j = -((roots.map (fun α => α ^ j)).sum) := by
  have hs : monicSeries (hayesValue K χ) = (roots.map lin).prod := by
    rw [← root_product_series]
    ext n
    rw [monicSeries, coeff_mk, Polynomial.coeff_coe, hr]
    rfl
  rw [← coeff_ld_monicSeries (hayesValue K χ)
    (by rw [hayesValue_one]; exact one_ne_zero)
    (fun _ _ => hayesValue_mul_monic χ), hs]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact coeff_ld_roots _ _

end
end HayesCharacters
#print axioms HayesCharacters.hayes_log_derivative
