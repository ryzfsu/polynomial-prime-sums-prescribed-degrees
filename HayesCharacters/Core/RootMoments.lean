/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.FormalEuler
public import HayesCharacters.Core.Statements

@[expose] public section

open scoped BigOperators
namespace HayesCharacters
open PowerSeries
open FormalEuler
noncomputable section

theorem coeff_X_derivative (f : S) (i : ℕ) :
    coeff i (X * PowerSeries.derivative (R := ℂ) f) = coeff i f * i := by
  cases i <;> simp [coeff_succ_X_mul, coeff_derivative]

private theorem coeff_mul_congr_through {f f' g g' : S} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f = coeff i f')
    (hg : ∀ i ≤ n, coeff i g = coeff i g') :
    ∀ i ≤ n, coeff i (f*g) = coeff i (f'*g') := by
  intro i hi
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = i := by simpa using hp
  rw [hf _ (by omega), hg _ (by omega)]

theorem ld_congr_through {f g : S} {n : ℕ}
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    ∀ i ≤ n, coeff i (ld f) = coeff i (ld g) := by
  have hleft : ld f * f = X * PowerSeries.derivative (R := ℂ) f := by
    rw [ld, mul_assoc, PowerSeries.inv_mul_cancel f hf, mul_one]
  have hright : ld g * g = X * PowerSeries.derivative (R := ℂ) g := by
    rw [ld, mul_assoc, PowerSeries.inv_mul_cancel g hg, mul_one]
  have hg' : ∀ i ≤ n, coeff i (ld f * g) = coeff i (ld g * g) := by
    intro i hi
    rw [← coeff_mul_congr_through (fun _ _ => rfl) h i hi, hleft, hright,
      coeff_X_derivative, coeff_X_derivative, h i hi]
  have hh := coeff_mul_congr_through hg' (g := g⁻¹) (g' := g⁻¹) (fun _ _ => rfl)
  simpa only [mul_assoc, PowerSeries.mul_inv_cancel g hg, mul_one] using hh

theorem root_product_series (rs : List ℂ) :
    ((inverseRootPolynomial rs : Polynomial ℂ) : S) = (rs.map lin).prod := by
  induction rs with
  | nil => simp [inverseRootPolynomial]
  | cons a rs ih =>
    change (((1 - Polynomial.C a * Polynomial.X) * inverseRootPolynomial rs : Polynomial ℂ) : S)
      = lin a * (rs.map lin).prod
    push_cast
    rw [ih]
    rfl

theorem nonprincipal_root_moment {K : Type*} [Field K] [Fintype K]
    {M : Poly K} (roots : DirichletChar K M → List ℂ) (hr : RootsKnown K roots)
    (χ : DirichletChar K M) (hc : χ ≠ 1) (j : ℕ) (hj : 0 < j) :
    coeff j (ld (mk (dirichletLCoeff K (toHayes K χ)))) =
      -((roots χ).map (fun α => α^j)).sum := by
  have hs : (mk (dirichletLCoeff K (toHayes K χ)) : S) = ((roots χ).map lin).prod := by
    rw [← root_product_series]
    ext i
    rw [coeff_mk, Polynomial.coeff_coe, hr χ hc i]
  rw [hs]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact coeff_ld_roots _ _

theorem principal_root_moment (q : ℂ) (f : S) (n : ℕ) (hn : 0 < n)
    (h : ∀ i ≤ n, coeff i f = q^i) : coeff n (ld f) = q^n := by
  have hg : constantCoeff (geom q) ≠ 0 := by simp [geom, ← coeff_zero_eq_constantCoeff]
  have hf : constantCoeff f ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, h 0 (by omega), pow_zero]
    exact one_ne_zero
  rw [ld_congr_through hf hg (g := geom q) (fun i hi => by simpa [geom] using h i hi) n le_rfl,
    geom_inv, ld_inv _ (by simp [lin]), map_neg]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_ld_lin, neg_neg]

end
end HayesCharacters

#print axioms HayesCharacters.nonprincipal_root_moment
#print axioms HayesCharacters.principal_root_moment
