/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.Statements

@[expose] public section

open Polynomial

namespace HayesCharacters
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The Hayes weight has modulus at most one for every monic modulus. -/
theorem hayesValue_norm_le_one_of_monic {M : Poly K} (hM : M.Monic)
    (χ : HayesChar K M) (P : Poly K) : ‖hayesValue K χ P‖ ≤ 1 := by
  classical
  letI : Finite (Residue K M) :=
    Finite.of_injective (AdjoinRoot.powerBasisAux' hM).equivFun
      (AdjoinRoot.powerBasisAux' hM).equivFun.injective
  unfold hayesValue
  dsimp only
  split
  · exact (χ.norm_apply _).le
  · simp

/-- This includes (k = 0), when the quotient has a single element. -/
theorem dirichletWeight_norm_le_one (k : ℕ) (χ : DirichletChar K (X ^ k))
    (P : Poly K) : ‖hayesValue K (toHayes K χ) P‖ ≤ 1 :=
  hayesValue_norm_le_one_of_monic (monic_X.pow k) _ P

/-- A prime of degree at least two maps to a unit modulo every power of X. -/
theorem isUnit_residue_X_pow_of_irreducible (k : ℕ) {P : Poly K}
    (hP : Irreducible P) (hj : 2 ≤ P.natDegree) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X : Poly K) ^ k}) P) := by
  let f := AdjoinRoot.mk ((X : Poly K) ^ k)
  have hX : ¬ P ∣ (X : Poly K) := by
    intro hd
    have hle := natDegree_le_of_dvd hd (X_ne_zero : (X : Poly K) ≠ 0)
    rw [natDegree_X] at hle
    omega
  obtain ⟨a, b, hab⟩ : IsCoprime P ((X : Poly K) ^ k) :=
    ((hP.isCoprime_or_dvd X).resolve_right hX).pow_right
  have hzero : f ((X : Poly K) ^ k) = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have hmul : f P * f a = 1 := by
    have hh := congrArg f hab
    simpa [map_add, map_mul, hzero, mul_comm] using hh
  exact isUnit_iff_exists_inv.mpr ⟨f a, hmul⟩

/-- The principal weight on any irreducible of degree at least two is one. -/
theorem principal_dirichletWeight_eq_one (k : ℕ) {P : Poly K}
    (hP : Irreducible P) (hj : 2 ≤ P.natDegree) :
    hayesValue K (toHayes K (1 : DirichletChar K (X ^ k))) P = 1 := by
  classical
  simp [hayesValue, isUnit_residue_X_pow_of_irreducible k hP hj, toHayes]

end
end HayesCharacters

#print axioms HayesCharacters.dirichletWeight_norm_le_one
#print axioms HayesCharacters.principal_dirichletWeight_eq_one
