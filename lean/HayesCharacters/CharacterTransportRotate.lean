/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesCharacters.MomentBounds
noncomputable section

def WeilHayesLinearAt (a : ZMod 3) (e ell : ℕ) : Prop :=
  let M : Poly (ZMod 3) := (Polynomial.X - Polynomial.C a)^e
  ∀ (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ e + ell - 1 ∧
      (∀ α ∈ roots, ‖α‖ = Real.sqrt 3 ∨ ‖α‖ = 1) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P

theorem inverseRootPolynomial_rotate (c : ℂ) (roots : List ℂ) :
    inverseRootPolynomial (roots.map (fun α => α * c)) =
      (inverseRootPolynomial roots).comp (C c * X) := by
  induction roots with
  | nil => simp [inverseRootPolynomial]
  | cons α roots ih =>
    simp only [inverseRootPolynomial, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_comp, sub_comp, one_comp, mul_comp, C_comp, X_comp, ← ih, map_mul]
    ring

theorem comp_scale_coeff (p : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    (p.comp (C c * X)).coeff n = p.coeff n * c^n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, coeff_add, hp, hq, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]
    by_cases hn : m = n
    · subst m
      simp
    · simp [coeff_monomial, hn]

theorem inverseRootPolynomial_rotate_coeff (c : ℂ) (roots : List ℂ) (n : ℕ) :
    (inverseRootPolynomial (roots.map (fun α => α * c))).coeff n =
      (inverseRootPolynomial roots).coeff n * c^n := by
  rw [inverseRootPolynomial_rotate, comp_scale_coeff]

#print axioms inverseRootPolynomial_rotate_coeff
end
end HayesCharacters.MomentBounds
