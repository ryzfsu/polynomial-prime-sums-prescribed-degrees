/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportTopSubstitution
public import HayesCharacters.CharacterTransportReverseTranslation

@[expose] public section

open Polynomial
namespace HayesCharacters.CharacterTransportTopSubstitution

open HayesCharacters.MomentBounds HayesCharacters.CharacterTransportTranslate
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def topDenominator (ell : ℕ) (a : K) : Top K ell :=
  ⟨denominatorUnit (K := K) ell a, Units.ext (by
    change constant K ell ((denominatorUnit (K := K) ell a).val) = 1
    simp)⟩

def topSubstitution (ell : ℕ) (a : K) : Top K ell →* Top K ell where
  toFun t := ⟨Units.map (substitution (K := K) ell a).toMonoidHom t.val,
    Units.ext (by
      change constant K ell (substitution (K := K) ell a t.val.val) = 1
      change constant K ell (substitutionEquiv (K := K) ell a t.val.val) = 1
      rw [constant_substitution]
      exact congrArg Units.val t.property)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' _ _ := by
    apply Subtype.ext
    exact map_mul _ _ _

theorem topSubstitution_neg (ell : ℕ) (a : K) (t : Top K ell) :
    topSubstitution ell (-a) (topSubstitution ell a t) = t := by
  apply Subtype.ext
  apply Units.ext
  exact (substitutionEquiv (K := K) ell a).left_inv t.val.val

private theorem eval₂_class (ell : ℕ) (P : K[X]) :
    eval₂ ((truncMk K ell).comp C) (variableClass (K := K) ell) P =
      truncMk K ell P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [eval₂_add, map_add, hP, hQ]
  | monomial n c =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

private theorem eval₂_substitutionPoint (ell : ℕ) (a : K) (P : K[X]) :
    eval₂ ((truncMk K ell).comp C) (substitutionPoint (K := K) ell a) P =
      substitution (K := K) ell a (truncMk K ell P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [eval₂_add, map_add, map_add, hP, hQ]
  | monomial n c =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      substitution_constantClass]
    change _ = _ * substitution (K := K) ell a (variableClass (K := K) ell) ^ n
    rw [substitution_variableClass]
    rfl

private theorem topClass_val (ell : ℕ) (P : K[X]) (hP : P.Monic) :
    (topClass K ell P hP).val.val = truncMk K ell P.reverse := by
  unfold topClass
  exact IsUnit.unit_spec _

theorem topClass_translate (ell : ℕ) (a : K) (P : K[X]) (hP : P.Monic) :
    topClass K ell (translate a P) (translate_monic a hP) =
      topDenominator ell a ^ P.natDegree * topSubstitution ell a (topClass K ell P hP) := by
  apply Subtype.ext
  apply Units.ext
  change (topClass K ell (translate a P) (translate_monic a hP)).val.val =
    (denominatorUnit (K := K) ell a).val ^ P.natDegree *
      substitution (K := K) ell a (topClass K ell P hP).val.val
  rw [topClass_val, topClass_val, denominatorUnit_val, ← eval₂_class ell (translate a P).reverse,
    ← eval₂_substitutionPoint ell a P.reverse]
  apply eval_reverse_translate
  · change variableClass (K := K) ell * ↑((denominatorUnit (K := K) ell a)⁻¹) *
      denominator (K := K) ell a = variableClass (K := K) ell
    rw [← denominatorUnit_val, mul_assoc]
    have hi : ((denominatorUnit (K := K) ell a)⁻¹).val *
        (denominatorUnit (K := K) ell a).val = 1 :=
      (denominatorUnit (K := K) ell a).inv_val
    rw [hi, mul_one]
  · rfl

#print axioms topSubstitution_neg
#print axioms topClass_translate
end
end HayesCharacters.CharacterTransportTopSubstitution
