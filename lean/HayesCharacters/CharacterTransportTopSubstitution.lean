/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel

@[expose] public section

open Polynomial

namespace HayesCharacters.CharacterTransportTopSubstitution

open HayesCharacters.MomentBounds

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

abbrev Trunc (ell : ℕ) := HayesCharacters.MomentBounds.Truncated K ell

def variableClass (ell : ℕ) : Trunc (K := K) ell :=
  truncMk K ell (X : Polynomial K)

private theorem nilpotent_of_constant_zero (ell : ℕ) {z : Trunc (K := K) ell}
    (hz : constant K ell z = 0) : IsNilpotent z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hz
  use ell + 1
  rw [map_mul, mul_pow, ← map_pow]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]

theorem unit_of_constant_one (ell : ℕ) {z : Trunc (K := K) ell}
    (hz : constant K ell z = 1) : IsUnit z := by
  have hnil : IsNilpotent (z - 1) :=
    nilpotent_of_constant_zero (K := K) ell (by simp [hz])
  simpa using hnil.isUnit_add_right_of_commute
    (isUnit_one : IsUnit (1 : Trunc (K := K) ell)) (Commute.all _ _)

@[simp] theorem constant_variableClass (ell : ℕ) :
    constant K ell (variableClass (K := K) ell) = 0 := by
  simp [variableClass]

theorem variableClass_pow_eq_zero (ell : ℕ) :
    variableClass (K := K) ell ^ (ell + 1) = 0 := by
  have h : truncMk K ell ((X : Polynomial K) ^ (ell + 1)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  simpa [variableClass, map_pow] using h

def denominator (ell : ℕ) (a : K) : Trunc (K := K) ell :=
  1 + truncMk K ell (C a) * variableClass (K := K) ell

@[simp] theorem constant_denominator (ell : ℕ) (a : K) :
    constant K ell (denominator (K := K) ell a) = 1 := by
  simp [denominator, variableClass]

noncomputable def denominatorUnit (ell : ℕ) (a : K) : (Trunc (K := K) ell)ˣ :=
  (unit_of_constant_one (K := K) ell (constant_denominator (K := K) ell a)).unit

@[simp] theorem denominatorUnit_val (ell : ℕ) (a : K) :
    (denominatorUnit (K := K) ell a).val = denominator (K := K) ell a :=
  IsUnit.unit_spec _

noncomputable def substitutionPoint (ell : ℕ) (a : K) : Trunc (K := K) ell :=
  variableClass (K := K) ell * ↑((denominatorUnit (K := K) ell a)⁻¹)

@[simp] theorem constant_substitutionPoint (ell : ℕ) (a : K) :
    constant K ell (substitutionPoint (K := K) ell a) = 0 := by
  simp [substitutionPoint, variableClass]

theorem substitutionPoint_pow_eq_zero (ell : ℕ) (a : K) :
    substitutionPoint (K := K) ell a ^ (ell + 1) = 0 := by
  rw [substitutionPoint, mul_pow, variableClass_pow_eq_zero, zero_mul]

noncomputable def polynomialSubstitution (ell : ℕ) (a : K) :
    Polynomial K →+* Trunc (K := K) ell :=
  (Polynomial.aeval (substitutionPoint (K := K) ell a)).toRingHom

noncomputable def substitution (ell : ℕ) (a : K) :
    Trunc (K := K) ell →+* Trunc (K := K) ell :=
  Ideal.Quotient.lift (Ideal.span {(X : Polynomial K) ^ (ell + 1)})
    (polynomialSubstitution (K := K) ell a) (by
      intro P hP
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      simp [polynomialSubstitution, map_mul, map_pow,
        substitutionPoint_pow_eq_zero])

@[simp] theorem substitution_variableClass (ell : ℕ) (a : K) :
    substitution (K := K) ell a (variableClass (K := K) ell) =
      substitutionPoint (K := K) ell a := by
  simp [substitution, polynomialSubstitution, variableClass]

@[simp] theorem substitution_constantClass (ell : ℕ) (a c : K) :
    substitution (K := K) ell a (truncMk K ell (C c)) = truncMk K ell (C c) := by
  simp [substitution, polynomialSubstitution]
  rfl

private theorem quotientRingHom_ext {S : Type*} [Semiring S] (ell : ℕ)
    (f g : Trunc (K := K) ell →+* S)
    (hC : ∀ c : K, f (truncMk K ell (C c)) = g (truncMk K ell (C c)))
    (hX : f (variableClass (K := K) ell) = g (variableClass (K := K) ell)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      change f (truncMk K ell (C c)) * f (variableClass (K := K) ell)^n =
        g (truncMk K ell (C c)) * g (variableClass (K := K) ell)^n
      rw [hC c, hX]

theorem one_sub_mul_substitutionPoint (ell : ℕ) (a : K) :
    (1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a) *
        (denominatorUnit (K := K) ell a).val = 1 := by
  rw [denominatorUnit_val, substitutionPoint, denominator]
  let c := truncMk K ell (C a)
  let x := variableClass (K := K) ell
  let z := ((denominatorUnit (K := K) ell a)⁻¹).val
  have hdz : (1 + c * x) * z = 1 := by
    change denominator (K := K) ell a * z = 1
    rw [← denominatorUnit_val]
    simp [z]
  calc
    (1 - c * (x * z)) * (1 + c * x) =
        (1 + c * x) - (c * x * z) * (1 + c * x) := by ring
    _ = (1 + c * x) - c * x := by
      congr 1
      calc
        (c * x * z) * (1 + c * x) = (c * x) * (z * (1 + c * x)) := by ring
        _ = c * x := by rw [mul_comm z (1 + c * x), hdz]; simp
    _ = 1 := by ring

theorem one_sub_substitutionPoint_eq_inv (ell : ℕ) (a : K) :
    1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a =
      ↑((denominatorUnit (K := K) ell a)⁻¹) := by
  let d := (denominatorUnit (K := K) ell a).val
  let z := ((denominatorUnit (K := K) ell a)⁻¹).val
  have hdz : d * z = 1 := by simp [d, z]
  have hprod : (1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a) * d = 1 := by
    simpa [d] using one_sub_mul_substitutionPoint (K := K) ell a
  calc
    1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a =
        (1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a) * 1 := by ring
    _ = (1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a) * (d * z) := by
      rw [hdz]
    _ = ((1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a) * d) * z := by ring
    _ = 1 * z := by rw [hprod]
    _ = z := by simp [z]

theorem substitution_denominator_neg (ell : ℕ) (a : K) :
    substitution (K := K) ell a (denominator (K := K) ell (-a)) =
      ↑((denominatorUnit (K := K) ell a)⁻¹) := by
  rw [denominator, map_add, map_mul, substitution_constantClass, substitution_variableClass]
  simp only [map_one]
  calc
    1 + truncMk K ell (C (-a)) * substitutionPoint (K := K) ell a =
        1 - truncMk K ell (C a) * substitutionPoint (K := K) ell a := by
      rw [map_neg, map_neg, sub_eq_add_neg]
      congr 1
      apply eq_neg_of_add_eq_zero_left
      rw [← add_mul, neg_add_cancel, zero_mul]
    _ = ↑((denominatorUnit (K := K) ell a)⁻¹) :=
      one_sub_substitutionPoint_eq_inv (K := K) ell a

private theorem units_map_inv {R S : Type*} [Monoid R] [Monoid S]
    (f : R →* S) (u : Rˣ) : Units.map f (u⁻¹) = (Units.map f u)⁻¹ := by
  apply Units.ext
  simp

private theorem map_unit_inv_val {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (u : Rˣ) :
    f (↑(u⁻¹) : R) = ↑((Units.map f.toMonoidHom u)⁻¹) := by
  have h := congrArg Units.val (units_map_inv f.toMonoidHom u)
  simpa using h

theorem substitution_map_denominatorUnit_neg (ell : ℕ) (a : K) :
    Units.map (substitution (K := K) ell a).toMonoidHom
        (denominatorUnit (K := K) ell (-a)) =
      (denominatorUnit (K := K) ell a)⁻¹ := by
  apply Units.ext
  simpa using substitution_denominator_neg (K := K) ell a

theorem substitutionPoint_neg (ell : ℕ) (a : K) :
    substitution (K := K) ell a (substitutionPoint (K := K) ell (-a)) =
      variableClass (K := K) ell := by
  rw [substitutionPoint, map_mul, substitution_variableClass]
  rw [map_unit_inv_val, substitution_map_denominatorUnit_neg]
  simp only [inv_inv, substitutionPoint]
  rw [mul_assoc]
  change _ * ((↑((denominatorUnit (K := K) ell a)⁻¹) : Trunc (K := K) ell) * ↑(denominatorUnit (K := K) ell a)) = _
  simp only [Units.inv_mul, mul_one]

theorem substitutionPoint_neg' (ell : ℕ) (a : K) :
    substitution (K := K) ell (-a) (substitutionPoint (K := K) ell a) =
      variableClass (K := K) ell := by
  simpa using substitutionPoint_neg (K := K) ell (-a)

theorem constant_substitution_hom (ell : ℕ) (a : K) :
    (constant K ell).comp (substitution (K := K) ell a) = constant K ell := by
  apply quotientRingHom_ext (K := K) ell
  · intro c
    simp
  · simp [substitution_variableClass]

noncomputable def substitutionEquiv (ell : ℕ) (a : K) :
    Trunc (K := K) ell ≃+* Trunc (K := K) ell where
  toFun := substitution (K := K) ell a
  invFun := substitution (K := K) ell (-a)
  left_inv := by
    intro z
    have h := quotientRingHom_ext (K := K) ell
      ((substitution (K := K) ell (-a)).comp (substitution (K := K) ell a)) (RingHom.id _)
      (by intro c; simp) (by simp [substitution_variableClass, substitutionPoint_neg'])
    exact congrArg (fun f : Trunc (K := K) ell →+* Trunc (K := K) ell => f z) h
  right_inv := by
    intro z
    have h := quotientRingHom_ext (K := K) ell
      ((substitution (K := K) ell a).comp (substitution (K := K) ell (-a))) (RingHom.id _)
      (by intro c; simp) (by simp [substitution_variableClass, substitutionPoint_neg])
    exact congrArg (fun f : Trunc (K := K) ell →+* Trunc (K := K) ell => f z) h
  map_mul' := (substitution (K := K) ell a).map_mul
  map_add' := (substitution (K := K) ell a).map_add

@[simp] theorem constant_substitution (ell : ℕ) (a : K) (z : Trunc (K := K) ell) :
    constant K ell (substitutionEquiv (K := K) ell a z) = constant K ell z := by
  have h := congrArg (fun f : Trunc (K := K) ell →+* K => f z)
    (constant_substitution_hom (K := K) ell a)
  simpa [substitutionEquiv] using h

#print axioms substitutionEquiv
#print axioms constant_substitution
end
end HayesCharacters.CharacterTransportTopSubstitution
