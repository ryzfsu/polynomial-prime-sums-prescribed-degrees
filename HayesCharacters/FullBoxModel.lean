/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.Statements
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

open Polynomial

namespace HayesCharacters.MomentBounds
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Truncated (ell : ℕ) := Residue K ((X : Poly K) ^ (ell + 1))

abbrev truncMk (ell : ℕ) : Poly K →+* Truncated K ell := Ideal.Quotient.mk _

def constant (ell : ℕ) : Truncated K ell →+* K :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, map_pow]
    simp)

@[simp] theorem constant_mk (ell : ℕ) (f : Poly K) :
    constant K ell (truncMk K ell f) = f.coeff 0 := rfl

def constSection (ell : ℕ) : K →+* Truncated K ell :=
  (truncMk K ell).comp Polynomial.C

@[simp] theorem constant_section (ell : ℕ) (a : K) :
    constant K ell (constSection K ell a) = a := by simp [constSection]

theorem trunc_nilpotent (ell : ℕ) {a : Truncated K ell}
    (ha : constant K ell a = 0) : IsNilpotent a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr ha
  use ell + 1
  rw [map_mul, mul_pow, ← map_pow]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), zero_mul]

theorem trunc_isUnit (ell : ℕ) {a : Truncated K ell}
    (ha : constant K ell a = 1) : IsUnit a := by
  have hnil : IsNilpotent (a - 1) := trunc_nilpotent K ell (by simp [ha])
  simpa using hnil.isUnit_add_right_of_commute (isUnit_one : IsUnit (1 : Truncated K ell))
    (Commute.all _ _)

def TopGroup (ell : ℕ) : Subgroup (Truncated K ell)ˣ :=
  (Units.map (constant K ell).toMonoidHom).ker

abbrev Top (ell : ℕ) := ↥(TopGroup K ell)

def topOfConstOne (ell : ℕ) (a : Truncated K ell)
    (ha : constant K ell a = 1) : Top K ell :=
  ⟨(trunc_isUnit K ell ha).unit, Units.ext (by simpa using ha)⟩

@[simp] theorem topOfConstOne_val (ell : ℕ) (a : Truncated K ell)
    (ha : constant K ell a = 1) :
    ((topOfConstOne K ell a ha).val : Truncated K ell) = a := IsUnit.unit_spec _

theorem constant_top (ell : ℕ) (a : Top K ell) :
    constant K ell (a.val : Truncated K ell) = 1 :=
  congrArg Units.val a.property

def TopFiber (ell : ℕ) := {a : Truncated K ell // constant K ell a = 1}

def topEquivFiber (ell : ℕ) : Top K ell ≃ TopFiber K ell where
  toFun a := ⟨a.val.val, constant_top K ell a⟩
  invFun a := topOfConstOne K ell a.val a.property
  left_inv a := Subtype.ext (Units.ext (topOfConstOne_val K ell _ _))
  right_inv a := Subtype.ext (topOfConstOne_val K ell a.val a.property)

def truncEquiv (ell : ℕ) : Truncated K ell ≃ K × TopFiber K ell where
  toFun a := ⟨constant K ell a,
    ⟨a - constSection K ell (constant K ell a) + 1, by simp⟩⟩
  invFun p := p.2.val - 1 + constSection K ell p.1
  left_inv a := by
    change a - constSection K ell (constant K ell a) + 1 - 1 +
      constSection K ell (constant K ell a) = a
    abel
  right_inv p := by
    have h : constant K ell (p.2.val - 1 + constSection K ell p.1) = p.1 := by
      simp [p.2.property]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change p.2.val - 1 + constSection K ell p.1 -
        constSection K ell (constant K ell (p.2.val - 1 + constSection K ell p.1)) + 1 = p.2.val
      rw [h]
      abel

theorem top_card (ell : ℕ) : Nat.card (Top K ell) = Fintype.card K ^ ell := by
  have h : Nat.card (Truncated K ell) = Fintype.card K ^ (ell + 1) := by
    change Nat.card (AdjoinRoot ((X : Poly K) ^ (ell + 1))) = _
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' (monic_X_pow (ell + 1))).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr (truncEquiv K ell), Nat.card_prod, Nat.card_eq_fintype_card,
    pow_succ', ← Nat.card_congr (topEquivFiber K ell)] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

/-- The leading coefficient is normalized to one on the monic source. -/
def topClass (ell : ℕ) (P : Poly K) (hP : P.Monic) : Top K ell :=
  topOfConstOne K ell (truncMk K ell P.reverse) (by simp [hP.leadingCoeff])

theorem topClass_mul (ell : ℕ) (P Q : Poly K) (hP : P.Monic) (hQ : Q.Monic) :
    topClass K ell (P * Q) (hP.mul hQ) = topClass K ell P hP * topClass K ell Q hQ := by
  apply Subtype.ext
  apply Units.ext
  change ((topClass K ell (P*Q) (hP.mul hQ)).val : Truncated K ell) =
    ((topClass K ell P hP).val : Truncated K ell) * ((topClass K ell Q hQ).val : Truncated K ell)
  simp [topClass, Polynomial.reverse_mul_of_domain]

theorem topClass_eq_iff (ell : ℕ) (P Q : Poly K) (hP : P.Monic) (hQ : Q.Monic) :
    topClass K ell P hP = topClass K ell Q hQ ↔
      ∀ i ≤ ell, P.reverse.coeff i = Q.reverse.coeff i := by
  have h : topClass K ell P hP = topClass K ell Q hQ ↔
      truncMk K ell P.reverse = truncMk K ell Q.reverse := by
    constructor
    · intro he
      simpa only [topClass, topOfConstOne_val] using congrArg (fun u : Top K ell => u.val.val) he
    · intro he
      apply Subtype.ext
      apply Units.ext
      simpa [topClass] using he
  rw [h, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero, Nat.lt_succ_iff]

abbrev FullBoxChar (M : Poly K) (ell : ℕ) :=
  AddChar (Additive ((Residue K M)ˣ × Top K ell)) ℂ

def fullBoxValue {M : Poly K} {ell : ℕ} (χ : FullBoxChar K M ell) (P : Poly K) : ℂ := by
  classical
  let r := Ideal.Quotient.mk (Ideal.span {M}) P
  exact if hP : P.Monic then if hr : IsUnit r then
    χ (Additive.ofMul (hr.unit, topClass K ell P hP)) else 0 else 0

/-- Inverse-root input for characters of the complete residue and coefficient group. -/
def FullBoxHayesWeil : Prop :=
  ∀ (M : Poly K), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar K M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell ∧
      (∀ α ∈ roots, ‖α‖ = Real.sqrt (Fintype.card K) ∨ ‖α‖ = 1) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics K n, fullBoxValue K χ P

#print axioms top_card
#print axioms topClass_mul
#print axioms topClass_eq_iff
end
end HayesCharacters.MomentBounds
