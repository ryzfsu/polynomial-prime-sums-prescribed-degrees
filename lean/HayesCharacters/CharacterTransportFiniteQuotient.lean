/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportTranslate

@[expose] public section

open Polynomial

namespace HayesCharacters.CharacterTransportFiniteQuotient

open HayesCharacters.CharacterTransportTranslate

variable {K : Type*} [Field K]

/-- The finite jet algebra at the translated point `a`. -/
noncomputable def atIdeal (a : K) (ell : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X - C a) ^ (ell + 1)}

/-- The finite jet algebra at zero. -/
noncomputable def zeroIdeal (ell : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X : Polynomial K) ^ (ell + 1)}

abbrev AtQuotient (a : K) (ell : ℕ) := Polynomial K ⧸ atIdeal a ell
abbrev ZeroQuotient (ell : ℕ) := Polynomial K ⧸ zeroIdeal (K := K) ell

noncomputable def translateRingHom (a : K) : Polynomial K →+* Polynomial K where
  toFun := translate a
  map_one' := translate_one a
  map_mul' := translate_mul a
  map_zero' := translate_zero a
  map_add' := translate_add a

private theorem translate_mem_zeroIdeal (a : K) (ell : ℕ) {P : Polynomial K}
    (hP : P ∈ atIdeal a ell) : translate a P ∈ zeroIdeal (K := K) ell := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
  rw [translate_mul, translate_X_sub_C_pow]
  have hpow : (X : Polynomial K) ^ (ell + 1) ∈ zeroIdeal (K := K) ell := by
    apply Ideal.subset_span
    simp [zeroIdeal]
  simpa [mul_comm] using
    (Ideal.mul_mem_left (zeroIdeal (K := K) ell) (translate a Q) hpow)

private theorem translate_neg_mem_atIdeal (a : K) (ell : ℕ) {P : Polynomial K}
    (hP : P ∈ zeroIdeal (K := K) ell) : translate (-a) P ∈ atIdeal a ell := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
  rw [translate_mul]
  have hpow : (X - C a : Polynomial K) ^ (ell + 1) ∈ atIdeal a ell := by
    apply Ideal.subset_span
    simp [atIdeal]
  have htranslate : translate (-a) ((X : Polynomial K) ^ (ell + 1)) =
      (X - C a : Polynomial K) ^ (ell + 1) := by
    simp [HayesCharacters.CharacterTransportTranslate.translate, sub_eq_add_neg]
  rw [htranslate]
  simpa [mul_comm] using
    (Ideal.mul_mem_left (atIdeal a ell) (translate (-a) Q) hpow)

noncomputable def translateQuotientMap (a : K) (ell : ℕ) :
    AtQuotient a ell →+* ZeroQuotient (K := K) ell :=
  Ideal.Quotient.lift (atIdeal a ell)
    ((Ideal.Quotient.mk (zeroIdeal (K := K) ell)).comp (translateRingHom a)) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (translate_mem_zeroIdeal a ell hP))

noncomputable def translateNegQuotientMap (a : K) (ell : ℕ) :
    ZeroQuotient (K := K) ell →+* AtQuotient a ell :=
  Ideal.Quotient.lift (zeroIdeal (K := K) ell)
    ((Ideal.Quotient.mk (atIdeal a ell)).comp (translateRingHom (-a))) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (translate_neg_mem_atIdeal a ell hP))

noncomputable def translateTruncEquiv (a : K) (ell : ℕ) :
    AtQuotient a ell ≃+* ZeroQuotient (K := K) ell where
  toFun := translateQuotientMap a ell
  invFun := translateNegQuotientMap a ell
  left_inv := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (atIdeal a ell)
      (translate (-a) (translate a P)) = Ideal.Quotient.mk (atIdeal a ell) P
    rw [translate_neg_translate]
  right_inv := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (zeroIdeal (K := K) ell)
      (translate a (translate (-a) P)) = Ideal.Quotient.mk (zeroIdeal (K := K) ell) P
    rw [translate_neg_translate']
  map_mul' := (translateQuotientMap a ell).map_mul
  map_add' := (translateQuotientMap a ell).map_add

theorem natCard_at_eq_zero (a : K) (ell : ℕ) :
    Nat.card (AtQuotient a ell) = Nat.card (ZeroQuotient (K := K) ell) :=
  Nat.card_congr (translateTruncEquiv a ell).toEquiv

#print axioms translateTruncEquiv
end HayesCharacters.CharacterTransportFiniteQuotient
