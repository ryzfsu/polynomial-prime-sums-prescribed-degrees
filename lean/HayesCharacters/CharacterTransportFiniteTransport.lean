/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportFiniteQuotient

@[expose] public section

open Polynomial

namespace HayesCharacters.CharacterTransportFiniteTransport

open HayesCharacters.CharacterTransportTranslate
open HayesCharacters.CharacterTransportFiniteQuotient (translateRingHom)

variable {K : Type*} [Field K]

/-- The finite jet algebra at the translated point `a`. -/
noncomputable def atIdeal (a : K) (e : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X - C a) ^ (e)}

/-- The finite jet algebra at zero. -/
noncomputable def zeroIdeal (e : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X : Polynomial K) ^ (e)}

abbrev AtQuotient (a : K) (e : ℕ) := Polynomial K ⧸ atIdeal a e
abbrev ZeroQuotient (e : ℕ) := Polynomial K ⧸ zeroIdeal (K := K) e

private theorem translate_mem_zeroIdeal (a : K) (e : ℕ) {P : Polynomial K}
    (hP : P ∈ atIdeal a e) : translate a P ∈ zeroIdeal (K := K) e := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
  rw [translate_mul, translate_X_sub_C_pow]
  have hpow : (X : Polynomial K) ^ (e) ∈ zeroIdeal (K := K) e := by
    apply Ideal.subset_span
    simp [zeroIdeal]
  simpa [mul_comm] using
    (Ideal.mul_mem_left (zeroIdeal (K := K) e) (translate a Q) hpow)

private theorem translate_neg_mem_atIdeal (a : K) (e : ℕ) {P : Polynomial K}
    (hP : P ∈ zeroIdeal (K := K) e) : translate (-a) P ∈ atIdeal a e := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
  rw [translate_mul]
  have hpow : (X - C a : Polynomial K) ^ (e) ∈ atIdeal a e := by
    apply Ideal.subset_span
    simp [atIdeal]
  have htranslate : translate (-a) ((X : Polynomial K) ^ (e)) =
      (X - C a : Polynomial K) ^ (e) := by
    simp [HayesCharacters.CharacterTransportTranslate.translate, sub_eq_add_neg]
  rw [htranslate]
  simpa [mul_comm] using
    (Ideal.mul_mem_left (atIdeal a e) (translate (-a) Q) hpow)

noncomputable def translateQuotientMap (a : K) (e : ℕ) :
    AtQuotient a e →+* ZeroQuotient (K := K) e :=
  Ideal.Quotient.lift (atIdeal a e)
    ((Ideal.Quotient.mk (zeroIdeal (K := K) e)).comp (translateRingHom a)) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (translate_mem_zeroIdeal a e hP))

noncomputable def translateNegQuotientMap (a : K) (e : ℕ) :
    ZeroQuotient (K := K) e →+* AtQuotient a e :=
  Ideal.Quotient.lift (zeroIdeal (K := K) e)
    ((Ideal.Quotient.mk (atIdeal a e)).comp (translateRingHom (-a))) (by
      intro P hP
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (translate_neg_mem_atIdeal a e hP))

noncomputable def translateTruncEquiv (a : K) (e : ℕ) :
    AtQuotient a e ≃+* ZeroQuotient (K := K) e where
  toFun := translateQuotientMap a e
  invFun := translateNegQuotientMap a e
  left_inv := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (atIdeal a e)
      (translate (-a) (translate a P)) = Ideal.Quotient.mk (atIdeal a e) P
    rw [translate_neg_translate]
  right_inv := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (zeroIdeal (K := K) e)
      (translate a (translate (-a) P)) = Ideal.Quotient.mk (zeroIdeal (K := K) e) P
    rw [translate_neg_translate']
  map_mul' := (translateQuotientMap a e).map_mul
  map_add' := (translateQuotientMap a e).map_add

theorem translateTruncEquiv_mk (a : K) (e : ℕ) (P : K[X]) :
    translateTruncEquiv a e (Ideal.Quotient.mk (atIdeal a e) P) =
      Ideal.Quotient.mk (zeroIdeal (K := K) e) (translate a P) := rfl

#print axioms translateTruncEquiv
#print axioms translateTruncEquiv_mk
end HayesCharacters.CharacterTransportFiniteTransport
