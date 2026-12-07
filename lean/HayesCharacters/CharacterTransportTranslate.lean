/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open Polynomial

namespace HayesCharacters.CharacterTransportTranslate

variable {K : Type*} [Field K]

/-- Translation by `a` on the argument: `P(X)` is sent to `P(X + a)`. -/
noncomputable def translate (a : K) (P : Polynomial K) : Polynomial K :=
  P.comp (X + C a)

@[simp] theorem translate_zero (a : K) : translate a (0 : Polynomial K) = 0 := by
  simp [translate]

@[simp] theorem translate_one (a : K) : translate a (1 : Polynomial K) = 1 := by
  simp [translate]

theorem translate_add (a : K) (P Q : Polynomial K) :
    translate a (P + Q) = translate a P + translate a Q := by
  simp [translate]

theorem translate_mul (a : K) (P Q : Polynomial K) :
    translate a (P * Q) = translate a P * translate a Q := by
  simp [translate]

@[simp] theorem translate_X_sub_C_pow (a : K) (e : ℕ) :
    translate a ((X - C a) ^ e) = X ^ e := by
  simp [translate]

@[simp] theorem translate_neg_translate (a : K) (P : Polynomial K) :
    translate (-a) (translate a P) = P := by
  unfold translate
  rw [comp_assoc]
  simp

@[simp] theorem translate_neg_translate' (a : K) (P : Polynomial K) :
    translate a (translate (-a) P) = P := by
  simpa using (translate_neg_translate (-a) P)

theorem translate_natDegree (a : K) (P : Polynomial K) :
    (translate a P).natDegree = P.natDegree := by
  simp [translate, natDegree_comp]

theorem translate_monic (a : K) {P : Polynomial K} (hP : P.Monic) :
    (translate a P).Monic := by
  exact hP.comp (monic_X_add_C a) (by simp)

theorem translate_monic_iff (a : K) (P : Polynomial K) :
    (translate a P).Monic ↔ P.Monic := by
  constructor
  · intro h
    have h' := translate_monic (-a) h
    simpa using h'
  · exact translate_monic a

theorem translate_monic_degree_iff (a : K) (P : Polynomial K) (n : ℕ) :
    ((translate a P).Monic ∧ (translate a P).natDegree = n) ↔
      (P.Monic ∧ P.natDegree = n) := by
  rw [translate_monic_iff, translate_natDegree]

theorem translate_dvd_translate_iff (a : K) (P Q : Polynomial K) :
    translate a P ∣ translate a Q ↔ P ∣ Q := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨translate (-a) R, ?_⟩
    calc
      Q = translate (-a) (translate a Q) := by simp
      _ = translate (-a) (translate a P * R) := by rw [hR]
      _ = translate (-a) (translate a P) * translate (-a) R := translate_mul _ _ _
      _ = P * translate (-a) R := by simp
  · rintro ⟨R, hR⟩
    refine ⟨translate a R, ?_⟩
    calc
      translate a Q = translate a (P * R) := by rw [hR]
      _ = translate a P * translate a R := translate_mul _ _ _

theorem sub_C_pow_dvd_iff_translate_X_pow (a : K) (e : ℕ)
    (P : Polynomial K) :
    (X - C a) ^ e ∣ P ↔ X ^ e ∣ translate a P := by
  rw [← translate_X_sub_C_pow a e]
  exact (translate_dvd_translate_iff a ((X - C a) ^ e) P).symm

#print axioms translate_monic_degree_iff
#print axioms translate_dvd_translate_iff
end HayesCharacters.CharacterTransportTranslate
