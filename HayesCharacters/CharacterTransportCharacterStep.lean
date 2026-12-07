/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportTopTransport
public import HayesCharacters.CharacterTransportLayerBijection

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesCharacters.MomentBounds

open HayesCharacters.CharacterTransportTranslate HayesCharacters.CharacterTransportTopSubstitution
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
variable {M N : Poly K}

def translateBox (ell : ℕ) (a : K) (E : Residue K M ≃+* Residue K N) :
    ((Residue K M)ˣ × Top K ell) →* ((Residue K N)ˣ × Top K ell) where
  toFun p := (Units.map E.toMonoidHom p.1, topSubstitution ell a p.2)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' p q := Prod.ext (map_mul _ p.1 q.1) (map_mul _ p.2 q.2)

theorem translateBox_left_inv (ell : ℕ) (a : K) (E : Residue K M ≃+* Residue K N)
    (p : (Residue K M)ˣ × Top K ell) :
    translateBox ell (-a) E.symm (translateBox ell a E p) = p := by
  refine Prod.ext ?_ (topSubstitution_neg ell a p.2)
  apply Units.ext
  exact E.symm_apply_apply p.1.val

def translateCharacter (ell : ℕ) (a : K) (E : Residue K M ≃+* Residue K N)
    (χ : FullBoxChar K N ell) : FullBoxChar K M ell :=
  χ.compAddMonoidHom (translateBox ell a E).toAdditive

theorem translateCharacter_ne_one (ell : ℕ) (a : K)
    (E : Residue K M ≃+* Residue K N) (χ : FullBoxChar K N ell) (hχ : χ ≠ 1) :
    translateCharacter ell a E χ ≠ 1 := by
  intro h
  apply hχ
  rw [AddChar.eq_one_iff] at h ⊢
  intro p
  have hp := h (Additive.ofMul (translateBox ell (-a) E.symm (Additive.toMul p)))
  change χ (Additive.ofMul
    (translateBox ell a E (translateBox ell (-a) E.symm (Additive.toMul p)))) = 1 at hp
  have hi : translateBox ell a E (translateBox ell (-a) E.symm (Additive.toMul p)) =
      Additive.toMul p := by
    simpa only [neg_neg, RingEquiv.symm_symm] using
      translateBox_left_inv ell (-a) E.symm (Additive.toMul p)
  rw [hi] at hp
  exact hp

def translationScalar (ell : ℕ) (a : K) (χ : FullBoxChar K N ell) : ℂ :=
  χ (Additive.ofMul (1, topDenominator ell a))

theorem norm_translationScalar (ell : ℕ) (a : K) (χ : FullBoxChar K N ell) :
    ‖translationScalar ell a χ‖ = 1 := by
  letI : Finite (Top K ell) := Nat.finite_of_card_ne_zero
    (by rw [top_card]; exact pow_ne_zero _ (Nat.ne_of_gt Fintype.card_pos))
  let t : Additive (Top K ell) := Additive.ofMul (topDenominator ell a)
  let j : Additive (Top K ell) →+ Additive ((Residue K N)ˣ × Top K ell) :=
    { toFun := fun x => Additive.ofMul (1, Additive.toMul x)
      map_zero' := rfl
      map_add' := by
        intro x y
        change ((1 : (Residue K N)ˣ), Additive.toMul x * Additive.toMul y) =
          (1 * 1, Additive.toMul x * Additive.toMul y)
        rw [one_mul] }
  let ψ := χ.compAddMonoidHom j
  change ‖ψ t‖ = 1
  apply Complex.norm_eq_one_of_pow_eq_one _ (addOrderOf_pos t).ne'
  rw [← ψ.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, ψ.map_zero_eq_one]

theorem fullBoxValue_translate (ell : ℕ) (a : K)
    (E : Residue K M ≃+* Residue K N)
    (hE : ∀ P : Poly K, E (Ideal.Quotient.mk (Ideal.span {M}) P) =
      Ideal.Quotient.mk (Ideal.span {N}) (translate a P))
    (χ : FullBoxChar K N ell) (P : Poly K) (hP : P.Monic) :
    fullBoxValue K χ (translate a P) =
      fullBoxValue K (translateCharacter ell a E χ) P *
        translationScalar ell a χ ^ P.natDegree := by
  classical
  let r := Ideal.Quotient.mk (Ideal.span {M}) P
  let s := Ideal.Quotient.mk (Ideal.span {N}) (translate a P)
  have hs : E r = s := hE P
  by_cases hr : IsUnit r
  · have hs' : IsUnit s := hs ▸ hr.map E.toMonoidHom
    have hu : hs'.unit = Units.map E.toMonoidHom hr.unit := by
      apply Units.ext
      change hs'.unit.val = E hr.unit.val
      rw [IsUnit.unit_spec, IsUnit.unit_spec, hs]
    unfold fullBoxValue
    dsimp only [r, s] at hr hs' hu
    simp only [dite_eq_left hP, dite_eq_left (translate_monic a hP), dite_eq_left hr, dite_eq_left hs']
    rw [topClass_translate, hu]
    change χ (Additive.ofMul (Units.map E.toMonoidHom hr.unit,
      topDenominator ell a ^ P.natDegree * topSubstitution ell a (topClass K ell P hP))) =
      χ (Additive.ofMul (translateBox ell a E (hr.unit, topClass K ell P hP))) *
        χ (Additive.ofMul (1, topDenominator ell a)) ^ P.natDegree
    rw [← χ.map_nsmul_eq_pow, ← χ.map_add_eq_mul]
    congr 1
    rw [← ofMul_pow, ← ofMul_mul]
    apply congrArg Additive.ofMul
    apply Prod.ext
    · simp [translateBox]
    · exact
        mul_comm (topDenominator ell a ^ P.natDegree)
          (topSubstitution ell a (topClass K ell P hP))
  · have hs' : ¬ IsUnit s := by
      intro h
      apply hr
      have hv := h.map E.symm.toMonoidHom
      change IsUnit (E.symm s) at hv
      simpa only [← hs, RingEquiv.symm_apply_apply] using hv
    unfold fullBoxValue
    dsimp only [r, s] at hr hs'
    simp only [dite_eq_left hP, dite_eq_left (translate_monic a hP), dite_eq_right hr, dite_eq_right hs', zero_mul]

theorem sum_fullBoxValue_translate (ell : ℕ) (a : K)
    (E : Residue K M ≃+* Residue K N)
    (hE : ∀ P : Poly K, E (Ideal.Quotient.mk (Ideal.span {M}) P) =
      Ideal.Quotient.mk (Ideal.span {N}) (translate a P))
    (χ : FullBoxChar K N ell) (n : ℕ) :
    (∑ Q ∈ monics K n, fullBoxValue K χ Q) =
      (∑ P ∈ monics K n, fullBoxValue K (translateCharacter ell a E χ) P) *
        translationScalar ell a χ ^ n := by
  rw [← sum_monics_translate a n (fullBoxValue K χ), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨hmon, hdeg⟩ := ArithmeticEuler.mem_monics_iff.mp hP
  rw [fullBoxValue_translate ell a E hE χ P hmon, hdeg]

#print axioms norm_translationScalar
#print axioms translateCharacter_ne_one
#print axioms sum_fullBoxValue_translate
end
end HayesCharacters.MomentBounds
