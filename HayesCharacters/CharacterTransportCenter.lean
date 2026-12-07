/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportCoeffTransport
public import HayesCharacters.CharacterTransportCharacterStep
public import HayesCharacters.CharacterTransportFiniteTransport

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesCharacters.MomentBounds

open HayesCharacters.CharacterTransportTranslate HayesCharacters.CharacterTransportFiniteTransport
noncomputable section

variable {K : Type*} [Field K]

private theorem translate_comp (a b : K) (P : K[X]) :
    translate (-a) (translate b P) = translate (b - a) P := by
  unfold CharacterTransportTranslate.translate
  rw [comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp, map_neg]
  rw [map_sub C]
  ring

private def centerEquiv (a b : K) (e : ℕ) :
    Residue K ((X - C b)^e) ≃+* Residue K ((X - C a)^e) :=
  (translateTruncEquiv b e).trans (translateTruncEquiv a e).symm

private theorem centerEquiv_mk (a b : K) (e : ℕ) (P : K[X]) :
    centerEquiv a b e (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (translate (b - a) P) := by
  change Ideal.Quotient.mk (atIdeal a e) (translate (-a) (translate b P)) = _
  rw [translate_comp]
  rfl

theorem weilHayesLinearAt_of_center (a b : ZMod 3) (e ell : ℕ) :
    WeilHayesLinearAt b e ell → WeilHayesLinearAt a e ell := by
  apply weilHayesLinearAt_of_coeff_transport a b e ell
  intro χ hχ
  refine ⟨translateCharacter ell (b - a) (centerEquiv a b e) χ,
    translateCharacter_ne_one ell (b - a) (centerEquiv a b e) χ hχ,
    translationScalar ell (b - a) χ, norm_translationScalar ell (b - a) χ, ?_⟩
  intro n
  exact sum_fullBoxValue_translate ell (b - a) (centerEquiv a b e)
    (centerEquiv_mk a b e) χ n

theorem weilHayesLinearAt_iff_zero (a : ZMod 3) (e ell : ℕ) :
    WeilHayesLinearAt a e ell ↔ WeilHayesLinearAt 0 e ell :=
  ⟨weilHayesLinearAt_of_center 0 a e ell, weilHayesLinearAt_of_center a 0 e ell⟩

theorem weilHayesLinear (e ell : ℕ) :
    WeilHayesLinearAt 0 e ell → ∀ a : ZMod 3, WeilHayesLinearAt a e ell :=
  fun h a => (weilHayesLinearAt_iff_zero a e ell).2 h

#print axioms weilHayesLinearAt_iff_zero
#print axioms weilHayesLinear
end
end HayesCharacters.MomentBounds
