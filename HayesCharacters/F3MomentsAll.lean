/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.WeilHayesF3Le
public import HayesCharacters.WeilHayesF3Assembly

@[expose] public section

open scoped BigOperators

namespace HayesCharacters.MomentBounds

noncomputable local instance (r : ℕ) : Fintype (GaloisField 3 r) := Fintype.ofFinite _

/-- Eventual square-root moment bounds along positive extension strides. -/
def FullBoxMomentsF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic →
    ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
      ∃ s : ℕ, 0 < s ∧ ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N,
        ‖∑ x : GaloisField 3 (s * r),
          fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x)‖ ≤
          C * (Real.sqrt 3) ^ (s * r)

theorem fullBoxMomentsF3_of_tame_wild
    (tame : FullBoxTameMomentsF3) (wild : FullBoxWildMomentsF3) :
    FullBoxMomentsF3 := by
  intro M hM ell χ hχ
  by_cases htame : ell = 0 ∧ Squarefree M
  · obtain ⟨rfl, hsf⟩ := htame
    exact tame M hM hsf χ hχ
  · exact wild M hM ell htame χ hχ

theorem weilHayesF3Le_of_allMoments (h : FullBoxMomentsF3) : WeilHayesF3Le := by
  classical
  intro M hM ell χ hχ
  obtain ⟨roots, hlength, _, hcoeff⟩ := fullBox_nonzero_inverse_roots_with_length hM χ hχ
  obtain ⟨s, hs, C, N, hmoment⟩ := h M hM ell χ hχ
  exact ⟨roots, hlength, fullBox_radius_of_norm_sums χ roots hcoeff hs hmoment, hcoeff⟩

theorem weilHayesF3Le_of_tame_wild
    (tame : FullBoxTameMomentsF3) (wild : FullBoxWildMomentsF3) : WeilHayesF3Le :=
  weilHayesF3Le_of_allMoments (fullBoxMomentsF3_of_tame_wild tame wild)

#print axioms fullBoxMomentsF3_of_tame_wild
#print axioms weilHayesF3Le_of_allMoments
#print axioms weilHayesF3Le_of_tame_wild

end HayesCharacters.MomentBounds
