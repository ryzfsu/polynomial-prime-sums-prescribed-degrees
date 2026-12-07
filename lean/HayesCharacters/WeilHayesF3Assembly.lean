/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.WeilHayesF3
public import HayesCharacters.FullBoxNonzeroRoots
public import HayesCharacters.FullBoxNormBound
public import HayesCharacters.CharacterTransportCenter

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters.MomentBounds
noncomputable local instance (r : ℕ) : Fintype (GaloisField 3 r) := Fintype.ofFinite _

/-- The base case at the origin for moduli supported at one rational point.
The exponent zero also covers the constant monic modulus. -/
def FullBoxCenteredLinearF3 : Prop :=
  ∀ e ell : ℕ, WeilHayesLinearAt 0 e ell

/-- The character moment bound at squarefree finite moduli. -/
def FullBoxTameMomentsF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic → Squarefree M →
    ∀ (χ : FullBoxChar (ZMod 3) M 0), χ ≠ 1 →
    ∃ (s : ℕ), 0 < s ∧ ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N,
      ‖∑ x : GaloisField 3 (s * r),
        fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x)‖ ≤
        C * (Real.sqrt 3) ^ (s * r)

/-- Wild character-sum estimates give moments for the remaining finite and infinity moduli. -/
def FullBoxWildMomentsF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic →
    ∀ ell : ℕ, ¬ (ell = 0 ∧ Squarefree M) →
    ∀ (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∃ (s : ℕ), 0 < s ∧ ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N,
      ‖∑ x : GaloisField 3 (s * r),
        fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x)‖ ≤
        C * (Real.sqrt 3) ^ (s * r)

/-- The conductor and Gauss arguments upgrade every nonzero inverse root.
Zero entries may be inserted into an inverse-root list without changing its
polynomial, so the list is required to have no such padding. -/
def FullBoxNonzeroRadiusUpgradeF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic →
    ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∀ roots : List ℂ, roots.length ≤ M.natDegree + ell - 1 →
    (∀ a ∈ roots, a ≠ 0) →
    (∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P) →
    (∀ a ∈ roots, ‖a‖ ≤ Real.sqrt 3) →
    ∀ a ∈ roots, ‖a‖ = Real.sqrt 3 ∨ ‖a‖ = 1

/-- Assemble the centered case, the two moment producers, and the exact-radius
upgrade. The upgrade includes conductor reduction and deleted Euler factors. -/
theorem weilHayesF3_of_centered_tame_wild_moments
    (center : FullBoxCenteredLinearF3)
    (tame : FullBoxTameMomentsF3)
    (wild : FullBoxWildMomentsF3)
    (upgrade : FullBoxNonzeroRadiusUpgradeF3) : WeilHayesF3 := by
  classical
  intro M hM ell χ hχ
  by_cases hlinear : ∃ (a : ZMod 3) (e : ℕ), M = (X - C a) ^ e
  · obtain ⟨a, e, rfl⟩ := hlinear
    obtain ⟨roots, hlength, hnorm, hcoeff⟩ :=
      weilHayesLinear e ell (center e ell) a χ hχ
    exact ⟨roots, by simpa [natDegree_pow] using hlength, hnorm, hcoeff⟩
  · obtain ⟨roots, hlength, hnonzero, hcoeff⟩ := fullBox_nonzero_inverse_roots_with_length hM χ hχ
    have hmoment : ∃ (s : ℕ), 0 < s ∧ ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N,
        ‖∑ x : GaloisField 3 (s * r),
          fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x)‖ ≤
          C * (Real.sqrt 3) ^ (s * r) := by
      by_cases htame : ell = 0 ∧ Squarefree M
      · obtain ⟨rfl, hsf⟩ := htame
        exact tame M hM hsf χ hχ
      · exact wild M hM ell htame χ hχ
    obtain ⟨s, hs, C, N, hmoment⟩ := hmoment
    have hradius := fullBox_radius_of_norm_sums χ roots hcoeff hs hmoment
    exact ⟨roots, hlength, upgrade M hM ell χ hχ roots hlength hnonzero hcoeff hradius, hcoeff⟩

#print axioms weilHayesF3_of_centered_tame_wild_moments

end HayesCharacters.MomentBounds
