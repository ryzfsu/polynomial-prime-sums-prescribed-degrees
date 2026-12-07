/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxMomentRadius
public import HayesCharacters.Core.NormFiber

@[expose] public section

open scoped BigOperators

namespace HayesCharacters.MomentBounds

open ArithmeticEuler
noncomputable local instance (r : ℕ) : Fintype (GaloisField 3 r) := Fintype.ofFinite _

theorem fullBox_radius_of_norm_sums
    {M : Poly (ZMod 3)} {ell : ℕ} (χ : FullBoxChar (ZMod 3) M ell)
    (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P)
    {s : ℕ} (hs : 0 < s) {C : ℝ} {N : ℕ}
    (h : ∀ r ≥ N,
      ‖∑ x : GaloisField 3 (s * r),
        fullBoxValue (ZMod 3) χ (normLinear (K := ZMod 3) x)‖ ≤
        C * (Real.sqrt 3) ^ (s * r)) :
    ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt 3 := by
  apply fullBox_radius_of_extension_moments χ roots hcoeff hs (C := C) (N := max N 1)
  intro r hr
  have hr0 : 0 < r := (le_max_right N 1).trans hr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  have hsum := sum_normLinear (L := GaloisField 3 (s * r)) (fullBoxValue (ZMod 3) χ)
    (fun _ _ => fullBoxValue_mul_monic χ) (fullBoxValue_one χ)
  rw [GaloisField.finrank 3 (Nat.mul_pos hs hr0).ne'] at hsum
  rw [← hsum]
  exact h r hrN

end HayesCharacters.MomentBounds

#print axioms HayesCharacters.MomentBounds.fullBox_radius_of_norm_sums
