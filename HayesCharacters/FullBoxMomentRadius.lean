/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.BoxEuler
public import HayesCharacters.HayesExtension

@[expose] public section

open scoped BigOperators

namespace HayesCharacters.MomentBounds

private theorem list_sum_eq_grouped (roots : List ℂ) (r : ℕ) :
    (roots.map (fun a => a^r)).sum =
      ∑ a ∈ roots.toFinset, (roots.count a : ℂ) * a^r := by
  classical
  let s : Multiset ℂ := roots
  let F : Multiset ℂ →+ ℂ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun a => a^r))
  have h := congrArg F (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [map_sum] at h
  simp only [map_nsmul, nsmul_eq_mul, F, AddMonoidHom.comp_apply,
    Multiset.coe_sumAddMonoidHom, Multiset.coe_mapAddMonoidHom,
    Multiset.map_singleton, Multiset.sum_singleton, s, List.toFinset_coe,
    Multiset.coe_count, Multiset.map_coe, Multiset.sum_coe] at h
  exact h.symm

theorem fullBox_radius_of_extension_moments
    {M : Poly (ZMod 3)} {ell : ℕ} (χ : FullBoxChar (ZMod 3) M ell)
    (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P)
    {s : ℕ} (hs : 0 < s) {C : ℝ} {N : ℕ}
    (h : ∀ r ≥ N,
      ‖ArithmeticEuler.primePowerCoeff (fullBoxValue (ZMod 3) χ) (s * r)‖ ≤
        C * (Real.sqrt 3) ^ (s * r)) :
    ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt 3 := by
  classical
  intro a ha
  apply norm_le_of_extension_power_sum roots (Real.sqrt_pos.2 (by norm_num)) hs.ne'
      (C := C) (N := max N 1) _ ha
  intro r hr
  have hr0 : 0 < r := (le_max_right N 1).trans hr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  rw [← list_sum_eq_grouped, List.map_map]
  simp only [Function.comp_def, ← pow_mul]
  have hm := fullBox_log_derivative χ roots hcoeff (s * r) (Nat.mul_pos hs hr0)
  rw [← norm_neg ((roots.map (fun x => x ^ (s * r))).sum), ← hm]
  exact h r hrN

end HayesCharacters.MomentBounds

#print axioms HayesCharacters.MomentBounds.fullBox_radius_of_extension_moments
