/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.F3MomentsAll
public import HayesCharacters.TameCharacterSumCore

@[expose] public section

open Classical
open scoped BigOperators

namespace HayesCharacters.MomentBounds

noncomputable section

noncomputable local instance (r : ℕ) : Fintype (GaloisField 3 r) := Fintype.ofFinite _

private theorem fullBox_sum_eq_torsor_fibre_sum {E H : Type*} [Fintype E] [Fintype H]
    (val : E → ℂ) (Bad : Finset E) (ev : E → H) (ψ : H → ℂ)
    (hbad : ∀ x ∈ Bad, val x = 0)
    (hgood : ∀ x : E, x ∉ Bad → val x = ψ (ev x)) :
    (∑ h : H, ((Finset.univ \ Bad).filter (fun x => ev x = h)).card) =
      Fintype.card E - Bad.card ∧
    (∑ x : E, val x) =
      ∑ h : H, ψ h * (((Finset.univ \ Bad).filter (fun x => ev x = h)).card : ℂ) := by
  let U : Finset E := Finset.univ \ Bad
  have hU_card : U.card = Fintype.card E - Bad.card := by
    have hdisj : Disjoint U Bad := Finset.sdiff_disjoint
    have hunion : U ∪ Bad = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Bad)
    have hsum : U.card + Bad.card = Fintype.card E := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  have hpart : (∑ h : H, (U.filter (fun x => ev x = h)).card) = U.card :=
    (Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ) (f := ev)
      (fun _ _ => Finset.mem_univ _)).symm
  refine ⟨hpart.trans hU_card, ?_⟩
  have hres : (∑ x : E, val x) = ∑ x ∈ U, val x := by
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    intro x _ hxU
    have hxBad : x ∈ Bad := by
      by_contra hnot
      exact hxU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
    exact hbad x hxBad
  rw [hres, ← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.univ) (g := ev)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hconst : ∀ x ∈ U.filter (fun x => ev x = h), val x = ψ h := by
    intro x hxF
    obtain ⟨hxU, hev⟩ := Finset.mem_filter.mp hxF
    rw [hgood x (Finset.mem_sdiff.mp hxU).2, hev]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The norm dictionary and uniform square-root bounds for all its label fibres. -/
def FullBoxLabelCountsF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic →
    ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
      ∃ (s N : ℕ) (B : ℕ) (A : ℝ), 0 < s ∧ 0 ≤ A ∧
        ∀ r ≥ N,
          ∃ (H : Type) (inst : Fintype H),
            letI : Fintype H := inst
            let E := GaloisField 3 (s * r)
            ∃ (bad : Finset E) (label : E → H) (weight : H → ℂ),
              0 < Fintype.card H ∧
              (∑ h : H, weight h) = 0 ∧
              (∀ h, ‖weight h‖ ≤ 1) ∧ bad.card ≤ B ∧
              (∀ x ∈ bad, fullBoxValue (ZMod 3) χ
                (ArithmeticEuler.normLinear (K := ZMod 3) x) = 0) ∧
              (∀ x ∉ bad, fullBoxValue (ZMod 3) χ
                (ArithmeticEuler.normLinear (K := ZMod 3) x) = weight (label x)) ∧
              (∀ h, (Fintype.card H : ℝ) *
                (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) ≤
                (Fintype.card E : ℝ) + A * (Real.sqrt 3) ^ (s * r))

theorem fullBoxMomentsF3_of_label_counts (h : FullBoxLabelCountsF3) : FullBoxMomentsF3 := by
  intro M hM ell χ hχ
  obtain ⟨s, N, B, A, hs, hA, hcounts⟩ := h M hM ell χ hχ
  refine ⟨s, hs, 2 * (A + (B : ℝ)), N, ?_⟩
  intro r hr
  obtain ⟨H, inst, bad, label, weight, hm, hz, hn, hB, hbad, hgood, hu⟩ := hcounts r hr
  letI : Fintype H := inst
  let E := GaloisField 3 (s * r)
  let counts (i : H) := ((Finset.univ \ bad).filter (fun x => label x = i)).card
  let R := (Real.sqrt 3) ^ (s * r)
  have hR : 1 ≤ R := one_le_pow₀ (by
    simpa using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3))
  obtain ⟨hp, heq⟩ := fullBox_sum_eq_torsor_fibre_sum _ bad label weight hbad hgood
  have hpart : (∑ i : H, (counts i : ℝ)) = (Fintype.card E : ℝ) - (bad.card : ℝ) := by
    rw [← Nat.cast_sum, show (∑ i : H, counts i) = Fintype.card E - bad.card from hp,
      Nat.cast_sub (Finset.card_le_univ bad)]
  have hbound := TameCharacterSums.tame_moment_bound_of_uniform_upper weight hz hn counts
    (Fintype.card E) bad.card (A * R) hm
    (mul_nonneg hA (zero_le_one.trans hR)) hpart hu
  have hbadR : (bad.card : ℝ) ≤ (B : ℝ) * R := calc
    _ ≤ (B : ℝ) := by exact_mod_cast hB
    _ = (B : ℝ) * 1 := by rw [mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg B)
  rw [heq]
  calc
    _ ≤ 2 * (A * R + (bad.card : ℝ)) := hbound
    _ ≤ 2 * (A * R + (B : ℝ) * R) := by gcongr
    _ = _ := by change _ = 2 * (A + (B : ℝ)) * R; ring

#print axioms fullBoxMomentsF3_of_label_counts

end

end HayesCharacters.MomentBounds
