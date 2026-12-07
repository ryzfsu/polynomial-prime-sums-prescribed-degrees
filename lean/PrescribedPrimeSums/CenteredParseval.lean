/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PrescribedPrimeSums.ResidueClasses

open scoped BigOperators ComplexConjugate

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The counting-measure Fourier transform, with positive character convention. -/
def classFourier (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  ∑ y : G, (f y : ℂ) * χ y

private theorem norm_product (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change _ = z * conj z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem class_parseval (f : G → ℝ) :
    (∑ χ : AddChar G ℂ, ‖classFourier f χ‖^2) =
      (Fintype.card G : ℝ) * ∑ x : G, f x ^ 2 := by
  classical
  have hstar (χ : AddChar G ℂ) (x : G) : star (χ x) = χ (-x) := by
    change conj (χ x) = χ (-x)
    rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]
  have h := Complex.ofReal_injective
  apply h
  push_cast
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G,
        ((f x : ℂ) * (f y : ℂ)) * χ (x-y) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [← Complex.ofReal_pow, norm_product, classFourier]
      change _ * conj (∑ y : G, (f y : ℂ) * χ y) = _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [map_mul, show conj (f y : ℂ) = (f y : ℂ) by simp, show conj (χ y) = χ (-y) from hstar χ y,
        sub_eq_add_neg, χ.map_add_eq_mul]
      ring
    _ = ∑ x : G, ∑ y : G,
        ((f x : ℂ) * (f y : ℂ)) * (∑ χ : AddChar G ℂ, χ (x-y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      have horth (x y : G) :
          (∑ χ : AddChar G ℂ, χ (x-y)) = if x = y then (Fintype.card G : ℂ) else 0 := by
        simp [AddChar.sum_apply_eq_ite, sub_eq_zero]
      simp_rw [horth, mul_ite, mul_zero]
      simp [pow_two, Finset.mul_sum, mul_comm]

/-- The nonprincipal Fourier energy equals the counting-measure variance. -/
theorem centered_character_parseval (f : G → ℝ) :
    (∑ x : G, (f x - (∑ y : G, f y) / (Fintype.card G : ℝ))^2) =
      (∑ χ : AddChar G ℂ, if χ = 1 then 0 else ‖classFourier f χ‖^2) /
        (Fintype.card G : ℝ) := by
  classical
  let m : ℝ := (∑ y : G, f y) / (Fintype.card G : ℝ)
  let g : G → ℝ := fun x => f x - m
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hsum : ∑ x : G, g x = 0 := by
    simp [g, m, Finset.sum_sub_distrib, div_mul_cancel₀ _ hcard, mul_div_cancel₀ _ hcard,
      mul_comm (Fintype.card G : ℝ)]
  have hχ (χ : AddChar G ℂ) :
      ‖classFourier g χ‖^2 = if χ = 1 then 0 else ‖classFourier f χ‖^2 := by
    by_cases hc : χ = 1
    · subst χ
      have hz : (∑ x : G, (g x : ℂ)) = 0 := by exact_mod_cast hsum
      simp [classFourier, hz]
    · have hz := AddChar.sum_eq_zero_iff_ne_zero.mpr hc
      have hg : classFourier g χ = classFourier f χ := by
        simp [classFourier, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
      rw [hg, ite_eq_right hc]
  have he := class_parseval g
  simp_rw [hχ] at he
  change (∑ x : G, (g x)^2) = _
  apply (eq_div_iff hcard).2
  rw [mul_comm, ← he]

/-- A uniform nonprincipal coefficient bound controls the fraction of zero fibers. -/
theorem zero_fiber_fraction (f : G → ℝ) {L B q : ℝ} (hL : 0 < L)
    (_hB : 0 ≤ B) (hmass : L ≤ ∑ x : G, f x)
    (hcard : (Fintype.card G : ℝ) ≤ q)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖classFourier f χ‖ ≤ B) :
    ((Finset.univ.filter (fun x : G => f x = 0)).card : ℝ) /
      (Fintype.card G : ℝ) ≤ q * (B/L)^2 := by
  classical
  let H : ℝ := Fintype.card G
  let m : ℝ := (∑ x : G, f x) / H
  let Z := Finset.univ.filter (fun x : G => f x = 0)
  have hH : 0 < H := by
    dsimp [H]
    exact_mod_cast (Fintype.card_pos (α := G))
  have hm : (L/H)^2 ≤ m^2 :=
    pow_le_pow_left₀ (div_nonneg hL.le hH.le) (div_le_div_of_nonneg_right hmass hH.le) _
  have hzero : ∑ x ∈ Z, (f x - m)^2 = (Z.card : ℝ) * m^2 := by
    trans ∑ _x ∈ Z, m^2
    · apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2, zero_sub, neg_sq]
    · simp
  have henergy : (Z.card : ℝ) * (L/H)^2 ≤ B^2 := calc
    _ ≤ (Z.card : ℝ) * m^2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = ∑ x ∈ Z, (f x - m)^2 := hzero.symm
    _ ≤ ∑ x : G, (f x - m)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = (∑ χ : AddChar G ℂ, if χ = 1 then 0 else ‖classFourier f χ‖^2) / H :=
      centered_character_parseval f
    _ ≤ B^2 := by
      apply (div_le_iff₀ hH).2
      calc
        _ ≤ ∑ _χ : AddChar G ℂ, B^2 := by
          apply Finset.sum_le_sum
          intro χ _
          split_ifs with hc
          · positivity
          · exact pow_le_pow_left₀ (norm_nonneg _) (hbound χ hc) _
        _ = (Fintype.card (AddChar G ℂ) : ℝ) * B^2 := by simp
        _ ≤ H * B^2 := mul_le_mul_of_nonneg_right
          (by dsimp [H]; exact_mod_cast (AddChar.card_addChar_le G ℂ)) (sq_nonneg _)
        _ = B^2 * H := mul_comm _ _
  change (Z.card : ℝ) / H ≤ q * (B/L)^2
  calc
    _ = ((Z.card : ℝ) * (L/H)^2) * H / L^2 := by field_simp <;> ring
    _ ≤ B^2 * H / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right henergy hH.le) (sq_nonneg _)
    _ = H * (B/L)^2 := by field_simp <;> ring
    _ ≤ q * (B/L)^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

end

end PrescribedPrimeSums.ResidueClasses

#print axioms PrescribedPrimeSums.ResidueClasses.centered_character_parseval
#print axioms PrescribedPrimeSums.ResidueClasses.zero_fiber_fraction
