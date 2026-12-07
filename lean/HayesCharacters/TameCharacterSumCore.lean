/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # TameCharacterSumCore -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters.TameCharacterSums

noncomputable section
open Classical

/-! ### 1. Centering and character-sum bound from uniform upper counts -/

/-- Pure real/complex centering lemma for the tame and wild character-sum estimates:
given a nontrivial character `lam : H → ℂ` (`∑ h, lam h = 0`, `‖lam h‖ ≤ 1`),
nonnegative counts `counts : H → ℕ` summing to `Q - b`, and uniform upper bound
`m * counts h ≤ Q + E_err` (where `m = Fintype.card H > 0`), we obtain
`‖∑ h, lam h * counts h‖ ≤ 2 * (E_err + b)`. -/
theorem tame_moment_bound_of_uniform_upper {H : Type*} [Fintype H]
    (lam : H → ℂ) (hsum_lam : ∑ h : H, lam h = 0) (hnorm_lam : ∀ h, ‖lam h‖ ≤ 1)
    (counts : H → ℕ) (Q b : ℕ) (E_err : ℝ)
    (hm : 0 < Fintype.card H) (hE : 0 ≤ E_err)
    (hpart : (∑ h : H, (counts h : ℝ)) = (Q : ℝ) - (b : ℝ))
    (hupper : ∀ h : H, (Fintype.card H : ℝ) * (counts h : ℝ) ≤ (Q : ℝ) + E_err) :
    ‖∑ h : H, lam h * (counts h : ℂ)‖ ≤ 2 * (E_err + (b : ℝ)) := by
  let m : ℝ := (Fintype.card H : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  let μ : ℝ := ((Q : ℝ) - (b : ℝ)) / m
  let dev : H → ℝ := fun h => (counts h : ℝ) - μ
  have hdev_sum : (∑ h : H, dev h) = 0 := by
    simp only [dev, Finset.sum_sub_distrib, hpart, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change (Q : ℝ) - (b : ℝ) - m * μ = 0
    dsimp [μ]
    rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
  have hdev_le : ∀ h : H, dev h ≤ (E_err + (b : ℝ)) / m := by
    intro h
    dsimp [dev, μ]
    have h1 : (counts h : ℝ) ≤ ((Q : ℝ) + E_err) / m :=
      (le_div_iff₀ hm_pos).mpr (by simpa [m, mul_comm] using hupper h)
    linarith [show ((Q : ℝ) + E_err) / m - ((Q : ℝ) - (b : ℝ)) / m = (E_err + (b : ℝ)) / m by ring]
  have hshift : (∑ h : H, lam h * (counts h : ℂ)) = ∑ h : H, lam h * (dev h : ℂ) := by
    have hsub : (∑ h : H, lam h * (counts h : ℂ)) - ∑ h : H, lam h * (dev h : ℂ) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ h : H, lam h * (counts h : ℂ) - lam h * (dev h : ℂ) = lam h * (μ : ℂ) := by
        intro h
        dsimp [dev]
        push_cast
        ring
      simp_rw [hterm, ← Finset.sum_mul, hsum_lam, zero_mul]
    exact sub_eq_zero.mp hsub
  have hl1 : (∑ h : H, |dev h|) ≤ 2 * (E_err + (b : ℝ)) := by
    let B : ℝ := (E_err + (b : ℝ)) / m
    have hB_nn : 0 ≤ B := div_nonneg (by positivity) hm_pos.le
    have hpt : ∀ h : H, |dev h| ≤ 2 * B - dev h := by
      intro h
      have hd : dev h ≤ B := hdev_le h
      rcases le_total 0 (dev h) with hnn | hnp
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_nonpos hnp]; linarith
    calc
      (∑ h : H, |dev h|) ≤ ∑ h : H, (2 * B - dev h) := Finset.sum_le_sum fun h _ => hpt h
      _ = (∑ _h : H, (2 * B)) - ∑ h : H, dev h := Finset.sum_sub_distrib _ _
      _ = m * (2 * B) := by
        rw [hdev_sum, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (E_err + (b : ℝ)) := by
        dsimp [B]
        field_simp [hm_pos.ne']
  rw [hshift]
  calc
    ‖∑ h : H, lam h * (dev h : ℂ)‖ ≤ ∑ h : H, ‖lam h * (dev h : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ h : H, |dev h| := by
      apply Finset.sum_le_sum
      intro h _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖lam h‖ * |dev h| ≤ 1 * |dev h| := mul_le_mul_of_nonneg_right (hnorm_lam h) (abs_nonneg _)
        _ = |dev h| := one_mul _
    _ ≤ 2 * (E_err + (b : ℝ)) := hl1

/-! ### 2. Finite-field `m`-th power-residue partition and twist fibre count -/

/-- In a finite field `F` with `m ∣ Fintype.card F - 1` (`0 < m`), the `m`-th power-residue map
`u ↦ u ^ ((|F| - 1) / m)` lands in `μ_m(F) = {h : F // h ^ m = 1}` and has `m`-th powers as its
exact kernel. -/
theorem pow_residue_mem_rootsOfUnity {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : m ∣ Fintype.card F - 1) {u : F} (hu : u ≠ 0) :
    (u ^ ((Fintype.card F - 1) / m)) ^ m = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hm]
  exact FiniteField.pow_card_sub_one_eq_one u hu

/-- Over a finite field `F` with `m ∣ |F| - 1` (`0 < m`), the number of solutions `y : F` to
`y ^ m = a` (for `a ≠ 0`) equals `m` if `a ^ ((|F| - 1) / m) = 1` and `0` otherwise. -/
theorem card_pow_eq_in_finiteField {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm_pos : 0 < m) (hm_dvd : m ∣ Fintype.card F - 1)
    {a : F} (ha : a ≠ 0) :
    (Finset.univ.filter (fun y : F => y ^ m = a)).card =
      if a ^ ((Fintype.card F - 1) / m) = 1 then m else 0 := by
  let d := (Fintype.card F - 1) / m
  have hmd : d * m = Fintype.card F - 1 := Nat.div_mul_cancel hm_dvd
  haveI : IsCyclic Fˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpos_ord : 0 < orderOf g := orderOf_pos g
  -- Every unit is a nonnegative integer power of g, and in fact a power < orderOf g
  have hexists_nat : ∀ x : Fˣ, ∃ k : ℕ, g ^ k = x := by
    intro x
    have hmem : x ∈ Subgroup.zpowers g := hg x
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨z, hz⟩ := hmem
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · exact ⟨n, by simpa using hz⟩
    · refine ⟨orderOf g * n - n, ?_⟩
      have hle : n ≤ orderOf g * n := Nat.le_mul_of_pos_left n hpos_ord
      have h1 : g ^ (orderOf g * n - n) * g ^ n = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hle, pow_mul, pow_orderOf_eq_one, one_pow]
      have h2 : g ^ (-(n : ℤ)) = (g ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [← hz, h2]
      exact eq_inv_of_mul_eq_one_left h1
  have hpow_mod : ∀ k : ℕ, g ^ (k % orderOf g) = g ^ k := by
    intro k
    have hdiv := Nat.div_add_mod k (orderOf g)
    calc
      g ^ (k % orderOf g) = (g ^ orderOf g) ^ (k / orderOf g) * g ^ (k % orderOf g) := by
        rw [pow_orderOf_eq_one, one_pow, one_mul]
      _ = g ^ (orderOf g * (k / orderOf g) + k % orderOf g) := by rw [pow_add, pow_mul]
      _ = g ^ k := by rw [hdiv]
  have hpow_inj_lt : ∀ i j : ℕ, i < orderOf g → j < orderOf g → g ^ i = g ^ j → i = j := by
    intro i j hi hj hEq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hsub : g ^ (j - i) = 1 := by
        have h1 : g ^ i * g ^ (j - i) = g ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hEq]
        exact mul_left_cancel h1
      have hdvd : orderOf g ∣ j - i := orderOf_dvd_iff_pow_eq_one.mpr hsub
      have hle : orderOf g ≤ j - i := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      omega
    · rfl
    · exfalso
      have hsub : g ^ (i - j) = 1 := by
        have h1 : g ^ j * g ^ (i - j) = g ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hEq.symm]
        exact mul_left_cancel h1
      have hdvd : orderOf g ∣ i - j := orderOf_dvd_iff_pow_eq_one.mpr hsub
      have hle : orderOf g ≤ i - j := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
      omega
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := by
    have he : Fˣ ≃ {x : F // x ≠ 0} :=
      { toFun := fun u => ⟨u.val, u.ne_zero⟩
        invFun := fun x => Units.mk0 x.val x.property
        left_inv := fun u => Units.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    rw [Fintype.card_congr he, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [← hcard_units]
    have hfin : (Finset.univ : Finset (Fin (orderOf g))).card = (Finset.univ : Finset Fˣ).card := by
      refine Finset.card_bij (fun (j : Fin (orderOf g)) _ => g ^ j.val)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro i _ j _ hEq
        exact Fin.ext (hpow_inj_lt i.val j.val i.isLt j.isLt hEq)
      · intro x _
        obtain ⟨k, hk⟩ := hexists_nat x
        refine ⟨⟨k % orderOf g, Nat.mod_lt k hpos_ord⟩, Finset.mem_univ _, ?_⟩
        rw [hpow_mod, hk]
    simpa [Finset.card_univ, Fintype.card_fin] using hfin
  -- Every solution y to y^m = a is nonzero
  have hsol_ne : ∀ y : F, y ^ m = a → y ≠ 0 := by
    intro y hy h0
    rw [h0, zero_pow hm_pos.ne'] at hy
    exact ha hy.symm
  by_cases hres : a ^ d = 1
  · rw [ite_eq_left hres]
    -- Write a as a unit g^k with m ∣ k
    let au : Fˣ := Units.mk0 a ha
    obtain ⟨k, hk⟩ := hexists_nat au
    have hgk_d : g ^ (k * d) = 1 := by
      apply Units.ext
      rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_one, hk]
      exact hres
    have hord_dvd : orderOf g ∣ k * d := orderOf_dvd_iff_pow_eq_one.mpr hgk_d
    rw [hord, ← hmd] at hord_dvd
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
      rw [hd0, zero_mul] at hmd
      have hK2 : 1 < Fintype.card F := Fintype.one_lt_card
      have hzero : Fintype.card F - 1 = 0 := hmd.symm
      exact Nat.ne_of_gt (Nat.sub_pos_of_lt hK2) hzero
    have hm_dvd_k : m ∣ k := by
      obtain ⟨t, ht⟩ := hord_dvd
      refine ⟨t, ?_⟩
      have hmul : d * k = d * (m * t) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    obtain ⟨k₀, rfl⟩ := hm_dvd_k
    let y₀ : Fˣ := g ^ k₀
    have hy₀ : (y₀ : F) ^ m = a := by
      have h1 : y₀ ^ m = au := by dsimp [y₀]; rw [← pow_mul, Nat.mul_comm, hk]
      have h2 := congrArg Units.val h1
      simpa [Units.val_pow_eq_pow_val, au] using h2
    -- Biject Fin m with {y : F | y^m = a} via j ↦ (g^(d * j) * y₀)
    have hcard_eq :
        (Finset.univ : Finset (Fin m)).card =
          (Finset.univ.filter (fun y : F => y ^ m = a)).card := by
      refine Finset.card_bij (fun (j : Fin m) _ => ((g ^ (d * j.val) * y₀ : Fˣ) : F)) ?_ ?_ ?_
      · intro j _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Units.val_mul, mul_pow, hy₀]
        have h1 : (g ^ (d * j.val)) ^ m = 1 := by
          rw [← pow_mul, show d * j.val * m = (d * m) * j.val by ring, hmd, ← hord,
            pow_mul, pow_orderOf_eq_one, one_pow]
        have h1' : ((g ^ (d * j.val) : Fˣ) : F) ^ m = 1 := by
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
        rw [h1', one_mul]
      · intro j₁ _ j₂ _ heq
        have hu : g ^ (d * j₁.val) * y₀ = g ^ (d * j₂.val) * y₀ := Units.ext heq
        have hpow : g ^ (d * j₁.val) = g ^ (d * j₂.val) := mul_right_cancel hu
        have hlt1 : d * j₁.val < orderOf g := by
          rw [hord, ← hmd]; exact Nat.mul_lt_mul_of_pos_left j₁.isLt hd_pos
        have hlt2 : d * j₂.val < orderOf g := by
          rw [hord, ← hmd]; exact Nat.mul_lt_mul_of_pos_left j₂.isLt hd_pos
        have hEq : d * j₁.val = d * j₂.val := hpow_inj_lt _ _ hlt1 hlt2 hpow
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd_pos hEq)
      · intro y hy
        have hym : y ^ m = a := (Finset.mem_filter.mp hy).2
        let yu : Fˣ := Units.mk0 y (hsol_ne y hym)
        let ζ : Fˣ := yu * y₀⁻¹
        have hζm : ζ ^ m = 1 := by
          dsimp [ζ]
          rw [mul_pow, inv_pow]
          have hyum : yu ^ m = au := Units.ext (by
            rw [Units.val_pow_eq_pow_val]; exact hym)
          have hy0m : y₀ ^ m = au := Units.ext (by
            rw [Units.val_pow_eq_pow_val]; exact hy₀)
          rw [hyum, hy0m, mul_inv_cancel]
        obtain ⟨t, ht⟩ := hexists_nat ζ
        have htm : g ^ (t * m) = 1 := by rw [pow_mul, ht, hζm]
        have hdvd_t : d * m ∣ t * m := by
          rw [hmd, ← hord]
          exact orderOf_dvd_iff_pow_eq_one.mpr htm
        have hd_dvd_t : d ∣ t := by
          obtain ⟨s, hs⟩ := hdvd_t
          refine ⟨s, ?_⟩
          have hmul : t * m = (d * s) * m := by linarith
          exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
        obtain ⟨j_raw, rfl⟩ := hd_dvd_t
        refine ⟨⟨j_raw % m, Nat.mod_lt j_raw hm_pos⟩, Finset.mem_univ _, ?_⟩
        have hgmod : g ^ (d * (j_raw % m)) = g ^ (d * j_raw) := by
          have hdiv := Nat.div_add_mod j_raw m
          have h1 : d * j_raw = (d * m) * (j_raw / m) + d * (j_raw % m) := by
            calc
              d * j_raw = d * (m * (j_raw / m) + j_raw % m) := by rw [hdiv]
              _ = (d * m) * (j_raw / m) + d * (j_raw % m) := by ring
          calc
            g ^ (d * (j_raw % m)) = (g ^ (d * m)) ^ (j_raw / m) * g ^ (d * (j_raw % m)) := by
              rw [hmd, ← hord, pow_orderOf_eq_one, one_pow, one_mul]
            _ = g ^ ((d * m) * (j_raw / m) + d * (j_raw % m)) := by rw [← pow_mul, ← pow_add]
            _ = g ^ (d * j_raw) := by rw [← h1]
        have hfinal : g ^ (d * (j_raw % m)) * y₀ = yu := by
          rw [hgmod, ht]
          dsimp [ζ]
          rw [mul_assoc, inv_mul_cancel, mul_one]
        exact congrArg Units.val hfinal
    exact hcard_eq.symm.trans (Finset.card_fin m)
  · rw [ite_eq_right hres, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hym
    apply hres
    have hyne : y ≠ 0 := hsol_ne y hym
    rw [← hym, ← pow_mul, Nat.mul_comm, hmd]
    exact FiniteField.pow_card_sub_one_eq_one y hyne

/-- Exact affine Kummer twist count:
for `U ⊆ F` with `∀ x ∈ U, f x ≠ 0`, `m ∣ |F| - 1` (`0 < m`), `h ∈ μ_m(F)`, and `c ≠ 0` with
`c ^ ((|F| - 1) / m) = h⁻¹`, the affine twist `{(x, y) ∈ U × F | y ^ m = c * f x}` has exact
cardinality `m * (U.filter (fun x => (f x) ^ ((|F| - 1) / m) = h)).card`. -/
theorem tame_twist_point_count {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm_pos : 0 < m) (hm_dvd : m ∣ Fintype.card F - 1)
    (U : Finset F) (f : F → F) (hf : ∀ x ∈ U, f x ≠ 0)
    (h c : F) (hc : c ≠ 0) (hch : c ^ ((Fintype.card F - 1) / m) = h⁻¹) :
    ((U ×ˢ (Finset.univ : Finset F)).filter (fun xy => xy.2 ^ m = c * f xy.1)).card =
      m * (U.filter (fun x => (f x) ^ ((Fintype.card F - 1) / m) = h)).card := by
  let d := (Fintype.card F - 1) / m
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hch
    exact pow_ne_zero d hc hch
  have hfiber :
      ((U ×ˢ (Finset.univ : Finset F)).filter (fun xy => xy.2 ^ m = c * f xy.1)).card =
        ∑ x ∈ U, (Finset.univ.filter (fun y : F => y ^ m = c * f x)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  rw [hfiber]
  have hterm : ∀ x ∈ U,
      (Finset.univ.filter (fun y : F => y ^ m = c * f x)).card =
        if (f x) ^ d = h then m else 0 := by
    intro x hx
    rw [card_pow_eq_in_finiteField hm_pos hm_dvd (mul_ne_zero hc (hf x hx)), mul_pow, hch]
    have hiff : h⁻¹ * (f x) ^ d = 1 ↔ (f x) ^ d = h := by
      constructor
      · intro he
        calc
          (f x) ^ d = h * (h⁻¹ * (f x) ^ d) := by rw [← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul]
          _ = h := by rw [he, mul_one]
      · intro he
        rw [he, inv_mul_cancel₀ hh_ne]
    change (if h⁻¹ * (f x) ^ d = 1 then m else 0) = if (f x) ^ d = h then m else 0
    exact if_congr hiff rfl rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Partition of `U` by `m`-th power residues in `μ_m(F) = {h : F // h ^ m = 1}`. -/
theorem tame_power_residue_partition {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm_dvd : m ∣ Fintype.card F - 1)
    (U : Finset F) (f : F → F) (hf : ∀ x ∈ U, f x ≠ 0) :
    (∑ h : {h : F // h ^ m = 1},
      (U.filter (fun x => (f x) ^ ((Fintype.card F - 1) / m) = h.val)).card) = U.card := by
  let φ : F → {h : F // h ^ m = 1} := fun x =>
    if hx : f x ≠ 0 then
      ⟨(f x) ^ ((Fintype.card F - 1) / m), pow_residue_mem_rootsOfUnity hm_dvd hx⟩
    else ⟨1, one_pow m⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (s := U)
    (t := (Finset.univ : Finset {h : F // h ^ m = 1})) (f := φ) (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hxU, hEq⟩
    refine ⟨hxU, Subtype.ext ?_⟩
    simp only [φ, dite_eq_left (hf x hxU)]
    exact hEq
  · rintro ⟨hxU, hEq⟩
    refine ⟨hxU, ?_⟩
    have hval := congrArg Subtype.val hEq
    simpa only [φ, dite_eq_left (hf x hxU)] using hval

/-! ### 3. Kummer fibre cardinality and non-`d`-th-power criterion -/

/-- Over an algebraically closed field `E` with `(m : E) ≠ 0` and `a ≠ 0`, `X ^ m - C a` is
separable and has exactly `m` distinct roots in `E`. -/
theorem kummer_fibre_card_eq {E : Type*} [Field E] [IsAlgClosed E]
    (m : ℕ) (hm : (m : E) ≠ 0) (a : E) (ha : a ≠ 0) :
    (X ^ m - C a : E[X]).Separable ∧
      (X ^ m - C a : E[X]).roots.toFinset.card = m := by
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
  have hderiv : Polynomial.derivative (X ^ m - C a : E[X]) = C (m : E) * X ^ (m - 1) := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  have hsep : (X ^ m - C a : E[X]).Separable := by
    rw [Polynomial.Separable, hderiv]
    refine ⟨-C a⁻¹, C (a⁻¹ * (m : E)⁻¹) * X, ?_⟩
    have hpow : X * (C (m : E) * X ^ (m - 1) : E[X]) = C (m : E) * X ^ m := by
      have hexp : (m - 1) + 1 = m := by omega
      calc
        X * (C (m : E) * X ^ (m - 1)) = C (m : E) * (X ^ (m - 1) * X) := by ring
        _ = C (m : E) * X ^ m := by rw [← pow_succ, hexp]
    calc
      -C a⁻¹ * (X ^ m - C a) + C (a⁻¹ * (m : E)⁻¹) * X * (C (m : E) * X ^ (m - 1))
        = -C a⁻¹ * X ^ m + C (a⁻¹ * a) + C (a⁻¹ * (m : E)⁻¹) * (X * (C (m : E) * X ^ (m - 1))) := by
            simp only [map_mul]; ring
      _ = -C a⁻¹ * X ^ m + 1 + C (a⁻¹ * ((m : E)⁻¹ * (m : E))) * X ^ m := by
            rw [hpow, inv_mul_cancel₀ ha, map_one, ← mul_assoc, ← map_mul, mul_assoc]
      _ = 1 := by rw [inv_mul_cancel₀ hm, mul_one]; ring
  have hdeg : (X ^ m - C a : E[X]).natDegree = m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow m
    · rw [natDegree_C, natDegree_X_pow]; exact hm_pos
  have hsplit : (X ^ m - C a : E[X]).Splits := IsAlgClosed.splits _
  have hnodup : (X ^ m - C a : E[X]).roots.Nodup := Polynomial.nodup_roots hsep
  refine ⟨hsep, ?_⟩
  rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots, hdeg]

private theorem rootMultiplicity_eq_zero_of_eval_ne {E : Type*} [Field E]
    {a : E} {p : E[X]} (heval : p.eval a ≠ 0) :
    Polynomial.rootMultiplicity a p = 0 := by
  by_contra h0
  have hpos : 0 < Polynomial.rootMultiplicity a p := Nat.pos_of_ne_zero h0
  have hdvd1 : X - C a ∣ (X - C a) ^ Polynomial.rootMultiplicity a p :=
    dvd_pow_self (X - C a) hpos.ne'
  have hdvd2 : X - C a ∣ p := dvd_trans hdvd1 (Polynomial.pow_rootMultiplicity_dvd p a)
  obtain ⟨q, rfl⟩ := hdvd2
  exact heval (by simp)

private theorem rootMultiplicity_pow_eq {E : Type*} [Field E] (r : E) (p : E[X]) (hp : p ≠ 0) :
    ∀ n : ℕ, Polynomial.rootMultiplicity r (p ^ n) = n * Polynomial.rootMultiplicity r p
  | 0 => by
      rw [pow_zero, zero_mul]
      exact rootMultiplicity_eq_zero_of_eval_ne (by simp)
  | n + 1 => by
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),
        rootMultiplicity_pow_eq r p hp n, Nat.add_one_mul]

/-- Non-`d`-th-power criterion in `E(X)` for split tame polynomials (including the stress
case `m = 10` with exponents `2, 5` where no single exponent is coprime to `m`):
if `γ : ι → E` is injective, `c ≠ 0`, `0 < m`, and `∀ d ∣ m, (∀ i, d ∣ a i) → d = 1`,
then `C c * ∏ i, (C (γ i) - X) ^ a i` is not a `d`-th power in `E(X)` for any `1 < d ∣ m`. -/
theorem kummer_not_dth_power_in_ratFunc {E : Type*} [Field E] {ι : Type*} [Fintype ι]
    (m : ℕ) (hm_pos : 0 < m) (γ : ι → E) (hγ : Function.Injective γ) (a : ι → ℕ)
    (hgcd : ∀ d : ℕ, d ∣ m → (∀ i, d ∣ a i) → d = 1)
    (c : E) (hc : c ≠ 0)
    (d : ℕ) (hd : d ∣ m) (u v : E[X]) (hv : v ≠ 0)
    (heq : (C c * ∏ i : ι, (C (γ i) - X) ^ a i) * v ^ d = u ^ d) : d = 1 := by
  have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
  have hlin_eq : ∀ y : E, (C y - X : E[X]) = C (-1 : E) * (X - C y) := by
    intro y; rw [map_neg, map_one]; ring
  have hlin_ne : ∀ y : E, (C y - X : E[X]) ≠ 0 := by
    intro y
    rw [hlin_eq]
    exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) (X_sub_C_ne_zero y)
  let P : E[X] := C c * ∏ i : ι, (C (γ i) - X) ^ a i
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero (C_ne_zero.mpr hc) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero (a i) (hlin_ne (γ i))
  have hPv_ne : P * v ^ d ≠ 0 := mul_ne_zero hP_ne (pow_ne_zero d hv)
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd_ne] at heq
    exact hPv_ne heq
  apply hgcd d hd
  intro i
  -- Evaluate rootMultiplicity at γ i on both sides of P * v^d = u^d
  have hrm_eq : Polynomial.rootMultiplicity (γ i) (P * v ^ d) =
      Polynomial.rootMultiplicity (γ i) (u ^ d) := congrArg (Polynomial.rootMultiplicity (γ i)) heq
  rw [Polynomial.rootMultiplicity_mul hPv_ne, rootMultiplicity_pow_eq (γ i) v hv d,
    rootMultiplicity_pow_eq (γ i) u hu_ne d] at hrm_eq
  -- Compute rootMultiplicity (γ i) P = a i
  have hP_split : P = (C (γ i) - X) ^ a i *
      (C c * ∏ j ∈ Finset.univ.erase i, (C (γ j) - X) ^ a j) := by
    dsimp [P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  let Q : E[X] := C c * ∏ j ∈ Finset.univ.erase i, (C (γ j) - X) ^ a j
  have hQ_eval : Q.eval (γ i) ≠ 0 := by
    dsimp [Q]
    rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    rw [eval_pow, eval_sub, eval_C, eval_X]
    have hne : γ j - γ i ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hγ h))
    exact pow_ne_zero (a j) hne
  have hQ_ne : Q ≠ 0 := fun h0 => hQ_eval (by rw [h0, eval_zero])
  have hQ_rm : Polynomial.rootMultiplicity (γ i) Q = 0 :=
    rootMultiplicity_eq_zero_of_eval_ne hQ_eval
  have hlin_rm : Polynomial.rootMultiplicity (γ i) (C (γ i) - X) = 1 := by
    rw [hlin_eq, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) (X_sub_C_ne_zero (γ i)))]
    have hc_rm : Polynomial.rootMultiplicity (γ i) (C (-1 : E)) = 0 :=
      rootMultiplicity_eq_zero_of_eval_ne (by rw [eval_C]; exact neg_ne_zero.mpr one_ne_zero)
    rw [hc_rm, zero_add]
    simp [Polynomial.rootMultiplicity_X_sub_C]
  have hP_rm : Polynomial.rootMultiplicity (γ i) P = a i := by
    rw [hP_split, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero (a i) (hlin_ne (γ i))) hQ_ne),
      rootMultiplicity_pow_eq (γ i) _ (hlin_ne (γ i)) (a i), hlin_rm, mul_one, hQ_rm, add_zero]
  rw [hP_rm] at hrm_eq
  refine ⟨Polynomial.rootMultiplicity (γ i) u - Polynomial.rootMultiplicity (γ i) v, ?_⟩
  have hle : Polynomial.rootMultiplicity (γ i) v ≤ Polynomial.rootMultiplicity (γ i) u := by
    by_contra hlt
    push Not at hlt
    have h1 : d * Polynomial.rootMultiplicity (γ i) u < d * Polynomial.rootMultiplicity (γ i) v :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hd_ne)
    omega
  rw [Nat.mul_sub_left_distrib]
  omega

end
end HayesCharacters.TameCharacterSums

#print axioms HayesCharacters.TameCharacterSums.tame_moment_bound_of_uniform_upper
#print axioms HayesCharacters.TameCharacterSums.card_pow_eq_in_finiteField
#print axioms HayesCharacters.TameCharacterSums.tame_twist_point_count
#print axioms HayesCharacters.TameCharacterSums.tame_power_residue_partition
#print axioms HayesCharacters.TameCharacterSums.kummer_fibre_card_eq
#print axioms HayesCharacters.TameCharacterSums.kummer_not_dth_power_in_ratFunc
