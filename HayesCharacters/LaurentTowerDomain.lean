/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # LaurentTowerDomain -/

@[expose] public section

namespace HayesCharacters.LaurentTower

open Module Polynomial
open scoped BigOperators

universe u

/-! ### 1. `WithBot ℤ` additive degree valuations and ultrametric helpers -/

private theorem wbz_add (a b : ℤ) : (a : WithBot ℤ) + (b : WithBot ℤ) = ↑(a + b) := rfl

/-- `WithBot ℤ`-valued multiplicative ultrametric degree function on a commutative ring `R`. -/
structure IntWeightedDeg (R : Type*) [CommRing R] where
  val : R → WithBot ℤ
  val_zero : val 0 = ⊥
  val_eq_bot_iff : ∀ x, val x = ⊥ ↔ x = 0
  val_one : val 1 = 0
  val_add_le : ∀ x y, val (x + y) ≤ max (val x) (val y)
  val_mul : ∀ x y, val (x * y) = val x + val y

namespace IntWeightedDeg

variable {R : Type*} [CommRing R]

theorem val_neg_one (v : IntWeightedDeg R) : v.val (-1) = 0 := by
  have h : v.val (-1) + v.val (-1) = 0 := by
    rw [← v.val_mul, neg_one_mul, neg_neg, v.val_one]
  cases hx : v.val (-1) with
  | bot => simp [hx] at h
  | coe a =>
    rw [hx] at h
    have hn : a + a = 0 := WithBot.coe_injective h
    have ha : a = 0 := by omega
    simp [ha]

theorem val_neg (v : IntWeightedDeg R) (x : R) : v.val (-x) = v.val x := by
  rw [← neg_one_mul, v.val_mul, v.val_neg_one, zero_add]

theorem val_pow (v : IntWeightedDeg R) (x : R) (n : ℕ) :
    v.val (x ^ n) = n • v.val x := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih => rw [pow_succ, v.val_mul, ih, succ_nsmul]

theorem val_pow_coe (v : IntWeightedDeg R) {x : R} {w : ℤ}
    (hx : v.val x = ↑w) (n : ℕ) :
    v.val (x ^ n) = ↑((n : ℤ) * w) := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih =>
    rw [pow_succ, v.val_mul, ih, hx, wbz_add]
    exact congrArg (fun z : ℤ => (z : WithBot ℤ)) (by push_cast; ring)

theorem isDomain [Nontrivial R] (v : IntWeightedDeg R) : IsDomain R := by
  have : NoZeroDivisors R := by
    refine ⟨fun {x y} hxy => ?_⟩
    have hv : v.val x + v.val y = ⊥ := by rw [← v.val_mul, hxy, v.val_zero]
    rw [WithBot.add_eq_bot] at hv
    rcases hv with hx | hy
    · exact Or.inl ((v.val_eq_bot_iff x).mp hx)
    · exact Or.inr ((v.val_eq_bot_iff y).mp hy)
  exact NoZeroDivisors.to_isDomain R

theorem val_add_eq_left_of_lt (v : IntWeightedDeg R) {x y : R} (h : v.val y < v.val x) :
    v.val (x + y) = v.val x := by
  refine le_antisymm ((v.val_add_le x y).trans (max_le le_rfl h.le)) ?_
  by_contra hnot
  have hlt : v.val (x + y) < v.val x := lt_of_not_ge hnot
  have hle : v.val x ≤ max (v.val (x + y)) (v.val (-y)) := by
    calc
      v.val x = v.val ((x + y) + (-y)) := by simp
      _ ≤ max (v.val (x + y)) (v.val (-y)) := v.val_add_le _ _
  rw [v.val_neg] at hle
  exact not_le_of_gt (max_lt hlt h) hle

theorem val_finset_sum_le {ι : Type*} (v : IntWeightedDeg R) (s : Finset ι) (g : ι → R) :
    v.val (∑ i ∈ s, g i) ≤ s.sup (fun i => v.val (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.val_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (v.val_add_le _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

/-- Scale an `IntWeightedDeg` by a positive natural number `N > 0`. -/
def wbScale (N : ℕ) : WithBot ℤ → WithBot ℤ
  | ⊥ => ⊥
  | (z : ℤ) => ↑((N : ℤ) * z)

private theorem wbScale_mono (N : ℕ) {a b : WithBot ℤ} (h : a ≤ b) :
    wbScale N a ≤ wbScale N b := by
  cases a with
  | bot => exact bot_le
  | coe za =>
    cases b with
    | bot => exact (not_lt_of_ge h (WithBot.bot_lt_coe za)).elim
    | coe zb =>
      exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp h) (by positivity))

def scale (v : IntWeightedDeg R) (N : ℕ) (hN : 0 < N) : IntWeightedDeg R where
  val x := wbScale N (v.val x)
  val_zero := by simp [wbScale, v.val_zero]
  val_eq_bot_iff x := by
    cases hx : v.val x with
    | bot => simp [wbScale, (v.val_eq_bot_iff x).mp hx]
    | coe z =>
      have hne : x ≠ 0 := fun h0 => by rw [h0, v.val_zero] at hx; exact WithBot.coe_ne_bot hx.symm
      simp only [wbScale, hne, iff_false]
      exact WithBot.coe_ne_bot
  val_one := by rw [v.val_one]; change wbScale N ((0 : ℤ) : WithBot ℤ) = 0; simp [wbScale]
  val_add_le x y := by
    refine (wbScale_mono N (v.val_add_le x y)).trans ?_
    rcases le_total (v.val x) (v.val y) with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (wbScale_mono N hxy)]
    · rw [max_eq_left hyx, max_eq_left (wbScale_mono N hyx)]
  val_mul x y := by
    rw [v.val_mul]
    cases v.val x with
    | bot => simp [wbScale]
    | coe za =>
      cases v.val y with
      | bot => simp [wbScale]
      | coe zb =>
        change wbScale N ↑(za + zb) = ↑((N : ℤ) * za) + ↑((N : ℤ) * zb)
        simp only [wbScale, wbz_add, mul_add]

theorem scale_dvd (v : IntWeightedDeg R) (N : ℕ) (hN : 0 < N) (x : R) (hx : x ≠ 0) :
    ∃ z : ℤ, (v.scale N hN).val x = ↑((N : ℤ) * z) := by
  cases h : v.val x with
  | bot => exact absurd ((v.val_eq_bot_iff x).mp h) hx
  | coe z => exact ⟨z, by simp [scale, wbScale, h]⟩

theorem scale_apply_coe (v : IntWeightedDeg R) (N : ℕ) (hN : 0 < N) {x : R} {z : ℤ}
    (hx : v.val x = ↑z) :
    (v.scale N hN).val x = ↑((N : ℤ) * z) := by
  simp [scale, wbScale, hx]

theorem scale_le_zero (v : IntWeightedDeg R) (N : ℕ) (hN : 0 < N) {x : R}
    (hx : v.val x ≤ 0) :
    (v.scale N hN).val x ≤ 0 := by
  have h0 : wbScale N (0 : WithBot ℤ) = 0 := by
    change wbScale N ((0 : ℤ) : WithBot ℤ) = 0; simp [wbScale]
  rw [← h0]
  exact wbScale_mono N hx

end IntWeightedDeg

/-! ### 2. `stepPoly` and one-step `WithBot ℤ` weighted-adjoin theorem -/

private theorem sub_add_eq_left_of_lt {A : Type*} [AddCommGroup A]
    (f : A → WithBot ℤ) (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y))
    (hneg : ∀ x, f (-x) = f x) {x y : A} (h : f y < f x) :
    f (x + y) = f x := by
  refine le_antisymm ((hadd x y).trans (max_le le_rfl h.le)) ?_
  by_contra hnot
  have hlt : f (x + y) < f x := lt_of_not_ge hnot
  have hle : f x ≤ max (f (x + y)) (f (-y)) := by
    calc
      f x = f ((x + y) + (-y)) := by simp
      _ ≤ max (f (x + y)) (f (-y)) := hadd _ _
  rw [hneg] at hle
  exact not_le_of_gt (max_lt hlt h) hle

private theorem sub_finset_sum_le {A ι : Type*} [AddCommGroup A]
    (f : A → WithBot ℤ) (h0 : f 0 = ⊥) (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y))
    (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) ≤ s.sup (fun i => f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hadd _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

private theorem sub_finset_sum_eq_of_unique_max {A ι : Type*} [AddCommGroup A] [DecidableEq ι]
    (f : A → WithBot ℤ) (h0 : f 0 = ⊥) (hbot : ∀ x, f x = ⊥ → x = 0)
    (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y)) (hneg : ∀ x, f (-x) = f x)
    (s : Finset ι) (g : ι → A) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, i ≠ i₀ → f (g i) < f (g i₀)) :
    f (∑ i ∈ s, g i) = f (g i₀) := by
  by_cases hbot0 : f (g i₀) = ⊥
  · have hother : ∀ i ∈ s.erase i₀, g i = 0 := by
      intro i hi
      have hlt : f (g i) < ⊥ :=
        hbot0 ▸ hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      exact hbot _ (le_bot_iff.mp hlt.le)
    rw [← Finset.add_sum_erase s g hi₀, Finset.sum_eq_zero hother, add_zero]
  · rw [← Finset.add_sum_erase s g hi₀]
    refine sub_add_eq_left_of_lt f hadd hneg ?_
    refine (sub_finset_sum_le f h0 hadd (s.erase i₀) g).trans_lt ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hbot0)]
    exact fun i hi => hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

/-- Monic Kummer / Artin–Schreier step polynomial `X ^ d - C c * X - C a`. -/
noncomputable def stepPoly {R : Type*} [CommRing R] (d : ℕ) (c a : R) : R[X] :=
  X ^ d - C c * X - C a

private theorem tail_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) (hzero : C c * X + C a ≠ 0) :
    (C c * X + C a).natDegree < d := by
  rcases hc with rfl | hd2
  · simp only [map_zero, zero_mul, zero_add, natDegree_C]
    exact hd
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_C_mul_le c X).trans_lt (by rw [natDegree_X]; omega)
    · rw [natDegree_C]; omega

theorem stepPoly_monic {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    (stepPoly d c a).Monic := by
  unfold stepPoly
  rw [sub_sub]
  by_cases hzero : C c * X + C a = 0
  · rw [hzero, sub_zero]
    exact monic_X_pow d
  · exact monic_X_pow_sub ((natDegree_lt_iff_degree_lt hzero).mp (tail_natDegree_lt hd hc hzero))

theorem stepPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    (stepPoly d c a).natDegree = d := by
  unfold stepPoly
  rw [sub_sub]
  by_cases hzero : C c * X + C a = 0
  · rw [hzero, sub_zero, natDegree_X_pow]
  · have hlt : (C c * X + C a).natDegree < (X ^ d : R[X]).natDegree := by
      rw [natDegree_X_pow]
      exact tail_natDegree_lt hd hc hzero
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

theorem nontrivial_adjoinRoot_stepPoly {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) {c a : R} (hc : c = 0 ∨ 2 ≤ d) :
    Nontrivial (AdjoinRoot (stepPoly d c a)) := by
  let P := stepPoly d c a
  have hP : P.Monic := stepPoly_monic hd hc
  have hdeg : P.natDegree = d := stepPoly_natDegree hd hc
  let pb := AdjoinRoot.powerBasis' hP
  have hdim : 0 < pb.dim := by change 0 < P.natDegree; omega
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have hr := congrArg (fun x => pb.basis.repr x ⟨0, hdim⟩) h
  have h1 : (1 : AdjoinRoot P) = pb.basis ⟨0, hdim⟩ := by
    rw [pb.basis_eq_pow]; simp
  rw [h1, pb.basis.repr_self, map_zero] at hr
  simp at hr

noncomputable def stepBasis {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) (c a : R) (hc : c = 0 ∨ 2 ≤ d) :
    Basis (Fin d) R (AdjoinRoot (stepPoly d c a)) :=
  (AdjoinRoot.powerBasis' (stepPoly_monic hd hc)).basis.reindex
    (finCongr (stepPoly_natDegree hd hc))

theorem stepBasis_apply {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 1 ≤ d) (c a : R) (hc : c = 0 ∨ 2 ≤ d) (i : Fin d) :
    stepBasis hd c a hc i = AdjoinRoot.root (stepPoly d c a) ^ (i : ℕ) := by
  rw [stepBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private noncomputable def stepVal {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (x : AdjoinRoot (stepPoly d c a)) : WithBot ℤ :=
  Finset.univ.sup (fun i : Fin d =>
    v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ))

private theorem stepVal_le_of_coord {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (x : AdjoinRoot (stepPoly d c a)) (i : Fin d) :
    v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ) ≤ stepVal v hd ω c a hc x :=
  Finset.le_sup (f := fun j : Fin d =>
    v.val ((stepBasis hd c a hc).repr x j) + ↑((j.val * ω : ℕ) : ℤ)) (Finset.mem_univ i)

private theorem stepVal_zero {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d) :
    stepVal v hd ω c a hc 0 = ⊥ :=
  le_bot_iff.mp (Finset.sup_le fun _ _ => by simp [v.val_zero])

private theorem stepVal_eq_bot_iff {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (x : AdjoinRoot (stepPoly d c a)) :
    stepVal v hd ω c a hc x = ⊥ ↔ x = 0 := by
  constructor
  · intro hx
    apply (stepBasis hd c a hc).repr.injective
    ext i
    have hi : v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ) ≤ ⊥ :=
      hx ▸ stepVal_le_of_coord v hd ω c a hc x i
    have hbot : v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ) = ⊥ :=
      le_bot_iff.mp hi
    rw [WithBot.add_eq_bot] at hbot
    rcases hbot with h1 | h2
    · simpa using (v.val_eq_bot_iff _).mp h1
    · exact (WithBot.coe_ne_bot h2).elim
  · rintro rfl; exact stepVal_zero v hd ω c a hc

private theorem stepVal_add_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (x y : AdjoinRoot (stepPoly d c a)) :
    stepVal v hd ω c a hc (x + y) ≤ max (stepVal v hd ω c a hc x) (stepVal v hd ω c a hc y) := by
  refine Finset.sup_le fun i _ => ?_
  rw [map_add, Finsupp.coe_add, Pi.add_apply]
  rcases le_max_iff.mp (v.val_add_le ((stepBasis hd c a hc).repr x i)
      ((stepBasis hd c a hc).repr y i)) with hx | hy
  · exact le_max_of_le_left ((add_le_add hx le_rfl).trans (stepVal_le_of_coord v hd ω c a hc x i))
  · exact le_max_of_le_right ((add_le_add hy le_rfl).trans (stepVal_le_of_coord v hd ω c a hc y i))

private theorem stepVal_neg {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (x : AdjoinRoot (stepPoly d c a)) :
    stepVal v hd ω c a hc (-x) = stepVal v hd ω c a hc x := by
  simp only [stepVal, map_neg, Finsupp.coe_neg, Pi.neg_apply, v.val_neg]

private theorem stepVal_smul_eq {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (r : R) (i : Fin d) :
    stepVal v hd ω c a hc (r • AdjoinRoot.root (stepPoly d c a) ^ i.val) =
      v.val r + ↑((i.val * ω : ℕ) : ℤ) := by
  classical
  rw [← stepBasis_apply hd c a hc i]
  have hrepr : (stepBasis hd c a hc).repr (r • stepBasis hd c a hc i) = Finsupp.single i r := by
    rw [map_smul, (stepBasis hd c a hc).repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ => ?_
    rw [hrepr]
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj, v.val_zero]
  · refine le_trans ?_ (stepVal_le_of_coord v hd ω c a hc (r • stepBasis hd c a hc i) i)
    rw [hrepr, Finsupp.single_eq_same]

private theorem stepVal_smul_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (r : R) (x : AdjoinRoot (stepPoly d c a)) :
    stepVal v hd ω c a hc (r • x) ≤ v.val r + stepVal v hd ω c a hc x := by
  refine Finset.sup_le fun i _ => ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, v.val_mul, add_assoc]
  exact add_le_add le_rfl (stepVal_le_of_coord v hd ω c a hc x i)

private theorem stepVal_one {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d) :
    stepVal v hd ω c a hc 1 = 0 := by
  have h1 : (1 : AdjoinRoot (stepPoly d c a)) =
      (1 : R) • AdjoinRoot.root (stepPoly d c a) ^ (⟨0, hd⟩ : Fin d).val := by simp
  rw [h1, stepVal_smul_eq, v.val_one]
  simp

private theorem stepRoot_pow_d {R : Type*} [CommRing R] (d : ℕ) (c a : R) :
    AdjoinRoot.root (stepPoly d c a) ^ d =
      a • (1 : AdjoinRoot (stepPoly d c a)) + c • AdjoinRoot.root (stepPoly d c a) := by
  have heval : aeval (AdjoinRoot.root (stepPoly d c a)) (stepPoly d c a) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  conv_lhs at heval => arg 2; unfold stepPoly
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul] at heval
  linear_combination heval

private theorem stepVal_root_pow_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (ha : v.val a = ↑((d * ω : ℕ) : ℤ))
    (hc_lt : v.val c + ↑(ω : ℤ) < ↑((d * ω : ℕ) : ℤ)) :
    ∀ k : ℕ, stepVal v hd ω c a hc (AdjoinRoot.root (stepPoly d c a) ^ k) ≤ ↑((k * ω : ℕ) : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < d
    · have h1 : AdjoinRoot.root (stepPoly d c a) ^ k =
          (1 : R) • AdjoinRoot.root (stepPoly d c a) ^ (⟨k, hk⟩ : Fin d).val := by simp
      rw [h1, stepVal_smul_eq, v.val_one, zero_add]
    · have hle : d ≤ k := le_of_not_gt hk
      let t : ℕ := k - d
      have hk_eq : k = d + t := (Nat.add_sub_of_le hle).symm
      rw [hk_eq, pow_add, stepRoot_pow_d, add_mul, Algebra.smul_mul_assoc, one_mul,
        Algebra.smul_mul_assoc, ← pow_succ']
      refine (stepVal_add_le v hd ω c a hc _ _).trans (max_le ?_ ?_)
      · calc
          stepVal v hd ω c a hc (a • AdjoinRoot.root (stepPoly d c a) ^ t)
              ≤ v.val a + stepVal v hd ω c a hc (AdjoinRoot.root (stepPoly d c a) ^ t) :=
            stepVal_smul_le v hd ω c a hc a _
          _ ≤ ↑((d * ω : ℕ) : ℤ) + ↑((t * ω : ℕ) : ℤ) := add_le_add ha.le (ih t (by omega))
          _ = ↑(((d + t) * ω : ℕ) : ℤ) := by rw [wbz_add]; congr 1; push_cast; ring
      · by_cases hc0 : c = 0
        · have hzero : c • AdjoinRoot.root (stepPoly d c a) ^ (t + 1) = 0 := by
            rw [hc0, zero_smul]
          rw [hzero, stepVal_zero]; exact bot_le
        · have hd2 : 2 ≤ d := hc.resolve_left hc0
          have h1t : t + 1 < k := by omega
          calc
            stepVal v hd ω c a hc (c • AdjoinRoot.root (stepPoly d c a) ^ (t + 1))
                ≤ v.val c + stepVal v hd ω c a hc (AdjoinRoot.root (stepPoly d c a) ^ (t + 1)) :=
              stepVal_smul_le v hd ω c a hc c _
            _ ≤ v.val c + ↑(((t + 1) * ω : ℕ) : ℤ) := add_le_add le_rfl (ih (t + 1) h1t)
            _ = (v.val c + ↑(ω : ℤ)) + ↑((t * ω : ℕ) : ℤ) := by
              have hcast : (((t + 1) * ω : ℕ) : ℤ) = (ω : ℤ) + ((t * ω : ℕ) : ℤ) := by push_cast; ring
              rw [hcast, ← wbz_add, add_assoc]
            _ ≤ ↑((d * ω : ℕ) : ℤ) + ↑((t * ω : ℕ) : ℤ) := add_le_add hc_lt.le le_rfl
            _ = ↑(((d + t) * ω : ℕ) : ℤ) := by rw [wbz_add]; congr 1; push_cast; ring

private theorem stepVal_mono_mul {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (ha : v.val a = ↑((d * ω : ℕ) : ℤ))
    (hc_lt : v.val c + ↑(ω : ℤ) < ↑((d * ω : ℕ) : ℤ))
    (r₁ r₂ : R) (i j : Fin d) :
    stepVal v hd ω c a hc
        ((r₁ • AdjoinRoot.root (stepPoly d c a) ^ i.val) *
          (r₂ • AdjoinRoot.root (stepPoly d c a) ^ j.val)) =
      (v.val r₁ + ↑((i.val * ω : ℕ) : ℤ)) + (v.val r₂ + ↑((j.val * ω : ℕ) : ℤ)) := by
  have hprod_eq :
      (r₁ • AdjoinRoot.root (stepPoly d c a) ^ i.val) *
          (r₂ • AdjoinRoot.root (stepPoly d c a) ^ j.val) =
        (r₁ * r₂) • AdjoinRoot.root (stepPoly d c a) ^ (i.val + j.val) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_add]
  rw [hprod_eq]
  by_cases hlt : i.val + j.val < d
  · have h1 := stepVal_smul_eq v hd ω c a hc (r₁ * r₂) ⟨i.val + j.val, hlt⟩
    rw [h1, v.val_mul]
    have hcast : (((i.val + j.val) * ω : ℕ) : ℤ) =
        ((i.val * ω : ℕ) : ℤ) + ((j.val * ω : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, ← wbz_add]
    ac_rfl
  · have hle : d ≤ i.val + j.val := le_of_not_gt hlt
    let t : ℕ := i.val + j.val - d
    have hij_eq : i.val + j.val = d + t := (Nat.add_sub_of_le hle).symm
    have ht_lt : t < d := by omega
    rw [hij_eq, pow_add, stepRoot_pow_d, add_mul, smul_add]
    by_cases hr12 : r₁ * r₂ = 0
    · have hr_zero : r₁ = 0 ∨ r₂ = 0 := by
        have hv := congrArg v.val hr12
        rw [v.val_mul, v.val_zero, WithBot.add_eq_bot] at hv
        rcases hv with h1 | h2
        · exact Or.inl ((v.val_eq_bot_iff _).mp h1)
        · exact Or.inr ((v.val_eq_bot_iff _).mp h2)
      simp only [hr12, zero_smul, add_zero, stepVal_zero]
      rcases hr_zero with rfl | rfl <;> simp [v.val_zero]
    · have hmain_term :
          (r₁ * r₂) • ((a • (1 : AdjoinRoot (stepPoly d c a))) *
              AdjoinRoot.root (stepPoly d c a) ^ t) =
            (r₁ * r₂ * a) • AdjoinRoot.root (stepPoly d c a) ^ (⟨t, ht_lt⟩ : Fin d).val := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul]
      have htail_term :
          (r₁ * r₂) • ((c • AdjoinRoot.root (stepPoly d c a)) *
              AdjoinRoot.root (stepPoly d c a) ^ t) =
            (r₁ * r₂ * c) • AdjoinRoot.root (stepPoly d c a) ^ (t + 1) := by
        rw [Algebra.smul_mul_assoc, smul_smul, ← pow_succ']
      cases hvr1 : v.val r₁ with
      | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr1, zero_mul]))
      | coe z1 =>
        cases hvr2 : v.val r₂ with
        | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr2, mul_zero]))
        | coe z2 =>
          have hwt : d * ω + t * ω = i.val * ω + j.val * ω := by
            rw [← add_mul, ← hij_eq, add_mul]
          have hwtZ : ((d * ω : ℕ) : ℤ) + ((t * ω : ℕ) : ℤ) =
              ((i.val * ω : ℕ) : ℤ) + ((j.val * ω : ℕ) : ℤ) := by
            exact_mod_cast hwt
          have hmain_val :
              stepVal v hd ω c a hc ((r₁ * r₂) • ((a • (1 : AdjoinRoot (stepPoly d c a))) *
                  AdjoinRoot.root (stepPoly d c a) ^ t)) =
                (↑z1 + ↑((i.val * ω : ℕ) : ℤ)) + (↑z2 + ↑((j.val * ω : ℕ) : ℤ)) := by
            rw [hmain_term, stepVal_smul_eq, v.val_mul, v.val_mul, hvr1, hvr2, ha]
            simp only [wbz_add]
            exact congrArg (fun z : ℤ => (z : WithBot ℤ)) (by linarith)
          have htail_lt :
              stepVal v hd ω c a hc ((r₁ * r₂) • ((c • AdjoinRoot.root (stepPoly d c a)) *
                  AdjoinRoot.root (stepPoly d c a) ^ t)) <
                stepVal v hd ω c a hc ((r₁ * r₂) • ((a • (1 : AdjoinRoot (stepPoly d c a))) *
                  AdjoinRoot.root (stepPoly d c a) ^ t)) := by
            rw [hmain_val, htail_term]
            refine (stepVal_smul_le v hd ω c a hc _ _).trans_lt ?_
            have hpow_le : v.val (r₁ * r₂ * c) +
                stepVal v hd ω c a hc (AdjoinRoot.root (stepPoly d c a) ^ (t + 1)) ≤
                v.val (r₁ * r₂ * c) + ↑(((t + 1) * ω : ℕ) : ℤ) :=
              add_le_add le_rfl (stepVal_root_pow_le v hd ω c a hc ha hc_lt (t + 1))
            refine hpow_le.trans_lt ?_
            cases hvc : v.val c with
            | bot =>
              rw [(v.val_eq_bot_iff _).mp hvc, mul_zero, v.val_zero, WithBot.bot_add]
              simp only [wbz_add]
              exact WithBot.bot_lt_coe _
            | coe zc =>
              have hzc_lt : zc + (ω : ℤ) < ((d * ω : ℕ) : ℤ) := by
                rw [hvc, wbz_add] at hc_lt; exact WithBot.coe_lt_coe.mp hc_lt
              rw [v.val_mul, v.val_mul, hvr1, hvr2, hvc]
              simp only [wbz_add]
              apply WithBot.coe_lt_coe.mpr
              have h1t : (((t + 1) * ω : ℕ) : ℤ) = (ω : ℤ) + ((t * ω : ℕ) : ℤ) := by
                push_cast; ring
              linarith
          rw [sub_add_eq_left_of_lt (stepVal v hd ω c a hc) (stepVal_add_le v hd ω c a hc)
            (stepVal_neg v hd ω c a hc) htail_lt, hmain_val]

private theorem stepVal_unique_max {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) (lam : ℕ)
    (hdvd : ∀ x : R, x ≠ 0 → ∃ z : ℤ, v.val x = ↑((lam : ℤ) * z))
    {d : ℕ} (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (hsep : ∀ i j : Fin d, i.val * ω ≡ j.val * ω [MOD lam] → i = j)
    {x : AdjoinRoot (stepPoly d c a)} (hx : x ≠ 0) :
    ∃ i₀ : Fin d,
      stepVal v hd ω c a hc x =
        v.val ((stepBasis hd c a hc).repr x i₀) + ↑((i₀.val * ω : ℕ) : ℤ) ∧
      ∀ i : Fin d, i ≠ i₀ →
        v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ) <
          stepVal v hd ω c a hc x := by
  have hx_ne : stepVal v hd ω c a hc x ≠ ⊥ :=
    fun h => hx ((stepVal_eq_bot_iff v hd ω c a hc x).mp h)
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun i => v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ))
  change stepVal v hd ω c a hc x = _ at hi₀
  refine ⟨i₀, hi₀, fun i hi => ?_⟩
  refine lt_of_le_of_ne (stepVal_le_of_coord v hd ω c a hc x i) fun heq => ?_
  have hi₀_ne : v.val ((stepBasis hd c a hc).repr x i₀) + ↑((i₀.val * ω : ℕ) : ℤ) ≠ ⊥ :=
    hi₀ ▸ hx_ne
  have hxi0 : (stepBasis hd c a hc).repr x i₀ ≠ 0 := fun hz => hi₀_ne (by simp [hz, v.val_zero])
  have hxi : (stepBasis hd c a hc).repr x i ≠ 0 :=
    fun hz => hi₀_ne (by rw [← hi₀, ← heq]; simp [hz, v.val_zero])
  obtain ⟨z₀, hz₀⟩ := hdvd ((stepBasis hd c a hc).repr x i₀) hxi0
  obtain ⟨z, hz⟩ := hdvd ((stepBasis hd c a hc).repr x i) hxi
  have hzeq : (lam : ℤ) * z + ↑(i.val * ω) = (lam : ℤ) * z₀ + ↑(i₀.val * ω) := by
    have hcoe := heq.trans hi₀
    rw [hz, hz₀, wbz_add, wbz_add] at hcoe
    exact WithBot.coe_injective hcoe
  have hdvd_z : (lam : ℤ) ∣ ((i₀.val * ω : ℕ) : ℤ) - ((i.val * ω : ℕ) : ℤ) :=
    ⟨z - z₀, by linarith⟩
  have hmod : i.val * ω ≡ i₀.val * ω [MOD lam] :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_z)
  exact hi (hsep i i₀ hmod)

private theorem abstract_int_step_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (v : IntWeightedDeg R) {d : ℕ} (ω : ℕ)
    (valS : S → WithBot ℤ) (repr : S → Fin d → R) (gen : S)
    (hzero : valS 0 = ⊥)
    (hbot : ∀ x, valS x = ⊥ → x = 0)
    (hadd : ∀ x y, valS (x + y) ≤ max (valS x) (valS y))
    (hneg : ∀ x, valS (-x) = valS x)
    (hrep : ∀ x : S, x = ∑ i : Fin d, repr x i • gen ^ i.val)
    (hle : ∀ x (i : Fin d), v.val (repr x i) + ↑((i.val * ω : ℕ) : ℤ) ≤ valS x)
    (hmono : ∀ (r₁ r₂ : R) (i j : Fin d),
      valS ((r₁ • gen ^ i.val) * (r₂ • gen ^ j.val)) =
        (v.val r₁ + ↑((i.val * ω : ℕ) : ℤ)) + (v.val r₂ + ↑((j.val * ω : ℕ) : ℤ)))
    (hunique : ∀ x : S, x ≠ 0 →
      ∃ i₀ : Fin d, valS x = v.val (repr x i₀) + ↑((i₀.val * ω : ℕ) : ℤ) ∧
        ∀ i : Fin d, i ≠ i₀ → v.val (repr x i) + ↑((i.val * ω : ℕ) : ℤ) < valS x)
    (x y : S) :
    valS (x * y) = valS x + valS y := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [hzero]
  by_cases hy : y = 0
  · subst hy; simp [hzero]
  obtain ⟨i₀, hi₀_eq, hi₀_max⟩ := hunique x hx
  obtain ⟨j₀, hj₀_eq, hj₀_max⟩ := hunique y hy
  have hxy_sum : x * y = ∑ p : Fin d × Fin d,
      (repr x p.1 • gen ^ p.1.val) * (repr y p.2 • gen ^ p.2.val) := by
    conv_lhs => rw [hrep x, hrep y]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
  rw [hxy_sum]
  have hmax_eq :
      valS (∑ p : Fin d × Fin d, (repr x p.1 • gen ^ p.1.val) * (repr y p.2 • gen ^ p.2.val)) =
        valS ((repr x i₀ • gen ^ i₀.val) * (repr y j₀ • gen ^ j₀.val)) := by
    refine sub_finset_sum_eq_of_unique_max valS hzero hbot hadd hneg
      Finset.univ _ (Finset.mem_univ (i₀, j₀)) fun p _ hp => ?_
    rw [hmono, hmono, ← hi₀_eq, ← hj₀_eq]
    have h2 := hle y p.2
    cases hvx : valS x with
    | bot => exact False.elim (hx (hbot x hvx))
    | coe zx =>
      cases hvy : valS y with
      | bot => exact False.elim (hy (hbot y hvy))
      | coe zy =>
        by_cases hp1 : p.1 = i₀
        · have hp2 : p.2 ≠ j₀ := fun h => hp (Prod.ext hp1 h)
          have h2lt := hj₀_max p.2 hp2
          rw [hp1, ← hi₀_eq, hvx]
          rw [hvy] at h2lt
          cases hvp2 : v.val (repr y p.2) + ↑((p.2.val * ω : ℕ) : ℤ) with
          | bot => simp [WithBot.bot_lt_coe]
          | coe zp2 =>
            rw [hvp2] at h2lt
            rw [wbz_add, wbz_add]
            exact WithBot.coe_lt_coe.mpr (by linarith [WithBot.coe_lt_coe.mp h2lt])
        · have h1lt := hi₀_max p.1 hp1
          rw [hvx] at h1lt
          rw [hvy] at h2
          cases hvp1 : v.val (repr x p.1) + ↑((p.1.val * ω : ℕ) : ℤ) with
          | bot => simp [WithBot.bot_lt_coe]
          | coe zp1 =>
            cases hvp2 : v.val (repr y p.2) + ↑((p.2.val * ω : ℕ) : ℤ) with
            | bot => simp [WithBot.bot_lt_coe]
            | coe zp2 =>
              rw [hvp1] at h1lt
              rw [hvp2] at h2
              rw [wbz_add, wbz_add]
              exact WithBot.coe_lt_coe.mpr
                (by linarith [WithBot.coe_lt_coe.mp h1lt, WithBot.coe_le_coe.mp h2])
  rw [hmax_eq, hmono, ← hi₀_eq, ← hj₀_eq]

/-- **One-Step `WithBot ℤ` Weighted-Adjoin Theorem** for `stepPoly d c a`. -/
theorem intWeightedAdjoin_stepPoly {R : Type*} [CommRing R] [Nontrivial R]
    (v : IntWeightedDeg R) (lam : ℕ) (_hlam : 0 < lam)
    (hdvd : ∀ x : R, x ≠ 0 → ∃ z : ℤ, v.val x = ↑((lam : ℤ) * z))
    (d : ℕ) (hd : 1 ≤ d) (ω : ℕ) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (ha : v.val a = ↑((d * ω : ℕ) : ℤ))
    (hc_lt : v.val c + ↑(ω : ℤ) < ↑((d * ω : ℕ) : ℤ))
    (hsep : ∀ i j : Fin d, i.val * ω ≡ j.val * ω [MOD lam] → i = j) :
    ∃ vS : IntWeightedDeg (AdjoinRoot (stepPoly d c a)),
      (∀ x : R, vS.val (AdjoinRoot.of (stepPoly d c a) x) = v.val x) ∧
      vS.val (AdjoinRoot.root (stepPoly d c a)) = ↑(ω : ℤ) ∧
      (∀ x : AdjoinRoot (stepPoly d c a),
        vS.val x = Finset.univ.sup (fun i : Fin d =>
          v.val ((stepBasis hd c a hc).repr x i) + ↑((i.val * ω : ℕ) : ℤ))) ∧
      (∀ x : AdjoinRoot (stepPoly d c a), x ≠ 0 →
        ∃ z : ℤ, vS.val x = ↑((Nat.gcd lam ω : ℤ) * z)) := by
  let vS : IntWeightedDeg (AdjoinRoot (stepPoly d c a)) :=
    { val := stepVal v hd ω c a hc
      val_zero := stepVal_zero v hd ω c a hc
      val_eq_bot_iff := stepVal_eq_bot_iff v hd ω c a hc
      val_one := stepVal_one v hd ω c a hc
      val_add_le := stepVal_add_le v hd ω c a hc
      val_mul := abstract_int_step_mul v ω (stepVal v hd ω c a hc)
        (fun z => (stepBasis hd c a hc).repr z) (AdjoinRoot.root (stepPoly d c a))
        (stepVal_zero v hd ω c a hc) (fun z hz => (stepVal_eq_bot_iff v hd ω c a hc z).mp hz)
        (stepVal_add_le v hd ω c a hc) (stepVal_neg v hd ω c a hc)
        (fun z => by simpa [stepBasis_apply] using ((stepBasis hd c a hc).sum_repr z).symm)
        (stepVal_le_of_coord v hd ω c a hc) (stepVal_mono_mul v hd ω c a hc ha hc_lt)
        (fun _ hz => stepVal_unique_max v lam hdvd hd ω c a hc hsep hz) }
  refine ⟨vS, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x
    have hof : AdjoinRoot.of (stepPoly d c a) x =
        x • AdjoinRoot.root (stepPoly d c a) ^ (⟨0, hd⟩ : Fin d).val := by
      simp [Algebra.smul_def]
    change stepVal v hd ω c a hc (AdjoinRoot.of (stepPoly d c a) x) = v.val x
    rw [hof, stepVal_smul_eq]; simp
  · change stepVal v hd ω c a hc (AdjoinRoot.root (stepPoly d c a)) = ↑(ω : ℤ)
    by_cases hd1 : d = 1
    · subst hd1
      have hc0 : c = 0 := hc.resolve_right (by omega)
      subst hc0
      have hroot1 : AdjoinRoot.root (stepPoly 1 0 a) =
          a • AdjoinRoot.root (stepPoly 1 0 a) ^ (⟨0, hd⟩ : Fin 1).val := by
        have hp := stepRoot_pow_d 1 (0 : R) a
        simpa using hp
      rw [hroot1, stepVal_smul_eq, ha]; simp
    · have hd2 : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
      have hroot2 : AdjoinRoot.root (stepPoly d c a) =
          (1 : R) • AdjoinRoot.root (stepPoly d c a) ^ (⟨1, hd2⟩ : Fin d).val := by simp
      rw [hroot2, stepVal_smul_eq, v.val_one]; simp
  · intro x hx
    obtain ⟨i₀, hi₀, _⟩ := stepVal_unique_max v lam hdvd hd ω c a hc hsep hx
    have hxi0 : (stepBasis hd c a hc).repr x i₀ ≠ 0 := fun hz =>
      hx ((stepVal_eq_bot_iff v hd ω c a hc x).mp (by rw [hi₀, hz, v.val_zero, WithBot.bot_add]))
    obtain ⟨z, hz⟩ := hdvd ((stepBasis hd c a hc).repr x i₀) hxi0
    rcases Nat.gcd_dvd_left lam ω with ⟨m1, hm1⟩
    rcases Nat.gcd_dvd_right lam ω with ⟨m2, hm2⟩
    refine ⟨(m1 : ℤ) * z + (i₀.val * m2 : ℕ), ?_⟩
    change stepVal v hd ω c a hc x = _
    rw [hi₀, hz, wbz_add]
    apply congrArg (fun k : ℤ => (k : WithBot ℤ))
    have h1 : (lam : ℤ) = (Nat.gcd lam ω : ℤ) * (m1 : ℤ) := by exact_mod_cast hm1
    have h2 : (ω : ℤ) = (Nat.gcd lam ω : ℤ) * (m2 : ℤ) := by exact_mod_cast hm2
    push_cast; rw [h1, h2]; ring

/-! ### 3. Concrete `IntWeightedDeg` instances on `E[X]` and `LaurentField E` (`E((z))`) -/

open Classical in
/-- Polynomial degree as an `IntWeightedDeg E[X]` (`val X = 1`, `val (C c) ≤ 0`). -/
noncomputable def polyIntWeightedDeg (E : Type*) [Field E] : IntWeightedDeg E[X] where
  val f := if f = 0 then ⊥ else ↑(f.natDegree : ℤ)
  val_zero := by simp
  val_eq_bot_iff f := by
    by_cases hf : f = 0
    · simp [hf]
    · simp [hf]
  val_one := by simp
  val_add_le f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [hfg]
    simp only [hf, hg, hfg, ↓reduceIte]
    rcases le_total f.natDegree g.natDegree with h | h
    · exact le_max_of_le_right (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr
        ((natDegree_add_le f g).trans (max_eq_right h).le)))
    · exact le_max_of_le_left (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr
        ((natDegree_add_le f g).trans (max_eq_left h).le)))
  val_mul f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hf, hg, mul_ne_zero hf hg, ↓reduceIte, natDegree_mul hf hg, Nat.cast_add, wbz_add]

theorem polyIntWeightedDeg_X (E : Type*) [Field E] :
    (polyIntWeightedDeg E).val Polynomial.X = 1 := by
  simp [polyIntWeightedDeg]

theorem polyIntWeightedDeg_C_le_zero (E : Type*) [Field E] (c : E) :
    (polyIntWeightedDeg E).val (Polynomial.C c) ≤ 0 := by
  by_cases hc : c = 0 <;> simp [polyIntWeightedDeg, hc]

theorem polyIntWeightedDeg_C_eq_zero {E : Type*} [Field E] {c : E} (hc : c ≠ 0) :
    (polyIntWeightedDeg E).val (Polynomial.C c) = 0 := by
  simp [polyIntWeightedDeg, hc]

/-- Formal Laurent series field `E((z))` realized as `FractionRing (PowerSeries E)`. -/
abbrev LaurentField (E : Type*) [Field E] : Type _ := FractionRing (PowerSeries E)

/-- Canonical injective embedding `E⟦z⟧ →+* E((z))`. -/
noncomputable abbrev toLaurentField (E : Type*) [Field E] : PowerSeries E →+* LaurentField E :=
  algebraMap (PowerSeries E) (LaurentField E)

/-- Uniformizer inverse `u = z⁻¹ ∈ E((z))`. -/
noncomputable def laurentParamInv (E : Type*) [Field E] : LaurentField E :=
  (toLaurentField E PowerSeries.X)⁻¹

theorem ps_exists_coeff_ne_zero {E : Type*} [Field E] {f : PowerSeries E} (hf : f ≠ 0) :
    ∃ n : ℕ, PowerSeries.coeff (R := E) n f ≠ 0 := by
  by_contra h
  apply hf
  ext n
  simpa using not_exists.mp h n

noncomputable def psOrderNat {E : Type*} [Field E] (f : PowerSeries E) (hf : f ≠ 0) : ℕ := by
  classical
  exact Nat.find (ps_exists_coeff_ne_zero hf)

private theorem psOrderNat_spec {E : Type*} [Field E] {f : PowerSeries E} (hf : f ≠ 0) :
    PowerSeries.coeff (R := E) (psOrderNat f hf) f ≠ 0 := by
  classical
  exact Nat.find_spec (ps_exists_coeff_ne_zero hf)

private theorem psOrderNat_min {E : Type*} [Field E] {f : PowerSeries E} (hf : f ≠ 0)
    {m : ℕ} (hm : m < psOrderNat f hf) :
    PowerSeries.coeff (R := E) m f = 0 := by
  classical
  by_contra hne
  exact Nat.find_min (ps_exists_coeff_ne_zero hf) hm hne

private theorem psOrderNat_eq_order {E : Type*} [Field E] {f : PowerSeries E} (hf : f ≠ 0) :
    f.order = (psOrderNat f hf : ℕ∞) :=
  PowerSeries.order_eq_nat.mpr ⟨psOrderNat_spec hf, fun _ hm => psOrderNat_min hf hm⟩

private theorem psOrderNat_mul {E : Type*} [Field E] {f g : PowerSeries E}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    psOrderNat (f * g) (mul_ne_zero hf hg) = psOrderNat f hf + psOrderNat g hg := by
  have hord : ((psOrderNat (f * g) (mul_ne_zero hf hg) : ℕ) : ℕ∞) =
      ((psOrderNat f hf + psOrderNat g hg : ℕ) : ℕ∞) := by
    rw [← psOrderNat_eq_order (mul_ne_zero hf hg), PowerSeries.order_mul,
      psOrderNat_eq_order hf, psOrderNat_eq_order hg, Nat.cast_add]
  exact Nat.cast_injective hord

private theorem psOrderNat_add_ge {E : Type*} [Field E] {f g : PowerSeries E}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (psOrderNat f hf) (psOrderNat g hg) ≤ psOrderNat (f + g) hfg := by
  by_contra hnot
  have hlt : psOrderNat (f + g) hfg < min (psOrderNat f hf) (psOrderNat g hg) := lt_of_not_ge hnot
  have h0 : PowerSeries.coeff (R := E) (psOrderNat (f + g) hfg) (f + g) = 0 := by
    rw [map_add, psOrderNat_min hf (lt_of_lt_of_le hlt (min_le_left _ _)),
      psOrderNat_min hg (lt_of_lt_of_le hlt (min_le_right _ _)), add_zero]
  exact psOrderNat_spec hfg h0

private theorem psOrderNat_eq_zero_of_coeff_zero {E : Type*} [Field E] {f : PowerSeries E}
    (hf0 : PowerSeries.coeff (R := E) 0 f ≠ 0) :
    psOrderNat f (fun h => hf0 (by simp [h])) = 0 := by
  by_contra hne
  exact hf0 (psOrderNat_min _ (Nat.pos_of_ne_zero hne))

private theorem psOrderNat_X (E : Type*) [Field E] :
    psOrderNat (PowerSeries.X : PowerSeries E) PowerSeries.X_ne_zero = 1 := by
  have h0 : PowerSeries.coeff (R := E) 0 (PowerSeries.X : PowerSeries E) = 0 := by simp
  have h1 : PowerSeries.coeff (R := E) 1 (PowerSeries.X : PowerSeries E) = 1 := by simp
  apply le_antisymm
  · by_contra hgt
    have hlt : 1 < psOrderNat (PowerSeries.X : PowerSeries E) PowerSeries.X_ne_zero :=
      lt_of_not_ge hgt
    exact one_ne_zero (h1.symm.trans (psOrderNat_min PowerSeries.X_ne_zero hlt))
  · by_contra hlt
    have heq0 : psOrderNat (PowerSeries.X : PowerSeries E) PowerSeries.X_ne_zero = 0 := by omega
    exact psOrderNat_spec PowerSeries.X_ne_zero (heq0.symm ▸ h0)

noncomputable def laurentRawVal {E : Type*} [Field E] (z : LaurentField E) : WithBot ℤ := by
  classical
  by_cases hz : z = 0
  · exact ⊥
  · let p := Classical.choose (IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z)
    have hp : z * toLaurentField E p.2.1 = toLaurentField E p.1 :=
      Classical.choose_spec (IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z)
    have hg : p.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.2.2
    have hf : p.1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hp
      rcases mul_eq_zero.mp hp with hz0 | hg0
      · exact hz hz0
      · exact hg (IsFractionRing.injective (PowerSeries E) (LaurentField E)
          (hg0.trans (map_zero _).symm))
    exact ↑((psOrderNat p.2.1 hg : ℤ) - (psOrderNat p.1 hf : ℤ))

private theorem laurentRawVal_eq_of_rel {E : Type*} [Field E] {z : LaurentField E}
    {f g : PowerSeries E} (hf : f ≠ 0) (hg : g ≠ 0)
    (hrel : z * toLaurentField E g = toLaurentField E f) :
    laurentRawVal z = ↑((psOrderNat g hg : ℤ) - (psOrderNat f hf : ℤ)) := by
  classical
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_mul] at hrel
    exact hf (IsFractionRing.injective (PowerSeries E) (LaurentField E)
      (hrel.symm.trans (map_zero _).symm))
  unfold laurentRawVal
  rw [dite_eq_right hz]
  let p := Classical.choose (IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z)
  have hp : z * toLaurentField E p.2.1 = toLaurentField E p.1 :=
    Classical.choose_spec (IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z)
  have hg₀ : p.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.2.2
  have hf₀ : p.1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hp
    exact (mul_ne_zero hz (fun hg0 => hg₀ (IsFractionRing.injective _ _
      (hg0.trans (map_zero _).symm)))) hp
  have hcross_map : toLaurentField E (f * p.2.1) = toLaurentField E (p.1 * g) := by
    rw [map_mul, map_mul, ← hrel, mul_assoc, mul_comm (toLaurentField E g), ← mul_assoc, hp]
  have hcross : f * p.2.1 = p.1 * g :=
    IsFractionRing.injective (PowerSeries E) (LaurentField E) hcross_map
  have hord_enat : ((psOrderNat (f * p.2.1) (mul_ne_zero hf hg₀) : ℕ) : ℕ∞) =
      ((psOrderNat (p.1 * g) (mul_ne_zero hf₀ hg) : ℕ) : ℕ∞) := by
    rw [← psOrderNat_eq_order, ← psOrderNat_eq_order, hcross]
  have hord : psOrderNat (f * p.2.1) (mul_ne_zero hf hg₀) =
      psOrderNat (p.1 * g) (mul_ne_zero hf₀ hg) := Nat.cast_injective hord_enat
  rw [psOrderNat_mul hf hg₀, psOrderNat_mul hf₀ hg] at hord
  have hgoal : (((psOrderNat p.2.1 hg₀ : ℤ) - (psOrderNat p.1 hf₀ : ℤ)) : WithBot ℤ) =
      (((psOrderNat g hg : ℤ) - (psOrderNat f hf : ℤ)) : WithBot ℤ) :=
    congrArg (fun k : ℤ => (k : WithBot ℤ)) (by omega)
  exact hgoal

/-- Degree valuation `deg = -ord_z` on `LaurentField E = E((z))`. -/
noncomputable def laurentFieldIntWeightedDeg (E : Type*) [Field E] :
    IntWeightedDeg (LaurentField E) where
  val := laurentRawVal
  val_zero := by classical simp [laurentRawVal]
  val_eq_bot_iff z := by
    classical
    by_cases hz : z = 0
    · simp [laurentRawVal, hz]
    · simp [laurentRawVal, hz]
  val_one := by
    have h10 : PowerSeries.coeff (R := E) 0 (1 : PowerSeries E) ≠ 0 := by simp
    have hrel : (1 : LaurentField E) * toLaurentField E 1 = toLaurentField E 1 := by
      rw [map_one, mul_one]
    rw [laurentRawVal_eq_of_rel one_ne_zero one_ne_zero hrel,
      psOrderNat_eq_zero_of_coeff_zero h10, sub_self]
    rfl
  val_add_le z₁ z₂ := by
    by_cases hz₁ : z₁ = 0
    · rw [hz₁, zero_add]; exact le_max_right _ _
    by_cases hz₂ : z₂ = 0
    · rw [hz₂, add_zero]; exact le_max_left _ _
    by_cases hz12 : z₁ + z₂ = 0
    · rw [hz12]; classical simp [laurentRawVal]
    obtain ⟨⟨f₁, g₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z₁
    obtain ⟨⟨f₂, g₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z₂
    have hg₁ : g₁.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g₁.2
    have hg₂ : g₂.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g₂.2
    have hf₁ : f₁ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h₁
      exact (mul_ne_zero hz₁ (fun h => hg₁ (IsFractionRing.injective _ _
        (h.trans (map_zero _).symm)))) h₁
    have hf₂ : f₂ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h₂
      exact (mul_ne_zero hz₂ (fun h => hg₂ (IsFractionRing.injective _ _
        (h.trans (map_zero _).symm)))) h₂
    have hrel_add : (z₁ + z₂) * toLaurentField E (g₁.1 * g₂.1) =
        toLaurentField E (f₁ * g₂.1 + f₂ * g₁.1) := by
      rw [map_add, map_mul, map_mul, map_mul, add_mul,
        ← mul_assoc z₁, h₁, ← mul_assoc z₂, mul_right_comm z₂, h₂]
    have hnum_ne : f₁ * g₂.1 + f₂ * g₁.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hrel_add
      exact (mul_ne_zero hz12 (fun h => mul_ne_zero hg₁ hg₂
        (IsFractionRing.injective _ _ (h.trans (map_zero _).symm)))) hrel_add
    rw [laurentRawVal_eq_of_rel hf₁ hg₁ h₁, laurentRawVal_eq_of_rel hf₂ hg₂ h₂,
      laurentRawVal_eq_of_rel hnum_ne (mul_ne_zero hg₁ hg₂) hrel_add,
      psOrderNat_mul hg₁ hg₂]
    have hmin := psOrderNat_add_ge (mul_ne_zero hf₁ hg₂) (mul_ne_zero hf₂ hg₁) hnum_ne
    rw [psOrderNat_mul hf₁ hg₂, psOrderNat_mul hf₂ hg₁] at hmin
    rcases le_total (psOrderNat f₁ hf₁ + psOrderNat g₂.1 hg₂)
        (psOrderNat f₂ hf₂ + psOrderNat g₁.1 hg₁) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact le_max_of_le_left (WithBot.coe_le_coe.mpr (by omega))
    · rw [min_eq_right hle] at hmin
      exact le_max_of_le_right (WithBot.coe_le_coe.mpr (by omega))
  val_mul z₁ z₂ := by
    by_cases hz₁ : z₁ = 0
    · classical simp [hz₁, laurentRawVal]
    by_cases hz₂ : z₂ = 0
    · classical simp [hz₂, laurentRawVal]
    obtain ⟨⟨f₁, g₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z₁
    obtain ⟨⟨f₂, g₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries E)) z₂
    have hg₁ : g₁.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g₁.2
    have hg₂ : g₂.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g₂.2
    have hf₁ : f₁ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h₁
      exact (mul_ne_zero hz₁ (fun h => hg₁ (IsFractionRing.injective _ _
        (h.trans (map_zero _).symm)))) h₁
    have hf₂ : f₂ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h₂
      exact (mul_ne_zero hz₂ (fun h => hg₂ (IsFractionRing.injective _ _
        (h.trans (map_zero _).symm)))) h₂
    have hrel_mul : (z₁ * z₂) * toLaurentField E (g₁.1 * g₂.1) = toLaurentField E (f₁ * f₂) := by
      rw [map_mul, map_mul, show (z₁ * z₂) * (toLaurentField E g₁.1 * toLaurentField E g₂.1) =
        (z₁ * toLaurentField E g₁.1) * (z₂ * toLaurentField E g₂.1) by ring, h₁, h₂]
    rw [laurentRawVal_eq_of_rel hf₁ hg₁ h₁, laurentRawVal_eq_of_rel hf₂ hg₂ h₂,
      laurentRawVal_eq_of_rel (mul_ne_zero hf₁ hf₂) (mul_ne_zero hg₁ hg₂) hrel_mul,
      psOrderNat_mul hg₁ hg₂, psOrderNat_mul hf₁ hf₂, wbz_add]
    exact congrArg (fun k : ℤ => (k : WithBot ℤ)) (by omega)

theorem laurentVal_paramInv (E : Type*) [Field E] :
    (laurentFieldIntWeightedDeg E).val (laurentParamInv E) = 1 := by
  have hX_map_ne : toLaurentField E PowerSeries.X ≠ 0 := fun h0 =>
    PowerSeries.X_ne_zero (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hrel : laurentParamInv E * toLaurentField E PowerSeries.X = toLaurentField E 1 := by
    unfold laurentParamInv; rw [inv_mul_cancel₀ hX_map_ne, map_one]
  have h10 : PowerSeries.coeff (R := E) 0 (1 : PowerSeries E) ≠ 0 := by simp
  change laurentRawVal (laurentParamInv E) = 1
  rw [laurentRawVal_eq_of_rel one_ne_zero PowerSeries.X_ne_zero hrel,
    psOrderNat_X E, psOrderNat_eq_zero_of_coeff_zero h10]
  rfl

theorem laurentVal_toLaurent_le_zero {E : Type*} [Field E] (f : PowerSeries E) :
    (laurentFieldIntWeightedDeg E).val (toLaurentField E f) ≤ 0 := by
  by_cases hf : f = 0
  · rw [hf, map_zero, (laurentFieldIntWeightedDeg E).val_zero]; exact bot_le
  · have h10 : PowerSeries.coeff (R := E) 0 (1 : PowerSeries E) ≠ 0 := by simp
    have hrel : toLaurentField E f * toLaurentField E 1 = toLaurentField E f := by
      rw [map_one, mul_one]
    change laurentRawVal (toLaurentField E f) ≤ 0
    rw [laurentRawVal_eq_of_rel hf one_ne_zero hrel, psOrderNat_eq_zero_of_coeff_zero h10]
    exact WithBot.coe_le_coe.mpr (by omega)

theorem laurentVal_toLaurent_eq_zero {E : Type*} [Field E] {f : PowerSeries E}
    (hf0 : PowerSeries.coeff (R := E) 0 f ≠ 0) :
    (laurentFieldIntWeightedDeg E).val (toLaurentField E f) = 0 := by
  have hf : f ≠ 0 := fun h => hf0 (by simp [h])
  have h10 : PowerSeries.coeff (R := E) 0 (1 : PowerSeries E) ≠ 0 := by simp
  have hrel : toLaurentField E f * toLaurentField E 1 = toLaurentField E f := by
    rw [map_one, mul_one]
  change laurentRawVal (toLaurentField E f) = 0
  rw [laurentRawVal_eq_of_rel hf one_ne_zero hrel, psOrderNat_eq_zero_of_coeff_zero h10,
    psOrderNat_eq_zero_of_coeff_zero hf0, sub_self]
  rfl

/-! ### 4. General twisted/shifted Lang and pure-wild towers and their degree theorems -/

/-- Pure wild pole weight `∑_{r < t} q^(m - 1 - r)` (`t ≤ m`). -/
def pureWildPoleWeight (q m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => q ^ (m - (t + 1)) + pureWildPoleWeight q m t

private theorem pureWildPoleWeight_pos {q m t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    0 < pureWildPoleWeight q m t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [pureWildPoleWeight]
  have hp : 0 < q ^ (m - (k + 1)) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  omega

private theorem pureWildPoleWeight_rec (q m : ℕ) :
    ∀ t : ℕ, t < m → q * pureWildPoleWeight q m (t + 1) = q ^ m + pureWildPoleWeight q m t
  | 0, ht => by
    simp only [pureWildPoleWeight, add_zero]
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  | t + 1, ht => by
    have hstep : pureWildPoleWeight q m (t + 2) =
        q ^ (m - (t + 2)) + pureWildPoleWeight q m (t + 1) := rfl
    have hstep1 : pureWildPoleWeight q m (t + 1) =
        q ^ (m - (t + 1)) + pureWildPoleWeight q m t := rfl
    rw [hstep, mul_add, pureWildPoleWeight_rec q m t (by omega), ← pow_succ',
      show m - (t + 2) + 1 = m - (t + 1) by omega, hstep1]
    ring

private theorem pureWildPoleWeight_strictMono {q m : ℕ} (hq : 2 ≤ q) :
    ∀ {a b : ℕ}, a < b → b ≤ m → pureWildPoleWeight q m a < pureWildPoleWeight q m b
  | a, 0, hab, _ => absurd hab (Nat.not_lt_zero a)
  | a, b + 1, hab, hbm => by
    simp only [pureWildPoleWeight]
    have hp : 0 < q ^ (m - (b + 1)) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    by_cases hab' : a = b
    · subst hab'; omega
    · have hih := pureWildPoleWeight_strictMono (m := m) hq (by omega : a < b) (by omega)
      omega

private theorem pureWildPoleWeight_dvd_of_le (q m s : ℕ) :
    ∀ t : ℕ, t ≤ s → q ^ (m - s) ∣ pureWildPoleWeight q m t
  | 0, _ => dvd_zero _
  | t + 1, hts => by
    simp only [pureWildPoleWeight]
    exact dvd_add (Nat.pow_dvd_pow q (by omega)) (pureWildPoleWeight_dvd_of_le q m s t (by omega))

private theorem sep_tame (q D : ℕ) (hD : 0 < D) (i j : Fin (q - 1))
    (h : i.val * D ≡ j.val * D [MOD (q - 1) * D]) : i = j :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt, Nat.mul_right_cancel_iff hD] using h)

private theorem sep_scaled_wild {q c_tame lam_next Q_s : ℕ} (hlam : 0 < lam_next)
    (hcop : Nat.Coprime c_tame q) (i j : Fin q)
    (h : i.val * (lam_next * (c_tame * (1 + q * Q_s))) ≡
      j.val * (lam_next * (c_tame * (1 + q * Q_s))) [MOD q * lam_next]) : i = j := by
  have hdvd : (q * lam_next : ℤ) ∣
      ((j.val * (lam_next * (c_tame * (1 + q * Q_s))) : ℕ) : ℤ) -
        ((i.val * (lam_next * (c_tame * (1 + q * Q_s))) : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
  obtain ⟨u, hu⟩ := hdvd
  have hcancel : (q : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) * (c_tame : ℤ) := by
    refine ⟨u - ((j.val : ℤ) - (i.val : ℤ)) * (c_tame : ℤ) * (Q_s : ℤ), ?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast hlam.ne' : (lam_next : ℤ) ≠ 0)
    push_cast at hu; linarith
  rcases le_total i.val j.val with hij | hji
  · have hnat : q ∣ (j.val - i.val) * c_tame := by
      exact_mod_cast (show (q : ℤ) ∣ (((j.val - i.val) * c_tame : ℕ) : ℤ) by
        rwa [Nat.cast_mul, Nat.cast_sub hij])
    have hq_dvd := hcop.symm.dvd_of_dvd_mul_right hnat
    have hdiff0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (by omega)
    exact Fin.ext (by omega)
  · have hnat : q ∣ (i.val - j.val) * c_tame := by
      obtain ⟨v, hv⟩ := hcancel
      have hv' : (q : ℤ) ∣ (((i.val - j.val) * c_tame : ℕ) : ℤ) :=
        ⟨-v, by rw [Nat.cast_mul, Nat.cast_sub hji]; linarith⟩
      exact_mod_cast hv'
    have hq_dvd := hcop.symm.dvd_of_dvd_mul_right hnat
    have hdiff0 : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (by omega)
    exact Fin.ext (by omega)

/-- Carrier state for an iterated Artin–Schreier–Lang wild chain over a base ring `B`. -/
structure WildChainStage (B : Type u) [CommRing B] where
  Ring : Type u
  commRing : CommRing Ring
  nontrivial : Nontrivial Ring
  baseMap : B →+* Ring
  w : ℕ → Ring

attribute [instance] WildChainStage.commRing WildChainStage.nontrivial

/-- Perturbation term `∑_{k=1}^s α_k * (w_{s+1-k} - u * w_{s-k}) + β_s` covering untwisted (`0`),
additive shifts (`α = 0`), and multiplicative truncated-series Lang twists (`β_s = α_{s+1}`). -/
noncomputable def wildPerturb {B : Type u} [CommRing B] (u : B) (α β : ℕ → B)
    (s : ℕ) (st : WildChainStage B) : st.Ring :=
  (∑ k ∈ Finset.Icc 1 s, st.baseMap (α k) * (st.w (s + 1 - k) - st.baseMap u * st.w (s - k))) +
    st.baseMap (β s)

noncomputable def nextWildStage {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (s : ℕ) (st : WildChainStage B) : WildChainStage B :=
  let rhs : st.Ring := -st.baseMap u * st.w s + wildPerturb u α β s st
  let P : st.Ring[X] := stepPoly q 1 rhs
  letI : Nontrivial (AdjoinRoot P) := nontrivial_adjoinRoot_stepPoly (d := q) (by omega) (Or.inr hq)
  { Ring := AdjoinRoot P
    commRing := inferInstance
    nontrivial := inferInstance
    baseMap := (AdjoinRoot.of P).comp st.baseMap
    w := fun t =>
      if t = 0 then 1
      else if t = s + 1 then AdjoinRoot.root P
      else AdjoinRoot.of P (st.w t) }

noncomputable def iterWildStage {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) : ℕ → WildChainStage B
  | 0 => st0
  | s + 1 => nextWildStage q hq u α β s (iterWildStage q hq u α β st0 s)

noncomputable instance iterWildAlgebra {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) (s : ℕ) :
    Algebra st0.Ring (iterWildStage q hq u α β st0 s).Ring := by
  induction s with
  | zero => exact Algebra.id st0.Ring
  | succ s ih =>
    let prev := iterWildStage q hq u α β st0 s
    let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
    letI : Algebra st0.Ring prev.Ring := ih
    change Algebra st0.Ring (AdjoinRoot P)
    exact RingHom.toAlgebra ((AdjoinRoot.of P).comp (algebraMap st0.Ring prev.Ring))

def wildDigitSucc (q s : ℕ) : (Fin s → Fin q) × Fin q ≃ (Fin (s + 1) → Fin q) where
  toFun p := Fin.cons p.2 p.1
  invFun f := (fun j => f j.succ, f 0)
  left_inv p := by simp
  right_inv f := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

set_option backward.isDefEq.respectTransparency false in
noncomputable def iterWildBasis {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) :
    (s : ℕ) → Basis (Fin s → Fin q) st0.Ring (iterWildStage q hq u α β st0 s).Ring
  | 0 =>
    (Basis.singleton Unit st0.Ring).reindex
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun j => Fin.elim0 j }
  | s + 1 => by
    let prev := iterWildStage q hq u α β st0 s
    let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
    letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
    letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
    letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
    letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
    letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
      IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P)
        (fun _ => rfl)
    exact ((iterWildBasis q hq u α β st0 s).smulTower
      (stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
        (Or.inr hq))).reindex (wildDigitSucc q s)

def wildChainWeight (c_tame q m s : ℕ) (b : Fin s → Fin q) : ℕ :=
  ∑ k : Fin s, (b k).val * (c_tame * pureWildPoleWeight q m (s - k.val))

private theorem wildChainWeight_succ (c_tame q m s : ℕ) (b : Fin s → Fin q) (j : Fin q) :
    wildChainWeight c_tame q m (s + 1) (wildDigitSucc q s (b, j)) =
      wildChainWeight c_tame q m s b + j.val * (c_tame * pureWildPoleWeight q m (s + 1)) := by
  unfold wildChainWeight
  rw [Fin.sum_univ_succ]
  simp only [wildDigitSucc, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
  ring

private theorem smulTower_repr_apply {R M N ι κ : Type*} [CommRing R] [CommRing M] [Algebra R M]
    [AddCommGroup N] [Module R N] [Module M N] [IsScalarTower R M N]
    [Fintype ι] [Fintype κ] (b₁ : Basis ι R M) (b₂ : Basis κ M N) (y : N) (p : ι × κ) :
    (b₁.smulTower b₂).repr y p = b₁.repr (b₂.repr y p.2) p.1 := by
  classical
  have hy : y = ∑ q : ι × κ, (b₁.repr (b₂.repr y q.2) q.1) • (b₁.smulTower b₂ q) := by
    conv_lhs => rw [← b₂.sum_repr y]
    have hinner : ∀ k : κ, b₂.repr y k • b₂ k =
        ∑ i : ι, (b₁.repr (b₂.repr y k) i) • (b₁.smulTower b₂ (i, k)) := by
      intro k
      conv_lhs => rw [← b₁.sum_repr (b₂.repr y k)]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Basis.smulTower_apply, smul_assoc]
    simp_rw [hinner]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hnot; exact absurd (Finset.mem_univ p) hnot

private theorem basis_reindex_repr_apply {R M ι ι' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [Fintype ι'] (b : Basis ι R M) (e : ι ≃ ι') (y : M) (i : ι) :
    (b.reindex e).repr y (e i) = b.repr y i := by
  classical
  have hy : y = ∑ j : ι, b.repr y j • (b.reindex e) (e j) := by
    conv_lhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Basis.reindex_apply, e.symm_apply_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : e j ≠ e i := fun h => hji (e.injective h)
    simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private theorem finset_sup_add_coe {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → WithBot ℤ) (c : ℤ) :
    Finset.univ.sup f + ↑c = Finset.univ.sup (fun i => f i + ↑c) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι)
    Finset.univ_nonempty f
  refine le_antisymm ?_ ?_
  · rw [hi₀]
    exact Finset.le_sup (f := fun i => f i + ↑c) (Finset.mem_univ i₀)
  · refine Finset.sup_le fun i _ => add_le_add (Finset.le_sup (f := f) (Finset.mem_univ i)) le_rfl

private theorem iterWildStage_baseMap_eq {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) :
    ∀ (s : ℕ) (b : B),
      (iterWildStage q hq u α β st0 s).baseMap b =
        (iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap b)
  | 0, _ => rfl
  | s + 1, b => by
      let prev := iterWildStage q hq u α β st0 s
      let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      change AdjoinRoot.of P (prev.baseMap b) =
        AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap b))
      exact congrArg (AdjoinRoot.of P) (iterWildStage_baseMap_eq q hq u α β st0 s b)

set_option backward.isDefEq.respectTransparency false in
private theorem wildChain_weightedExists {B : Type u} [CommRing B] (q m c_tame : ℕ)
    (hq : 2 ≤ q) (hc_pos : 0 < c_tame) (hcop : Nat.Coprime c_tame q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) (hw0 : st0.w 0 = 1)
    (v0 : IntWeightedDeg st0.Ring)
    (hu : v0.val (st0.baseMap u) = ↑((c_tame * q ^ m : ℕ) : ℤ))
    (hα : ∀ k, v0.val (st0.baseMap (α k)) ≤ 0)
    (hβ : ∀ k, v0.val (st0.baseMap (β k)) ≤ 0)
    (hdvd0 : ∀ x : st0.Ring, x ≠ 0 → ∃ z : ℤ, v0.val x = ↑((q ^ m : ℕ) * z)) :
    ∀ s : ℕ, s ≤ m →
      ∃ vs : IntWeightedDeg (iterWildStage q hq u α β st0 s).Ring,
        (∀ x : st0.Ring,
          vs.val (@algebraMap st0.Ring (iterWildStage q hq u α β st0 s).Ring _ _
            (iterWildAlgebra q hq u α β st0 s) x) = v0.val x) ∧
        vs.val ((iterWildStage q hq u α β st0 s).baseMap u) = ↑((c_tame * q ^ m : ℕ) : ℤ) ∧
        (∀ t ≤ s, vs.val ((iterWildStage q hq u α β st0 s).w t) =
          ↑((c_tame * pureWildPoleWeight q m t : ℕ) : ℤ)) ∧
        (∀ y : (iterWildStage q hq u α β st0 s).Ring,
          vs.val y = Finset.univ.sup (fun b : Fin s → Fin q =>
            v0.val ((iterWildBasis q hq u α β st0 s).repr y b) +
              ↑((wildChainWeight c_tame q m s b : ℕ) : ℤ))) ∧
        (∀ y : (iterWildStage q hq u α β st0 s).Ring, y ≠ 0 →
          ∃ z : ℤ, vs.val y = ↑((q ^ (m - s) : ℕ) * z))
  | 0, _ => by
    refine ⟨v0, fun _ => rfl, hu, ?_, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      change v0.val (st0.w 0) = ↑((c_tame * pureWildPoleWeight q m 0 : ℕ) : ℤ)
      rw [hw0, v0.val_one]; rfl
    · intro y
      have hb1 : (iterWildBasis q hq u α β st0 0) Fin.elim0 = 1 := by
        let e : Unit ≃ (Fin 0 → Fin q) :=
          { toFun := fun _ => Fin.elim0
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun j => Fin.elim0 j }
        exact (Basis.reindex_apply (Basis.singleton Unit st0.Ring) e Fin.elim0).trans
          (Basis.singleton_apply Unit st0.Ring ())
      have huniq : (Finset.univ : Finset (Fin 0 → Fin q)) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext j; exact Fin.elim0 j
      rw [huniq, Finset.sup_singleton]
      have hy : (iterWildBasis q hq u α β st0 0).repr y Fin.elim0 = y := by
        have hsum := (iterWildBasis q hq u α β st0 0).sum_repr y
        rw [huniq, Finset.sum_singleton, hb1] at hsum
        change ((iterWildBasis q hq u α β st0 0).repr y Fin.elim0) * (1 : st0.Ring) = y at hsum
        rwa [mul_one] at hsum
      rw [hy]; simp [wildChainWeight]
    · intro y hy
      simpa only [Nat.sub_zero] using hdvd0 y hy
  | s + 1, hsm => by
    obtain ⟨vs, hvs_alg, hvs_u, hvs_w, hvs_sup, hvs_dvd⟩ :=
      wildChain_weightedExists q m c_tame hq hc_pos hcop u α β st0 hw0 v0 hu hα hβ hdvd0
        s (by omega)
    let prev := iterWildStage q hq u α β st0 s
    letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
    have hbase_eq : ∀ b : B, prev.baseMap b = algebraMap st0.Ring prev.Ring (st0.baseMap b) :=
      iterWildStage_baseMap_eq q hq u α β st0 s
    let ω : ℕ := c_tame * pureWildPoleWeight q m (s + 1)
    have hω_pos : 0 < ω := Nat.mul_pos hc_pos (pureWildPoleWeight_pos hq (by omega))
    have hmain_eq : q * ω = c_tame * q ^ m + c_tame * pureWildPoleWeight q m s := by
      dsimp only [ω]
      calc
        q * (c_tame * pureWildPoleWeight q m (s + 1)) =
            c_tame * (q * pureWildPoleWeight q m (s + 1)) := by ring
        _ = c_tame * (q ^ m + pureWildPoleWeight q m s) := by
            rw [pureWildPoleWeight_rec q m s (by omega)]
        _ = c_tame * q ^ m + c_tame * pureWildPoleWeight q m s := by ring
    have hv_main : vs.val (-prev.baseMap u * prev.w s) = ↑((q * ω : ℕ) : ℤ) := by
      rw [vs.val_mul, vs.val_neg, hvs_u, hvs_w s le_rfl, wbz_add]
      exact congrArg (fun k : ℤ => (k : WithBot ℤ)) (by exact_mod_cast hmain_eq.symm)
    have hv_pert_lt : vs.val (wildPerturb u α β s prev) < ↑((q * ω : ℕ) : ℤ) := by
      unfold wildPerturb
      refine (vs.val_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (vs.val_finset_sum_le (Finset.Icc 1 s) _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro k hk
        obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk
        rw [vs.val_mul, hbase_eq (α k), hvs_alg, sub_eq_add_neg]
        have hαk : v0.val (st0.baseMap (α k)) ≤ 0 := hα k
        have hterm1 : vs.val (prev.w (s + 1 - k)) < ↑((q * ω : ℕ) : ℤ) := by
          rw [hvs_w (s + 1 - k) (by omega)]
          apply WithBot.coe_lt_coe.mpr; apply Nat.cast_lt.mpr
          have hle_wt : pureWildPoleWeight q m (s + 1 - k) ≤ pureWildPoleWeight q m s := by
            by_cases heq : s + 1 - k = s
            · rw [heq]
            · exact (pureWildPoleWeight_strictMono hq (by omega) (by omega)).le
          have hqpow : 0 < c_tame * q ^ m := Nat.mul_pos hc_pos (pow_pos (by omega) m)
          nlinarith
        have hterm2 : vs.val (-(prev.baseMap u * prev.w (s - k))) < ↑((q * ω : ℕ) : ℤ) := by
          rw [vs.val_neg, vs.val_mul, hvs_u, hvs_w (s - k) (by omega), wbz_add]
          apply WithBot.coe_lt_coe.mpr
          have hlt_wt : pureWildPoleWeight q m (s - k) < pureWildPoleWeight q m s :=
            pureWildPoleWeight_strictMono hq (by omega) (by omega)
          have hnat : c_tame * q ^ m + c_tame * pureWildPoleWeight q m (s - k) < q * ω := by
            rw [hmain_eq]; nlinarith
          exact_mod_cast hnat
        have hsum_sub : vs.val (prev.w (s + 1 - k) + -(prev.baseMap u * prev.w (s - k))) <
            ↑((q * ω : ℕ) : ℤ) :=
          (vs.val_add_le _ _).trans_lt (max_lt hterm1 hterm2)
        cases hvα : v0.val (st0.baseMap (α k)) with
        | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe _
        | coe zα =>
          rw [hvα] at hαk
          have hzα : zα ≤ 0 := WithBot.coe_le_coe.mp hαk
          cases hvs_sub : vs.val (prev.w (s + 1 - k) + -(prev.baseMap u * prev.w (s - k))) with
          | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe _
          | coe zsub =>
            rw [hvs_sub] at hsum_sub
            exact WithBot.coe_lt_coe.mpr (by linarith [WithBot.coe_lt_coe.mp hsum_sub])
      · rw [hbase_eq (β s), hvs_alg]
        exact (hβ s).trans_lt (WithBot.coe_lt_coe.mpr (by positivity))
    let rhs : prev.Ring := -prev.baseMap u * prev.w s + wildPerturb u α β s prev
    have hv_rhs : vs.val rhs = ↑((q * ω : ℕ) : ℤ) :=
      (vs.val_add_eq_left_of_lt (hv_pert_lt.trans_le hv_main.symm.le)).trans hv_main
    let lam_next : ℕ := q ^ (m - (s + 1))
    have hlam_next_pos : 0 < lam_next := pow_pos (by omega) _
    have hlam_s : q ^ (m - s) = q * lam_next := by
      dsimp only [lam_next]
      rw [← pow_succ', show m - (s + 1) + 1 = m - s by omega]
    obtain ⟨Q_s, hQ_s⟩ := (hlam_s ▸ pureWildPoleWeight_dvd_of_le q m s s le_rfl)
    have hω_fac : ω = lam_next * (c_tame * (1 + q * Q_s)) := by
      dsimp only [ω, pureWildPoleWeight, lam_next]
      rw [hQ_s]; ring
    have hc_lt : vs.val (1 : prev.Ring) + ↑(ω : ℤ) < ↑((q * ω : ℕ) : ℤ) := by
      rw [vs.val_one, zero_add]
      exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by nlinarith))
    obtain ⟨vNext, hv_of, hv_root, hv_repr, hv_gcd⟩ :=
      intWeightedAdjoin_stepPoly vs (q ^ (m - s)) (pow_pos (by omega) _)
        (fun x hx => by
          obtain ⟨z, hz⟩ := hvs_dvd x hx
          exact ⟨z, hz⟩)
        q (by omega) ω 1 rhs (Or.inr hq) hv_rhs hc_lt
        (fun i j hij => by
          rw [hω_fac, hlam_s] at hij
          exact sep_scaled_wild hlam_next_pos hcop i j hij)
    let P : prev.Ring[X] := stepPoly q 1 rhs
    refine ⟨vNext, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      change vNext.val (AdjoinRoot.of P (algebraMap st0.Ring prev.Ring x)) = v0.val x
      rw [hv_of, hvs_alg x]
    · change vNext.val (AdjoinRoot.of P (prev.baseMap u)) = _
      rw [hv_of, hvs_u]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        change vNext.val 1 = _
        rw [vNext.val_one]; rfl
      · by_cases hts : t = s + 1
        · subst hts
          change vNext.val (if s + 1 = 0 then 1 else if s + 1 = s + 1 then AdjoinRoot.root P else _) = _
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact hv_root
        · change vNext.val (if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root P
              else AdjoinRoot.of P (prev.w t)) = _
          rw [ite_eq_right ht0, ite_eq_right hts, hv_of, hvs_w t (by omega)]
    · intro y
      letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
      letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
      letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
      letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
        IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P)
          (fun _ => rfl)
      haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      let bStep : Basis (Fin q) prev.Ring (AdjoinRoot P) :=
        stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
          (Or.inr hq)
      let bProd : Basis ((Fin s → Fin q) × Fin q) st0.Ring (AdjoinRoot P) :=
        (iterWildBasis q hq u α β st0 s).smulTower bStep
      rw [hv_repr y]
      have hsup_eq :
          (Finset.univ.sup fun i : Fin q =>
              vs.val (bStep.repr y i) + ↑((i.val * ω : ℕ) : ℤ)) =
            Finset.univ.sup fun p : (Fin s → Fin q) × Fin q =>
              v0.val (bProd.repr y p) +
                ↑((wildChainWeight c_tame q m (s + 1) (wildDigitSucc q s p) : ℕ) : ℤ) := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun i _ => ?_
          rw [hvs_sup (bStep.repr y i), finset_sup_add_coe]
          refine Finset.sup_le fun b _ => ?_
          have hsm : bProd.repr y (b, i) =
              (iterWildBasis q hq u α β st0 s).repr (bStep.repr y i) b :=
            smulTower_repr_apply (iterWildBasis q hq u α β st0 s) bStep y (b, i)
          rw [← hsm, add_assoc, wbz_add, ← Nat.cast_add]
          dsimp only [ω]
          rw [← wildChainWeight_succ]
          exact Finset.le_sup (f := fun p : (Fin s → Fin q) × Fin q =>
            v0.val (bProd.repr y p) +
              ↑((wildChainWeight c_tame q m (s + 1) (wildDigitSucc q s p) : ℕ) : ℤ))
            (Finset.mem_univ (b, i))
        · refine Finset.sup_le fun p _ => ?_
          have hsm : bProd.repr y p =
              (iterWildBasis q hq u α β st0 s).repr (bStep.repr y p.2) p.1 :=
            smulTower_repr_apply (iterWildBasis q hq u α β st0 s) bStep y p
          rw [hsm, wildChainWeight_succ, Nat.cast_add, ← wbz_add, ← add_assoc]
          have h1 : v0.val ((iterWildBasis q hq u α β st0 s).repr (bStep.repr y p.2) p.1) +
              ↑((wildChainWeight c_tame q m s p.1 : ℕ) : ℤ) ≤
              vs.val (bStep.repr y p.2) := by
            rw [hvs_sup]
            exact Finset.le_sup (f := fun b : Fin s → Fin q =>
              v0.val ((iterWildBasis q hq u α β st0 s).repr (bStep.repr y p.2) b) +
                ↑((wildChainWeight c_tame q m s b : ℕ) : ℤ)) (Finset.mem_univ p.1)
          exact (add_le_add h1 le_rfl).trans
            (Finset.le_sup (f := fun i : Fin q =>
              vs.val (bStep.repr y i) + ↑((i.val * ω : ℕ) : ℤ)) (Finset.mem_univ p.2))
      change (Finset.univ.sup fun i : Fin q =>
        vs.val (bStep.repr y i) + ↑((i.val * ω : ℕ) : ℤ)) = _
      rw [hsup_eq]
      have hrepr : ∀ p : (Fin s → Fin q) × Fin q,
          (iterWildBasis q hq u α β st0 (s + 1)).repr y (wildDigitSucc q s p) = bProd.repr y p :=
        fun p => basis_reindex_repr_apply bProd (wildDigitSucc q s) y p
      refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun b _ => ?_)
      · rw [← hrepr p]
        exact Finset.le_sup (f := fun b : Fin (s + 1) → Fin q =>
          v0.val ((iterWildBasis q hq u α β st0 (s + 1)).repr y b) +
            ↑((wildChainWeight c_tame q m (s + 1) b : ℕ) : ℤ))
          (Finset.mem_univ (wildDigitSucc q s p))
      · obtain ⟨p, rfl⟩ := (wildDigitSucc q s).surjective b
        rw [hrepr p]
        exact Finset.le_sup (f := fun p : (Fin s → Fin q) × Fin q =>
          v0.val (bProd.repr y p) +
            ↑((wildChainWeight c_tame q m (s + 1) (wildDigitSucc q s p) : ℕ) : ℤ))
          (Finset.mem_univ p)
    · intro y hy
      obtain ⟨z, hz⟩ := hv_gcd y hy
      have hdvd_gcd : lam_next ∣ Nat.gcd (q ^ (m - s)) ω :=
        Nat.dvd_gcd ⟨q, by rw [hlam_s, mul_comm]⟩ ⟨c_tame * (1 + q * Q_s), hω_fac⟩
      obtain ⟨k, hk⟩ := hdvd_gcd
      refine ⟨(k : ℤ) * z, hz.trans ?_⟩
      apply congrArg (fun n : ℤ => (n : WithBot ℤ))
      have hk_int : (Nat.gcd (q ^ (m - s)) ω : ℤ) = (lam_next : ℤ) * (k : ℤ) := by
        exact_mod_cast hk
      rw [hk_int]; ring

/-! ### 5. Pure-wild and mixed twisted Lang towers, `laurentTower_wdeg_mul` & `isDomain` -/

abbrev TowerDigit (q m : ℕ) := Fin (q - 1) × (Fin m → Fin q)

/-- Initial stage for a pure-wild (infinity principal-unit) tower over `B`. -/
def initPureWildStage (B : Type u) [CommRing B] [Nontrivial B] : WildChainStage B where
  Ring := B
  commRing := inferInstance
  nontrivial := inferInstance
  baseMap := RingHom.id B
  w := fun _ => 1

/-- Pure-wild Artin–Schreier–Lang tower of depth `ell` over `B`. -/
abbrev PureWildTower (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ) : Type u :=
  (iterWildStage q hq u α β (initPureWildStage B) ell).Ring

noncomputable instance pureWildAlgebra (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ) :
    Algebra B (PureWildTower B q hq u α β ell) :=
  iterWildAlgebra q hq u α β (initPureWildStage B) ell

noncomputable def pureWildBasis (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ) :
    Basis (Fin ell → Fin q) B (PureWildTower B q hq u α β ell) :=
  iterWildBasis q hq u α β (initPureWildStage B) ell

noncomputable def pureWildWDeg {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ)
    (x : PureWildTower B q hq u α β ell) : WithBot ℤ :=
  Finset.univ.sup (fun b : Fin ell → Fin q =>
    (v.scale (q ^ ell) (pow_pos (by omega) ell)).val
      ((pureWildBasis B q hq u α β ell).repr x b) +
      ↑((wildChainWeight 1 q ell ell b : ℕ) : ℤ))

theorem pureWildTower_wdeg_mul {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ)
    (hu : v.val u = 1) (hα : ∀ k, v.val (α k) ≤ 0) (hβ : ∀ k, v.val (β k) ≤ 0)
    (x y : PureWildTower B q hq u α β ell) :
    pureWildWDeg v q hq u α β ell (x * y) =
      pureWildWDeg v q hq u α β ell x + pureWildWDeg v q hq u α β ell y := by
  have hN : 0 < q ^ ell := pow_pos (by omega) ell
  let v0 := v.scale (q ^ ell) hN
  obtain ⟨vT, _, _, _, hsup, _⟩ :=
    wildChain_weightedExists q ell 1 hq (by omega) (Nat.coprime_one_left q) u α β
      (initPureWildStage B) rfl v0
      (by
        change (v.scale (q ^ ell) hN).val u = ↑((1 * q ^ ell : ℕ) : ℤ)
        rw [v.scale_apply_coe (q ^ ell) hN hu]
        simp only [one_mul, mul_one])
      (fun k => v.scale_le_zero (q ^ ell) hN (hα k))
      (fun k => v.scale_le_zero (q ^ ell) hN (hβ k))
      (fun b hb => v.scale_dvd (q ^ ell) hN b hb) ell le_rfl
  have heq : ∀ z, vT.val z = pureWildWDeg v q hq u α β ell z := hsup
  rw [← heq, ← heq, ← heq, vT.val_mul]

theorem pureWildTower_isDomain {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ)
    (hu : v.val u = 1) (hα : ∀ k, v.val (α k) ≤ 0) (hβ : ∀ k, v.val (β k) ≤ 0) :
    IsDomain (PureWildTower B q hq u α β ell) := by
  have hN : 0 < q ^ ell := pow_pos (by omega) ell
  let v0 := v.scale (q ^ ell) hN
  obtain ⟨vT, _⟩ :=
    wildChain_weightedExists q ell 1 hq (by omega) (Nat.coprime_one_left q) u α β
      (initPureWildStage B) rfl v0
      (by
        change (v.scale (q ^ ell) hN).val u = ↑((1 * q ^ ell : ℕ) : ℤ)
        rw [v.scale_apply_coe (q ^ ell) hN hu]
        simp only [one_mul, mul_one])
      (fun k => v.scale_le_zero (q ^ ell) hN (hα k))
      (fun k => v.scale_le_zero (q ^ ell) hN (hβ k))
      (fun b hb => v.scale_dvd (q ^ ell) hN b hb) ell le_rfl
  exact vT.isDomain

/-- Initial Kummer stage `η^(q - 1) = -c₀ * u` over `B`. -/
noncomputable def initKummerStage (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) : WildChainStage B :=
  let P : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Nontrivial (AdjoinRoot P) :=
    nontrivial_adjoinRoot_stepPoly (d := q - 1) (by omega) (Or.inl rfl)
  { Ring := AdjoinRoot P
    commRing := inferInstance
    nontrivial := inferInstance
    baseMap := AdjoinRoot.of P
    w := fun _ => 1 }

/-- Mixed Kummer + wild Artin–Schreier–Lang twisted tower over `B`. -/
abbrev TwistedLangTower (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) : Type u :=
  (iterWildStage q hq u α β (initKummerStage B q hq u c₀) m).Ring

noncomputable instance twistedLangAlgebra (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) :
    Algebra B (TwistedLangTower B q hq u c₀ α β m) := by
  let st0 := initKummerStage B q hq u c₀
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  exact RingHom.toAlgebra
    ((algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m)).comp st0.baseMap)

set_option backward.isDefEq.respectTransparency false in
noncomputable def twistedLangBasis (B : Type u) [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) :
    Basis (TowerDigit q m) B (TwistedLangTower B q hq u c₀ α β m) := by
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra B st0.Ring := show Algebra B (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  let b0 : Basis (Fin (q - 1)) B st0.Ring :=
    stepBasis (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  letI : IsScalarTower B st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := st0.Ring)
      (A := TwistedLangTower B q hq u c₀ α β m) (fun _ => rfl)
  exact b0.smulTower (iterWildBasis q hq u α β st0 m)

def twistedDigitWeight (q m : ℕ) (d : TowerDigit q m) : ℕ :=
  d.1.val * q ^ m + wildChainWeight (q - 1) q m m d.2

noncomputable def twistedLangWDeg {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ)
    (x : TwistedLangTower B q hq u c₀ α β m) : WithBot ℤ :=
  Finset.univ.sup (fun d : TowerDigit q m =>
    (v.scale ((q - 1) * q ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) m))).val
      ((twistedLangBasis B q hq u c₀ α β m).repr x d) +
      ↑((twistedDigitWeight q m d : ℕ) : ℤ))

private theorem coprime_pred_self {q : ℕ} (hq : 2 ≤ q) : Nat.Coprime (q - 1) q := by
  have h1 : (q - 1) + 1 = q := by omega
  rw [← h1]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

set_option backward.isDefEq.respectTransparency false in
private theorem kummer_wild_weightedExists {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ)
    (hu : v.val u = 1) (hc₀ : v.val c₀ = 0)
    (hα : ∀ k, v.val (α k) ≤ 0) (hβ : ∀ k, v.val (β k) ≤ 0) :
    ∃ vT : IntWeightedDeg (TwistedLangTower B q hq u c₀ α β m),
      ∀ x : TwistedLangTower B q hq u c₀ α β m,
        vT.val x = twistedLangWDeg v q hq u c₀ α β m x := by
  let D : ℕ := q ^ m
  have hD : 0 < D := pow_pos (by omega) m
  let N : ℕ := (q - 1) * D
  have hN : 0 < N := Nat.mul_pos (by omega) hD
  let vB := v.scale N hN
  have ha_kum : vB.val (-c₀ * u) = ↑(((q - 1) * D : ℕ) : ℤ) := by
    have hcu : v.val (-c₀ * u) = 1 := by rw [v.val_mul, v.val_neg, hc₀, hu, zero_add]
    simpa [vB, N] using v.scale_apply_coe N hN hcu
  have hc_kum : vB.val (0 : B) + ↑(D : ℤ) < ↑(((q - 1) * D : ℕ) : ℤ) := by
    rw [vB.val_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe _
  obtain ⟨v0, hv0_of, _, hv0_repr, hv0_gcd⟩ :=
    intWeightedAdjoin_stepPoly vB N hN (fun b hb => v.scale_dvd N hN b hb)
      (q - 1) (by omega) D 0 (-c₀ * u) (Or.inl rfl) ha_kum hc_kum (sep_tame q D hD)
  let st0 := initKummerStage B q hq u c₀
  have hdvd0 : ∀ x : st0.Ring, x ≠ 0 → ∃ z : ℤ, v0.val x = ↑((D : ℕ) * z) := by
    intro x hx
    obtain ⟨z, hz⟩ := hv0_gcd x hx
    obtain ⟨k, hk⟩ := Nat.dvd_gcd (dvd_mul_left D (q - 1)) (dvd_refl D)
    refine ⟨(k : ℤ) * z, hz.trans ?_⟩
    apply congrArg (fun n : ℤ => (n : WithBot ℤ))
    have hk_int : (Nat.gcd N D : ℤ) = (D : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hk_int]; ring
  obtain ⟨vT, _, _, _, hsup, _⟩ :=
    wildChain_weightedExists q m (q - 1) hq (by omega) (coprime_pred_self hq) u α β
      st0 rfl v0
      (by
        change v0.val (AdjoinRoot.of _ u) = _
        rw [hv0_of]
        simpa [vB, N, D] using v.scale_apply_coe N hN hu)
      (fun k => by
        change v0.val (AdjoinRoot.of _ (α k)) ≤ 0
        rw [hv0_of]; exact v.scale_le_zero N hN (hα k))
      (fun k => by
        change v0.val (AdjoinRoot.of _ (β k)) ≤ 0
        rw [hv0_of]; exact v.scale_le_zero N hN (hβ k))
      hdvd0 m le_rfl
  refine ⟨vT, fun x => ?_⟩
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra B st0.Ring := show Algebra B (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  let b0 : Basis (Fin (q - 1)) B st0.Ring :=
    stepBasis (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  letI : IsScalarTower B st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := st0.Ring)
      (A := TwistedLangTower B q hq u c₀ α β m) (fun _ => rfl)
  have hv0_b0 : ∀ y : st0.Ring,
      v0.val y = Finset.univ.sup (fun a : Fin (q - 1) =>
        vB.val (b0.repr y a) + ↑((a.val * D : ℕ) : ℤ)) := hv0_repr
  rw [hsup x]
  unfold twistedLangWDeg
  haveI : Nonempty (Fin (q - 1)) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun b _ => ?_
    rw [hv0_b0 ((iterWildBasis q hq u α β st0 m).repr x b), finset_sup_add_coe]
    refine Finset.sup_le fun a _ => ?_
    have hsmul : (twistedLangBasis B q hq u c₀ α β m).repr x (a, b) =
        b0.repr ((iterWildBasis q hq u α β st0 m).repr x b) a :=
      smulTower_repr_apply b0 (iterWildBasis q hq u α β st0 m) x (a, b)
    rw [← hsmul, add_assoc, wbz_add, ← Nat.cast_add]
    exact Finset.le_sup (f := fun d : TowerDigit q m =>
      vB.val ((twistedLangBasis B q hq u c₀ α β m).repr x d) +
        ↑((twistedDigitWeight q m d : ℕ) : ℤ)) (Finset.mem_univ (a, b))
  · refine Finset.sup_le fun d _ => ?_
    have hsmul : (twistedLangBasis B q hq u c₀ α β m).repr x d =
        b0.repr ((iterWildBasis q hq u α β st0 m).repr x d.2) d.1 :=
      smulTower_repr_apply b0 (iterWildBasis q hq u α β st0 m) x d
    rw [hsmul]
    unfold twistedDigitWeight
    rw [Nat.cast_add, ← wbz_add, ← add_assoc]
    have h1 : vB.val (b0.repr ((iterWildBasis q hq u α β st0 m).repr x d.2) d.1) +
        ↑((d.1.val * D : ℕ) : ℤ) ≤
        v0.val ((iterWildBasis q hq u α β st0 m).repr x d.2) := by
      rw [hv0_b0]
      exact Finset.le_sup (f := fun a : Fin (q - 1) =>
        vB.val (b0.repr ((iterWildBasis q hq u α β st0 m).repr x d.2) a) +
          ↑((a.val * D : ℕ) : ℤ)) (Finset.mem_univ d.1)
    exact (add_le_add h1 le_rfl).trans
      (Finset.le_sup (f := fun b : Fin m → Fin q =>
        v0.val ((iterWildBasis q hq u α β st0 m).repr x b) +
          ↑((wildChainWeight (q - 1) q m m b : ℕ) : ℤ)) (Finset.mem_univ d.2))

/-- **General weighted degree multiplicativity (`twistedLangTower_wdeg_mul`)** over any `(B, IntWeightedDeg B)`. -/
theorem twistedLangTower_wdeg_mul {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ)
    (hu : v.val u = 1) (hc₀ : v.val c₀ = 0)
    (hα : ∀ k, v.val (α k) ≤ 0) (hβ : ∀ k, v.val (β k) ≤ 0)
    (x y : TwistedLangTower B q hq u c₀ α β m) :
    twistedLangWDeg v q hq u c₀ α β m (x * y) =
      twistedLangWDeg v q hq u c₀ α β m x + twistedLangWDeg v q hq u c₀ α β m y := by
  obtain ⟨vT, heq⟩ := kummer_wild_weightedExists v q hq u c₀ α β m hu hc₀ hα hβ
  rw [← heq, ← heq, ← heq, vT.val_mul]

/-- **General `IsDomain` (`twistedLangTower_isDomain`)** over any `(B, IntWeightedDeg B)`. -/
theorem twistedLangTower_isDomain {B : Type u} [CommRing B] [Nontrivial B]
    (v : IntWeightedDeg B) (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ)
    (hu : v.val u = 1) (hc₀ : v.val c₀ = 0)
    (hα : ∀ k, v.val (α k) ≤ 0) (hβ : ∀ k, v.val (β k) ≤ 0) :
    IsDomain (TwistedLangTower B q hq u c₀ α β m) := by
  obtain ⟨vT, _⟩ := kummer_wild_weightedExists v q hq u c₀ α β m hu hc₀ hα hβ
  exact vT.isDomain

/-- **Weighted degree multiplicativity over `LaurentField E = E((z))` (`langTower_laurent_wdeg_mul`)**. -/
theorem langTower_laurent_wdeg_mul (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (c₀ : PowerSeries E) (hc₀ : PowerSeries.coeff (R := E) 0 c₀ ≠ 0)
    (α β : ℕ → PowerSeries E) (m : ℕ)
    (x y : TwistedLangTower (LaurentField E) q hq (laurentParamInv E)
      (toLaurentField E c₀) (fun k => toLaurentField E (α k))
      (fun k => toLaurentField E (β k)) m) :
    twistedLangWDeg (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E)
        (toLaurentField E c₀) (fun k => toLaurentField E (α k))
        (fun k => toLaurentField E (β k)) m (x * y) =
      twistedLangWDeg (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E)
          (toLaurentField E c₀) (fun k => toLaurentField E (α k))
          (fun k => toLaurentField E (β k)) m x +
        twistedLangWDeg (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E)
          (toLaurentField E c₀) (fun k => toLaurentField E (α k))
          (fun k => toLaurentField E (β k)) m y :=
  twistedLangTower_wdeg_mul (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E)
    (toLaurentField E c₀) _ _ m (laurentVal_paramInv E) (laurentVal_toLaurent_eq_zero hc₀)
    (fun k => laurentVal_toLaurent_le_zero (α k)) (fun k => laurentVal_toLaurent_le_zero (β k)) x y

alias laurentTower_wdeg_mul := langTower_laurent_wdeg_mul

/-- **`IsDomain` of the base-changed twisted Lang tower over `LaurentField E = E((z))`**. -/
theorem laurentTower_isDomain (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (c₀ : PowerSeries E) (hc₀ : PowerSeries.coeff (R := E) 0 c₀ ≠ 0)
    (α β : ℕ → PowerSeries E) (m : ℕ) :
    IsDomain (TwistedLangTower (LaurentField E) q hq (laurentParamInv E)
      (toLaurentField E c₀) (fun k => toLaurentField E (α k))
      (fun k => toLaurentField E (β k)) m) :=
  twistedLangTower_isDomain (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E)
    (toLaurentField E c₀) _ _ m (laurentVal_paramInv E) (laurentVal_toLaurent_eq_zero hc₀)
    (fun k => laurentVal_toLaurent_le_zero (α k)) (fun k => laurentVal_toLaurent_le_zero (β k))

/-- **`IsDomain` of the pure-wild infinity principal-unit tower over `E[X]`**. -/
theorem pureWildTower_poly_isDomain (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (α β : ℕ → E) (ell : ℕ) :
    IsDomain (PureWildTower E[X] q hq Polynomial.X
      (fun k => Polynomial.C (α k)) (fun k => Polynomial.C (β k)) ell) :=
  pureWildTower_isDomain (polyIntWeightedDeg E) q hq Polynomial.X _ _ ell
    (polyIntWeightedDeg_X E) (fun k => polyIntWeightedDeg_C_le_zero E (α k))
    (fun k => polyIntWeightedDeg_C_le_zero E (β k))

/-- **`IsDomain` of the pure-wild tower over `LaurentField E = E((z))`**. -/
theorem pureWildTower_laurent_isDomain (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (α β : ℕ → PowerSeries E) (ell : ℕ) :
    IsDomain (PureWildTower (LaurentField E) q hq (laurentParamInv E)
      (fun k => toLaurentField E (α k)) (fun k => toLaurentField E (β k)) ell) :=
  pureWildTower_isDomain (laurentFieldIntWeightedDeg E) q hq (laurentParamInv E) _ _ ell
    (laurentVal_paramInv E) (fun k => laurentVal_toLaurent_le_zero (α k))
    (fun k => laurentVal_toLaurent_le_zero (β k))

/-- **`IsDomain` of the twisted Lang tower over `E[X]`**. -/
theorem polyTwistedLangTower_isDomain (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    {c₀ : E} (hc₀ : c₀ ≠ 0) (α β : ℕ → E) (m : ℕ) :
    IsDomain (TwistedLangTower E[X] q hq Polynomial.X (Polynomial.C c₀)
      (fun k => Polynomial.C (α k)) (fun k => Polynomial.C (β k)) m) :=
  twistedLangTower_isDomain (polyIntWeightedDeg E) q hq Polynomial.X (Polynomial.C c₀) _ _ m
    (polyIntWeightedDeg_X E) (polyIntWeightedDeg_C_eq_zero hc₀)
    (fun k => polyIntWeightedDeg_C_le_zero E (α k)) (fun k => polyIntWeightedDeg_C_le_zero E (β k))

#print axioms intWeightedAdjoin_stepPoly
#print axioms langTower_laurent_wdeg_mul
#print axioms laurentTower_isDomain
#print axioms pureWildTower_poly_isDomain
#print axioms pureWildTower_laurent_isDomain

end HayesCharacters.LaurentTower
