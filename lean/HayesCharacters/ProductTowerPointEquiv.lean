/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.FullBoxModel
public import HayesCharacters.WildNormSurjAndDict
public import HayesCharacters.LangTowerPointEquiv

/-! # ProductTowerPointEquiv -/

@[expose] public section

open Module Polynomial HayesCharacters.LaurentTower HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence
open scoped BigOperators

namespace HayesCharacters.TowerPoints

noncomputable section
open Classical

/-! ### 1. Concrete affine product tower & free basis -/

/-- Specification of one finite twisted Lang place (center `γ`, tame twist `c₀ ≠ 0`, wild
perturbation `α, β`, wild depth `depth`). Matches `ProductTower.FinitePlaceSpec`. -/
structure PlaceSpec (E : Type*) [Zero E] where
  center : E
  c₀ : E
  hc₀ : c₀ ≠ 0
  α : ℕ → E
  β : ℕ → E
  depth : ℕ

/-- Stage carrier for the iterated affine product tower over a base ring `B`. -/
structure AffineStage (B : Type u) [CommRing B] where
  Ring : Type u
  commRing : CommRing Ring
  nontrivial : Nontrivial Ring
  baseMap : B →+* Ring

attribute [instance] AffineStage.commRing AffineStage.nontrivial

/-- Concrete affine product tower over any base ring `A`:
stage `0` is `PureWildTower A q hq xA (cA ∘ α_inf) (cA ∘ β_inf) ell`,
stage `n + 1` adjoins `TwistedLangTower prev.Ring q hq (prev.baseMap (uA n)) ... (places n).depth`. -/
def affineTowerStage {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ℕ → AffineStage A
  | 0 =>
      let st := iterWildStage q hq xA (fun k => cA (α_inf k)) (fun k => cA (β_inf k))
        (initPureWildStage A) ell
      { Ring := st.Ring
        commRing := st.commRing
        nontrivial := st.nontrivial
        baseMap := st.baseMap }
  | n + 1 =>
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      let st := iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth
      { Ring := st.Ring
        commRing := st.commRing
        nontrivial := st.nontrivial
        baseMap := st.baseMap.comp prev.baseMap }

/-- Recursive `A`-algebra structure on `affineTowerStage`, definitionally compatible with
`pureWildAlgebra` at `0` and `twistedLangAlgebra` at each step `n + 1`. -/
def affineTowerAlgebra {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ, Algebra A (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring
  | 0 =>
      pureWildAlgebra A q hq xA (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) ell
  | n + 1 =>
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      letI : Algebra A prev.Ring :=
        affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n
      letI : Algebra prev.Ring
          (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
      RingHom.toAlgebra
        ((algebraMap prev.Ring
          (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring).comp
            (algebraMap A prev.Ring))

/-- Basis index type for `affineTowerStage ... n`. -/
def AffineTowerIdx {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) : ℕ → Type
  | 0 => Fin ell → Fin q
  | n + 1 => AffineTowerIdx q ell places n × TowerDigit q (places n).depth

instance instFintypeAffineTowerIdx {E : Type*} [Zero E] (q ell : ℕ)
    (places : ℕ → PlaceSpec E) : ∀ n : ℕ, Fintype (AffineTowerIdx q ell places n)
  | 0 => inferInstanceAs (Fintype (Fin ell → Fin q))
  | n + 1 =>
      letI := instFintypeAffineTowerIdx q ell places n
      inferInstanceAs (Fintype (AffineTowerIdx q ell places n × TowerDigit q (places n).depth))

instance instDecidableEqAffineTowerIdx {E : Type*} [Zero E] (q ell : ℕ)
    (places : ℕ → PlaceSpec E) : ∀ n : ℕ, DecidableEq (AffineTowerIdx q ell places n)
  | 0 => inferInstanceAs (DecidableEq (Fin ell → Fin q))
  | n + 1 =>
      letI := instDecidableEqAffineTowerIdx q ell places n
      inferInstanceAs (DecidableEq (AffineTowerIdx q ell places n × TowerDigit q (places n).depth))

/-- Total degree `mTot = q ^ ell * ∏ i : Fin n, (q - 1) * q ^ (places i.val).depth`. -/
def affineTowerDeg {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) (n : ℕ) : ℕ :=
  q ^ ell * ∏ i : Fin n, (q - 1) * q ^ (places i.val).depth

theorem card_affineTowerIdx {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ, Fintype.card (AffineTowerIdx q ell places n) = affineTowerDeg q ell places n
  | 0 => by
      change @Fintype.card (Fin ell → Fin q) inferInstance = affineTowerDeg q ell places 0
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      unfold affineTowerDeg
      simp
  | n + 1 => by
      have ih := card_affineTowerIdx q ell places n
      change Fintype.card (AffineTowerIdx q ell places n × TowerDigit q (places n).depth) = _
      rw [Fintype.card_prod, ih]
      have htd : Fintype.card (TowerDigit q (places n).depth) = (q - 1) * q ^ (places n).depth := by
        simp [TowerDigit]
      rw [htd]
      unfold affineTowerDeg
      rw [Fin.prod_univ_castSucc, mul_assoc]
      rfl

theorem affineTowerDeg_pos {E : Type*} [Zero E] {q : ℕ} (hq : 2 ≤ q) (ell : ℕ)
    (places : ℕ → PlaceSpec E) (n : ℕ) :
    0 < affineTowerDeg q ell places n := by
  unfold affineTowerDeg
  refine Nat.mul_pos (pow_pos (by omega) ell) ?_
  exact Finset.prod_pos fun i _ => Nat.mul_pos (by omega) (pow_pos (by omega) _)

private theorem iterWildAlgebra_baseMap_eq {B : Type u} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B) :
    ∀ (s : ℕ) (c : B),
      (iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c) =
        (iterWildStage q hq u α β st0 s).baseMap c
  | 0, _ => rfl
  | s + 1, c => by
      let prev := iterWildStage q hq u α β st0 s
      let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      change AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c)) =
        AdjoinRoot.of P (prev.baseMap c)
      congr 1
      exact iterWildAlgebra_baseMap_eq q hq u α β st0 s c

theorem affineTowerAlgebra_map_eq_baseMap {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ∀ (n : ℕ) (a : A),
      (affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n).algebraMap a =
        (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap a
  | 0, a =>
      iterWildAlgebra_baseMap_eq q hq xA (fun k => cA (α_inf k))
        (fun k => cA (β_inf k)) (initPureWildStage A) ell a
  | n + 1, a => by
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      have ih := affineTowerAlgebra_map_eq_baseMap q hq xA cA uA ell α_inf β_inf places n a
      change (iterWildAlgebra q hq (prev.baseMap (uA n)) _ _ _ pl.depth).algebraMap
        ((initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))).baseMap
          ((affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n).algebraMap a)) =
        (iterWildStage q hq (prev.baseMap (uA n)) _ _ _ pl.depth).baseMap (prev.baseMap a)
      rw [iterWildAlgebra_baseMap_eq q hq (prev.baseMap (uA n)) _ _
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth]
      rw [ih]

/-- Free `A`-basis of `affineTowerStage ... n` indexed by `AffineTowerIdx q ell places n`. -/
def affineTowerBasis {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ,
      @Module.Basis (AffineTowerIdx q ell places n) A
        (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring _ _
        (affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n).toModule
  | 0 =>
      pureWildBasis A q hq xA (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) ell
  | n + 1 => by
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      letI : Algebra A prev.Ring :=
        affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n
      letI : Algebra prev.Ring
          (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
      letI : Algebra A
          (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
        affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places (n + 1)
      haveI : IsScalarTower A prev.Ring
          (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      let bPrev := affineTowerBasis q hq xA cA uA ell α_inf β_inf places n
      let bStep := twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
      exact bPrev.smulTower bStep

/-! ### 2. Opaque base-change universal property for `iterWildStage` and `affineTowerStage` -/

private theorem adjoinRoot_ringHom_ext' {R S : Type*} [CommRing R] [CommRing S] {P : R[X]}
    {f g : AdjoinRoot P →+* S}
    (hof : ∀ r : R, f (AdjoinRoot.of P r) = g (AdjoinRoot.of P r))
    (hroot : f (AdjoinRoot.root P) = g (AdjoinRoot.root P)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
  have hcomp : f.comp (AdjoinRoot.mk P) = g.comp (AdjoinRoot.mk P) := by
    apply Polynomial.ringHom_ext
    · intro r; exact hof r
    · exact hroot
  exact DFunLike.congr_fun hcomp Q

/-- Ring homomorphisms `st.Ring →+* E` lying over a fixed base hom `φ : B →+* E`. -/
abbrev StageOver {B E : Type*} [CommRing B] [Field E] (φ : B →+* E) (st : WildChainStage B) :=
  { ψ : st.Ring →+* E // ψ.comp st.baseMap = φ }

/-- Opaque single-step base-change equivalence for `nextWildStage` over an arbitrary base `φ : B →+* E`. -/
def nextWildStageOverEquiv {B E : Type*} [CommRing B] [Nontrivial B] [Field E]
    (φ : B →+* E) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (s : ℕ) (st : WildChainStage B) :
    StageOver φ (nextWildStage q hq u α β s st) ≃
      { p : StageOver φ st × E //
        p.2 ^ q - p.2 =
          -(φ u) * p.1.val (st.w s) +
            (∑ k ∈ Finset.Icc 1 s,
              φ (α k) * (p.1.val (st.w (s + 1 - k)) - φ u * p.1.val (st.w (s - k)))) +
            φ (β s) } := by
  let rhs : st.Ring := -st.baseMap u * st.w s + wildPerturb u α β s st
  let P : st.Ring[X] := stepPoly q 1 rhs
  have hrhs_eval : ∀ (ψ0 : StageOver φ st),
      ψ0.val rhs =
        -(φ u) * ψ0.val (st.w s) +
          (∑ k ∈ Finset.Icc 1 s,
            φ (α k) * (ψ0.val (st.w (s + 1 - k)) - φ u * ψ0.val (st.w (s - k)))) +
          φ (β s) := fun ψ0 => by
    have hbase : ∀ c : B, ψ0.val (st.baseMap c) = φ c := fun c =>
      DFunLike.congr_fun ψ0.property c
    dsimp only [rhs, wildPerturb]
    simp only [map_add, map_mul, map_neg, map_sum, hbase]
    rw [add_assoc]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, map_sub, hbase]
  have hroot_of : ∀ (ψ0 : StageOver φ st) (y : E),
      y ^ q - y =
        -φ u * ψ0.val (st.w s) +
          (∑ k ∈ Finset.Icc 1 s, φ (α k) * (ψ0.val (st.w (s + 1 - k)) - φ u * ψ0.val (st.w (s - k)))) +
          φ (β s) →
      eval₂ ψ0.val y P = 0 := fun ψ0 y hy => by
    dsimp only [P, stepPoly]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul]
    rw [hrhs_eval ψ0]
    exact sub_eq_zero.mpr hy
  refine
    { toFun := fun ψ =>
        let ψ0 : st.Ring →+* E := ψ.val.comp (AdjoinRoot.of P)
        let y : E := ψ.val (AdjoinRoot.root P)
        ⟨(⟨ψ0, ψ.property⟩, y), by
          have hroot0 : eval₂ ψ0 y P = 0 := by
            let ψ' : AdjoinRoot P →+* E := ψ.val
            have h1 : ψ' (eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) P) = 0 := by
              rw [AdjoinRoot.eval₂_root P, map_zero]
            have h2 : ψ' (eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) P) = eval₂ ψ0 y P := by
              rw [Polynomial.hom_eval₂]; rfl
            rwa [h2] at h1
          dsimp only [P, stepPoly] at hroot0
          simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul] at hroot0
          rw [sub_eq_zero, hrhs_eval ⟨ψ0, ψ.property⟩] at hroot0
          exact hroot0⟩
      invFun := fun ⟨⟨ψ0, y⟩, hy⟩ =>
        ⟨AdjoinRoot.lift ψ0.val y (hroot_of ψ0 y hy), by
          apply RingHom.ext; intro c
          change AdjoinRoot.lift ψ0.val y (hroot_of ψ0 y hy) (AdjoinRoot.of P (st.baseMap c)) = φ c
          rw [AdjoinRoot.lift_of]
          exact DFunLike.congr_fun ψ0.property c⟩
      left_inv := fun ψ => by
        apply Subtype.ext
        apply adjoinRoot_ringHom_ext'
        · intro r; dsimp only; rw [AdjoinRoot.lift_of]; rfl
        · dsimp only; rw [AdjoinRoot.lift_root]; rfl
      right_inv := fun ⟨⟨ψ0, y⟩, hy⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext; apply RingHom.ext; intro r
          dsimp only
          exact AdjoinRoot.lift_of (hroot_of ψ0 y hy)
        · dsimp only
          exact AdjoinRoot.lift_root (hroot_of ψ0 y hy) }

/-- Inductive base-change bijection for `iterWildStage` over an arbitrary base hom `φ : B →+* E`. -/
def wildOverCons {E : Type*} (s : ℕ) (y : Fin s → E) (ynew : E) (i : Fin (s + 1)) : E :=
  if hi : i.val < s then y ⟨i.val, hi⟩ else ynew

private theorem validWildSeq_wildOverCons_iff {E : Type*} [Field E] (q : ℕ)
    (uE : E) (αE βE : ℕ → E) (s : ℕ) (y : Fin s → E) (ynew : E) :
    (ValidWildSeq q uE αE βE s y ∧
      ynew ^ q - ynew =
        -uE * (if hs : 1 ≤ s then y ⟨s - 1, by omega⟩ else 1) +
          (∑ k ∈ Finset.Icc 1 s,
            αE k *
              ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then y ⟨s + 1 - k - 1, by omega⟩ else 1) -
                uE * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then y ⟨s - k - 1, by omega⟩ else 1))) +
          βE s) ↔
    ValidWildSeq q uE αE βE (s + 1) (wildOverCons s y ynew) := by
  let wS : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ s then y ⟨t - 1, by omega⟩ else 1
  let wS1 : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ s + 1 then wildOverCons s y ynew ⟨t - 1, by omega⟩ else 1
  have hw_agree : ∀ t ≤ s, wS1 t = wS t := fun t ht => by
    dsimp only [wS1, wS, wildOverCons]
    by_cases h1 : 1 ≤ t
    · rw [dite_eq_left ⟨h1, by omega⟩, dite_eq_left (by omega : t - 1 < s), dite_eq_left ⟨h1, ht⟩]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hw_top : wS1 (s + 1) = ynew := by
    dsimp only [wS1, wildOverCons]
    rw [dite_eq_left ⟨by omega, le_rfl⟩, dite_eq_right (by omega)]
  have hw_s : wS s = (if hs : 1 ≤ s then y ⟨s - 1, by omega⟩ else 1) := by
    dsimp only [wS]
    by_cases hs : 1 ≤ s
    · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
    · rw [dite_eq_right (by omega), dite_eq_right hs]
  constructor
  · rintro ⟨hy, hnew⟩ j
    change wS1 (j.val + 1) ^ q - wS1 (j.val + 1) =
      -uE * wS1 j.val +
        (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS1 (j.val + 1 - k) - uE * wS1 (j.val - k))) +
        βE j.val
    by_cases hj : j.val < s
    · have h1 := hy ⟨j.val, hj⟩
      change wS (j.val + 1) ^ q - wS (j.val + 1) =
        -uE * wS j.val +
          (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS (j.val + 1 - k) - uE * wS (j.val - k))) +
          βE j.val at h1
      rw [hw_agree (j.val + 1) (by omega), hw_agree j.val (by omega)]
      have hsum : (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS1 (j.val + 1 - k) - uE * wS1 (j.val - k))) =
          ∑ k ∈ Finset.Icc 1 j.val, αE k * (wS (j.val + 1 - k) - uE * wS (j.val - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (j.val + 1 - k) (by omega), hw_agree (j.val - k) (by omega)]
      rw [hsum]; exact h1
    · have hjeq : j.val = s := by have := j.isLt; omega
      rw [hjeq, hw_top, hw_agree s le_rfl, hw_s]
      have hsum : (∑ k ∈ Finset.Icc 1 s, αE k * (wS1 (s + 1 - k) - uE * wS1 (s - k))) =
          ∑ k ∈ Finset.Icc 1 s, αE k * (wS (s + 1 - k) - uE * wS (s - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (s + 1 - k) (by omega), hw_agree (s - k) (by omega)]
      rw [hsum]; exact hnew
  · intro hall
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hall ⟨j.val, by have := j.isLt; omega⟩
      change wS1 (j.val + 1) ^ q - wS1 (j.val + 1) =
        -uE * wS1 j.val +
          (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS1 (j.val + 1 - k) - uE * wS1 (j.val - k))) +
          βE j.val at h1
      change wS (j.val + 1) ^ q - wS (j.val + 1) =
        -uE * wS j.val +
          (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS (j.val + 1 - k) - uE * wS (j.val - k))) +
          βE j.val
      have hjlt : j.val < s := j.isLt
      rw [hw_agree (j.val + 1) (by omega), hw_agree j.val (by omega)] at h1
      have hsum : (∑ k ∈ Finset.Icc 1 j.val, αE k * (wS1 (j.val + 1 - k) - uE * wS1 (j.val - k))) =
          ∑ k ∈ Finset.Icc 1 j.val, αE k * (wS (j.val + 1 - k) - uE * wS (j.val - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (j.val + 1 - k) (by omega), hw_agree (j.val - k) (by omega)]
      rw [hsum] at h1; exact h1
    · have h1 := hall ⟨s, Nat.lt_succ_self s⟩
      change wS1 (s + 1) ^ q - wS1 (s + 1) =
        -uE * wS1 s +
          (∑ k ∈ Finset.Icc 1 s, αE k * (wS1 (s + 1 - k) - uE * wS1 (s - k))) +
          βE s at h1
      rw [hw_top, hw_agree s le_rfl, hw_s] at h1
      have hsum : (∑ k ∈ Finset.Icc 1 s, αE k * (wS1 (s + 1 - k) - uE * wS1 (s - k))) =
          ∑ k ∈ Finset.Icc 1 s, αE k * (wS (s + 1 - k) - uE * wS (s - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (s + 1 - k) (by omega), hw_agree (s - k) (by omega)]
      rw [hsum] at h1; exact h1

theorem validWildSeq_wildOverSplit {E : Type*} [Field E] (q : ℕ)
    (uE : E) (αE βE : ℕ → E) (s : ℕ) (yAll : Fin (s + 1) → E)
    (hyAll : ValidWildSeq q uE αE βE (s + 1) yAll) :
    ValidWildSeq q uE αE βE s (fun i : Fin s => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
    (yAll ⟨s, Nat.lt_succ_self s⟩) ^ q - yAll ⟨s, Nat.lt_succ_self s⟩ =
      -uE * (if hs : 1 ≤ s then yAll ⟨s - 1, by omega⟩ else 1) +
        (∑ k ∈ Finset.Icc 1 s,
          αE k *
            ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then yAll ⟨s + 1 - k - 1, by omega⟩ else 1) -
              uE * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then yAll ⟨s - k - 1, by omega⟩ else 1))) +
        βE s := by
  let yPrev : Fin s → E := fun i => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let ynew : E := yAll ⟨s, Nat.lt_succ_self s⟩
  have hseq_eq : wildOverCons s yPrev ynew = yAll := by
    funext i; dsimp only [wildOverCons, yPrev, ynew]
    by_cases hi : i.val < s
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]; congr 1; exact Fin.ext (by dsimp only; have := i.isLt; omega)
  exact (validWildSeq_wildOverCons_iff q uE αE βE s yPrev ynew).mpr (hseq_eq.symm ▸ hyAll)

def wildStageOverStepEquiv {B E : Type*} [CommRing B] [Nontrivial B] [Field E]
    (φ : B →+* E) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B)
    (st0 : WildChainStage B) (s : ℕ)
    (ePrev : StageOver φ (iterWildStage q hq u α β st0 s) ≃
      StageOver φ st0 × {y : Fin s → E // ValidWildSeq q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s y})
    (hw_prev : ∀ (ψ0 : StageOver φ (iterWildStage q hq u α β st0 s)) (t : ℕ), t ≤ s →
      ψ0.val ((iterWildStage q hq u α β st0 s).w t) =
        if ht : 1 ≤ t ∧ t ≤ s then (ePrev ψ0).2.val ⟨t - 1, by omega⟩ else 1)
    (eStep : StageOver φ (nextWildStage q hq u α β s (iterWildStage q hq u α β st0 s)) ≃
      { p : StageOver φ (iterWildStage q hq u α β st0 s) × E //
        p.2 ^ q - p.2 = -(φ u) * p.1.val ((iterWildStage q hq u α β st0 s).w s) +
          (∑ k ∈ Finset.Icc 1 s, φ (α k) *
            (p.1.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
              φ u * p.1.val ((iterWildStage q hq u α β st0 s).w (s - k)))) +
          φ (β s) }) :
    StageOver φ (nextWildStage q hq u α β s (iterWildStage q hq u α β st0 s)) ≃
      StageOver φ st0 × {y : Fin (s + 1) → E // ValidWildSeq q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) (s + 1) y} where
  toFun ψ :=
    ((ePrev (eStep ψ).1.1).1,
     ⟨wildOverCons s (ePrev (eStep ψ).1.1).2.val (eStep ψ).1.2, by
       refine (validWildSeq_wildOverCons_iff q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s
         (ePrev (eStep ψ).1.1).2.val (eStep ψ).1.2).mp ⟨(ePrev (eStep ψ).1.1).2.property, ?_⟩
       have hynew := (eStep ψ).2
       have hws : (eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w s) =
           (if hs : 1 ≤ s then (ePrev (eStep ψ).1.1).2.val ⟨s - 1, by omega⟩ else 1) := by
         rw [hw_prev (eStep ψ).1.1 s le_rfl]
         by_cases hs : 1 ≤ s
         · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
         · rw [dite_eq_right (by omega), dite_eq_right hs]
       rw [hws] at hynew
       have hsum :
           (∑ k ∈ Finset.Icc 1 s, φ (α k) *
             ((eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
               φ u * (eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w (s - k)))) =
           ∑ k ∈ Finset.Icc 1 s,
             φ (α k) *
               ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then
                   (ePrev (eStep ψ).1.1).2.val ⟨s + 1 - k - 1, by omega⟩ else 1) -
                 φ u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then
                   (ePrev (eStep ψ).1.1).2.val ⟨s - k - 1, by omega⟩ else 1)) :=
         Finset.sum_congr rfl fun k hk => by
           have hk1 := (Finset.mem_Icc.mp hk).1
           rw [hw_prev (eStep ψ).1.1 (s + 1 - k) (by omega), hw_prev (eStep ψ).1.1 (s - k) (by omega)]
       rwa [hsum] at hynew⟩)
  invFun p :=
    let yPrev : Fin s → E := fun i => p.2.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let ynew : E := p.2.val ⟨s, Nat.lt_succ_self s⟩
    let ψ0 : StageOver φ (iterWildStage q hq u α β st0 s) :=
      ePrev.symm (p.1, ⟨yPrev, (validWildSeq_wildOverSplit q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s
        p.2.val p.2.property).1⟩)
    eStep.symm ⟨(ψ0, ynew), by
      have hprev_eq : (ePrev ψ0).2.val = yPrev := by rw [ePrev.apply_symm_apply]
      have hws : ψ0.val ((iterWildStage q hq u α β st0 s).w s) =
          (if hs : 1 ≤ s then yPrev ⟨s - 1, by omega⟩ else 1) := by
        rw [hw_prev ψ0 s le_rfl, hprev_eq]
        by_cases hs : 1 ≤ s
        · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
        · rw [dite_eq_right (by omega), dite_eq_right hs]
      rw [hws]
      have hsum :
          (∑ k ∈ Finset.Icc 1 s, φ (α k) *
            (ψ0.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
              φ u * ψ0.val ((iterWildStage q hq u α β st0 s).w (s - k)))) =
          ∑ k ∈ Finset.Icc 1 s,
            φ (α k) *
              ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then yPrev ⟨s + 1 - k - 1, by omega⟩ else 1) -
                φ u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then yPrev ⟨s - k - 1, by omega⟩ else 1)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_prev ψ0 (s + 1 - k) (by omega), hw_prev ψ0 (s - k) (by omega), hprev_eq]
      rw [hsum]
      exact (validWildSeq_wildOverSplit q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s
        p.2.val p.2.property).2⟩
  left_inv ψ := by
    dsimp only
    apply eStep.injective
    rw [eStep.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      apply ePrev.injective
      rw [ePrev.apply_symm_apply]
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext i
        dsimp only [wildOverCons]
        rw [dite_eq_left i.isLt]
    · dsimp only [wildOverCons]
      rw [dite_eq_right (lt_irrefl s)]
  right_inv p := by
    dsimp only
    simp only [eStep.apply_symm_apply]
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst (ePrev.apply_symm_apply _)
    · apply Subtype.ext
      funext i
      dsimp only [wildOverCons]
      by_cases hi : i.val < s
      · rw [dite_eq_left hi]
        have h2 : (ePrev (ePrev.symm (p.1, ⟨fun j : Fin s => p.2.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
            (validWildSeq_wildOverSplit q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s
              p.2.val p.2.property).1⟩))).2.val =
            fun j : Fin s => p.2.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
          congrArg (fun z => z.2.val) (ePrev.apply_symm_apply _)
        rw [h2]
      · rw [dite_eq_right hi]
        change p.2.val ⟨s, Nat.lt_succ_self s⟩ = p.2.val i
        have hi_eq : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = i :=
          Fin.ext (show s = i.val by have := i.isLt; omega)
        rw [hi_eq]

def iterWildStageOverEquiv {B E : Type*} [CommRing B] [Nontrivial B] [Field E]
    (φ : B →+* E) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B)
    (st0 : WildChainStage B) (h0 : st0.w 0 = 1) :
    ∀ s : ℕ,
      { e : StageOver φ (iterWildStage q hq u α β st0 s) ≃
          StageOver φ st0 × {y : Fin s → E // ValidWildSeq q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) s y} //
        ∀ (ψ : StageOver φ (iterWildStage q hq u α β st0 s)) (t : ℕ),
          t ≤ s →
          ψ.val ((iterWildStage q hq u α β st0 s).w t) =
            if ht : 1 ≤ t ∧ t ≤ s then (e ψ).2.val ⟨t - 1, by omega⟩ else 1 }
  | 0 =>
      ⟨{ toFun := fun ψ => (ψ, ⟨Fin.elim0, fun j => Fin.elim0 j⟩)
         invFun := fun p => p.1
         left_inv := fun _ => rfl
         right_inv := fun ⟨ψ0, ⟨y, hy⟩⟩ => Prod.ext rfl (Subtype.ext (funext fun j => Fin.elim0 j)) },
       fun ψ t ht => by
         have ht0 : t = 0 := by omega
         subst ht0
         rw [dite_eq_right (by omega)]
         let ψ' : st0.Ring →+* E := ψ.val
         change ψ' (st0.w 0) = 1
         rw [h0, map_one]⟩
  | s + 1 =>
      let prev := iterWildStage q hq u α β st0 s
      let prevRes := iterWildStageOverEquiv φ q hq u α β st0 h0 s
      let eStep := nextWildStageOverEquiv φ q hq u α β s prev
      ⟨wildStageOverStepEquiv φ q hq u α β st0 s prevRes.1 prevRes.2 eStep, fun ψ t ht => by
        let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
        let ψ' : AdjoinRoot P →+* E := ψ.val
        change ψ' (if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root P else AdjoinRoot.of P (prev.w t)) = _
        by_cases ht0 : t = 0
        · subst ht0; rw [ite_eq_left rfl, map_one, dite_eq_right (by omega)]
        · rw [ite_eq_right ht0]
          by_cases htop : t = s + 1
          · subst htop; rw [ite_eq_left rfl, dite_eq_left ⟨by omega, le_rfl⟩]
            change (eStep ψ).1.2 = wildOverCons s (prevRes.1 (eStep ψ).1.1).2.val (eStep ψ).1.2 ⟨s, Nat.lt_succ_self s⟩
            dsimp only [wildOverCons]; rw [dite_eq_right (lt_irrefl s)]
          · rw [ite_eq_right htop]
            have htle : t ≤ s := by omega
            have h1 : ψ' (AdjoinRoot.of P (prev.w t)) = (eStep ψ).1.1.val (prev.w t) := rfl
            rw [h1, prevRes.2 (eStep ψ).1.1 t htle, dite_eq_left ⟨by omega, htle⟩, dite_eq_left ⟨by omega, ht⟩]
            change (prevRes.1 (eStep ψ).1.1).2.val ⟨t - 1, by omega⟩ =
              wildOverCons s (prevRes.1 (eStep ψ).1.1).2.val (eStep ψ).1.2 ⟨t - 1, by omega⟩
            dsimp only [wildOverCons]; rw [dite_eq_left (by omega)]⟩

/-- Base-change equivalence for `PureWildTower B` along any `φ : B →+* E`. -/
def pureWildOverEquiv {B E : Type*} [CommRing B] [Nontrivial B] [Field E]
    (φ : B →+* E) (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (ell : ℕ) :
    StageOver φ (iterWildStage q hq u α β (initPureWildStage B) ell) ≃
      (PureWildTower E q hq (φ u) (fun k => φ (α k)) (fun k => φ (β k)) ell →ₐ[E] E) :=
  let eWild := (iterWildStageOverEquiv φ q hq u α β (initPureWildStage B) rfl ell).1
  let eDrop : StageOver φ (initPureWildStage B) ×
      {y : Fin ell → E // ValidWildSeq q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) ell y} ≃
      {y : Fin ell → E // ValidWildSeq q (φ u) (fun k => φ (α k)) (fun k => φ (β k)) ell y} :=
    { toFun := Prod.snd
      invFun := fun y => (⟨φ, rfl⟩, y)
      left_inv := fun ⟨ψ0, y⟩ =>
        Prod.ext (Subtype.ext ((RingHom.comp_id ψ0.val).symm.trans ψ0.property).symm) rfl
      right_inv := fun _ => rfl }
  (eWild.trans eDrop).trans (pureWildAlgHomEquiv q hq (φ u) (fun k => φ (α k)) (fun k => φ (β k)) ell).symm

/-- Base-change equivalence for `TwistedLangTower B` along any `φ : B →+* E`. -/
def twistedLangOverEquiv {B E : Type*} [CommRing B] [Nontrivial B] [Field E]
    (φ : B →+* E) (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) :
    StageOver φ (iterWildStage q hq u α β (initKummerStage B q hq u c₀) m) ≃
      (TwistedLangTower E q hq (φ u) (φ c₀) (fun k => φ (α k)) (fun k => φ (β k)) m →ₐ[E] E) :=
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  let eWild := (iterWildStageOverEquiv φ q hq u α β st0 rfl m).1
  let hroot_kum : ∀ (ζ : E), ζ ^ (q - 1) = -(φ c₀) * (φ u) → eval₂ φ ζ P0 = 0 := fun ζ hζ => by
    dsimp only [P0, stepPoly]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero,
      map_zero, zero_mul, sub_zero]
    rw [map_mul, map_neg]
    exact sub_eq_zero.mpr hζ
  let eKum : StageOver φ st0 ≃ {ζ : E // ζ ^ (q - 1) = -(φ c₀) * (φ u)} :=
    { toFun := fun ψ0 =>
        let ζ : E := ψ0.val (AdjoinRoot.root P0)
        ⟨ζ, by
          have hroot0 : eval₂ φ ζ P0 = 0 := by
            let ψ0' : AdjoinRoot P0 →+* E := ψ0.val
            have h1 : ψ0' (eval₂ (AdjoinRoot.of P0) (AdjoinRoot.root P0) P0) = 0 := by
              rw [AdjoinRoot.eval₂_root P0, map_zero]
            rw [Polynomial.hom_eval₂] at h1
            have hcomp : ψ0'.comp (AdjoinRoot.of P0) = φ := ψ0.property
            rwa [hcomp] at h1
          dsimp only [P0, stepPoly] at hroot0
          simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero,
            map_zero, zero_mul, sub_zero] at hroot0
          rw [map_mul, map_neg] at hroot0
          exact sub_eq_zero.mp hroot0⟩
      invFun := fun ⟨ζ, hζ⟩ =>
        ⟨AdjoinRoot.lift φ ζ (hroot_kum ζ hζ), by
          apply RingHom.ext; intro c
          change AdjoinRoot.lift φ ζ (hroot_kum ζ hζ) (AdjoinRoot.of P0 c) = φ c
          rw [AdjoinRoot.lift_of]⟩
      left_inv := fun ψ0 => by
        apply Subtype.ext
        apply adjoinRoot_ringHom_ext'
        · intro r; dsimp only; rw [AdjoinRoot.lift_of]; exact (DFunLike.congr_fun ψ0.property r).symm
        · dsimp only; rw [AdjoinRoot.lift_root]; rfl
      right_inv := fun ⟨ζ, hζ⟩ => Subtype.ext (by dsimp only; exact AdjoinRoot.lift_root (hroot_kum ζ hζ)) }
  (eWild.trans (Equiv.prodCongr eKum (Equiv.refl _))).trans
    (twistedLangAlgHomEquiv q hq (φ u) (φ c₀) (fun k => φ (α k)) (fun k => φ (β k)) m).symm

def stageOverTwistedEquiv {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (cA : E →+* A) (u : A) (pl : PlaceSpec E)
    (prev : AffineStage A) (φ : A →+* E) (hφc : ∀ e : E, φ (cA e) = e)
    (ψ0 : prev.Ring →+* E) (hψ0 : ψ0.comp prev.baseMap = φ) :
    StageOver ψ0 (iterWildStage q hq (prev.baseMap u)
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
      (initKummerStage prev.Ring q hq (prev.baseMap u) (prev.baseMap (cA pl.c₀))) pl.depth) ≃
      (TwistedLangTower E q hq (φ u) pl.c₀ pl.α pl.β pl.depth →ₐ[E] E) := by
  have hu : ψ0 (prev.baseMap u) = φ u := DFunLike.congr_fun hψ0 u
  have hc0 : ψ0 (prev.baseMap (cA pl.c₀)) = pl.c₀ :=
    (DFunLike.congr_fun hψ0 (cA pl.c₀)).trans (hφc pl.c₀)
  have hα : (fun k => ψ0 (prev.baseMap (cA (pl.α k)))) = pl.α :=
    funext fun k => (DFunLike.congr_fun hψ0 (cA (pl.α k))).trans (hφc (pl.α k))
  have hβ : (fun k => ψ0 (prev.baseMap (cA (pl.β k)))) = pl.β :=
    funext fun k => (DFunLike.congr_fun hψ0 (cA (pl.β k))).trans (hφc (pl.β k))
  let eStep := twistedLangOverEquiv ψ0 q hq (prev.baseMap u)
    (prev.baseMap (cA pl.c₀)) (fun k => prev.baseMap (cA (pl.α k)))
    (fun k => prev.baseMap (cA (pl.β k))) pl.depth
  exact eStep.trans (Equiv.cast (by rw [hu, hc0, hα, hβ]))

/-- Concrete evaluation equivalence for `affineTowerStage ... n`:
for ANY base homomorphism `φ : A →+* E` fixing `E` (`φ (cA e) = e`), `E`-points of
`affineTowerStage ... n` lying over `φ` biject canonically with the exact product of specialized
`PureWildTower` and `TwistedLangTower` `E`-algebra homomorphisms. -/
def affineTowerPointsOverEquiv {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (φ : A →+* E) (hφc : ∀ e : E, φ (cA e) = e) :
    ∀ n : ℕ,
      { ψ : (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring →+* E //
          ψ.comp (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap = φ } ≃
        (PureWildTower E q hq (φ xA) α_inf β_inf ell →ₐ[E] E) ×
        (∀ i : Fin n, TwistedLangTower E q hq (φ (uA i.val)) (places i.val).c₀
          (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
  | 0 => by
      have hα : (fun k => φ (cA (α_inf k))) = α_inf := funext fun k => hφc (α_inf k)
      have hβ : (fun k => φ (cA (β_inf k))) = β_inf := funext fun k => hφc (β_inf k)
      let e0 := pureWildOverEquiv φ q hq xA (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) ell
      let eCast : (PureWildTower E q hq (φ xA) (fun k => φ (cA (α_inf k)))
          (fun k => φ (cA (β_inf k))) ell →ₐ[E] E) ≃
          (PureWildTower E q hq (φ xA) α_inf β_inf ell →ₐ[E] E) :=
        Equiv.cast (by rw [hα, hβ])
      let e0' : { ψ : (affineTowerStage q hq xA cA uA ell α_inf β_inf places 0).Ring →+* E //
          ψ.comp (affineTowerStage q hq xA cA uA ell α_inf β_inf places 0).baseMap = φ } ≃
          (PureWildTower E q hq (φ xA) α_inf β_inf ell →ₐ[E] E) :=
        e0.trans eCast
      exact e0'.trans
        { toFun := fun f => (f, fun i => Fin.elim0 i)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨f, g⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
  | n + 1 => by
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      let st := iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth
      let ePrev := affineTowerPointsOverEquiv q hq xA cA uA ell α_inf β_inf places φ hφc n
      have hψ0_of : ∀ (ψ : st.Ring →+* E),
          ψ.comp (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).baseMap = φ →
          (ψ.comp st.baseMap).comp prev.baseMap = φ := fun ψ hψ => by
        rw [RingHom.comp_assoc]; exact hψ
      let eSplit :
          { ψ : (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring →+* E //
              ψ.comp (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).baseMap = φ } ≃
            { ψ0 : prev.Ring →+* E // ψ0.comp prev.baseMap = φ } ×
            (TwistedLangTower E q hq (φ (uA n)) pl.c₀ pl.α pl.β pl.depth →ₐ[E] E) :=
        { toFun := fun ⟨ψ, hψ⟩ =>
            let ψ0 : prev.Ring →+* E := ψ.comp st.baseMap
            (⟨ψ0, hψ0_of ψ hψ⟩, stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc ψ0 (hψ0_of ψ hψ) ⟨ψ, rfl⟩)
          invFun := fun ⟨⟨ψ0, hψ0⟩, fNew⟩ =>
            let res := (stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc ψ0 hψ0).symm fNew
            ⟨res.val, by
              change res.val.comp (st.baseMap.comp prev.baseMap) = φ
              rw [← RingHom.comp_assoc, res.property, hψ0]⟩
          left_inv := fun ⟨ψ, hψ⟩ => by
            dsimp only
            apply Subtype.ext
            simp only [(stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc
              (ψ.comp st.baseMap) (hψ0_of ψ hψ)).symm_apply_apply ⟨ψ, rfl⟩]
          right_inv := fun ⟨⟨ψ0, hψ0⟩, fNew⟩ => by
            dsimp only
            set res := (stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc ψ0 hψ0).symm fNew
            have hcomp : res.val.comp st.baseMap = ψ0 := res.property
            apply Prod.ext
            · exact Subtype.ext hcomp
            · have hcast : ∀ (ψ0' : prev.Ring →+* E) (hEq : ψ0' = ψ0) (hψ0' : ψ0'.comp prev.baseMap = φ)
                  (z : StageOver ψ0' st), z.val = res.val →
                  stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc ψ0' hψ0' z = fNew := by
                intro ψ0' hEq hψ0' z hz
                subst hEq
                have hz' : z = res := Subtype.ext hz
                rw [hz']
                exact (stageOverTwistedEquiv q hq cA (uA n) pl prev φ hφc ψ0' hψ0').apply_symm_apply fNew
              exact hcast _ hcomp _ ⟨res.val, rfl⟩ rfl }
      let eSnoc :
          ((PureWildTower E q hq (φ xA) α_inf β_inf ell →ₐ[E] E) ×
            (∀ i : Fin n, TwistedLangTower E q hq (φ (uA i.val)) (places i.val).c₀
              (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)) ×
          (TwistedLangTower E q hq (φ (uA n)) pl.c₀ pl.α pl.β pl.depth →ₐ[E] E) ≃
          (PureWildTower E q hq (φ xA) α_inf β_inf ell →ₐ[E] E) ×
          (∀ i : Fin (n + 1), TwistedLangTower E q hq (φ (uA i.val)) (places i.val).c₀
            (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) :=
        { toFun := fun ⟨⟨fInf, fFin⟩, fNew⟩ =>
            (fInf, Fin.snoc fFin fNew)
          invFun := fun ⟨fInf, fAll⟩ =>
            ((fInf, fun i => fAll i.castSucc), fAll (Fin.last n))
          left_inv := fun ⟨⟨fInf, fFin⟩, fNew⟩ => by
            dsimp only
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · funext i
                simp only [Fin.snoc_castSucc]
            · simp only [Fin.snoc_last]
          right_inv := fun ⟨fInf, fAll⟩ => by
            dsimp only
            apply Prod.ext
            · rfl
            · funext i
              refine Fin.lastCases ?_ ?_ i
              · simp only [Fin.snoc_last]
              · intro j; simp only [Fin.snoc_castSucc] }
      exact (eSplit.trans (Equiv.prodCongr ePrev (Equiv.refl _))).trans eSnoc

/-! ### 3. Concrete moved-chart localization `MovedBase E c γ = Localization.Away (movedDenom c γ)` -/

/-- Moved-chart common denominator polynomial `W_c(X) = X * ∏_{i < n} (1 + (c - γ_i) X) ∈ E[X]`. -/
def movedDenom {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : E[X] :=
  X * ∏ i : Fin n, (1 + C (c - γ i) * X)

theorem movedDenom_factor_ne_zero {E : Type*} [Field E] (a : E) :
    (1 + C a * X : E[X]) ≠ 0 := fun h0 => by
  have hc := congrArg (fun p : E[X] => p.coeff 0) h0
  simp only [coeff_add, coeff_one_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
    coeff_zero] at hc
  exact one_ne_zero hc

theorem movedDenom_ne_zero {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedDenom c γ ≠ 0 := by
  unfold movedDenom
  exact mul_ne_zero Polynomial.X_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => movedDenom_factor_ne_zero (c - γ i))

theorem movedDenom_natDegree_le {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    (movedDenom c γ).natDegree ≤ n + 1 := by
  unfold movedDenom
  have h1 : (X * ∏ i : Fin n, (1 + C (c - γ i) * X)).natDegree ≤
      (X : E[X]).natDegree + (∏ i : Fin n, (1 + C (c - γ i) * X)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (∏ i : Fin n, (1 + C (c - γ i) * X)).natDegree ≤
      ∑ i : Fin n, (1 + C (c - γ i) * X).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have h3 : ∀ i : Fin n, (1 + C (c - γ i) * X).natDegree ≤ 1 := fun i => by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_one]; omega
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
  have h4 : (∑ i : Fin n, (1 + C (c - γ i) * X).natDegree) ≤ n := by
    calc
      (∑ i : Fin n, (1 + C (c - γ i) * X).natDegree)
        ≤ ∑ _i : Fin n, (1 : ℕ) :=
          Finset.sum_le_sum (f := fun i : Fin n => (1 + C (c - γ i) * X).natDegree)
            (g := fun _ : Fin n => (1 : ℕ)) fun i _ => h3 i
      _ = n := by simp
  rw [Polynomial.natDegree_X] at h1
  omega

theorem movedDenom_eval_ne_zero_iff {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (a : E) :
    (movedDenom c γ).eval a ≠ 0 ↔ a ≠ 0 ∧ ∀ i : Fin n, 1 + (c - γ i) * a ≠ 0 := by
  unfold movedDenom
  rw [eval_mul, eval_X, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨ha, hprod⟩
    refine ⟨ha, fun i => ?_⟩
    have hi := hprod i (Finset.mem_univ i)
    simpa [eval_add, eval_one, eval_mul, eval_C, eval_X] using hi
  · rintro ⟨ha, hall⟩
    refine ⟨ha, fun i _ => ?_⟩
    simpa [eval_add, eval_one, eval_mul, eval_C, eval_X] using hall i

/-- Localized polynomial ring `MovedBase E c γ = Localization.Away (movedDenom c γ)`. -/
abbrev MovedBase (E : Type*) [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : Type _ :=
  Localization.Away (movedDenom c γ)

theorem localizationAway_ringHom_ext {R S : Type*} [CommRing R] [CommRing S] (W : R)
    {f g : Localization.Away W →+* S}
    (h : ∀ r : R, f (algebraMap R (Localization.Away W) r) = g (algebraMap R (Localization.Away W) r)) :
    f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers W) z
  obtain ⟨u, hu⟩ := (IsLocalization.map_units (Localization.Away W) s).map g
  have hmul : f z * g (algebraMap R (Localization.Away W) s) =
      g z * g (algebraMap R (Localization.Away W) s) := by
    calc
      f z * g (algebraMap R (Localization.Away W) s)
        = f z * f (algebraMap R (Localization.Away W) s) := by rw [h s]
      _ = f (z * algebraMap R (Localization.Away W) s) := (map_mul f _ _).symm
      _ = f (algebraMap R (Localization.Away W) r) := by rw [hs]
      _ = g (algebraMap R (Localization.Away W) r) := h r
      _ = g (z * algebraMap R (Localization.Away W) s) := by rw [hs]
      _ = g z * g (algebraMap R (Localization.Away W) s) := map_mul g _ _
  have hcancel := congrArg (· * (u⁻¹ : Sˣ).val) hmul
  rw [mul_assoc, mul_assoc, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    mul_one, mul_one] at hcancel
  exact hcancel

/-- Canonical injective `E[X]`-algebra embedding `MovedBase E c γ →ₐ[E[X]] FractionRing E[X]`. -/
def movedToFrac {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    MovedBase E c γ →ₐ[E[X]] FractionRing E[X] :=
  let φ : MovedBase E c γ →+* FractionRing E[X] :=
    IsLocalization.lift (M := Submonoid.powers (movedDenom c γ))
      (g := algebraMap E[X] (FractionRing E[X])) fun ⟨y, hy⟩ => by
        obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
        have hne : algebraMap E[X] (FractionRing E[X]) (movedDenom c γ) ≠ 0 := fun h0 =>
          movedDenom_ne_zero c γ (IsFractionRing.injective E[X] (FractionRing E[X])
            (h0.trans (map_zero _).symm))
        rw [map_pow]
        exact (isUnit_iff_ne_zero.mpr hne).pow k
  { φ with commutes' := fun p => IsLocalization.lift_eq _ p }

theorem movedToFrac_injective {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    Function.Injective (movedToFrac c γ) := by
  intro z₁ z₂ hz
  obtain ⟨⟨r₁, s₁⟩, hs₁⟩ := IsLocalization.surj (Submonoid.powers (movedDenom c γ)) z₁
  obtain ⟨⟨r₂, s₂⟩, hs₂⟩ := IsLocalization.surj (Submonoid.powers (movedDenom c γ)) z₂
  have h1 : movedToFrac c γ (z₁ * algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) =
      movedToFrac c γ (z₂ * algebraMap E[X] _ s₂ * algebraMap E[X] _ s₁) := by
    simp only [map_mul, hz]; ring
  rw [hs₁, hs₂, ← map_mul, ← map_mul, (movedToFrac c γ).commutes, (movedToFrac c γ).commutes] at h1
  have hpoly : r₁ * (s₂ : E[X]) = r₂ * (s₁ : E[X]) :=
    IsFractionRing.injective E[X] (FractionRing E[X]) h1
  have hprod : z₁ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) =
      z₂ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) := by
    calc
      z₁ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂)
        = (z₁ * algebraMap E[X] _ s₁) * algebraMap E[X] _ s₂ := by ring
      _ = algebraMap E[X] _ (r₁ * s₂) := by rw [hs₁, map_mul]
      _ = algebraMap E[X] _ (r₂ * s₁) := by rw [hpoly]
      _ = (z₂ * algebraMap E[X] _ s₂) * algebraMap E[X] _ s₁ := by rw [map_mul, ← hs₂]
      _ = z₂ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) := by ring
  obtain ⟨u, hu⟩ := (IsLocalization.map_units (MovedBase E c γ) s₁).mul
    (IsLocalization.map_units (MovedBase E c γ) s₂)
  calc
    z₁ = z₁ * ((u : MovedBase E c γ) * u.inv) := by rw [u.val_inv, mul_one]
    _ = z₁ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) * u.inv := by rw [← mul_assoc, hu]
    _ = z₂ * (algebraMap E[X] _ s₁ * algebraMap E[X] _ s₂) * u.inv := by rw [hprod]
    _ = z₂ * ((u : MovedBase E c γ) * u.inv) := by rw [mul_assoc, ← hu]
    _ = z₂ := by rw [u.val_inv, mul_one]

instance instNontrivialMovedBase {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    Nontrivial (MovedBase E c γ) :=
  ⟨⟨0, 1, fun h01 => zero_ne_one (by
    have := congrArg (movedToFrac c γ) h01
    simpa only [map_zero, map_one] using this)⟩⟩

/-- Moved chart coordinate `xc = X ∈ MovedBase E c γ`. -/
def movedXc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : MovedBase E c γ :=
  algebraMap E[X] (MovedBase E c γ) X

/-- Constant embedding `E →+* MovedBase E c γ`. -/
def movedConst {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : E →+* MovedBase E c γ :=
  (algebraMap E[X] (MovedBase E c γ)).comp C

theorem isUnit_movedXc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    IsUnit (movedXc c γ) := by
  have hu : IsUnit (algebraMap E[X] (MovedBase E c γ) (movedDenom c γ)) :=
    IsLocalization.map_units (MovedBase E c γ) ⟨movedDenom c γ, Submonoid.mem_powers _⟩
  unfold movedDenom at hu
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem isUnit_movedWi {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) :
    IsUnit (algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X)) := by
  have hu : IsUnit (algebraMap E[X] (MovedBase E c γ) (movedDenom c γ)) :=
    IsLocalization.map_units (MovedBase E c γ) ⟨movedDenom c γ, Submonoid.mem_powers _⟩
  have hdvd : (1 + C (c - γ i) * X) ∣ movedDenom c γ :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) X
  obtain ⟨q, hq⟩ := hdvd
  have heq : algebraMap E[X] (MovedBase E c γ) (movedDenom c γ) =
      algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) *
      algebraMap E[X] (MovedBase E c γ) q := by
    rw [← map_mul]; exact congrArg (algebraMap E[X] (MovedBase E c γ)) hq
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Inverse `xc⁻¹ ∈ MovedBase E c γ`. -/
def movedXcInv {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : MovedBase E c γ :=
  ((isUnit_movedXc c γ).unit⁻¹ : (MovedBase E c γ)ˣ).val

theorem movedXc_mul_inv {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedXc c γ * movedXcInv c γ = 1 :=
  (congrArg (· * movedXcInv c γ) (isUnit_movedXc c γ).unit_spec.symm).trans
    (isUnit_movedXc c γ).unit.val_inv

/-- Original coordinate `x = c + xc⁻¹ ∈ MovedBase E c γ`. -/
def movedX {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) : MovedBase E c γ :=
  movedConst c γ c + movedXcInv c γ

theorem movedXc_mul_movedX {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedXc c γ * movedX c γ = movedConst c γ c * movedXc c γ + 1 := by
  unfold movedX
  rw [mul_add, movedXc_mul_inv, mul_comm (movedXc c γ)]

/-- Local finite-place parameter `u_i = xc * (1 + (c - γ_i) xc)⁻¹ = (x - γ_i)⁻¹ ∈ MovedBase E c γ`. -/
def movedU {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) : MovedBase E c γ :=
  movedXc c γ * ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val

theorem movedWi_mul_movedU {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) :
    algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) * movedU c γ i = movedXc c γ := by
  unfold movedU
  have hinv : algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) *
      ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val = 1 :=
    (congrArg (· * ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val)
      (isUnit_movedWi c γ i).unit_spec.symm).trans (isUnit_movedWi c γ i).unit.val_inv
  calc
    algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) *
        (movedXc c γ * ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val)
      = (algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) *
          ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val) * movedXc c γ := by ring
    _ = movedXc c γ := by rw [hinv, one_mul]

theorem movedX_sub_mul_movedU {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) :
    (movedX c γ - movedConst c γ (γ i)) * movedU c γ i = 1 := by
  have h1 : (movedX c γ - movedConst c γ (γ i)) * movedXc c γ =
      algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) := by
    unfold movedX movedConst movedXc
    simp only [RingHom.comp_apply, map_add, map_one, map_mul, map_sub]
    calc
      (algebraMap E[X] (MovedBase E c γ) (C c) + movedXcInv c γ -
          algebraMap E[X] (MovedBase E c γ) (C (γ i))) *
          algebraMap E[X] (MovedBase E c γ) X
        = (algebraMap E[X] (MovedBase E c γ) (C c) -
            algebraMap E[X] (MovedBase E c γ) (C (γ i))) *
            algebraMap E[X] (MovedBase E c γ) X +
          movedXc c γ * movedXcInv c γ := by unfold movedXc; ring
      _ = 1 + (algebraMap E[X] (MovedBase E c γ) (C c) -
            algebraMap E[X] (MovedBase E c γ) (C (γ i))) *
            algebraMap E[X] (MovedBase E c γ) X := by rw [movedXc_mul_inv]; ring
  have hinv : algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ i) * X) *
      ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val = 1 :=
    (congrArg (· * ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val)
      (isUnit_movedWi c γ i).unit_spec.symm).trans (isUnit_movedWi c γ i).unit.val_inv
  unfold movedU
  calc
    (movedX c γ - movedConst c γ (γ i)) *
        (movedXc c γ * ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val)
      = ((movedX c γ - movedConst c γ (γ i)) * movedXc c γ) *
          ((isUnit_movedWi c γ i).unit⁻¹ : (MovedBase E c γ)ˣ).val := by ring
    _ = 1 := by rw [h1, hinv]

/-- Injective Möbius embedding `MovedBase E c γ →+* FractionRing E[X]` sending
`movedX ↦ X`, `movedConst e ↦ C e`, and `movedU i ↦ (X - C (γ i))⁻¹`
(directly feeding `ProductTowerDomain.affineProductTower_isDomain`). -/
def movedMobiusToFrac {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    MovedBase E c γ →+* FractionRing E[X] :=
  let K := FractionRing E[X]
  let T : K := algebraMap E[X] K (X - C c)
  have hT_ne : T ≠ 0 := fun h0 =>
    (Polynomial.monic_X_sub_C c).ne_zero (IsFractionRing.injective E[X] K (h0.trans (map_zero _).symm))
  let fK : E[X] →+* K := (Polynomial.aeval T⁻¹).toRingHom
  have hfW_ne : fK (movedDenom c γ) ≠ 0 := by
    unfold movedDenom
    rw [map_mul, map_prod]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    · change Polynomial.aeval T⁻¹ X ≠ 0
      rw [Polynomial.aeval_X]
      exact inv_ne_zero hT_ne
    · change Polynomial.aeval T⁻¹ (1 + C (c - γ i) * X) ≠ 0
      rw [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have hfac : (1 : K) + algebraMap E K (c - γ i) * T⁻¹ =
          algebraMap E[X] K (X - C (γ i)) * T⁻¹ := by
        have hsum : algebraMap E[X] K (X - C (γ i)) = T + algebraMap E K (c - γ i) := by
          dsimp only [T]
          rw [IsScalarTower.algebraMap_apply E E[X] K, Polynomial.algebraMap_eq, ← map_add]
          congr 1
          rw [map_sub]
          ring
        rw [hsum, add_mul, mul_inv_cancel₀ hT_ne]
      rw [hfac]
      have hXγ : algebraMap E[X] K (X - C (γ i)) ≠ 0 := fun h0 =>
        (Polynomial.monic_X_sub_C (γ i)).ne_zero
          (IsFractionRing.injective E[X] K (h0.trans (map_zero _).symm))
      exact mul_ne_zero hXγ (inv_ne_zero hT_ne)
  IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := fK) fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hfW_ne).pow k

theorem movedMobiusToFrac_injective {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    Function.Injective (movedMobiusToFrac c γ) := by
  let K := FractionRing E[X]
  let T : K := algebraMap E[X] K (X - C c)
  have hT_ne : T ≠ 0 := fun h0 =>
    (Polynomial.monic_X_sub_C c).ne_zero (IsFractionRing.injective E[X] K (h0.trans (map_zero _).symm))
  have hfK_inj : Function.Injective ((Polynomial.aeval T⁻¹).toRingHom : E[X] →+* K) := by
    rw [injective_iff_map_eq_zero]
    intro P hP0
    by_contra hPne
    let d := P.natDegree
    have hmul0 : T ^ d * Polynomial.aeval T⁻¹ P = 0 := by
      change T ^ d * ((Polynomial.aeval T⁻¹).toRingHom P) = 0
      rw [hP0, mul_zero]
    let R : E[X] := ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * (X - C c) ^ (d - i)
    have hR_map : algebraMap E[X] K R = T ^ d * Polynomial.aeval T⁻¹ P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      dsimp only [R]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_pow, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K]
      change algebraMap E K (P.coeff i) * T ^ (d - i) =
        T ^ d * (algebraMap E K (P.coeff i) * (T⁻¹) ^ i)
      have hpow : T ^ d = T ^ (d - i) * T ^ i := by rw [← pow_add, Nat.sub_add_cancel hile]
      rw [hpow, inv_pow]
      calc
        algebraMap E K (P.coeff i) * T ^ (d - i)
          = algebraMap E K (P.coeff i) * T ^ (d - i) * (T ^ i * (T ^ i)⁻¹) := by
              rw [mul_inv_cancel₀ (pow_ne_zero i hT_ne), mul_one]
        _ = T ^ (d - i) * T ^ i * (algebraMap E K (P.coeff i) * (T ^ i)⁻¹) := by ring
    rw [hmul0] at hR_map
    have hR0 : R = 0 := IsFractionRing.injective E[X] K (hR_map.trans (map_zero _).symm)
    have heval : R.eval c = P.leadingCoeff := by
      dsimp only [R]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single d]
      · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C, Polynomial.leadingCoeff]
      · intro i hi hid
        have hilt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self,
          zero_pow (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hmem
    have hlc0 : P.leadingCoeff = 0 := by rw [← heval, hR0, eval_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne hlc0
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (movedDenom c γ)) z
  have hr0 : movedMobiusToFrac c γ (algebraMap E[X] (MovedBase E c γ) r) = 0 := by
    rw [← hs, map_mul, hz, zero_mul]
  unfold movedMobiusToFrac at hr0
  dsimp only at hr0
  rw [IsLocalization.lift_eq] at hr0
  have hr_eq : r = 0 := hfK_inj (hr0.trans (map_zero _).symm)
  rw [hr_eq, map_zero] at hs
  obtain ⟨u, hu⟩ := IsLocalization.map_units (MovedBase E c γ) s
  have h1 := congrArg (· * (u⁻¹ : (MovedBase E c γ)ˣ).val) hs
  rw [zero_mul, mul_assoc, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1
  exact h1

theorem movedMobiusToFrac_const {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (e : E) :
    movedMobiusToFrac c γ (movedConst c γ e) = algebraMap E[X] (FractionRing E[X]) (C e) := by
  unfold movedMobiusToFrac movedConst
  dsimp only
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  change Polynomial.aeval _ (C e) = algebraMap E[X] (FractionRing E[X]) (C e)
  rw [Polynomial.aeval_C, IsScalarTower.algebraMap_apply E E[X] (FractionRing E[X]),
    Polynomial.algebraMap_eq]

theorem movedMobiusToFrac_X {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedMobiusToFrac c γ (movedX c γ) = algebraMap E[X] (FractionRing E[X]) X := by
  let K := FractionRing E[X]
  let T : K := algebraMap E[X] K (X - C c)
  have hT_ne : T ≠ 0 := fun h0 =>
    (Polynomial.monic_X_sub_C c).ne_zero (IsFractionRing.injective E[X] K (h0.trans (map_zero _).symm))
  have hxc : movedMobiusToFrac c γ (movedXc c γ) = T⁻¹ := by
    unfold movedMobiusToFrac movedXc
    dsimp only
    rw [IsLocalization.lift_eq]
    exact Polynomial.aeval_X T⁻¹
  have hxcInv : movedMobiusToFrac c γ (movedXcInv c γ) = T := by
    have hmul := congrArg (movedMobiusToFrac c γ) (movedXc_mul_inv c γ)
    rw [map_mul, map_one, hxc] at hmul
    exact mul_left_cancel₀ (inv_ne_zero hT_ne) (hmul.trans (inv_mul_cancel₀ hT_ne).symm)
  unfold movedX
  rw [map_add, movedMobiusToFrac_const, hxcInv]
  dsimp only [T]
  rw [← map_add]
  congr 1; ring

theorem movedMobiusToFrac_U {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) :
    movedMobiusToFrac c γ (movedU c γ i) =
      (algebraMap E[X] (FractionRing E[X]) (X - C (γ i)))⁻¹ := by
  let K := FractionRing E[X]
  have hmul := congrArg (movedMobiusToFrac c γ) (movedX_sub_mul_movedU c γ i)
  rw [map_mul, map_sub, map_one, movedMobiusToFrac_X, movedMobiusToFrac_const, ← map_sub] at hmul
  have hne : algebraMap E[X] K (X - C (γ i)) ≠ 0 := fun h0 =>
    (Polynomial.monic_X_sub_C (γ i)).ne_zero
      (IsFractionRing.injective E[X] K (h0.trans (map_zero _).symm))
  exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

/-! ### 4. Moved-chart evaluation equivalence, `Fintype` instances, and split-Lang sum identity -/

/-- Exact bijection between moved coordinates `{a : E // W_c(a) ≠ 0}` and good points
`{x : E // x ≠ c ∧ ∀ i, x ≠ γ i}` via `a ↦ c + a⁻¹`, `x ↦ (x - c)⁻¹`. -/
def movedGoodCoordEquiv {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    { a : E // (movedDenom c γ).eval a ≠ 0 } ≃ { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i } where
  toFun a :=
    have ha : a.val ≠ 0 ∧ ∀ i : Fin n, 1 + (c - γ i) * a.val ≠ 0 :=
      (movedDenom_eval_ne_zero_iff c γ a.val).mp a.property
    ⟨c + a.val⁻¹, ⟨fun h => inv_ne_zero ha.1 (by linear_combination h), fun i h => by
      have hsub : (c + a.val⁻¹ - γ i) * a.val = 1 + (c - γ i) * a.val := by
        calc
          (c + a.val⁻¹ - γ i) * a.val = a.val⁻¹ * a.val + (c - γ i) * a.val := by ring
          _ = 1 + (c - γ i) * a.val := by rw [inv_mul_cancel₀ ha.1]
      rw [h, sub_self, zero_mul] at hsub
      exact ha.2 i hsub.symm⟩⟩
  invFun x :=
    ⟨(x.val - c)⁻¹, (movedDenom_eval_ne_zero_iff c γ (x.val - c)⁻¹).mpr
      ⟨inv_ne_zero (sub_ne_zero.mpr x.property.1), fun i => by
        have hne_xc : x.val - c ≠ 0 := sub_ne_zero.mpr x.property.1
        have hfac : 1 + (c - γ i) * (x.val - c)⁻¹ = (x.val - γ i) * (x.val - c)⁻¹ := by
          calc
            1 + (c - γ i) * (x.val - c)⁻¹
              = (x.val - c) * (x.val - c)⁻¹ + (c - γ i) * (x.val - c)⁻¹ := by
                  rw [mul_inv_cancel₀ hne_xc]
            _ = (x.val - γ i) * (x.val - c)⁻¹ := by ring
        rw [hfac]
        exact mul_ne_zero (sub_ne_zero.mpr (x.property.2 i)) (inv_ne_zero hne_xc)⟩⟩
  left_inv a := by
    apply Subtype.ext
    have ha0 : a.val ≠ 0 := ((movedDenom_eval_ne_zero_iff c γ a.val).mp a.property).1
    change (c + a.val⁻¹ - c)⁻¹ = a.val
    rw [add_sub_cancel_left, inv_inv]
  right_inv x := by
    apply Subtype.ext
    change c + ((x.val - c)⁻¹)⁻¹ = x.val
    rw [inv_inv]; ring

/-- Concrete evaluation `E`-algebra hom `ev_x : MovedBase E c γ →ₐ[E] E` at a good point
`x ≠ c`, `∀ i, x ≠ γ i`, sending `xc ↦ (x - c)⁻¹`, `x ↦ x`, `u_i ↦ (x - γ i)⁻¹`. -/
def movedBaseEval {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i }) :
    MovedBase E c γ →ₐ[E] E :=
  let a : { a : E // (movedDenom c γ).eval a ≠ 0 } := (movedGoodCoordEquiv c γ).symm x
  let evP : E[X] →+* E := (Polynomial.aeval a.val).toRingHom
  let φ : MovedBase E c γ →+* E :=
    IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := evP) fun ⟨y, hy⟩ => by
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
      rw [map_pow]
      have hne : evP (movedDenom c γ) ≠ 0 := by
        change (movedDenom c γ).eval a.val ≠ 0
        exact a.property
      exact (isUnit_iff_ne_zero.mpr hne).pow k
  { φ with
    commutes' := fun e => by
      rw [IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ), Polynomial.algebraMap_eq]
      exact (IsLocalization.lift_eq (M := Submonoid.powers (movedDenom c γ)) (g := evP) _ (C e)).trans
        (Polynomial.aeval_C a.val e) }

theorem movedBaseEval_xc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i }) :
    movedBaseEval c γ x (movedXc c γ) = (x.val - c)⁻¹ := by
  unfold movedBaseEval movedXc
  change IsLocalization.lift (M := Submonoid.powers (movedDenom c γ))
    (g := (Polynomial.aeval ((movedGoodCoordEquiv c γ).symm x).val).toRingHom) _
    (algebraMap E[X] (MovedBase E c γ) X) = (x.val - c)⁻¹
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X (x.val - c)⁻¹

theorem movedBaseEval_X {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i }) :
    movedBaseEval c γ x (movedX c γ) = x.val := by
  have hne : x.val - c ≠ 0 := sub_ne_zero.mpr x.property.1
  have hmul := congrArg (movedBaseEval c γ x) (movedXc_mul_inv c γ)
  rw [map_mul, map_one, movedBaseEval_xc] at hmul
  have hinv : movedBaseEval c γ x (movedXcInv c γ) = x.val - c :=
    mul_left_cancel₀ (inv_ne_zero hne) (hmul.trans (inv_mul_cancel₀ hne).symm)
  unfold movedX
  rw [map_add, hinv]
  have hc : movedBaseEval c γ x (movedConst c γ c) = c := by
    unfold movedConst
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ)]
    exact (movedBaseEval c γ x).commutes c
  rw [hc]; ring

theorem movedBaseEval_U {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i }) (i : Fin n) :
    movedBaseEval c γ x (movedU c γ i) = (x.val - γ i)⁻¹ := by
  have hmul := congrArg (movedBaseEval c γ x) (movedX_sub_mul_movedU c γ i)
  rw [map_mul, map_sub, map_one, movedBaseEval_X] at hmul
  have hγ : movedBaseEval c γ x (movedConst c γ (γ i)) = γ i := by
    unfold movedConst
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ)]
    exact (movedBaseEval c γ x).commutes (γ i)
  rw [hγ] at hmul
  have hne : x.val - γ i ≠ 0 := sub_ne_zero.mpr (x.property.2 i)
  exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

/-- Exact bijection `(MovedBase E c γ →ₐ[E] E) ≃ { x : E // x ≠ c ∧ ∀ i, x ≠ γ i }`. -/
def movedBaseAlgHomEquiv {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    (MovedBase E c γ →ₐ[E] E) ≃ { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i } :=
  let hW_ne : ∀ ev : MovedBase E c γ →ₐ[E] E, (movedDenom c γ).eval (ev (movedXc c γ)) ≠ 0 :=
    fun ev => by
      have hu : IsUnit (ev (algebraMap E[X] (MovedBase E c γ) (movedDenom c γ))) :=
        (IsLocalization.map_units (MovedBase E c γ) ⟨movedDenom c γ, Submonoid.mem_powers _⟩).map ev.toRingHom
      have hev : ev (algebraMap E[X] (MovedBase E c γ) (movedDenom c γ)) =
          (movedDenom c γ).eval (ev (movedXc c γ)) := by
        have hcomp : ev.toRingHom.comp (algebraMap E[X] (MovedBase E c γ)) =
            (Polynomial.aeval (ev (movedXc c γ))).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro e
            change ev (algebraMap E[X] (MovedBase E c γ) (C e)) =
              Polynomial.aeval (ev (movedXc c γ)) (C e)
            rw [Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ)]
            exact ev.commutes e
          · change ev (movedXc c γ) = Polynomial.aeval (ev (movedXc c γ)) X
            rw [Polynomial.aeval_X]
        exact DFunLike.congr_fun hcomp (movedDenom c γ)
      rw [hev] at hu
      exact hu.ne_zero
  let toF : (MovedBase E c γ →ₐ[E] E) → { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i } :=
    fun ev => movedGoodCoordEquiv c γ ⟨ev (movedXc c γ), hW_ne ev⟩
  { toFun := toF
    invFun := fun x => movedBaseEval c γ x
    left_inv := fun ev => by
      apply AlgHom.toRingHom_injective
      apply localizationAway_ringHom_ext (movedDenom c γ)
      have hcomp : (movedBaseEval c γ (toF ev)).toRingHom.comp (algebraMap E[X] (MovedBase E c γ)) =
          ev.toRingHom.comp (algebraMap E[X] (MovedBase E c γ)) := by
        apply Polynomial.ringHom_ext
        · intro e
          change movedBaseEval c γ (toF ev) (algebraMap E[X] (MovedBase E c γ) (C e)) =
            ev (algebraMap E[X] (MovedBase E c γ) (C e))
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ),
            (movedBaseEval c γ (toF ev)).commutes e, ev.commutes e]
        · change movedBaseEval c γ (toF ev) (movedXc c γ) = ev (movedXc c γ)
          rw [movedBaseEval_xc]
          exact congrArg Subtype.val
            ((movedGoodCoordEquiv c γ).symm_apply_apply ⟨ev (movedXc c γ), hW_ne ev⟩)
      exact fun p => DFunLike.congr_fun hcomp p
    right_inv := fun x => by
      apply Subtype.ext
      have hxc : movedBaseEval c γ x (movedXc c γ) = (x.val - c)⁻¹ := movedBaseEval_xc c γ x
      change c + (movedBaseEval c γ x (movedXc c γ))⁻¹ = x.val
      rw [hxc, inv_inv]; ring }

/-- Concrete moved-chart affine product tower `MovedTowerStage`. -/
def movedTowerStage {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    AffineStage (MovedBase E c (fun i : Fin n => (places i.val).center)) :=
  let γ : Fin n → E := fun i => (places i.val).center
  affineTowerStage q hq (movedX c γ) (movedConst c γ)
    (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n

/-- `E`-algebra structure on the moved-chart tower ring. -/
def movedTowerEAlgebra {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    Algebra E (movedTowerStage (n := n) q hq c ell α_inf β_inf places).Ring :=
  let γ : Fin n → E := fun i => (places i.val).center
  RingHom.toAlgebra ((movedTowerStage (n := n) q hq c ell α_inf β_inf places).baseMap.comp (movedConst c γ))

/-- `E`-algebra homomorphisms from `movedTowerStage.Ring` to `E` using `movedTowerEAlgebra`
explicitly (zero `letI` in declaration signatures). -/
abbrev MovedTowerAlgHom {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) : Type _ :=
  @AlgHom E (movedTowerStage (n := n) q hq c ell α_inf β_inf places).Ring E _ _ _
    (movedTowerEAlgebra (n := n) q hq c ell α_inf β_inf places) _

/-- Concrete evaluation equivalence from ALL `E`-points of `movedTowerStage` to the finite Sigma
sum over good points `x ≠ c`, `∀ i, x ≠ (places i).center` of the product of specialized
`PureWildTower` and `TwistedLangTower` `E`-algebra homomorphisms. -/
def movedTowerPointsEquiv {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    MovedTowerAlgHom (n := n) q hq c ell α_inf β_inf places ≃
      Σ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center },
        (PureWildTower E q hq x.val α_inf β_inf ell →ₐ[E] E) ×
        (∀ i : Fin n, TwistedLangTower E q hq ((x.val - (places i.val).center)⁻¹) (places i.val).c₀
          (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) := by
  let γ : Fin n → E := fun i => (places i.val).center
  letI := movedTowerEAlgebra (n := n) q hq c ell α_inf β_inf places
  let st := movedTowerStage (n := n) q hq c ell α_inf β_inf places
  let uA : ℕ → MovedBase E c γ := fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0
  let fib : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i } → Type _ := fun x =>
    (PureWildTower E q hq x.val α_inf β_inf ell →ₐ[E] E) ×
    (∀ i : Fin n, TwistedLangTower E q hq ((x.val - γ i)⁻¹) (places i.val).c₀
      (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
  let eFib : ∀ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i },
      { ψ : st.Ring →+* E // ψ.comp st.baseMap = (movedBaseEval c γ x).toRingHom } ≃ fib x := fun x => by
    have hxA : (movedBaseEval c γ x).toRingHom (movedX c γ) = x.val := movedBaseEval_X c γ x
    have huA : ∀ i : Fin n, (movedBaseEval c γ x).toRingHom (uA i.val) = (x.val - γ i)⁻¹ := fun i => by
      dsimp only [uA]; rw [dite_eq_left i.isLt]; exact movedBaseEval_U c γ x i
    let eRaw := affineTowerPointsOverEquiv q hq (movedX c γ) (movedConst c γ) uA
      ell α_inf β_inf places (movedBaseEval c γ x).toRingHom
      (fun e => by
        change movedBaseEval c γ x (algebraMap E[X] (MovedBase E c γ) (C e)) = e
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ)]
        exact (movedBaseEval c γ x).commutes e) n
    let eRaw' : { ψ : st.Ring →+* E // ψ.comp st.baseMap = (movedBaseEval c γ x).toRingHom } ≃ fib x :=
      eRaw.trans (Equiv.prodCongr (Equiv.cast (by rw [hxA]))
        (Equiv.piCongrRight fun i => Equiv.cast (by rw [huA i])))
    exact eRaw'
  let eToSigma : (st.Ring →ₐ[E] E) ≃
      Σ ev : (MovedBase E c γ →ₐ[E] E), { ψ : st.Ring →+* E // ψ.comp st.baseMap = ev.toRingHom } :=
    { toFun := fun φ =>
        let ev : MovedBase E c γ →ₐ[E] E :=
          { φ.toRingHom.comp st.baseMap with
            commutes' := fun e => by
              rw [IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ), Polynomial.algebraMap_eq]
              exact φ.commutes e }
        ⟨ev, ⟨φ.toRingHom, rfl⟩⟩
      invFun := fun ⟨ev, ⟨ψ, hψ⟩⟩ =>
        { ψ with
          commutes' := fun e => by
            change (ψ.comp st.baseMap) (movedConst c γ e) = e
            rw [hψ]
            change ev (algebraMap E[X] (MovedBase E c γ) (C e)) = e
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ)]
            exact ev.commutes e }
      left_inv := fun φ => by ext z; rfl
      right_inv := fun ⟨ev, ⟨ψ, hψ⟩⟩ => by
        dsimp only
        have hsigma : ∀ (ev' : MovedBase E c γ →ₐ[E] E) (h : ev' = ev)
            (p : { f : st.Ring →+* E // f.comp st.baseMap = ev'.toRingHom }),
            p.val = ψ →
            (⟨ev', p⟩ : Σ e : MovedBase E c γ →ₐ[E] E,
              { f : st.Ring →+* E // f.comp st.baseMap = e.toRingHom }) =
              ⟨ev, ⟨ψ, hψ⟩⟩ := by
          intro ev' h p hp; subst h; exact congrArg (Sigma.mk ev') (Subtype.ext hp)
        refine hsigma _ ?_ _ rfl
        exact AlgHom.ext fun z => DFunLike.congr_fun hψ z }
  let eReidx :
      (Σ ev : (MovedBase E c γ →ₐ[E] E), { ψ : st.Ring →+* E // ψ.comp st.baseMap = ev.toRingHom }) ≃
      (Σ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ γ i },
        { ψ : st.Ring →+* E // ψ.comp st.baseMap = (movedBaseEval c γ x).toRingHom }) :=
    Equiv.sigmaCongr (movedBaseAlgHomEquiv c γ) fun ev =>
      { toFun := fun ⟨ψ, hψ⟩ => ⟨ψ, hψ.trans (congrArg AlgHom.toRingHom
          ((movedBaseAlgHomEquiv c γ).symm_apply_apply ev).symm)⟩
        invFun := fun ⟨ψ, hψ⟩ => ⟨ψ, hψ.trans (congrArg AlgHom.toRingHom
          ((movedBaseAlgHomEquiv c γ).symm_apply_apply ev))⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  exact (eToSigma.trans eReidx).trans (Equiv.sigmaCongrRight eFib)

theorem movedTowerPointsEquiv_xc {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (φ : MovedTowerAlgHom (n := n) q hq c ell α_inf β_inf places) :
    φ ((movedTowerStage (n := n) q hq c ell α_inf β_inf places).baseMap
        (movedXc c (fun i : Fin n => (places i.val).center))) =
      (((movedTowerPointsEquiv (n := n) q hq c ell α_inf β_inf places φ).1.val) - c)⁻¹ := by
  let γ : Fin n → E := fun i => (places i.val).center
  letI := movedTowerEAlgebra (n := n) q hq c ell α_inf β_inf places
  let ev : MovedBase E c γ →ₐ[E] E :=
    { φ.toRingHom.comp (movedTowerStage (n := n) q hq c ell α_inf β_inf places).baseMap with
      commutes' := fun e => by
        rw [IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ), Polynomial.algebraMap_eq]
        exact φ.commutes e }
  have h1 : (movedTowerPointsEquiv (n := n) q hq c ell α_inf β_inf places φ).1 =
      movedBaseAlgHomEquiv c γ ev := rfl
  rw [h1]
  have h2 := congrArg (fun f : MovedBase E c γ →ₐ[E] E => f (movedXc c γ))
    ((movedBaseAlgHomEquiv c γ).symm_apply_apply ev)
  exact h2.symm.trans (movedBaseEval_xc c γ (movedBaseAlgHomEquiv c γ ev))

/-- Fibre equivalence at any fixed good point `x ≠ c`, `∀ i, x ≠ γ i`. -/
def movedTowerFibreEquiv {E : Type*} [Field E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q) (c : E)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center }) :
    { φ : MovedTowerAlgHom (n := n) q hq c ell α_inf β_inf places //
        φ ((movedTowerStage (n := n) q hq c ell α_inf β_inf places).baseMap
            (movedXc c (fun i : Fin n => (places i.val).center))) =
          (x.val - c)⁻¹ } ≃
      (PureWildTower E q hq x.val α_inf β_inf ell →ₐ[E] E) ×
      (∀ i : Fin n, TwistedLangTower E q hq ((x.val - (places i.val).center)⁻¹) (places i.val).c₀
        (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) := by
  let γ : Fin n → E := fun i => (places i.val).center
  letI := movedTowerEAlgebra (n := n) q hq c ell α_inf β_inf places
  let eAll := movedTowerPointsEquiv (n := n) q hq c ell α_inf β_inf places
  let fib : { y : E // y ≠ c ∧ ∀ i : Fin n, y ≠ γ i } → Type _ := fun y =>
    (PureWildTower E q hq y.val α_inf β_inf ell →ₐ[E] E) ×
    (∀ i : Fin n, TwistedLangTower E q hq ((y.val - γ i)⁻¹) (places i.val).c₀
      (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
  have hiff : ∀ φ : MovedTowerAlgHom (n := n) q hq c ell α_inf β_inf places,
      φ ((movedTowerStage (n := n) q hq c ell α_inf β_inf places).baseMap (movedXc c γ)) = (x.val - c)⁻¹ ↔
        (eAll φ).1 = x := by
    intro φ
    rw [movedTowerPointsEquiv_xc]
    change ((eAll φ).1.val - c)⁻¹ = (x.val - c)⁻¹ ↔ (eAll φ).1 = x
    constructor
    · intro h
      apply Subtype.ext
      have h1 := congrArg Inv.inv h
      rw [inv_inv, inv_inv] at h1
      linear_combination h1
    · intro h; rw [h]
  refine
    { toFun := fun ⟨φ, hφ⟩ =>
        cast (congrArg fib ((hiff φ).mp hφ)) (eAll φ).2
      invFun := fun v =>
        ⟨eAll.symm ⟨x, v⟩, (hiff _).mpr (by rw [eAll.apply_symm_apply])⟩
      left_inv := fun ⟨φ, hφ⟩ => by
        apply Subtype.ext
        have hEq : (⟨x, cast (congrArg fib ((hiff φ).mp hφ)) (eAll φ).2⟩ : Sigma fib) = eAll φ := by
          refine Sigma.ext ((hiff φ).mp hφ).symm ?_
          exact cast_heq _ _
        change eAll.symm (⟨x, cast (congrArg fib ((hiff φ).mp hφ)) (eAll φ).2⟩ : Sigma fib) = φ
        rw [hEq, eAll.symm_apply_apply]
      right_inv := fun v => by
        have hEq : eAll (eAll.symm ⟨x, v⟩) = ⟨x, v⟩ := eAll.apply_symm_apply ⟨x, v⟩
        have hheq : HEq (cast (congrArg fib ((hiff (eAll.symm ⟨x, v⟩)).mp
            ((hiff _).mpr (by rw [hEq])))) (eAll (eAll.symm ⟨x, v⟩)).2) v := by
          refine (cast_heq _ _).trans ?_
          rw [hEq]
        exact eq_of_heq hheq }

/-- Derived `Fintype` instance on `PureWildTower E ... →ₐ[E] E`. -/
def instFintypePureWildAlgHom {E : Type*} [Field E] [Fintype E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (ell : ℕ) :
    Fintype (PureWildTower E q hq u α β ell →ₐ[E] E) :=
  Fintype.ofEquiv {y : Fin ell → E // ValidWildSeq q u α β ell y}
    (pureWildAlgHomEquiv q hq u α β ell).symm

/-- Derived `Fintype` instance on `TwistedLangTower E ... →ₐ[E] E`. -/
def instFintypeTwistedLangAlgHom {E : Type*} [Field E] [Fintype E] (q : ℕ) (hq : 2 ≤ q)
    (u c₀ : E) (α β : ℕ → E) (m : ℕ) :
    Fintype (TwistedLangTower E q hq u c₀ α β m →ₐ[E] E) :=
  Fintype.ofEquiv
    ({ζ : E // ζ ^ (q - 1) = -c₀ * u} × {y : Fin m → E // ValidWildSeq q u α β m y})
    (twistedLangAlgHomEquiv q hq u c₀ α β m).symm

/-- Derived `Fintype` instance on `MovedTowerStage.Ring →ₐ[E] E` (`Pts` for `rationalPointCount_le`). -/
def instFintypeMovedTowerAlgHom {E : Type*} [Field E] [Fintype E] {n : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    Fintype (MovedTowerAlgHom (n := n) q hq c ell α_inf β_inf places) := by
  letI := movedTowerEAlgebra (n := n) q hq c ell α_inf β_inf places
  letI : ∀ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center },
      Fintype (PureWildTower E q hq x.val α_inf β_inf ell →ₐ[E] E) :=
    fun x => instFintypePureWildAlgHom q hq x.val α_inf β_inf ell
  letI : ∀ (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center }) (i : Fin n),
      Fintype (TwistedLangTower E q hq ((x.val - (places i.val).center)⁻¹) (places i.val).c₀
        (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) :=
    fun x i => instFintypeTwistedLangAlgHom q hq ((x.val - (places i.val).center)⁻¹)
      (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth
  exact Fintype.ofEquiv _ (movedTowerPointsEquiv (n := n) q hq c ell α_inf β_inf places).symm

/-- Construct `PlaceSpec E` sequence from split centers `γ : Fin n → E`, depths `m : Fin n → ℕ`,
and twists `cFin : ∀ i : Fin n, (Truncated E (m i))ˣ`. -/
def placeSpecOfTwists {E : Type*} [Field E] [Fintype E] {n : ℕ}
    (γ : Fin n → E) (m : Fin n → ℕ) (cFin : ∀ i : Fin n, (Truncated E (m i))ˣ) :
    ℕ → PlaceSpec E := fun k =>
  if hk : k < n then
    let i : Fin n := ⟨k, hk⟩
    { center := γ i
      c₀ := constant E (m i) (cFin i).val
      hc₀ := ((cFin i).isUnit.map (constant E (m i))).ne_zero
      α := fun j => truncCoeff (m i) (truncUnitEquiv E (m i) (cFin i)⁻¹).2.val.val j
      β := fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cFin i)⁻¹).2.val.val (s + 1)
      depth := m i }
  else
    { center := 0, c₀ := 1, hc₀ := one_ne_zero, α := fun _ => 0, β := fun _ => 0, depth := 0 }

/-- Split Lang fibre count at a good point `x : E` (`∀ i : Fin n, x ≠ γ i`). -/
def splitLangCount {E : Type*} [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p]
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (c : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (x : E) (hx : ∀ i : Fin n, x ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)] : ℕ :=
  ((Finset.univ : Finset ((∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)).filter
    (fun Y =>
      (∀ i : Fin n, frobTruncUnits E p f (m i) (Y.1 i) * (Y.1 i)⁻¹ =
        truncLinUnit (m i) (hx i) * (c.1 i)⁻¹) ∧
      frobTopEndo E p f ell Y.2 * Y.2⁻¹ =
        topClass E ell (X - C x) (monic_X_sub_C x) * c.2⁻¹)).card

theorem splitLangCount_eq_prod_algHom {E : Type*} [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (x : E) (hx : ∀ i : Fin n, x ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    [Fintype (PureWildTower E (p ^ f) hq x
      (fun k => truncCoeff ell cTwist.2⁻¹.val.val k)
      (fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)) ell →ₐ[E] E)]
    [∀ i : Fin n, Fintype (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
      (constant E (m i) (cTwist.1 i).val)
      (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
      (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1))
      (m i) →ₐ[E] E)] :
    splitLangCount p f γ m ell cTwist x hx =
      Fintype.card (PureWildTower E (p ^ f) hq x
        (fun k => truncCoeff ell cTwist.2⁻¹.val.val k)
        (fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)) ell →ₐ[E] E) *
      ∏ i : Fin n, Fintype.card (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1))
        (m i) →ₐ[E] E) := by
  have hcard := card_productLang_eq_prod_algHom E p f hq γ m ell x hx cTwist
  refine Eq.trans ?_ hcard
  unfold splitLangCount
  exact congrArg Finset.card (Finset.ext fun Y => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and])

/-- **Main Moved-Chart Split-Lang Sum Identity (`sum_splitLang_eq_movedPts_add_excluded`)**:
summing `splitLangCount` over ALL good `x ∈ E` (`∀ i : Fin n, x ≠ γ i`) equals the cardinality
of the concrete `E`-point set `Finset.univ : Finset (MovedTowerRing →ₐ[E] E)` (fed directly to
`rationalPointCount_le`) plus the single excluded fibre at `x = c` (when `∀ i, c ≠ γ i`). -/
theorem sum_splitLang_eq_movedPts_add_excluded {E : Type*} [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (c : E) (hc : ∀ i : Fin n, c ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)] :
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    let places := placeSpecOfTwists γ m cTwist.1
    (∑ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property) =
      (@Finset.univ (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
        (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)).card +
      splitLangCount p f γ m ell cTwist c hc := by
  intro α_inf β_inf places
  letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
  letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
  have hplaces_center : (fun i : Fin n => (places i.val).center) = γ := by
    funext i; dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  letI : ∀ x : { x : E // ∀ i : Fin n, x ≠ γ i },
      Fintype (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E) :=
    fun x => instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell
  letI : ∀ (x : { x : E // ∀ i : Fin n, x ≠ γ i }) (i : Fin n),
      Fintype (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹) (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
    fun x i => instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - γ i)⁻¹) _ _ _ (m i)
  let cSub : { x : E // ∀ i : Fin n, x ≠ γ i } := ⟨c, hc⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cSub), add_comm]
  congr 1
  -- Identify Finset.univ.erase cSub with { x : E // x ≠ c ∧ ∀ i, x ≠ γ i }
  let eIdx : { y : { x : E // ∀ i : Fin n, x ≠ γ i } // y ≠ cSub } ≃
      { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center } :=
    { toFun := fun ⟨y, hy⟩ => ⟨y.val, ⟨fun h => hy (Subtype.ext h), fun i => by
        rw [show (places i.val).center = γ i by dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]]
        exact y.property i⟩⟩
      invFun := fun x => ⟨⟨x.val, fun i => by
        have h := x.property.2 i
        rwa [show (places i.val).center = γ i by dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]] at h⟩,
        fun h => x.property.1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hpts_card :
      (@Finset.univ (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
        (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)).card =
        ∑ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center },
          @Fintype.card (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E)
            (instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell) *
          ∏ i : Fin n,
            @Fintype.card (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
              (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
              (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) := by
    change @Fintype.card (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
      (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places) = _
    letI : ∀ x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center },
        Fintype (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E) :=
      fun x => instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell
    letI : ∀ (x : { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center }) (i : Fin n),
        Fintype (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) :=
      fun x i => instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _
    rw [Fintype.card_congr (movedTowerPointsEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_prod, Fintype.card_pi]
  rw [hpts_card, ← Finset.sum_coe_sort (Finset.univ.erase cSub)]
  let eErase : ↥(Finset.univ.erase cSub) ≃
      { x : E // x ≠ c ∧ ∀ i : Fin n, x ≠ (places i.val).center } :=
    { toFun := fun y => eIdx ⟨y.val, (Finset.mem_erase.mp y.property).1⟩
      invFun := fun x =>
        ⟨(eIdx.symm x).val, Finset.mem_erase.mpr ⟨(eIdx.symm x).property, Finset.mem_univ _⟩⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        change (eIdx.symm (eIdx ⟨y, (Finset.mem_erase.mp hy).1⟩)).val = y
        rw [eIdx.symm_apply_apply]
      right_inv := fun x => eIdx.apply_symm_apply x }
  refine Fintype.sum_equiv eErase _ _ fun ⟨y, hy⟩ => ?_
  change splitLangCount p f γ m ell cTwist y.val y.property = _
  rw [splitLangCount_eq_prod_algHom p f hq γ m ell cTwist y.val y.property]
  refine congrArg₂ (· * ·) (Fintype.card_congr (Equiv.refl _)) (Finset.prod_congr rfl fun i _ => ?_)
  have hpi : places i.val =
      { center := γ i
        c₀ := constant E (m i) (cTwist.1 i).val
        hc₀ := ((cTwist.1 i).isUnit.map (constant E (m i))).ne_zero
        α := fun j => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val j
        β := fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)
        depth := m i } := by
    dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  have hy_eq : (eErase ⟨y, hy⟩).val = y.val := rfl
  exact @Fintype.card_congr _ _
    (instFintypeTwistedLangAlgHom (p ^ f) hq ((y.val - γ i)⁻¹) _ _ _ (m i))
    (instFintypeTwistedLangAlgHom (p ^ f) hq (((eErase ⟨y, hy⟩).val - (places i.val).center)⁻¹)
      (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth)
    (Equiv.cast (by rw [hy_eq, hpi]))

/-! ### 5. Exact fibre cardinality via `F`-torsor action (`PointBoundData.fibre` and excluded-fibre bound) -/

theorem frobFixed_surj {F E : Type*} [Field F] [Fintype F] [Field E]
    (ι : F →+* E) (q : ℕ) (hq : Fintype.card F = q) (hfix : ∀ a : F, (ι a) ^ q = ι a) :
    ∀ y : E, y ^ q = y → ∃ a : F, ι a = y := by
  have hq_pos : 1 ≤ q := by rw [← hq]; exact Fintype.card_pos
  have hq_ne : q ≠ 0 := by omega
  have hinj : Function.Injective ι := ι.injective
  intro y hy
  by_contra hnot
  let P : E[X] := X ^ q - X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero] at hdeg
    by_cases hq1 : q = 1
    · have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    · have hlt : (X : E[X]).natDegree < (X ^ q : E[X]).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow] at hdeg
      omega
  have hP_deg : P.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_X]; omega
  let S : Finset E := insert y (Finset.univ.image ι)
  have hy_not_mem : y ∉ Finset.univ.image ι := by
    intro hmem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    exact hnot ⟨a, ha⟩
  have hS_card : S.card = q + 1 := by
    rw [Finset.card_insert_of_notMem hy_not_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, hq]
  have hS_roots : ∀ z ∈ S, P.IsRoot z := by
    intro z hz
    rw [Polynomial.IsRoot.def]
    dsimp only [P]
    rw [eval_sub, eval_pow, eval_X]
    rcases Finset.mem_insert.mp hz with rfl | hmem
    · exact sub_eq_zero.mpr hy
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
      exact sub_eq_zero.mpr (hfix a)
  have hle : S.card ≤ P.natDegree := by
    calc
      S.card ≤ P.roots.toFinset.card := Finset.card_le_card fun z hz =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hS_roots z hz))
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

def frobFixed_equiv_subfield {F E : Type*} [Field F] [Fintype F] [Field E]
    (ι : F →+* E) (q : ℕ) (hq : Fintype.card F = q) (hfix : ∀ a : F, (ι a) ^ q = ι a) :
    { y : E // y ^ q = y } ≃ F where
  toFun y := Classical.choose (frobFixed_surj ι q hq hfix y.val y.property)
  invFun a := ⟨ι a, hfix a⟩
  left_inv y := Subtype.ext (Classical.choose_spec (frobFixed_surj ι q hq hfix y.val y.property))
  right_inv a := ι.injective (Classical.choose_spec (frobFixed_surj ι q hq hfix (ι a) (hfix a)))

private theorem frobFixed_equiv_subfield_symm_val {F E : Type*} [Field F] [Fintype F] [Field E]
    (ι : F →+* E) (q : ℕ) (hq : Fintype.card F = q) (hfix : ∀ a : F, (ι a) ^ q = ι a) (a : F) :
    ((frobFixed_equiv_subfield ι q hq hfix).symm a).val = ι a := rfl

private theorem frobFixed_equiv_subfield_spec {F E : Type*} [Field F] [Fintype F] [Field E]
    (ι : F →+* E) (q : ℕ) (hq : Fintype.card F = q) (hfix : ∀ a : F, (ι a) ^ q = ι a)
    (y : { y : E // y ^ q = y }) :
    ι (frobFixed_equiv_subfield ι q hq hfix y) = y.val :=
  Classical.choose_spec (frobFixed_surj ι q hq hfix y.val y.property)

private theorem frobFixed_equiv_subfield_apply_ι {F E : Type*} [Field F] [Fintype F] [Field E]
    (ι : F →+* E) (q : ℕ) (hq : Fintype.card F = q) (hfix : ∀ a : F, (ι a) ^ q = ι a)
    (a : F) (ha : (ι a) ^ q = ι a) :
    frobFixed_equiv_subfield ι q hq hfix ⟨ι a, ha⟩ = a :=
  ι.injective (frobFixed_equiv_subfield_spec ι q hq hfix ⟨ι a, ha⟩)

private theorem truncCoeff_frob {E : Type*} [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime]
    [CharP E p] (m : ℕ) (z : Truncated E m) {k : ℕ} (hk : k ≤ m) :
    truncCoeff m (frobTruncRing E p f m z) k = (truncCoeff m z k) ^ (p ^ f) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  change truncCoeff m (truncMk E m (P.map (frobPowHom E p f 1))) k = _
  rw [truncCoeff_mk m _ hk, truncCoeff_mk m _ hk, Polynomial.coeff_map, frobPowHom_apply, pow_one]

/-- Fixed points of `frobTopEndo E p f ell` biject with `Fin ell → F`. -/
def frobTopFixedEquiv {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι : F →+* E)
    (hq : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a) (ell : ℕ) :
    { Z : Top E ell // frobTopEndo E p f ell Z = Z } ≃ (Fin ell → F) :=
  let eF := frobFixed_equiv_subfield ι (p ^ f) hq hfix
  { toFun := fun ⟨Z, hZ⟩ i =>
      eF ⟨truncCoeff ell Z.val.val (i.val + 1), by
        have h1 := congrArg (fun u : Top E ell => truncCoeff ell u.val.val (i.val + 1)) hZ
        change truncCoeff ell (frobTruncRing E p f ell Z.val.val) (i.val + 1) = _ at h1
        rwa [truncCoeff_frob p f ell Z.val.val (by have := i.isLt; omega)] at h1⟩
    invFun := fun v =>
      let a : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ ell then ι (v ⟨k - 1, by omega⟩) else 1
      let Z : Top E ell := topOfPoly ell (truncPoly ell a) (by
        rw [coeff_truncPoly, ite_eq_left (Nat.zero_le _)]; dsimp only [a]; rw [dite_eq_right (by omega)])
      ⟨Z, by
        apply Subtype.ext; apply Units.ext
        change frobTruncRing E p f ell (truncMk E ell (truncPoly ell a)) =
          truncMk E ell (truncPoly ell a)
        change truncMk E ell ((truncPoly ell a).map (frobPowHom E p f 1)) =
          truncMk E ell (truncPoly ell a)
        rw [truncMk_eq_iff_coeffs]
        intro k hk
        rw [Polynomial.coeff_map, frobPowHom_apply, pow_one, coeff_truncPoly, ite_eq_left hk]
        dsimp only [a]
        by_cases hk1 : 1 ≤ k
        · rw [dite_eq_left ⟨hk1, hk⟩]; exact hfix _
        · rw [dite_eq_right (by omega), one_pow]⟩
    left_inv := fun ⟨Z, hZ⟩ => by
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      dsimp only
      rw [topOfPoly_val]
      conv_rhs => rw [← truncMk_truncPoly_coeffs ell Z.val.val]
      rw [truncMk_eq_iff_coeffs]
      intro k hk
      rw [coeff_truncPoly, ite_eq_left hk, coeff_truncPoly, ite_eq_left hk]
      by_cases hk0 : k = 0
      · subst hk0; rw [dite_eq_right (by omega), truncCoeff_zero]
        exact (congrArg Units.val Z.property).symm
      · rw [dite_eq_left ⟨by omega, hk⟩]
        have hkeq : k - 1 + 1 = k := by omega
        have hfix_k : (truncCoeff ell Z.val.val (k - 1 + 1)) ^ (p ^ f) =
            truncCoeff ell Z.val.val (k - 1 + 1) := by
          have h1 := congrArg (fun u : Top E ell => truncCoeff ell u.val.val (k - 1 + 1)) hZ
          change truncCoeff ell (frobTruncRing E p f ell Z.val.val) (k - 1 + 1) = _ at h1
          rwa [truncCoeff_frob p f ell Z.val.val (by omega)] at h1
        have hleft : ι (eF ⟨truncCoeff ell Z.val.val (k - 1 + 1), hfix_k⟩) =
            truncCoeff ell Z.val.val (k - 1 + 1) :=
          frobFixed_equiv_subfield_spec ι (p ^ f) hq hfix ⟨truncCoeff ell Z.val.val (k - 1 + 1), hfix_k⟩
        exact hleft.trans (congrArg (truncCoeff ell Z.val.val) hkeq)
    right_inv := fun v => by
      funext i
      dsimp only
      apply eF.symm.injective
      rw [eF.symm_apply_apply]
      apply Subtype.ext
      dsimp only [eF]
      rw [frobFixed_equiv_subfield_symm_val, topOfPoly_val, truncCoeff_mk ell _ (by have := i.isLt; omega),
        coeff_truncPoly, ite_eq_left (by have := i.isLt; omega),
        dite_eq_left ⟨by omega, by have := i.isLt; omega⟩]
      exact congrArg (fun j => ι (v j)) (Fin.ext (Nat.add_sub_cancel i.val 1)) }

/-- Fixed points of `frobTruncUnits E p f m` biject with `Fˣ × (Fin m → F)`. -/
def frobTruncUnitsFixedEquiv {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι : F →+* E)
    (hq : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a) (m : ℕ) :
    { Z : (Truncated E m)ˣ // frobTruncUnits E p f m Z = Z } ≃ Fˣ × (Fin m → F) :=
  let eF := frobFixed_equiv_subfield ι (p ^ f) hq hfix
  let eUnit : { u : Eˣ // u ^ (p ^ f) = u } ≃ Fˣ :=
    { toFun := fun ⟨u, hu⟩ =>
        Units.mk0 (eF ⟨u.val, congrArg Units.val hu⟩) (fun h0 => by
          have h1 : ι (eF ⟨u.val, congrArg Units.val hu⟩) = u.val :=
            frobFixed_equiv_subfield_spec ι (p ^ f) hq hfix ⟨u.val, congrArg Units.val hu⟩
          rw [h0, map_zero] at h1
          exact u.ne_zero h1.symm)
      invFun := fun a =>
        ⟨Units.mk0 (ι a.val) (fun h0 => a.ne_zero (ι.injective (h0.trans (map_zero ι).symm))),
         Units.ext (by change (ι a.val) ^ (p ^ f) = ι a.val; exact hfix a.val)⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext; apply Units.ext
        dsimp only
        exact frobFixed_equiv_subfield_spec ι (p ^ f) hq hfix ⟨u.val, congrArg Units.val hu⟩
      right_inv := fun a => by
        apply Units.ext
        dsimp only
        exact frobFixed_equiv_subfield_apply_ι ι (p ^ f) hq hfix a.val _ }
  let eTop := frobTopFixedEquiv p f ι hq hfix m
  let eSplit : { Z : (Truncated E m)ˣ // frobTruncUnits E p f m Z = Z } ≃
      { u : Eˣ // u ^ (p ^ f) = u } × { t : Top E m // frobTopEndo E p f m t = t } :=
    { toFun := fun ⟨Z, hZ⟩ =>
        (⟨(truncUnitEquiv E m Z).1, by
            have hpair := congrArg (truncUnitEquiv E m) hZ
            rw [truncUnitEquiv_frob, Prod.ext_iff] at hpair
            exact hpair.1⟩,
         ⟨(truncUnitEquiv E m Z).2, by
            have hpair := congrArg (truncUnitEquiv E m) hZ
            rw [truncUnitEquiv_frob, Prod.ext_iff] at hpair
            exact hpair.2⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨t, ht⟩⟩ =>
        ⟨(truncUnitEquiv E m).symm (u, t), by
          apply (truncUnitEquiv E m).injective
          rw [truncUnitEquiv_frob, (truncUnitEquiv E m).apply_symm_apply]
          exact Prod.ext hu ht⟩
      left_inv := fun ⟨Z, hZ⟩ => Subtype.ext ((truncUnitEquiv E m).symm_apply_apply Z)
      right_inv := fun ⟨⟨u, hu⟩, ⟨t, ht⟩⟩ => by
        apply Prod.ext <;>
          · apply Subtype.ext
            dsimp only
            rw [(truncUnitEquiv E m).apply_symm_apply] }
  eSplit.trans (Equiv.prodCongr eUnit eTop)

/-- Torsor bijection for any group endomorphism `σ : G →* G`: a nonempty fibre of `g ↦ σ(g) * g⁻¹`
bijects with `ker (g ↦ σ(g) * g⁻¹) = { z // σ(z) = z }`. -/
def langFibreEquivFixed {G : Type*} [CommGroup G] (σ : G →* G) (t : G)
    (g₀ : G) (hg₀ : σ g₀ * g₀⁻¹ = t) :
    { g : G // σ g * g⁻¹ = t } ≃ { z : G // σ z = z } where
  toFun g := ⟨g.val * g₀⁻¹, by
    rw [map_mul, map_inv]
    have h1 : σ g.val * (σ g₀)⁻¹ = g.val * g₀⁻¹ := by
      have heq : σ g.val * g.val⁻¹ = σ g₀ * g₀⁻¹ := g.property.trans hg₀.symm
      calc
        σ g.val * (σ g₀)⁻¹
          = (σ g.val * g.val⁻¹) * g.val * (σ g₀)⁻¹ := by
              rw [mul_assoc (σ g.val) g.val⁻¹ g.val, inv_mul_cancel, mul_one]
        _ = (σ g₀ * g₀⁻¹) * g.val * (σ g₀)⁻¹ := by rw [heq]
        _ = g.val * g₀⁻¹ := by
            rw [mul_comm (σ g₀) g₀⁻¹, mul_assoc, mul_comm g.val (σ g₀)⁻¹, ← mul_assoc,
              mul_assoc g₀⁻¹ (σ g₀) (σ g₀)⁻¹, mul_inv_cancel, mul_one, mul_comm]
    exact h1⟩
  invFun z := ⟨z.val * g₀, by
    rw [map_mul, z.property, mul_inv]
    calc
      z.val * σ g₀ * (z.val⁻¹ * g₀⁻¹)
        = σ g₀ * (z.val * z.val⁻¹ * g₀⁻¹) := by
            rw [mul_comm z.val (σ g₀), mul_assoc (σ g₀) z.val, ← mul_assoc z.val z.val⁻¹ g₀⁻¹]
      _ = σ g₀ * g₀⁻¹ := by rw [mul_inv_cancel, one_mul]
      _ = t := hg₀⟩
  left_inv g := Subtype.ext (by change g.val * g₀⁻¹ * g₀ = g.val; rw [mul_assoc, inv_mul_cancel, mul_one])
  right_inv z := Subtype.ext (by change z.val * g₀ * g₀⁻¹ = z.val; rw [mul_assoc, mul_inv_cancel, mul_one])

theorem card_pureWildLang_of_nonempty {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ι : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a)
    (ell : ℕ) (x : E) (c : Top E ell)
    (hne : Nonempty (PureWildTower E (p ^ f) hq x
      (fun k => truncCoeff ell c⁻¹.val.val k)
      (fun s => truncCoeff ell c⁻¹.val.val (s + 1)) ell →ₐ[E] E)) :
    @Fintype.card (PureWildTower E (p ^ f) hq x
      (fun k => truncCoeff ell c⁻¹.val.val k)
      (fun s => truncCoeff ell c⁻¹.val.val (s + 1)) ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq x _ _ ell) = (p ^ f) ^ ell := by
  let eL := pureWildLangEquiv E p f hq ell x c
  obtain ⟨φ₀⟩ := hne
  let g₀ := eL.symm φ₀
  let eFix := (eL.symm.trans (langFibreEquivFixed (frobTopEndo E p f ell) _ g₀.val g₀.property)).trans
    (frobTopFixedEquiv p f ι hcardF hfix ell)
  letI := instFintypePureWildAlgHom (p ^ f) hq x
    (fun k => truncCoeff ell c⁻¹.val.val k) (fun s => truncCoeff ell c⁻¹.val.val (s + 1)) ell
  rw [Fintype.card_congr eFix, Fintype.card_fun, Fintype.card_fin, hcardF]

theorem card_twistedLang_of_nonempty {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ι : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a)
    (m : ℕ) {x γ : E} (hx : x ≠ γ) (c : (Truncated E m)ˣ)
    (hne : Nonempty (TwistedLangTower E (p ^ f) hq ((x - γ)⁻¹) (constant E m c.val)
      (fun k => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val k)
      (fun s => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val (s + 1)) m →ₐ[E] E)) :
    @Fintype.card (TwistedLangTower E (p ^ f) hq ((x - γ)⁻¹) (constant E m c.val)
      (fun k => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val k)
      (fun s => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val (s + 1)) m →ₐ[E] E)
      (instFintypeTwistedLangAlgHom (p ^ f) hq ((x - γ)⁻¹) _ _ _ m) =
      (p ^ f - 1) * (p ^ f) ^ m := by
  let eL := twistedLangEquiv E p f hq m hx c
  obtain ⟨φ₀⟩ := hne
  let g₀ := eL.symm φ₀
  let eFix := (eL.symm.trans (langFibreEquivFixed (frobTruncUnits E p f m) _ g₀.val g₀.property)).trans
    (frobTruncUnitsFixedEquiv p f ι hcardF hfix m)
  letI := instFintypeTwistedLangAlgHom (p ^ f) hq ((x - γ)⁻¹) (constant E m c.val)
    (fun k => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val k)
    (fun s => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val (s + 1)) m
  rw [Fintype.card_congr eFix, Fintype.card_prod, Fintype.card_units, Fintype.card_fun,
    Fintype.card_fin, hcardF]

/-- **Exact `PointBoundData.fibre` theorem**: for every `E`-point `φ` of the moved-chart product tower
over a finite extension `ι : F →+* E` (`|F| = p^f`), the fibre `{ψ // ψ xc = φ xc}` has exact
cardinality `affineTowerDeg (p ^ f) ell places n = (p^f)^ell * ∏ i, (p^f - 1) * (p^f)^(m i)`. -/
theorem card_movedFibre_eq_mTot {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ι : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell) (c : E) :
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    let places := placeSpecOfTwists γ m cTwist.1
    ∀ φ : MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places,
      ((@Finset.univ (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
          (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)).filter
        (fun ψ => ψ ((movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).baseMap
          (movedXc c (fun i : Fin n => (places i.val).center))) =
          φ ((movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).baseMap
            (movedXc c (fun i : Fin n => (places i.val).center))))).card =
        affineTowerDeg (p ^ f) ell places n := by
  intro α_inf β_inf places φ
  letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
  letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
  let x := (movedTowerPointsEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places φ).1
  have hφ_xc : φ ((movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).baseMap
      (movedXc c (fun i : Fin n => (places i.val).center))) = (x.val - c)⁻¹ :=
    movedTowerPointsEquiv_xc (n := n) (p ^ f) hq c ell α_inf β_inf places φ
  rw [hφ_xc, ← Fintype.card_subtype]
  let eF := movedTowerFibreEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places x
  letI : Fintype (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E) :=
    instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell
  letI : ∀ i : Fin n, Fintype (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
      (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E) :=
    fun i => instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _
  rw [Fintype.card_congr eF, Fintype.card_prod, Fintype.card_pi]
  have hpair := eF ⟨φ, hφ_xc⟩
  unfold affineTowerDeg
  refine congrArg₂ (· * ·) ?_ ?_
  · exact card_pureWildLang_of_nonempty p f hq ι hcardF hfix ell x.val cTwist.2 ⟨hpair.1⟩
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hpi : places i.val =
        { center := γ i
          c₀ := constant E (m i) (cTwist.1 i).val
          hc₀ := ((cTwist.1 i).isUnit.map (constant E (m i))).ne_zero
          α := fun j => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val j
          β := fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)
          depth := m i } := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    have hxγ : x.val ≠ γ i := by
      have h := x.property.2 i
      rwa [show (places i.val).center = γ i by rw [hpi]] at h
    have hne_i : Nonempty (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
      ⟨cast (by rw [hpi]) (hpair.2 i)⟩
    have hcard_i := card_twistedLang_of_nonempty p f hq ι hcardF hfix (m i) hxγ (cTwist.1 i) hne_i
    have hcard_eq :
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹)
          (constant E (m i) (cTwist.1 i).val)
          (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
          (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - γ i)⁻¹) _ _ _ (m i)) :=
      @Fintype.card_congr _ _
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
        (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - γ i)⁻¹) _ _ _ (m i))
        (Equiv.cast (by rw [hpi]))
    have hdepth : (places i.val).depth = m i := by rw [hpi]
    exact (hcard_eq.trans hcard_i).trans (congrArg (fun d => (p ^ f - 1) * (p ^ f) ^ d) hdepth.symm)

/-- Uniform upper bound on any single fibre `splitLangCount c ≤ mTot` (bounds the excluded `x = c` fibre). -/
theorem splitLangCount_le_mTot {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ι : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (x : E) (hx : ∀ i : Fin n, x ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)] :
    splitLangCount p f γ m ell cTwist x hx ≤
      affineTowerDeg (p ^ f) ell (placeSpecOfTwists γ m cTwist.1) n := by
  let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
  let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
  letI : Fintype (PureWildTower E (p ^ f) hq x α_inf β_inf ell →ₐ[E] E) :=
    instFintypePureWildAlgHom (p ^ f) hq x α_inf β_inf ell
  letI : ∀ i : Fin n, Fintype (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
      (constant E (m i) (cTwist.1 i).val)
      (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
      (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
    fun i => instFintypeTwistedLangAlgHom (p ^ f) hq ((x - γ i)⁻¹) _ _ _ (m i)
  rw [splitLangCount_eq_prod_algHom p f hq γ m ell cTwist x hx]
  unfold affineTowerDeg
  refine Nat.mul_le_mul ?_ (Finset.prod_le_prod fun i _ => ?_)
  · by_cases hne : Nonempty (PureWildTower E (p ^ f) hq x α_inf β_inf ell →ₐ[E] E)
    · exact le_of_eq (card_pureWildLang_of_nonempty p f hq ι hcardF hfix ell x cTwist.2 hne)
    · haveI : IsEmpty (PureWildTower E (p ^ f) hq x α_inf β_inf ell →ₐ[E] E) :=
        not_nonempty_iff.mp hne
      rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  · have hdepth : (placeSpecOfTwists γ m cTwist.1 i.val).depth = m i := by
      dsimp only [placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    rw [hdepth]
    by_cases hne : Nonempty (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)
    · exact le_of_eq (card_twistedLang_of_nonempty p f hq ι hcardF hfix (m i) (hx i) (cTwist.1 i) hne)
    · haveI : IsEmpty (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
        not_nonempty_iff.mp hne
      rw [Fintype.card_eq_zero]; exact Nat.zero_le _

end
end HayesCharacters.TowerPoints

#print axioms HayesCharacters.TowerPoints.affineTowerBasis
#print axioms HayesCharacters.TowerPoints.affineTowerPointsOverEquiv
#print axioms HayesCharacters.TowerPoints.movedToFrac_injective
#print axioms HayesCharacters.TowerPoints.movedMobiusToFrac_injective
#print axioms HayesCharacters.TowerPoints.movedBaseAlgHomEquiv
#print axioms HayesCharacters.TowerPoints.movedTowerPointsEquiv
#print axioms HayesCharacters.TowerPoints.movedTowerFibreEquiv
#print axioms HayesCharacters.TowerPoints.sum_splitLang_eq_movedPts_add_excluded
#print axioms HayesCharacters.TowerPoints.card_movedFibre_eq_mTot
#print axioms HayesCharacters.TowerPoints.splitLangCount_le_mTot
