/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.F3MomentsEngine
public import HayesCharacters.HenselAndNormDiag
public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.ClearedBasisAndSpaces
public import HayesCharacters.TowerHenselAndClearing
public import HayesCharacters.IntegralNormPoly
public import HayesCharacters.ProductTowerPointEquiv
public import HayesCharacters.BridgeBranchHelpers

/-! # MovedTowerPointBoundBridge -/

@[expose] public section

open Module Polynomial HayesCharacters HayesCharacters.LaurentTower HayesCharacters.PointBound
  HayesCharacters.TowerPointBound HayesCharacters.TowerPoints HayesCharacters.LangFiberCorrespondence
  HayesCharacters.MomentBounds
open scoped BigOperators

namespace HayesCharacters.MovedPointBound

noncomputable section
open Classical

private theorem isUnit_det_of_eq {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E]
    {M₁ M₂ : Matrix ι ι E} (h : M₁ = M₂) (h2 : IsUnit M₂.det) : IsUnit M₁.det :=
  h ▸ h2

private theorem iterWildAlgebra_map_baseMap_bridge {B : Type*} [CommRing B]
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
      exact iterWildAlgebra_map_baseMap_bridge q hq u α β st0 s c

private theorem iterWildBasis_zero_apply' {B : Type*} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) (b : Fin 0 → Fin q) :
    iterWildBasis q hq u α β st0 0 b = 1 := by
  let e : Unit ≃ (Fin 0 → Fin q) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => Fin.elim0 j }
  have h : ((Basis.singleton Unit st0.Ring).reindex e) b = 1 :=
    (Basis.reindex_apply (Basis.singleton Unit st0.Ring) e b).trans (Basis.singleton_apply Unit st0.Ring ())
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem iterWildBasis_succ_apply' {B : Type*} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B)
    (s : ℕ) (b : Fin (s + 1) → Fin q) :
    iterWildBasis q hq u α β st0 (s + 1) b =
      (AdjoinRoot.of (stepPoly q 1
        (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
          wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
          (iterWildStage q hq u α β st0 s).Ring →+* (iterWildStage q hq u α β st0 (s + 1)).Ring)
        (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        ((AdjoinRoot.root (stepPoly q 1
          (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
            wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
            (iterWildStage q hq u α β st0 (s + 1)).Ring)) ^ (b 0).val := by
  let prev := iterWildStage q hq u α β st0 s
  let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
  letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
  letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
  letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
    IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P) (fun _ => rfl)
  let bStep : Basis (Fin q) prev.Ring (AdjoinRoot P) :=
    stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev) (Or.inr hq)
  have h1 : (((iterWildBasis q hq u α β st0 s).smulTower bStep).reindex (wildDigitSucc q s)) b =
      ((iterWildBasis q hq u α β st0 s).smulTower bStep) ((wildDigitSucc q s).symm b) :=
    Basis.reindex_apply _ _ b
  have h2 : ((iterWildBasis q hq u α β st0 s).smulTower bStep) (fun j => b j.succ, b 0) =
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) :=
    Basis.smulTower_apply (iterWildBasis q hq u α β st0 s) bStep (fun j => b j.succ, b 0)
  have h3 : (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) =
      AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        AdjoinRoot.root P ^ (b 0).val := by
    dsimp only [bStep]
    rw [Algebra.smul_def, stepBasis_apply]
    rfl
  exact (h1.trans h2).trans h3

set_option backward.isDefEq.respectTransparency false in
private theorem twistedLangBasis_apply' {B : Type*} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) (d : TowerDigit q m) :
    twistedLangBasis B q hq u c₀ α β m d =
      ((iterWildAlgebra q hq u α β (initKummerStage B q hq u c₀) m).algebraMap
        (AdjoinRoot.root (stepPoly (q - 1) 0 (-c₀ * u)) : (initKummerStage B q hq u c₀).Ring)) ^ d.1.val *
        iterWildBasis q hq u α β (initKummerStage B q hq u c₀) m d.2 := by
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra B st0.Ring := show Algebra B (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  let b0 : Basis (Fin (q - 1)) B st0.Ring :=
    stepBasis (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  letI : IsScalarTower B st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := st0.Ring) (A := TwistedLangTower B q hq u c₀ α β m) (fun _ => rfl)
  have hsm : (b0.smulTower (iterWildBasis q hq u α β st0 m)) d =
      b0 d.1 • iterWildBasis q hq u α β st0 m d.2 :=
    Basis.smulTower_apply b0 (iterWildBasis q hq u α β st0 m) d
  have hstep : b0 d.1 = @id st0.Ring (AdjoinRoot.root P0) ^ d.1.val :=
    stepBasis_apply (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl) d.1
  rw [Algebra.smul_def, hstep, map_pow] at hsm
  exact hsm

set_option backward.isDefEq.respectTransparency false in
private theorem affineTowerBasis_succ_apply' {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (n : ℕ) (iPrev : AffineTowerIdx q ell places n) (dNew : TowerDigit q (places n).depth) :
    affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew) =
      (iterWildStage q hq ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
        (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).α k)))
        (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).β k)))
        (initKummerStage (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring q hq
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA (places n).c₀)))
        (places n).depth).baseMap
          (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev) *
        twistedLangBasis (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring q hq
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA (places n).c₀))
          (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).α k)))
          (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).β k)))
          (places n).depth dNew := by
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
  let bStep : Module.Basis (TowerDigit q pl.depth) prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
    twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
  have hsm : (bPrev.smulTower bStep) (iPrev, dNew) = bPrev iPrev • bStep dNew :=
    Basis.smulTower_apply bPrev bStep (iPrev, dNew)
  rw [Algebra.smul_def] at hsm
  have halg : algebraMap prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring (bPrev iPrev) =
      (iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth).baseMap
          (bPrev iPrev) :=
    iterWildAlgebra_map_baseMap_bridge q hq (prev.baseMap (uA n))
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
      (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth (bPrev iPrev)
  rw [halg] at hsm
  exact hsm

/-! ### 1. Root-count pigeonhole & full-splitting criteria -/

private theorem card_roots_stepPoly_le {E : Type*} [Field E] [Fintype E]
    (d : ℕ) (hd : 1 ≤ d) (c a : E) (hc : c = 0 ∨ 2 ≤ d) :
    Fintype.card { y : E // (stepPoly d c a).eval y = 0 } ≤ d := by
  let P : E[X] := stepPoly d c a
  have hPmon : P.Monic := stepPoly_monic hd hc
  have hPdeg : P.natDegree = d := stepPoly_natDegree hd hc
  let S : Finset E := Finset.univ.filter (fun y : E => P.eval y = 0)
  have hcard : Fintype.card { y : E // P.eval y = 0 } = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  calc
    S.card ≤ P.roots.toFinset.card := Finset.card_le_card fun y hy =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPmon.ne_zero).mpr
        (Polynomial.IsRoot.def.mpr (Finset.mem_filter.mp hy).2))
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = d := hPdeg

def validWildRHS {E : Type*} [Field E] (u : E) (α β : ℕ → E) (t : ℕ) (y : Fin t → E) : E :=
  let w : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t then y ⟨k - 1, by omega⟩ else 1
  (-u) * w t + (∑ k ∈ Finset.Icc 1 t, α k * (w (t + 1 - k) - u * w (t - k))) + β t

private def validWildStepEquiv {E : Type*} [Field E] (q : ℕ) (u : E) (α β : ℕ → E) (t : ℕ) :
    { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } ≃
      Σ y : { y : Fin t → E // ValidWildSeq q u α β t y },
        { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val } := by
  let toSeq : (Fin t → E) → E → (Fin (t + 1) → E) := fun y ynew i =>
    if hi : i.val < t then y ⟨i.val, hi⟩ else ynew
  have hiff : ∀ (y : Fin t → E) (ynew : E),
      ValidWildSeq q u α β (t + 1) (toSeq y ynew) ↔
        (ValidWildSeq q u α β t y ∧ ynew ^ q - ynew = validWildRHS u α β t y) := by
    intro y ynew
    let wT : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t then y ⟨k - 1, by omega⟩ else 1
    let wT1 : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t + 1 then toSeq y ynew ⟨k - 1, by omega⟩ else 1
    have hagree : ∀ k ≤ t, wT1 k = wT k := fun k hk => by
      dsimp only [wT1, wT, toSeq]
      by_cases h1 : 1 ≤ k
      · rw [dite_eq_left ⟨h1, by omega⟩, dite_eq_left (by omega : k - 1 < t), dite_eq_left ⟨h1, hk⟩]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have htop : wT1 (t + 1) = ynew := by
      dsimp only [wT1, toSeq]
      rw [dite_eq_left ⟨by omega, le_rfl⟩, dite_eq_right (by omega)]
    constructor
    · intro hall
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        change wT1 (j.val + 1) ^ q - wT1 (j.val + 1) =
          -u * wT1 j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) +
            β j.val at h1
        change wT (j.val + 1) ^ q - wT (j.val + 1) =
          -u * wT j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k))) +
            β j.val
        have hjlt : j.val < t := j.isLt
        rw [hagree (j.val + 1) (by omega), hagree j.val (by omega)] at h1
        have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) =
            ∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (j.val + 1 - k) (by omega), hagree (j.val - k) (by omega)]
        rw [hsum] at h1; exact h1
      · have h1 := hall ⟨t, Nat.lt_succ_self t⟩
        change wT1 (t + 1) ^ q - wT1 (t + 1) =
          -u * wT1 t +
            (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) +
            β t at h1
        rw [htop, hagree t le_rfl] at h1
        have hsum : (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) =
            ∑ k ∈ Finset.Icc 1 t, α k * (wT (t + 1 - k) - u * wT (t - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (t + 1 - k) (by omega), hagree (t - k) (by omega)]
        rw [hsum] at h1; exact h1
    · rintro ⟨hy, hnew⟩ j
      change wT1 (j.val + 1) ^ q - wT1 (j.val + 1) =
        -u * wT1 j.val +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) +
          β j.val
      by_cases hj : j.val < t
      · have h1 := hy ⟨j.val, hj⟩
        change wT (j.val + 1) ^ q - wT (j.val + 1) =
          -u * wT j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k))) +
            β j.val at h1
        rw [hagree (j.val + 1) (by omega), hagree j.val (by omega)]
        have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) =
            ∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (j.val + 1 - k) (by omega), hagree (j.val - k) (by omega)]
        rw [hsum]; exact h1
      · have hjeq : j.val = t := by have := j.isLt; omega
        rw [hjeq, htop, hagree t le_rfl]
        have hsum : (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) =
            ∑ k ∈ Finset.Icc 1 t, α k * (wT (t + 1 - k) - u * wT (t - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (t + 1 - k) (by omega), hagree (t - k) (by omega)]
        rw [hsum]; exact hnew
  have hseq_of : ∀ yAll : Fin (t + 1) → E,
      toSeq (fun i : Fin t => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (yAll ⟨t, Nat.lt_succ_self t⟩) = yAll :=
    fun yAll => by
      funext i; dsimp only [toSeq]
      by_cases hi : i.val < t
      · rw [dite_eq_left hi]
      · rw [dite_eq_right hi]
        change yAll ⟨t, Nat.lt_succ_self t⟩ = yAll i
        have hi_eq : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = i :=
          Fin.ext (show t = i.val by have := i.isLt; omega)
        rw [hi_eq]
  exact
    { toFun := fun ⟨yAll, hyAll⟩ =>
        let yPrev : Fin t → E := fun i => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let ynew : E := yAll ⟨t, Nat.lt_succ_self t⟩
        ⟨⟨yPrev, ((hiff yPrev ynew).mp ((hseq_of yAll).symm ▸ hyAll)).1⟩,
         ⟨ynew, ((hiff yPrev ynew).mp ((hseq_of yAll).symm ▸ hyAll)).2⟩⟩
      invFun := fun ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ =>
        ⟨toSeq yPrev ynew, (hiff yPrev ynew).mpr ⟨hyPrev, hynew⟩⟩
      left_inv := fun ⟨yAll, _⟩ => Subtype.ext (hseq_of yAll)
      right_inv := fun ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ => by
        have h1 : (fun i : Fin t => toSeq yPrev ynew ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = yPrev := by
          funext i; dsimp only [toSeq]; rw [dite_eq_left i.isLt]
        have h2 : toSeq yPrev ynew ⟨t, Nat.lt_succ_self t⟩ = ynew := by
          dsimp only [toSeq]; rw [dite_eq_right (lt_irrefl t)]
        have hsigma : ∀ (p : { y : Fin t → E // ValidWildSeq q u α β t y })
            (hp : p = ⟨yPrev, hyPrev⟩)
            (r : { ynew' : E // ynew' ^ q - ynew' = validWildRHS u α β t p.val }),
            r.val = ynew →
            (⟨p, r⟩ : Σ y : { y : Fin t → E // ValidWildSeq q u α β t y },
              { ynew' : E // ynew' ^ q - ynew' = validWildRHS u α β t y.val }) =
              ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ := by
          intro p hp r hr; subst hp
          exact congrArg (Sigma.mk (⟨yPrev, hyPrev⟩ : { y : Fin t → E // ValidWildSeq q u α β t y })) (Subtype.ext hr)
        exact hsigma _ (Subtype.ext h1) _ h2 }

private theorem card_as_roots_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (r : E) :
    Fintype.card { y : E // y ^ q - y = r } ≤ q := by
  have heq : { y : E // y ^ q - y = r } ≃ { y : E // (stepPoly q 1 r).eval y = 0 } :=
    { toFun := fun ⟨y, hy⟩ => ⟨y, by
        simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_mul]
        exact sub_eq_zero.mpr hy⟩
      invFun := fun ⟨y, hy⟩ => ⟨y, by
        simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_mul] at hy
        exact sub_eq_zero.mp hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq]
  exact card_roots_stepPoly_le q (by omega) 1 r (Or.inr hq)

/-- Stepwise upper bound `|{y : Fin (t + 1) → E // ValidWildSeq ...}| ≤ q * |{y : Fin t → E // ValidWildSeq ...}|`. -/
theorem card_validWildSeq_succ_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (t : ℕ) :
    Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } ≤
      q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
  rw [Fintype.card_congr (validWildStepEquiv q u α β t), Fintype.card_sigma]
  calc
    (∑ y : { y : Fin t → E // ValidWildSeq q u α β t y },
        Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
      ≤ ∑ _y : { y : Fin t → E // ValidWildSeq q u α β t y }, q :=
        Finset.sum_le_sum fun y _ => card_as_roots_le q hq (validWildRHS u α β t y.val)
    _ = Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by simp
    _ = q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := mul_comm _ _

/-- Inductive upper bound `|{y : Fin s → E // ValidWildSeq ...}| ≤ q ^ s`. -/
theorem card_validWildSeq_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) :
    ∀ s : ℕ, Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } ≤ q ^ s
  | 0 => by
      have h1 : Fintype.card { y : Fin 0 → E // ValidWildSeq q u α β 0 y } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨Fin.elim0, fun j => Fin.elim0 j⟩, fun ⟨y, _⟩ => Subtype.ext (funext fun j => Fin.elim0 j)⟩
      rw [h1, pow_zero]
  | s + 1 => by
      calc
        Fintype.card { y : Fin (s + 1) → E // ValidWildSeq q u α β (s + 1) y }
          ≤ q * Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } :=
            card_validWildSeq_succ_le q hq u α β s
        _ ≤ q * q ^ s := Nat.mul_le_mul_left q (card_validWildSeq_le q hq u α β s)
        _ = q ^ (s + 1) := (pow_succ' q s).symm

private theorem card_validWildSeq_le_pow_mul {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (t : ℕ) :
    ∀ k : ℕ,
      Fintype.card { y : Fin (t + k) → E // ValidWildSeq q u α β (t + k) y } ≤
        q ^ k * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }
  | 0 => by simp
  | k + 1 => by
      have h1 := card_validWildSeq_succ_le q hq u α β (t + k)
      have ih := card_validWildSeq_le_pow_mul q hq u α β t k
      calc
        Fintype.card { y : Fin (t + (k + 1)) → E // ValidWildSeq q u α β (t + (k + 1)) y }
          ≤ q * Fintype.card { y : Fin (t + k) → E // ValidWildSeq q u α β (t + k) y } := h1
        _ ≤ q * (q ^ k * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }) :=
            Nat.mul_le_mul_left q ih
        _ = q ^ (k + 1) * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
            rw [← mul_assoc, pow_succ']

/-- **Pigeonhole full-splitting theorem for `ValidWildSeq`**:
if `|{y : Fin s → E // ValidWildSeq ...}| = q ^ s`, then for EVERY `t < s` and EVERY valid prefix
`y : Fin t → E`, there exists `ynew : E` extending `y` at step `t`. -/
theorem validWildSeq_extends_of_card_eq {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (s : ℕ)
    (hfull : Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } = q ^ s)
    (t : ℕ) (ht : t < s) (y₀ : Fin t → E) (hy₀ : ValidWildSeq q u α β t y₀) :
    ∃ ynew : E, ynew ^ q - ynew = validWildRHS u α β t y₀ := by
  by_contra hnone
  have hzero : Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y₀ } = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨ynew, hy⟩ => hnone ⟨ynew, hy⟩⟩
  let ySub : { y : Fin t → E // ValidWildSeq q u α β t y } := ⟨y₀, hy₀⟩
  have hlt_succ :
      Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } <
        q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
    rw [Fintype.card_congr (validWildStepEquiv q u α β t), Fintype.card_sigma,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ySub), hzero, zero_add]
    have hrest :
        (∑ y ∈ Finset.univ.erase ySub,
            Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val }) ≤
          (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := by
      calc
        (∑ y ∈ Finset.univ.erase ySub,
            Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
          ≤ ∑ _y ∈ Finset.univ.erase ySub, q :=
            Finset.sum_le_sum fun y _ => card_as_roots_le q hq (validWildRHS u α β t y.val)
        _ = (Finset.univ.erase ySub).card * q := by simp
        _ = (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ySub), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } :=
      Fintype.card_pos_iff.mpr ⟨ySub⟩
    calc
      (∑ y ∈ Finset.univ.erase ySub,
          Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
        ≤ (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := hrest
      _ < Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by
          have hc : Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1 + 1 =
              Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } :=
            Nat.sub_add_cancel hpos
          have : (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q + q =
              Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by
            calc
              (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q + q
                = (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1 + 1) * q := by ring
              _ = Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by rw [hc]
          omega
      _ = q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := mul_comm _ _
  let k := s - (t + 1)
  have hsk : t + 1 + k = s := by omega
  have hle_s := card_validWildSeq_le_pow_mul q hq u α β (t + 1) k
  rw [hsk, hfull] at hle_s
  have hqt : Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } ≤ q ^ t :=
    card_validWildSeq_le q hq u α β t
  have hpow_pos : 0 < q ^ k := pow_pos (by omega) k
  have hstrict :
      q ^ k * Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } < q ^ s := by
    calc
      q ^ k * Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y }
        < q ^ k * (q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }) :=
          Nat.mul_lt_mul_of_pos_left hlt_succ hpow_pos
      _ ≤ q ^ k * (q * q ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q hqt)
      _ = q ^ (t + 1 + k) := by rw [← pow_succ', ← pow_add, add_comm k (t + 1)]
      _ = q ^ s := by rw [hsk]
  omega

/-- From full cardinality `(q - 1) * q ^ m` of `TwistedLangTower E ... →ₐ[E] E`, extracts BOTH a
Kummer root `ζ₀` AND full cardinality `q ^ m` of `ValidWildSeq`. -/
theorem kummer_and_wild_split_of_card_eq {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : E) (α β : ℕ → E) (m : ℕ)
    (hcard : @Fintype.card (TwistedLangTower E q hq u c₀ α β m →ₐ[E] E)
      (instFintypeTwistedLangAlgHom q hq u c₀ α β m) = (q - 1) * q ^ m) :
    (∃ ζ₀ : E, ζ₀ ^ (q - 1) = -c₀ * u) ∧
      Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } = q ^ m := by
  letI := instFintypeTwistedLangAlgHom q hq u c₀ α β m
  rw [Fintype.card_congr (twistedLangAlgHomEquiv q hq u c₀ α β m), Fintype.card_prod] at hcard
  have hkum_le : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } ≤ q - 1 := by
    have heq : { ζ : E // ζ ^ (q - 1) = -c₀ * u } ≃
        { ζ : E // (stepPoly (q - 1) 0 (-c₀ * u)).eval ζ = 0 } :=
      { toFun := fun ⟨ζ, hζ⟩ => ⟨ζ, by
          simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, zero_mul, sub_zero]
          exact sub_eq_zero.mpr hζ⟩
        invFun := fun ⟨ζ, hζ⟩ => ⟨ζ, by
          simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, zero_mul, sub_zero] at hζ
          exact sub_eq_zero.mp hζ⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq]
    exact card_roots_stepPoly_le (q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  have hwild_le : Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } ≤ q ^ m :=
    card_validWildSeq_le q hq u α β m
  have hq1_pos : 0 < q - 1 := by omega
  have hqm_pos : 0 < q ^ m := pow_pos (by omega) m
  have hkum_eq : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } = q - 1 := by
    by_contra hne
    have hlt : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } < q - 1 := by omega
    have hprod_lt : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } *
        Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } < (q - 1) * q ^ m := by
      calc
        Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } *
            Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y }
          ≤ Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } * q ^ m :=
            Nat.mul_le_mul_left _ hwild_le
        _ < (q - 1) * q ^ m := Nat.mul_lt_mul_of_pos_right hlt hqm_pos
    omega
  have hwild_eq : Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } = q ^ m := by
    rw [hkum_eq] at hcard
    exact Nat.eq_of_mul_eq_mul_left hq1_pos hcard
  have hkum_pos : 0 < Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } := by omega
  obtain ⟨⟨ζ₀, hζ₀⟩⟩ := Fintype.card_pos_iff.mp hkum_pos
  exact ⟨⟨ζ₀, hζ₀⟩, hwild_eq⟩

/-! ### 2. Layer-by-layer Hensel branch assembly on `iterWildStage` and `affineTowerStage` -/

private theorem iterWildStage_split_branches {A F E : Type*}
    [CommRing A] [Nontrivial A] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    (Φ : A →+* PowerSeries E) (u : A) (α β : ℕ → A)
    (st0 : WildChainStage A) (h0 : st0.w 0 = 1)
    {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Algebra A st0.Ring] (halg0 : ∀ a : A, algebraMap A st0.Ring a = st0.baseMap a)
    (b₀ : Module.Basis ι₀ A st0.Ring)
    (σ₀ : ι₀ → (st0.Ring →+* E)) (τ₀ : ι₀ → (st0.Ring →+* PowerSeries E))
    (hτ₀_base : ∀ i a, τ₀ i (st0.baseMap a) = Φ a)
    (hτ₀_const : ∀ i z, PowerSeries.constantCoeff (τ₀ i z) = σ₀ i z)
    (hσ₀_all : ∀ ψ : st0.Ring →+* E, ψ.comp st0.baseMap = PowerSeries.constantCoeff.comp Φ →
      ∃! i : ι₀, σ₀ i = ψ)
    (hdet₀ : IsUnit (Matrix.of fun i j => σ₀ i (b₀ j)).det)
    (s : ℕ)
    (hfull : Fintype.card { y : Fin s → E //
      ValidWildSeq (p ^ f) (PowerSeries.constantCoeff (Φ u))
        (fun k => PowerSeries.constantCoeff (Φ (α k)))
        (fun k => PowerSeries.constantCoeff (Φ (β k))) s y } = (p ^ f) ^ s) :
    ∀ t : ℕ, t ≤ s →
      let st := iterWildStage (p ^ f) hq u α β st0 t
      ∃ (σ : ι₀ × (Fin t → Fin (p ^ f)) → (st.Ring →+* E))
        (τ : ι₀ × (Fin t → Fin (p ^ f)) → (st.Ring →+* PowerSeries E)),
        (∀ idx a, τ idx (st.baseMap a) = Φ a) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : st.Ring →+* E, ψ.comp st.baseMap = PowerSeries.constantCoeff.comp Φ →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ =>
          σ idx₁ ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ idx₂.1) *
            iterWildBasis (p ^ f) hq u α β st0 t idx₂.2)).det := by
  intro t
  induction t with
  | zero =>
      intro _ st
      let e0 : ι₀ × (Fin 0 → Fin (p ^ f)) ≃ ι₀ :=
        { toFun := Prod.fst
          invFun := fun i => (i, Fin.elim0)
          left_inv := fun ⟨i, v⟩ => Prod.ext rfl (funext fun j => Fin.elim0 j)
          right_inv := fun _ => rfl }
      refine ⟨fun idx => σ₀ idx.1, fun idx => τ₀ idx.1,
        fun idx a => hτ₀_base idx.1 a,
        fun idx z => hτ₀_const idx.1 z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨i, hi, huniq⟩ := hσ₀_all ψ hψ
        refine ⟨(i, Fin.elim0), hi, fun ⟨i', v'⟩ hi' => ?_⟩
        exact Prod.ext (huniq i' hi') (funext fun j => Fin.elim0 j)
      · exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            dsimp only [Matrix.of_apply, e0, Equiv.symm_symm, Equiv.coe_fn_mk]
            rw [iterWildBasis_zero_apply', mul_one]
            rfl)
          (reindex_det_isUnit e0.symm e0.symm (Matrix.of fun i j => σ₀ i (b₀ j)) hdet₀)
  | succ t ih =>
      intro ht st
      have ht_lt : t < s := by omega
      obtain ⟨σPrev, τPrev, hτPrev_base, hτPrev_const, hσPrev_all, hdetPrev⟩ := ih (by omega)
      let prev := iterWildStage (p ^ f) hq u α β st0 t
      let rhs : prev.Ring := -prev.baseMap u * prev.w t + wildPerturb u α β t prev
      let P : prev.Ring[X] := stepPoly (p ^ f) 1 rhs
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      letI : Algebra st0.Ring prev.Ring := iterWildAlgebra (p ^ f) hq u α β st0 t
      letI : Algebra A prev.Ring := RingHom.toAlgebra ((algebraMap st0.Ring prev.Ring).comp (algebraMap A st0.Ring))
      letI : IsScalarTower A st0.Ring prev.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let bPrev : Module.Basis (ι₀ × (Fin t → Fin (p ^ f))) A prev.Ring :=
        b₀.smulTower (iterWildBasis (p ^ f) hq u α β st0 t)
      have halgPrev : ∀ a : A, algebraMap A prev.Ring a = prev.baseMap a := fun a => by
        change (iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (algebraMap A st0.Ring a) = prev.baseMap a
        rw [halg0 a]
        -- iterWildAlgebra maps st0.baseMap a to prev.baseMap a
        have haux : ∀ (k : ℕ) (c : A),
            (iterWildAlgebra (p ^ f) hq u α β st0 k).algebraMap (st0.baseMap c) =
              (iterWildStage (p ^ f) hq u α β st0 k).baseMap c := by
          intro k
          induction k with
          | zero => intro c; rfl
          | succ k ih =>
              intro c
              change AdjoinRoot.of _ ((iterWildAlgebra (p ^ f) hq u α β st0 k).algebraMap (st0.baseMap c)) =
                AdjoinRoot.of _ ((iterWildStage (p ^ f) hq u α β st0 k).baseMap c)
              congr 1; exact ih c
        exact haux t a
      have hτPrev_alg : ∀ idx a, τPrev idx (algebraMap A prev.Ring a) = Φ a := fun idx a => by
        rw [halgPrev a]; exact hτPrev_base idx a
      -- Extract a root at each branch idx via validWildSeq_extends_of_card_eq!
      obtain ⟨eOver, heOver⟩ := iterWildStageOverEquiv φ₀ (p ^ f) hq u α β st0 h0 t
      have hroot_ex : ∀ idx : ι₀ × (Fin t → Fin (p ^ f)),
          ∃ y₀ : E, y₀ ^ (p ^ f) - y₀ = σPrev idx rhs := fun idx => by
        have hcomp : (σPrev idx).comp prev.baseMap = φ₀ := by
          apply RingHom.ext; intro a
          change σPrev idx (prev.baseMap a) = PowerSeries.constantCoeff (Φ a)
          rw [← hτPrev_const idx (prev.baseMap a), hτPrev_base idx a]
        let sec : StageOver φ₀ prev := ⟨σPrev idx, hcomp⟩
        let yPair := (eOver sec).2
        obtain ⟨ynew, hynew⟩ := validWildSeq_extends_of_card_eq (p ^ f) hq
          (φ₀ u) (fun k => φ₀ (α k)) (fun k => φ₀ (β k)) s hfull t ht_lt yPair.val yPair.property
        refine ⟨ynew, hynew.trans ?_⟩
        have hbase : ∀ a : A, σPrev idx (prev.baseMap a) = φ₀ a := fun a => DFunLike.congr_fun hcomp a
        have hw : ∀ k ≤ t, σPrev idx (prev.w k) =
            if hk : 1 ≤ k ∧ k ≤ t then yPair.val ⟨k - 1, by omega⟩ else 1 :=
          fun k hk => heOver sec k hk
        dsimp only [validWildRHS, rhs, wildPerturb]
        simp only [map_add, map_mul, map_neg, map_sub, map_sum, hbase]
        rw [hw t le_rfl, add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [hw (t + 1 - k) (by omega), hw (t - k) (by omega)]
      have hsplit_step : ∀ idx : ι₀ × (Fin t → Fin (p ^ f)),
          ∃ r : Fin (p ^ f) → E,
            Function.Injective r ∧
            (∀ j, (P.map (σPrev idx)).eval (r j) = 0) ∧
            (∀ j, (Polynomial.derivative (P.map (σPrev idx))).eval (r j) ≠ 0) ∧
            (∀ y, (P.map (σPrev idx)).eval y = 0 → ∃ j, r j = y) := fun idx => by
        obtain ⟨y₀, hy₀⟩ := hroot_ex idx
        obtain ⟨hr_inj', hr_eq', hr_all'⟩ :=
          artinSchreier_split_roots p f ιF hcardF (σPrev idx rhs) y₀ hy₀
        let eF : Fin (p ^ f) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
        let r : Fin (p ^ f) → E := fun j => y₀ + ιF (eF j)
        have hr_inj : Function.Injective r := hr_inj'.comp eF.injective
        have hr_eq : ∀ j, (r j) ^ (p ^ f) - r j = σPrev idx rhs := fun j => hr_eq' (eF j)
        have hr_all : ∀ y, y ^ (p ^ f) - y = σPrev idx rhs → ∃ j, r j = y := fun y hy => by
          obtain ⟨c, hc⟩ := hr_all' y hy
          exact ⟨eF.symm c, by dsimp only [r]; rw [eF.apply_symm_apply]; exact hc.symm⟩
        have hPmap : P.map (σPrev idx) = X ^ (p ^ f) - X - C (σPrev idx rhs) := by
          dsimp only [P, stepPoly]
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_C, map_one, one_mul]
        have hderiv : Polynomial.derivative (P.map (σPrev idx)) = -1 := by
          rw [hPmap, Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
          have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
            have hfpos : 1 ≤ f := by
              by_contra h0
              have hf0 : f = 0 := by omega
              rw [hf0, pow_zero] at hq; omega
            rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
          rw [hpf0, map_zero, zero_mul, zero_sub]
        refine ⟨r, hr_inj, fun j => ?_, fun j => ?_, fun y hy => ?_⟩
        · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C]
          exact sub_eq_zero.mpr (hr_eq j)
        · rw [hderiv, eval_neg, eval_one]
          exact neg_ne_zero.mpr one_ne_zero
        · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C] at hy
          exact hr_all y (sub_eq_zero.mp hy)
      let r : (ι₀ × (Fin t → Fin (p ^ f))) → Fin (p ^ f) → E := fun idx => Classical.choose (hsplit_step idx)
      have hr_spec : ∀ idx, Function.Injective (r idx) ∧
          (∀ j, (P.map (σPrev idx)).eval (r idx j) = 0) ∧
          (∀ j, (Polynomial.derivative (P.map (σPrev idx))).eval (r idx j) ≠ 0) ∧
          (∀ y, (P.map (σPrev idx)).eval y = 0 → ∃ j, r idx j = y) :=
        fun idx => Classical.choose_spec (hsplit_step idx)
      have hdetPrev' : IsUnit (Matrix.of fun idx₁ idx₂ => σPrev idx₁ (bPrev idx₂)).det := by
        convert hdetPrev using 2
        apply Matrix.ext; intro idx₁ idx₂
        simp only [Matrix.of_apply, bPrev, Basis.smulTower_apply, Algebra.smul_def]; rfl
      obtain ⟨σNext, τNext, hτNext_base, hτNext_const, hσNext_of, _, _, hσNext_all, hdetNext⟩ :=
        adjoinRoot_step_split_branches (b := bPrev) (Φ := Φ) (σ := σPrev) (τ := τPrev)
          hτPrev_alg hτPrev_const hdetPrev' (p ^ f) (by omega) 1 rhs (Or.inr hq) r
          (fun idx => (hr_spec idx).1) (fun idx => (hr_spec idx).2.1)
          (fun idx => (hr_spec idx).2.2.1) (fun idx => (hr_spec idx).2.2.2)
      -- Reindex (ι₀ × (Fin t → Fin q)) × Fin q ≃ ι₀ × (Fin (t + 1) → Fin q)
      let eIdx : (ι₀ × (Fin t → Fin (p ^ f))) × Fin (p ^ f) ≃ ι₀ × (Fin (t + 1) → Fin (p ^ f)) :=
        { toFun := fun ⟨⟨i₀, tail⟩, head⟩ => (i₀, Fin.cons head tail)
          invFun := fun ⟨i₀, b⟩ => ((i₀, fun j => b j.succ), b 0)
          left_inv := fun ⟨⟨i₀, tail⟩, head⟩ => by
            dsimp only
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · funext j; simp only [Fin.cons_succ]
            · simp only [Fin.cons_zero]
          right_inv := fun ⟨i₀, b⟩ => by
            dsimp only
            apply Prod.ext
            · rfl
            · funext j
              refine Fin.cases ?_ ?_ j
              · simp only [Fin.cons_zero]
              · intro k; simp only [Fin.cons_succ] }
      refine ⟨fun idx => σNext (eIdx.symm idx), fun idx => τNext (eIdx.symm idx), ?_, ?_, ?_, ?_⟩
      · intro idx a
        have h1 := hτNext_base (eIdx.symm idx) a
        change τNext (eIdx.symm idx) (AdjoinRoot.of P (algebraMap A prev.Ring a)) = Φ a at h1
        rw [halgPrev a] at h1
        exact h1
      · intro idx z; exact hτNext_const (eIdx.symm idx) z
      · intro ψ hψ
        let ψPrev : prev.Ring →+* E := ψ.comp (AdjoinRoot.of P)
        have hψPrev : ψPrev.comp prev.baseMap = φ₀ :=
          RingHom.ext fun a => DFunLike.congr_fun hψ a
        obtain ⟨β, hβ, hβ_uniq⟩ := hσPrev_all ψPrev hψPrev
        obtain ⟨j, hj, hj_uniq⟩ := hσNext_all β ψ hβ.symm
        refine ⟨eIdx (β, j), by dsimp only; rw [eIdx.symm_apply_apply]; exact hj, fun idx' hidx' => ?_⟩
        let p' := eIdx.symm idx'
        have hp' : σNext p' = ψ := hidx'
        have hβ' : σPrev p'.1 = ψPrev := by
          apply RingHom.ext; intro z
          rw [← hσNext_of p' z, hp']; rfl
        have hp1 : p'.1 = β := hβ_uniq p'.1 hβ'
        have hp2 : p'.2 = j := by
          apply hj_uniq p'.2
          have hpair : (β, p'.2) = p' := Prod.ext hp1.symm rfl
          rw [hpair]; exact hp'
        have hpeq : p' = (β, j) := Prod.ext hp1 hp2
        rw [← eIdx.apply_symm_apply idx']; exact congrArg eIdx hpeq
      · -- Show (iterWildAlgebra ... (t+1)).algebraMap (b₀ _) * iterWildBasis ... (t+1) _ = AdjoinRoot.of P (bPrev _) * (AdjoinRoot.root P) ^ _
        have hbasis_eq : ∀ qIdx : (ι₀ × (Fin t → Fin (p ^ f))) × Fin (p ^ f),
            (iterWildAlgebra (p ^ f) hq u α β st0 (t + 1)).algebraMap (b₀ (eIdx qIdx).1) *
              iterWildBasis (p ^ f) hq u α β st0 (t + 1) (eIdx qIdx).2 =
            AdjoinRoot.of P (bPrev qIdx.1) * (AdjoinRoot.root P) ^ qIdx.2.val := by
          rintro ⟨⟨i₀, tail⟩, head⟩
          dsimp only [bPrev, eIdx, Equiv.coe_fn_mk]
          rw [Basis.smulTower_apply]
          have hiter : iterWildBasis (p ^ f) hq u α β st0 (t + 1) (Fin.cons head tail) =
              AdjoinRoot.of P (iterWildBasis (p ^ f) hq u α β st0 t tail) *
                (AdjoinRoot.root P) ^ head.val := by
            let v : Fin (t + 1) → Fin (p ^ f) := Fin.cons head tail
            have h1 := iterWildBasis_succ_apply' (p ^ f) hq u α β st0 t v
            have htail : (fun j : Fin t => v j.succ) = tail :=
              funext fun j => by dsimp only [v]; simp only [Fin.cons_succ]
            have hhead : v 0 = head := by dsimp only [v]; simp only [Fin.cons_zero]
            rw [htail, hhead] at h1
            exact h1
          rw [hiter, Algebra.smul_def]
          change AdjoinRoot.of P ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ i₀)) *
              (AdjoinRoot.of P (iterWildBasis (p ^ f) hq u α β st0 t tail) *
                (AdjoinRoot.root P) ^ head.val) =
            AdjoinRoot.of P ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ i₀) *
              iterWildBasis (p ^ f) hq u α β st0 t tail) *
              (AdjoinRoot.root P) ^ head.val
          rw [map_mul, mul_assoc]
        exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σNext (eIdx.symm idx₁) ((iterWildAlgebra (p ^ f) hq u α β st0 (t + 1)).algebraMap (b₀ idx₂.1) *
                iterWildBasis (p ^ f) hq u α β st0 (t + 1) idx₂.2) =
              σNext (eIdx.symm idx₁) (AdjoinRoot.of P (bPrev (eIdx.symm idx₂).1) *
                (AdjoinRoot.root P) ^ (eIdx.symm idx₂).2.val)
            rw [← hbasis_eq (eIdx.symm idx₂), eIdx.apply_symm_apply])
          (reindex_det_isUnit eIdx eIdx _ hdetNext)

/-- **Main Layer-by-Layer Hensel Branch Assembly on `affineTowerStage`**:
for ANY base ring `A`, `Φ : A →+* PowerSeries E` fixing `E` (`Φ (cA e) = PowerSeries.C e`), and
full fibre splitting at `φ₀ = constantCoeff ∘ Φ` (`|PureWildTower| = q^ell` and
`|TwistedLangTower i| = (q-1)*q^(depth i)` with `φ₀ (uA i) ≠ 0`), constructs `mTot` branches
`(σ, τ)` indexed by `AffineTowerIdx` with constant terms exhausting the entire fibre over `φ₀` and
`IsUnit det` of the constant-term branch matrix against `affineTowerBasis`. -/
theorem affineTower_split_branches {A F E : Type*}
    [CommRing A] [Nontrivial A] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    (Φ : A →+* PowerSeries E) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (hΦc : ∀ e : E, Φ (cA e) = PowerSeries.C e)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hInf_full : @Fintype.card
      (PureWildTower E (p ^ f) hq (PowerSeries.constantCoeff (Φ xA)) α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell) = (p ^ f) ^ ell) :
    ∀ n : ℕ,
      (∀ i : Fin n, PowerSeries.constantCoeff (Φ (uA i.val)) ≠ 0) →
      (∀ i : Fin n, @Fintype.card
        (TwistedLangTower E (p ^ f) hq (PowerSeries.constantCoeff (Φ (uA i.val)))
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
          (p ^ f - 1) * (p ^ f) ^ (places i.val).depth) →
      let st := affineTowerStage (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let b := affineTowerBasis (p ^ f) hq xA cA uA ell α_inf β_inf places n
      ∃ (σ : AffineTowerIdx (p ^ f) ell places n → (st.Ring →+* E))
        (τ : AffineTowerIdx (p ^ f) ell places n → (st.Ring →+* PowerSeries E)),
        (∀ idx a, τ idx (st.baseMap a) = Φ a) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : st.Ring →+* E, ψ.comp st.baseMap = PowerSeries.constantCoeff.comp Φ →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ => σ idx₁ (b idx₂)).det := by
  intro n
  induction n with
  | zero =>
      intro _ _ st b
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      have hφ₀c : ∀ e : E, φ₀ (cA e) = e := fun e => by
        change PowerSeries.constantCoeff (Φ (cA e)) = e
        rw [hΦc e, PowerSeries.constantCoeff_C]
      have hwild_full : Fintype.card { y : Fin ell → E //
          ValidWildSeq (p ^ f) (φ₀ xA) (fun k => φ₀ (cA (α_inf k)))
            (fun k => φ₀ (cA (β_inf k))) ell y } = (p ^ f) ^ ell := by
        have hα : (fun k => φ₀ (cA (α_inf k))) = α_inf := funext fun k => hφ₀c (α_inf k)
        have hβ : (fun k => φ₀ (cA (β_inf k))) = β_inf := funext fun k => hφ₀c (β_inf k)
        rw [hα, hβ]
        letI := instFintypePureWildAlgHom (p ^ f) hq (φ₀ xA) α_inf β_inf ell
        rw [← Fintype.card_congr (pureWildAlgHomEquiv (p ^ f) hq (φ₀ xA) α_inf β_inf ell)]
        exact hInf_full
      letI : Algebra A (initPureWildStage A).Ring := Algebra.id A
      let b0 : Module.Basis Unit A (initPureWildStage A).Ring := Module.Basis.singleton Unit A
      obtain ⟨σ0, τ0, hτ0_base, hτ0_const, hσ0_all, hdet0'⟩ :=
        iterWildStage_split_branches p f hq ιF hcardF hfix Φ xA
          (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) (initPureWildStage A) rfl
          (fun _ => rfl) b0 (fun _ : Unit => (φ₀ : (initPureWildStage A).Ring →+* E))
          (fun _ : Unit => (Φ : (initPureWildStage A).Ring →+* PowerSeries E))
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun ψ hψ => ⟨(), hψ.symm.trans (RingHom.comp_id ψ), fun _ _ => rfl⟩)
          (HayesCharacters.BridgeHelpers.unitSingleton_branchMatrix_det_isUnit
            (φ₀ : (initPureWildStage A).Ring →+* E) b0
            (show b0 default = 1 from Module.Basis.singleton_apply Unit A ()))
          ell hwild_full ell le_rfl
      let e0 : Unit × (Fin ell → Fin (p ^ f)) ≃ (Fin ell → Fin (p ^ f)) := Equiv.punitProd _
      refine ⟨fun idx => σ0 (e0.symm idx), fun idx => τ0 (e0.symm idx),
        fun idx a => hτ0_base (e0.symm idx) a,
        fun idx z => hτ0_const (e0.symm idx) z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨p0, hp0, huniq⟩ := hσ0_all ψ hψ
        exact ⟨e0 p0, by dsimp only; rw [e0.symm_apply_apply]; exact hp0, fun idx' hidx' => by
          have := huniq (e0.symm idx') hidx'
          rw [← e0.apply_symm_apply idx', this]⟩
      · exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σ0 (e0.symm idx₁) (b idx₂) =
              σ0 (e0.symm idx₁) ((iterWildAlgebra (p ^ f) hq xA (fun k => cA (α_inf k))
                (fun k => cA (β_inf k)) (initPureWildStage A) ell).algebraMap (b0 ()) *
                iterWildBasis (p ^ f) hq xA (fun k => cA (α_inf k))
                  (fun k => cA (β_inf k)) (initPureWildStage A) ell idx₂)
            rw [show b0 () = 1 from Module.Basis.singleton_apply Unit A (), map_one, one_mul]
            rfl)
          (reindex_det_isUnit e0 e0 _ hdet0')
  | succ n ih =>
      intro hu_ne hFin_full st b
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      have hφ₀c : ∀ e : E, φ₀ (cA e) = e := fun e => by
        change PowerSeries.constantCoeff (Φ (cA e)) = e
        rw [hΦc e, PowerSeries.constantCoeff_C]
      obtain ⟨σPrev, τPrev, hτPrev_base, hτPrev_const, hσPrev_all, hdetPrev⟩ :=
        ih (fun i => hu_ne i.castSucc) (fun i => hFin_full i.castSucc)
      let prev := affineTowerStage (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      letI : Algebra A prev.Ring := affineTowerAlgebra (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let bPrev := affineTowerBasis (p ^ f) hq xA cA uA ell α_inf β_inf places n
      have halgPrevA : ∀ a : A, algebraMap A prev.Ring a = prev.baseMap a := fun a =>
        affineTowerAlgebra_map_eq_baseMap (p ^ f) hq xA cA uA ell α_inf β_inf places n a
      have hτPrev_alg : ∀ idx a, τPrev idx (algebraMap A prev.Ring a) = Φ a := fun idx a => by
        rw [halgPrevA a]; exact hτPrev_base idx a
      have hLast := hFin_full (Fin.last n)
      obtain ⟨⟨ζ₀, hζ₀⟩, hwild_full⟩ := kummer_and_wild_split_of_card_eq (p ^ f) hq
        (φ₀ (uA n)) pl.c₀ pl.α pl.β pl.depth hLast
      have hkum_ne : -pl.c₀ * φ₀ (uA n) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr pl.hc₀) (hu_ne (Fin.last n))
      -- Step 1: Kummer base step `initKummerStage prev.Ring`
      let stKum := initKummerStage prev.Ring (p ^ f) hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
      let P0 : prev.Ring[X] := stepPoly (p ^ f - 1) 0 (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n))
      obtain ⟨_, hrKum_inj', hrKum_eq', hrKum_all'⟩ :=
        kummer_split_roots (p ^ f) hq ιF hcardF hkum_ne ζ₀ hζ₀
      let eFU : Fin (p ^ f - 1) ≃ Fˣ :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_units, hcardF])).symm
      let rKum : Fin (p ^ f - 1) → E := fun j => ζ₀ * ιF (eFU j).val
      have hrKum_inj : Function.Injective rKum := hrKum_inj'.comp eFU.injective
      have hrKum_eq : ∀ j, (rKum j) ^ (p ^ f - 1) = -pl.c₀ * φ₀ (uA n) := fun j => hrKum_eq' (eFU j)
      have hrKum_all : ∀ y, y ^ (p ^ f - 1) = -pl.c₀ * φ₀ (uA n) → ∃ j, rKum j = y := fun y hy => by
        obtain ⟨u, hu⟩ := hrKum_all' y hy
        exact ⟨eFU.symm u, by dsimp only [rKum]; rw [eFU.apply_symm_apply]; exact hu.symm⟩
      have hσPrev_base : ∀ idx a, σPrev idx (prev.baseMap a) = φ₀ a := fun idx a => by
        rw [← hτPrev_const idx (prev.baseMap a), hτPrev_base idx a]
        rfl
      have hP0_map : ∀ idx, P0.map (σPrev idx) = X ^ (p ^ f - 1) - C (-pl.c₀ * φ₀ (uA n)) := fun idx => by
        dsimp only [P0, stepPoly]
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, map_zero, zero_mul, sub_zero]
        rw [map_mul, map_neg, hσPrev_base, hσPrev_base, hφ₀c]
      have hkum_deriv_ne : ∀ idx (j : Fin (p ^ f - 1)),
          (Polynomial.derivative (P0.map (σPrev idx))).eval (rKum j) ≠ 0 := fun idx j => by
        rw [hP0_map idx, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
        have hc_ne : ((p ^ f - 1 : ℕ) : E) ≠ 0 := by
          have hfpos : 1 ≤ f := by
            by_contra h0
            have hf0 : f = 0 := by omega
            rw [hf0, pow_zero] at hq
            omega
          have h1 : ((p ^ f - 1 : ℕ) : E) + 1 = ((p ^ f : ℕ) : E) := by
            have hnat : (p ^ f - 1) + 1 = p ^ f := Nat.sub_add_cancel (by omega)
            have hcast := congrArg (fun k : ℕ => (k : E)) hnat
            simpa only [Nat.cast_add, Nat.cast_one] using hcast
          have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
            rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
          rw [hpf0] at h1
          intro h0; rw [h0, zero_add] at h1; exact one_ne_zero h1
        have hr_ne : rKum j ≠ 0 := fun h0 => by
          have hpow := hrKum_eq j
          rw [h0, zero_pow (by omega)] at hpow
          exact hkum_ne hpow.symm
        exact mul_ne_zero hc_ne (pow_ne_zero _ hr_ne)
      obtain ⟨σKum, τKum, hτKum_base, hτKum_const, hσKum_of, _, _, hσKum_all, hdetKum⟩ :=
        adjoinRoot_step_split_branches (b := bPrev) (Φ := Φ) (σ := σPrev) (τ := τPrev)
          hτPrev_alg hτPrev_const hdetPrev (p ^ f - 1) (by omega) 0
          (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl) (fun _ => rKum)
          (fun _ => hrKum_inj)
          (fun idx j => by rw [hP0_map idx, eval_sub, eval_pow, eval_X, eval_C]; exact sub_eq_zero.mpr (hrKum_eq j))
          hkum_deriv_ne
          (fun idx y hy => by
            rw [hP0_map idx, eval_sub, eval_pow, eval_X, eval_C] at hy
            exact hrKum_all y (sub_eq_zero.mp hy))
      -- Step 2: Lift across the `pl.depth` wild Artin–Schreier steps above `stKum`
      letI : Algebra prev.Ring stKum.Ring :=
        show Algebra prev.Ring (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
      letI : Algebra A stKum.Ring :=
        RingHom.toAlgebra ((AdjoinRoot.of P0).comp (algebraMap A prev.Ring))
      letI : SMul A stKum.Ring := Algebra.toSMul
      letI : SMul prev.Ring stKum.Ring := Algebra.toSMul
      letI : IsScalarTower A prev.Ring stKum.Ring :=
        IsScalarTower.of_algebraMap_eq (R := A) (S := prev.Ring) (A := stKum.Ring) (fun _ => rfl)
      let bKumStep : Module.Basis (Fin (p ^ f - 1)) prev.Ring stKum.Ring :=
        stepBasis (d := p ^ f - 1) (by omega) 0
          (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl)
      let bKum : Module.Basis (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) A stKum.Ring :=
        bPrev.smulTower bKumStep
      have hbKum_apply : ∀ (i : AffineTowerIdx (p ^ f) ell places n) (j : Fin (p ^ f - 1)),
          bKum (i, j) = stKum.baseMap (bPrev i) * (@id stKum.Ring (AdjoinRoot.root P0)) ^ j.val := fun i j => by
        have hsm : (bPrev.smulTower bKumStep) (i, j) = bPrev i • bKumStep j :=
          Basis.smulTower_apply bPrev bKumStep (i, j)
        have hstep : bKumStep j = @id stKum.Ring (AdjoinRoot.root P0) ^ j.val :=
          stepBasis_apply (d := p ^ f - 1) (by omega) 0
            (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl) j
        rw [Algebra.smul_def, hstep] at hsm
        exact hsm
      have hKum_all_over : ∀ ψ : stKum.Ring →+* E,
          ψ.comp (stKum.baseMap.comp prev.baseMap) = φ₀ →
          ∃! idx : AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1), σKum idx = ψ := by
        intro ψ hψ
        let ψPrev : prev.Ring →+* E := ψ.comp (AdjoinRoot.of P0)
        have hψPrev : ψPrev.comp prev.baseMap = φ₀ :=
          RingHom.ext fun a => DFunLike.congr_fun hψ a
        obtain ⟨β, hβ, hβ_uniq⟩ := hσPrev_all ψPrev hψPrev
        obtain ⟨j, hj, hj_uniq⟩ := hσKum_all β ψ hβ.symm
        refine ⟨(β, j), hj, fun ⟨β', j'⟩ h' => ?_⟩
        have hβ' : σPrev β' = ψPrev := by
          apply RingHom.ext; intro z; rw [← hσKum_of (β', j') z, h']; rfl
        have h1 : β' = β := hβ_uniq β' hβ'
        subst h1
        exact Prod.ext rfl (hj_uniq j' h')
      -- Prove the pl.depth wild steps directly by a local induction on t ≤ pl.depth:
      have hwild_on_stKum : ∀ t : ℕ, t ≤ pl.depth →
          let stW := iterWildStage (p ^ f) hq (prev.baseMap (uA n))
            (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
          ∃ (σW : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f)) →
              (stW.Ring →+* E))
            (τW : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f)) →
              (stW.Ring →+* PowerSeries E)),
            (∀ idx a, τW idx (stW.baseMap (prev.baseMap a)) = Φ a) ∧
            (∀ idx z, PowerSeries.constantCoeff (τW idx z) = σW idx z) ∧
            (∀ ψ : stW.Ring →+* E, ψ.comp (stW.baseMap.comp prev.baseMap) = φ₀ →
              ∃! idx, σW idx = ψ) ∧
            IsUnit (Matrix.of fun idx₁ idx₂ =>
              σW idx₁ ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t).algebraMap
                  (bKum idx₂.1) *
                iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                  (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t idx₂.2)).det := by
        intro t
        induction t with
        | zero =>
            intro _ stW
            let e0 : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin 0 → Fin (p ^ f)) ≃
                AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1) :=
              { toFun := Prod.fst
                invFun := fun i => (i, Fin.elim0)
                left_inv := fun ⟨i, v⟩ => Prod.ext rfl (funext fun j => Fin.elim0 j)
                right_inv := fun _ => rfl }
            refine ⟨fun idx => σKum idx.1, fun idx => τKum idx.1, ?_, ?_, ?_, ?_⟩
            · intro idx a
              have h1 := hτKum_base idx.1 a
              change τKum idx.1 (AdjoinRoot.of P0 (algebraMap A prev.Ring a)) = Φ a at h1
              rwa [halgPrevA a] at h1
            · intro idx z; exact hτKum_const idx.1 z
            · intro ψ hψ
              obtain ⟨i, hi, huniq⟩ := hKum_all_over ψ hψ
              exact ⟨(i, Fin.elim0), hi, fun ⟨i', v'⟩ h' =>
                Prod.ext (huniq i' h') (funext fun j => Fin.elim0 j)⟩
            · exact isUnit_det_of_eq (by
                  apply Matrix.ext; intro idx₁ idx₂
                  dsimp only [Matrix.of_apply, e0, Equiv.symm_symm, Equiv.coe_fn_mk]
                  rw [iterWildBasis_zero_apply', mul_one]
                  change σKum idx₁.1 (bKum (idx₂.1.1, idx₂.1.2)) =
                    σKum idx₁.1 (stKum.baseMap (bPrev idx₂.1.1) * (@id stKum.Ring (AdjoinRoot.root P0)) ^ idx₂.1.2.val)
                  rw [hbKum_apply])
                (reindex_det_isUnit e0.symm e0.symm _ hdetKum)
        | succ t ih =>
            intro ht stW
            obtain ⟨σP, τP, hτP_base, hτP_const, hσP_all, hdetP⟩ := ih (by omega)
            let prevW := iterWildStage (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
            let rhsW : prevW.Ring := -prevW.baseMap (prev.baseMap (uA n)) * prevW.w t +
              wildPerturb (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                (fun k => prev.baseMap (cA (pl.β k))) t prevW
            let PW : prevW.Ring[X] := stepPoly (p ^ f) 1 rhsW
            letI : Algebra stKum.Ring prevW.Ring :=
              iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
            letI : Algebra A prevW.Ring :=
              RingHom.toAlgebra ((algebraMap stKum.Ring prevW.Ring).comp (algebraMap A stKum.Ring))
            letI : IsScalarTower A stKum.Ring prevW.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
            let bP : Module.Basis ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) ×
                (Fin t → Fin (p ^ f))) A prevW.Ring :=
              bKum.smulTower (iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t)
            have halgP : ∀ a : A, algebraMap A prevW.Ring a = prevW.baseMap (prev.baseMap a) := fun a => by
              have haux : ∀ (k : ℕ) (c : prev.Ring),
                  (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum k).algebraMap
                      (stKum.baseMap c) =
                    (iterWildStage (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum k).baseMap c := by
                intro k
                induction k with
                | zero => intro c; rfl
                | succ k ihk =>
                    intro c
                    change AdjoinRoot.of _ _ = AdjoinRoot.of _ _
                    congr 1; exact ihk c
              change (iterWildAlgebra (p ^ f) hq _ _ _ stKum t).algebraMap
                (stKum.baseMap (algebraMap A prev.Ring a)) = prevW.baseMap (prev.baseMap a)
              rw [halgPrevA a, haux t (prev.baseMap a)]
            have hτP_alg : ∀ idx a, τP idx (algebraMap A prevW.Ring a) = Φ a := fun idx a => by
              rw [halgP a]; exact hτP_base idx a
            have hrootW_ex : ∀ idx, ∃ y₀ : E, y₀ ^ (p ^ f) - y₀ = σP idx rhsW := fun idx => by
              let φP : prev.Ring →+* E := (σP idx).comp prevW.baseMap
              have hφP_base : φP.comp prev.baseMap = φ₀ := by
                apply RingHom.ext; intro a
                change σP idx (prevW.baseMap (prev.baseMap a)) = PowerSeries.constantCoeff (Φ a)
                rw [← hτP_const idx _, hτP_base idx a]
              obtain ⟨eOverP, heOverP⟩ := iterWildStageOverEquiv φP (p ^ f) hq
                (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                (fun k => prev.baseMap (cA (pl.β k))) stKum rfl t
              have huP : φP (prev.baseMap (uA n)) = φ₀ (uA n) := DFunLike.congr_fun hφP_base (uA n)
              have hαP : (fun k => φP (prev.baseMap (cA (pl.α k)))) = pl.α :=
                funext fun k => (DFunLike.congr_fun hφP_base (cA (pl.α k))).trans (hφ₀c (pl.α k))
              have hβP : (fun k => φP (prev.baseMap (cA (pl.β k)))) = pl.β :=
                funext fun k => (DFunLike.congr_fun hφP_base (cA (pl.β k))).trans (hφ₀c (pl.β k))
              let yPair := (eOverP ⟨σP idx, rfl⟩).2
              let yVal : Fin t → E := yPair.val
              have hyPair_valid : ValidWildSeq (p ^ f) (φ₀ (uA n)) pl.α pl.β t yVal := by
                have hprop : ValidWildSeq (p ^ f) (φP (prev.baseMap (uA n)))
                    (fun k => φP (prev.baseMap (cA (pl.α k))))
                    (fun k => φP (prev.baseMap (cA (pl.β k)))) t yVal := yPair.property
                rwa [huP, hαP, hβP] at hprop
              obtain ⟨ynew, hynew⟩ := validWildSeq_extends_of_card_eq (p ^ f) hq
                (φ₀ (uA n)) pl.α pl.β pl.depth hwild_full t (by omega) yVal hyPair_valid
              refine ⟨ynew, hynew.trans ?_⟩
              have hw : ∀ k ≤ t, σP idx (prevW.w k) =
                  if hk : 1 ≤ k ∧ k ≤ t then yPair.val ⟨k - 1, by omega⟩ else 1 :=
                fun k hk => heOverP ⟨σP idx, rfl⟩ k hk
              have hbase : ∀ a : A, σP idx (prevW.baseMap (prev.baseMap a)) = φ₀ a := fun a =>
                DFunLike.congr_fun hφP_base a
              dsimp only [validWildRHS, rhsW, wildPerturb]
              simp only [map_add, map_mul, map_neg, map_sub, map_sum, hbase, hφ₀c]
              rw [hw t le_rfl, add_assoc]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk1 := (Finset.mem_Icc.mp hk).1
              rw [hw (t + 1 - k) (by omega), hw (t - k) (by omega)]
            have hsplitW : ∀ idx, ∃ r : Fin (p ^ f) → E,
                Function.Injective r ∧
                (∀ j, (PW.map (σP idx)).eval (r j) = 0) ∧
                (∀ j, (Polynomial.derivative (PW.map (σP idx))).eval (r j) ≠ 0) ∧
                (∀ y, (PW.map (σP idx)).eval y = 0 → ∃ j, r j = y) := fun idx => by
              obtain ⟨y₀, hy₀⟩ := hrootW_ex idx
              obtain ⟨hr_inj', hr_eq', hr_all'⟩ :=
                artinSchreier_split_roots p f ιF hcardF (σP idx rhsW) y₀ hy₀
              let eF : Fin (p ^ f) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
              let r : Fin (p ^ f) → E := fun j => y₀ + ιF (eF j)
              have hr_inj : Function.Injective r := hr_inj'.comp eF.injective
              have hr_eq : ∀ j, (r j) ^ (p ^ f) - r j = σP idx rhsW := fun j => hr_eq' (eF j)
              have hr_all : ∀ y, y ^ (p ^ f) - y = σP idx rhsW → ∃ j, r j = y := fun y hy => by
                obtain ⟨c, hc⟩ := hr_all' y hy
                exact ⟨eF.symm c, by dsimp only [r]; rw [eF.apply_symm_apply]; exact hc.symm⟩
              have hPmap : PW.map (σP idx) = X ^ (p ^ f) - X - C (σP idx rhsW) := by
                dsimp only [PW, stepPoly]
                simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
                  Polynomial.map_C, map_one, one_mul]
              have hderiv : Polynomial.derivative (PW.map (σP idx)) = -1 := by
                rw [hPmap, Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
                  Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
                have hfpos : 1 ≤ f := by
                  by_contra h0
                  have hf0 : f = 0 := by omega
                  rw [hf0, pow_zero] at hq
                  omega
                have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
                  rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
                rw [hpf0, map_zero, zero_mul, zero_sub]
              refine ⟨r, hr_inj, fun j => ?_, fun j => ?_, fun y hy => ?_⟩
              · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C]; exact sub_eq_zero.mpr (hr_eq j)
              · rw [hderiv, eval_neg, eval_one]; exact neg_ne_zero.mpr one_ne_zero
              · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C] at hy
                exact hr_all y (sub_eq_zero.mp hy)
            let rW := fun idx => Classical.choose (hsplitW idx)
            have hrW_spec := fun idx => Classical.choose_spec (hsplitW idx)
            have hdetP' : IsUnit (Matrix.of fun idx₁ idx₂ => σP idx₁ (bP idx₂)).det := by
              convert hdetP using 2
              apply Matrix.ext; intro idx₁ idx₂
              simp only [Matrix.of_apply, bP, Basis.smulTower_apply, Algebra.smul_def]; rfl
            obtain ⟨σN, τN, hτN_base, hτN_const, hσN_of, _, _, hσN_all, hdetN⟩ :=
              adjoinRoot_step_split_branches (b := bP) (Φ := Φ) (σ := σP) (τ := τP)
                hτP_alg hτP_const hdetP' (p ^ f) (by omega) 1 rhsW (Or.inr hq) rW
                (fun idx => (hrW_spec idx).1) (fun idx => (hrW_spec idx).2.1)
                (fun idx => (hrW_spec idx).2.2.1) (fun idx => (hrW_spec idx).2.2.2)
            let eW : ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f))) ×
                Fin (p ^ f) ≃
                (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin (t + 1) → Fin (p ^ f)) :=
              { toFun := fun ⟨⟨i0, tail⟩, head⟩ => (i0, Fin.cons head tail)
                invFun := fun ⟨i0, bv⟩ => ((i0, fun j => bv j.succ), bv 0)
                left_inv := fun ⟨⟨i0, tail⟩, head⟩ => by
                  dsimp only
                  apply Prod.ext
                  · apply Prod.ext
                    · rfl
                    · funext j; simp only [Fin.cons_succ]
                  · simp only [Fin.cons_zero]
                right_inv := fun ⟨i0, bv⟩ => by
                  dsimp only
                  apply Prod.ext
                  · rfl
                  · funext j
                    refine Fin.cases ?_ ?_ j
                    · simp only [Fin.cons_zero]
                    · intro k; simp only [Fin.cons_succ] }
            refine ⟨fun idx => σN (eW.symm idx), fun idx => τN (eW.symm idx), ?_, ?_, ?_, ?_⟩
            · intro idx a
              have h1 := hτN_base (eW.symm idx) a
              change τN (eW.symm idx) (AdjoinRoot.of PW (algebraMap A prevW.Ring a)) = Φ a at h1
              rwa [halgP a] at h1
            · intro idx z; exact hτN_const (eW.symm idx) z
            · intro ψ hψ
              let ψP : prevW.Ring →+* E := ψ.comp (AdjoinRoot.of PW)
              have hψP : ψP.comp (prevW.baseMap.comp prev.baseMap) = φ₀ :=
                RingHom.ext fun a => DFunLike.congr_fun hψ a
              obtain ⟨β, hβ, hβ_uniq⟩ := hσP_all ψP hψP
              obtain ⟨j, hj, hj_uniq⟩ := hσN_all β ψ hβ.symm
              refine ⟨eW (β, j), by dsimp only; rw [eW.symm_apply_apply]; exact hj, fun idx' hidx' => ?_⟩
              let p' := eW.symm idx'
              have hp' : σN p' = ψ := hidx'
              have hβ' : σP p'.1 = ψP := by
                apply RingHom.ext; intro z
                rw [← hσN_of p' z, hp']; rfl
              have hp1 : p'.1 = β := hβ_uniq p'.1 hβ'
              have hp2 : p'.2 = j := by
                apply hj_uniq p'.2
                have hpair : (β, p'.2) = p' := Prod.ext hp1.symm rfl
                rw [hpair]; exact hp'
              have hpeq : p' = (β, j) := Prod.ext hp1 hp2
              rw [← eW.apply_symm_apply idx']; exact congrArg eW hpeq
            · have hbasis_eq : ∀ qIdx : ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) ×
                    (Fin t → Fin (p ^ f))) × Fin (p ^ f),
                  (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1)).algebraMap
                      (bKum (eW qIdx).1) *
                    iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1) (eW qIdx).2 =
                  AdjoinRoot.of PW (bP qIdx.1) * (AdjoinRoot.root PW) ^ qIdx.2.val := by
                rintro ⟨⟨i0, tail⟩, head⟩
                dsimp only [bP, eW, Equiv.coe_fn_mk]
                let bW : Module.Basis (Fin t → Fin (p ^ f)) stKum.Ring prevW.Ring :=
                  iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
                apply Eq.trans (HayesCharacters.BridgeHelpers.iterWild_smulTower_step_eq
                  (p ^ f) hq (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                  (fun k => prev.baseMap (cA (pl.β k))) stKum t (bKum i0) tail head)
                apply congrArg (fun x : prevW.Ring => AdjoinRoot.of PW x * (AdjoinRoot.root PW) ^ head.val)
                exact ((Algebra.smul_def (bKum i0) (bW tail)).symm).trans
                  (Basis.smulTower_apply bKum bW (i0, tail)).symm
              exact isUnit_det_of_eq (by
                  apply Matrix.ext; intro idx₁ idx₂
                  change σN (eW.symm idx₁) ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1)).algebraMap
                        (bKum idx₂.1) *
                      iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1) idx₂.2) =
                    σN (eW.symm idx₁) (AdjoinRoot.of PW (bP (eW.symm idx₂).1) *
                      (AdjoinRoot.root PW) ^ (eW.symm idx₂).2.val)
                  rw [← hbasis_eq (eW.symm idx₂), eW.apply_symm_apply])
                (reindex_det_isUnit eW eW _ hdetN)
      -- Reassociate ((AffineTowerIdx n × Fin (q-1)) × (Fin depth → Fin q)) ≃ AffineTowerIdx n × TowerDigit q depth
      obtain ⟨σW, τW, hτW_base, hτW_const, hσW_all, hdetW⟩ := hwild_on_stKum pl.depth le_rfl
      let eAssoc : AffineTowerIdx (p ^ f) ell places (n + 1) ≃
          (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin pl.depth → Fin (p ^ f)) :=
        { toFun := fun ⟨iPrev, ⟨jKum, wDig⟩⟩ => ((iPrev, jKum), wDig)
          invFun := fun ⟨⟨iPrev, jKum⟩, wDig⟩ => (iPrev, (jKum, wDig))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      refine ⟨fun idx => σW (eAssoc idx), fun idx => τW (eAssoc idx),
        fun idx a => hτW_base (eAssoc idx) a,
        fun idx z => hτW_const (eAssoc idx) z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨p0, hp0, huniq⟩ := hσW_all ψ hψ
        exact ⟨eAssoc.symm p0, by dsimp only; rw [eAssoc.apply_symm_apply]; exact hp0, fun idx' hidx' => by
          rw [← eAssoc.symm_apply_apply idx']; exact congrArg eAssoc.symm (huniq (eAssoc idx') hidx')⟩
      · have hbasis_eq : ∀ idx : AffineTowerIdx (p ^ f) ell places (n + 1),
            b idx = (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth).algebraMap
                  (bKum (eAssoc idx).1) *
              iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth (eAssoc idx).2 := by
          rintro ⟨iPrev, ⟨jKum, wDig⟩⟩
          dsimp only [b, eAssoc, Equiv.coe_fn_mk]
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply', hbKum_apply, map_mul, map_pow, mul_assoc]
          have hbase_kum :
              (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
                stKum pl.depth).algebraMap (algebraMap prev.Ring stKum.Ring (bPrev iPrev)) =
              (iterWildStage (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
                stKum pl.depth).baseMap (bPrev iPrev) :=
            iterWildAlgebra_map_baseMap_bridge (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth (bPrev iPrev)
          exact congrArg (· * (((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth).algebraMap (@id stKum.Ring (AdjoinRoot.root P0))) ^ jKum.val *
            iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth wDig)) hbase_kum.symm
        exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σW (eAssoc idx₁) (b idx₂) =
              σW (eAssoc idx₁) ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth).algebraMap
                  (bKum (eAssoc idx₂).1) *
                iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                  (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth (eAssoc idx₂).2)
            exact congrArg (σW (eAssoc idx₁)) (hbasis_eq idx₂))
          (reindex_det_isUnit eAssoc.symm eAssoc.symm _ hdetW)

/-! ### 3. Moved-infinity chart `z = 1/X`, Laurent branch pullback & infinity norm decomposition -/

/-- PowerSeries embedding into `LaurentSeries E` has pole order `0` (`HasPoleLe 0`). -/
theorem hasPoleLe_zero_ofPowerSeries {E : Type*} [Field E] (f : PowerSeries E) :
    HasPoleLe 0 (HahnSeries.ofPowerSeries ℤ E f) := by
  intro j hj
  have hj0 : j < 0 := by omega
  exact HahnSeries.embDomain_of_notMem_range (by
    rintro ⟨n, hn⟩
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    change (n : ℤ) = j at hn
    omega)

theorem ofPowerSeries_X_mul_invX {E : Type*} [Field E] :
    (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) *
      HahnSeries.ofPowerSeries ℤ E PowerSeries.X = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [HahnSeries.coeff_one, HahnSeries.coeff_single, hj, Ne.symm hj]

/-- Moved-infinity base homomorphism `MovedBase E c γ →+* LaurentSeries E` sending
`X_moved ↦ HahnSeries.single (-1) 1` (`z⁻¹`), `movedX ↦ C c + z`, `movedU i ↦ (C (c - γ i) + z)⁻¹`. -/
def movedInfBaseMap {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    MovedBase E c γ →+* LaurentSeries E :=
  let invX : LaurentSeries E := HahnSeries.single (-1 : ℤ) (1 : E)
  let fL : E[X] →+* LaurentSeries E := (Polynomial.aeval invX).toRingHom
  have hfW_ne : fL (movedDenom c γ) ≠ 0 := fun h0 =>
    movedDenom_ne_zero c γ (poly_eq_zero_of_isStrictlyRegular_aeval_invX (movedDenom c γ) (by
      change IsStrictlyRegular (fL (movedDenom c γ))
      rw [h0]; intro j _; exact HahnSeries.coeff_zero))
  IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := fL) fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hfW_ne).pow k

theorem movedInfBaseMap_xc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedInfBaseMap c γ (movedXc c γ) = HahnSeries.single (-1 : ℤ) (1 : E) := by
  unfold movedInfBaseMap movedXc
  dsimp only
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

private theorem laurent_algebraMap_eq_ofPowerSeries_C {E : Type*} [Field E] (e : E) :
    algebraMap E (LaurentSeries E) e = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) := by
  have h1 : algebraMap E (LaurentSeries E) e = HahnSeries.C e := by
    rw [HahnSeries.algebraMap_apply']
    exact HahnSeries.ofPowerSeries_C _
  have h2 : HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) = HahnSeries.C e := by
    rw [HahnSeries.ofPowerSeries_C]
  exact h1.trans h2.symm

theorem movedInfBaseMap_const {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (e : E) :
    movedInfBaseMap c γ (movedConst c γ e) = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) := by
  unfold movedInfBaseMap movedConst
  dsimp only
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  change Polynomial.aeval _ (C e) = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e)
  rw [Polynomial.aeval_C]
  exact laurent_algebraMap_eq_ofPowerSeries_C e

theorem movedInfBaseMap_X {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedInfBaseMap c γ (movedX c γ) =
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.C c + PowerSeries.X) := by
  have hinv : movedInfBaseMap c γ (movedXcInv c γ) = HahnSeries.ofPowerSeries ℤ E PowerSeries.X := by
    have hmul := congrArg (movedInfBaseMap c γ) (movedXc_mul_inv c γ)
    rw [map_mul, map_one, movedInfBaseMap_xc] at hmul
    have hne : (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) ≠ 0 := fun h0 => by
      have hc := congrArg (fun f : LaurentSeries E => f.coeff (-1)) h0
      simp [HahnSeries.coeff_single, HahnSeries.coeff_zero] at hc
    exact mul_left_cancel₀ hne (hmul.trans ofPowerSeries_X_mul_invX.symm)
  unfold movedX
  rw [map_add, movedInfBaseMap_const, hinv, map_add]

theorem isUnit_movedInf_denom {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    IsUnit (PowerSeries.C (c - γ i) + PowerSeries.X) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc i)))

/-- Unit inverse `(C (c - γ i) + X)⁻¹ ∈ PowerSeries E` for `c ≠ γ i`. -/
def movedInfUPS {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) : PowerSeries E :=
  ((isUnit_movedInf_denom c γ hc i).unit⁻¹ : (PowerSeries E)ˣ).val

private theorem movedInfUPS_mul {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
  (congrArg (· * movedInfUPS c γ hc i) (isUnit_movedInf_denom c γ hc i).unit_spec.symm).trans
    (isUnit_movedInf_denom c γ hc i).unit.val_inv

theorem movedInfBaseMap_U {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    movedInfBaseMap c γ (movedU c γ i) = HahnSeries.ofPowerSeries ℤ E (movedInfUPS c γ hc i) := by
  have hmul := congrArg (movedInfBaseMap c γ) (movedX_sub_mul_movedU c γ i)
  rw [map_mul, map_sub, map_one, movedInfBaseMap_X, movedInfBaseMap_const, ← map_sub] at hmul
  have hps_sub : (PowerSeries.C c + PowerSeries.X - PowerSeries.C (γ i) : PowerSeries E) =
      PowerSeries.C (c - γ i) + PowerSeries.X := by
    rw [map_sub]; ring
  rw [hps_sub] at hmul
  have hps_inv : (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
    movedInfUPS_mul c γ hc i
  have hlaur_inv := congrArg (HahnSeries.ofPowerSeries ℤ E) hps_inv
  rw [map_mul, map_one] at hlaur_inv
  have hne : HahnSeries.ofPowerSeries ℤ E (PowerSeries.C (c - γ i) + PowerSeries.X) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hlaur_inv; exact zero_ne_one hlaur_inv
  exact mul_left_cancel₀ hne (hmul.trans hlaur_inv.symm)

/-- Opaque transport of ring homs across `iterWildStage` preserving `w t` and `iterWildBasis` values. -/
private theorem iterWildStage_pullback_hom {B₁ B₂ L : Type*}
    [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂] [CommRing L]
    (q : ℕ) (hq : 2 ≤ q) (u₁ : B₁) (α₁ β₁ : ℕ → B₁) (st1_0 : WildChainStage B₁) (h1_0 : st1_0.w 0 = 1)
    (u₂ : B₂) (α₂ β₂ : ℕ → B₂) (st2_0 : WildChainStage B₂) (h2_0 : st2_0.w 0 = 1)
    (ψ₁ : B₁ →+* L) (ψ₂ : B₂ →+* L)
    (hu : ψ₁ u₁ = ψ₂ u₂) (hα : ∀ k, ψ₁ (α₁ k) = ψ₂ (α₂ k)) (hβ : ∀ k, ψ₁ (β₁ k) = ψ₂ (β₂ k))
    (f₀ : st1_0.Ring →+* L) (g₀ : st2_0.Ring →+* L)
    (hf₀ : f₀.comp st1_0.baseMap = ψ₁) (hg₀ : g₀.comp st2_0.baseMap = ψ₂) :
    ∀ (s : ℕ) (g : (iterWildStage q hq u₂ α₂ β₂ st2_0 s).Ring →+* L),
      g.comp (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap = g₀ →
      ∃ f : (iterWildStage q hq u₁ α₁ β₁ st1_0 s).Ring →+* L,
        f.comp (iterWildAlgebra q hq u₁ α₁ β₁ st1_0 s).algebraMap = f₀ ∧
        f.comp (iterWildStage q hq u₁ α₁ β₁ st1_0 s).baseMap = ψ₁ ∧
        (∀ t ≤ s, f ((iterWildStage q hq u₁ α₁ β₁ st1_0 s).w t) =
          g ((iterWildStage q hq u₂ α₂ β₂ st2_0 s).w t)) ∧
        (∀ b : Fin s → Fin q, f (iterWildBasis q hq u₁ α₁ β₁ st1_0 s b) =
          g (iterWildBasis q hq u₂ α₂ β₂ st2_0 s b))
  | 0, g, hg =>
      ⟨f₀, RingHom.comp_id f₀, hf₀,
        fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0
          change f₀ (st1_0.w 0) = g (st2_0.w 0)
          rw [h1_0, h2_0]
          change f₀ 1 = g 1
          rw [map_one, map_one],
        fun b => by
          rw [iterWildBasis_zero_apply', iterWildBasis_zero_apply']
          change f₀ 1 = g 1
          rw [map_one, map_one]⟩
  | s + 1, g, hg => by
      let prev1 := iterWildStage q hq u₁ α₁ β₁ st1_0 s
      let prev2 := iterWildStage q hq u₂ α₂ β₂ st2_0 s
      let rhs1 : prev1.Ring := -prev1.baseMap u₁ * prev1.w s + wildPerturb u₁ α₁ β₁ s prev1
      let rhs2 : prev2.Ring := -prev2.baseMap u₂ * prev2.w s + wildPerturb u₂ α₂ β₂ s prev2
      let P1 : prev1.Ring[X] := stepPoly q 1 rhs1
      let P2 : prev2.Ring[X] := stepPoly q 1 rhs2
      let gPrev : prev2.Ring →+* L := g.comp (AdjoinRoot.of P2)
      have hgPrev : gPrev.comp (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap = g₀ := hg
      obtain ⟨fPrev, hfPrev_alg, hfPrev_base, hfPrev_w, hfPrev_basis⟩ :=
        iterWildStage_pullback_hom q hq u₁ α₁ β₁ st1_0 h1_0 u₂ α₂ β₂ st2_0 h2_0 ψ₁ ψ₂ hu hα hβ
          f₀ g₀ hf₀ hg₀ s gPrev hgPrev
      have hgPrev_base : gPrev.comp prev2.baseMap = ψ₂ := by
        apply RingHom.ext; intro c
        have h1 : (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap (st2_0.baseMap c) = prev2.baseMap c := by
          have haux : ∀ (k : ℕ) (x : B₂),
              (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 k).algebraMap (st2_0.baseMap x) =
                (iterWildStage q hq u₂ α₂ β₂ st2_0 k).baseMap x := by
            intro k; induction k with
            | zero => intro x; rfl
            | succ k ihk => intro x; change AdjoinRoot.of _ _ = AdjoinRoot.of _ _; congr 1; exact ihk x
          exact haux s c
        change gPrev (prev2.baseMap c) = ψ₂ c
        rw [← h1]
        exact (DFunLike.congr_fun hgPrev (st2_0.baseMap c)).trans (DFunLike.congr_fun hg₀ c)
      have hrhs_eq : fPrev rhs1 = gPrev rhs2 := by
        have hb1 : ∀ x, fPrev (prev1.baseMap x) = ψ₁ x := fun x => DFunLike.congr_fun hfPrev_base x
        have hb2 : ∀ x, gPrev (prev2.baseMap x) = ψ₂ x := fun x => DFunLike.congr_fun hgPrev_base x
        have hsum :
            (∑ k ∈ Finset.Icc 1 s, ψ₁ (α₁ k) * (fPrev (prev1.w (s + 1 - k)) - ψ₁ u₁ * fPrev (prev1.w (s - k)))) =
            ∑ k ∈ Finset.Icc 1 s, ψ₂ (α₂ k) * (gPrev (prev2.w (s + 1 - k)) - ψ₂ u₂ * gPrev (prev2.w (s - k))) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hα k, hu, hfPrev_w (s + 1 - k) (by omega), hfPrev_w (s - k) (by omega)]
        dsimp only [rhs1, rhs2, wildPerturb]
        simp only [map_add, map_mul, map_neg, map_sub, map_sum, hb1, hb2]
        rw [hsum, hu, hβ s, hfPrev_w s le_rfl]
      let g' : AdjoinRoot P2 →+* L := g
      let y : L := g' (AdjoinRoot.root P2)
      have hy_root : eval₂ fPrev y P1 = 0 := by
        have hg0' : g' (eval₂ (AdjoinRoot.of P2) (AdjoinRoot.root P2) P2) = 0 := by
          rw [AdjoinRoot.eval₂_root P2, map_zero]
        rw [Polynomial.hom_eval₂] at hg0'
        dsimp only [P1, P2, stepPoly] at hg0' ⊢
        simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul] at hg0' ⊢
        rwa [hrhs_eq]
      let f : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).Ring →+* L := AdjoinRoot.lift fPrev y hy_root
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · apply RingHom.ext; intro z
        change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 _) = f₀ z
        rw [AdjoinRoot.lift_of]
        exact DFunLike.congr_fun hfPrev_alg z
      · apply RingHom.ext; intro c
        change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 (prev1.baseMap c)) = ψ₁ c
        rw [AdjoinRoot.lift_of]
        exact DFunLike.congr_fun hfPrev_base c
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w 0 = 1 := by
            change (if (0 : ℕ) = 0 then (1 : AdjoinRoot P1)
              else if (0 : ℕ) = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w 0)) = 1
            simp
          have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w 0 = 1 := by
            change (if (0 : ℕ) = 0 then (1 : AdjoinRoot P2)
              else if (0 : ℕ) = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w 0)) = 1
            simp
          rw [hL, hR, map_one, map_one]
        · by_cases htop : t = s + 1
          · subst htop
            have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w (s + 1) = AdjoinRoot.root P1 := by
              change (if s + 1 = 0 then (1 : AdjoinRoot P1)
                else if s + 1 = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w (s + 1))) =
                AdjoinRoot.root P1
              simp
            have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w (s + 1) = AdjoinRoot.root P2 := by
              change (if s + 1 = 0 then (1 : AdjoinRoot P2)
                else if s + 1 = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w (s + 1))) =
                AdjoinRoot.root P2
              simp
            rw [hL, hR]
            exact AdjoinRoot.lift_root hy_root
          · have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w t = AdjoinRoot.of P1 (prev1.w t) := by
              change (if t = 0 then (1 : AdjoinRoot P1)
                else if t = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w t)) =
                AdjoinRoot.of P1 (prev1.w t)
              simp [ht0, htop]
            have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w t = AdjoinRoot.of P2 (prev2.w t) := by
              change (if t = 0 then (1 : AdjoinRoot P2)
                else if t = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w t)) =
                AdjoinRoot.of P2 (prev2.w t)
              simp [ht0, htop]
            rw [hL, hR]
            change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 (prev1.w t)) = gPrev (prev2.w t)
            rw [AdjoinRoot.lift_of]
            exact hfPrev_w t (by omega)
      · intro b
        let bTail : Fin s → Fin q := fun j => b j.succ
        have hb1 : iterWildBasis q hq u₁ α₁ β₁ st1_0 (s + 1) b =
            AdjoinRoot.of P1 (iterWildBasis q hq u₁ α₁ β₁ st1_0 s bTail) * (AdjoinRoot.root P1) ^ (b 0).val :=
          iterWildBasis_succ_apply' q hq u₁ α₁ β₁ st1_0 s b
        have hb2 : iterWildBasis q hq u₂ α₂ β₂ st2_0 (s + 1) b =
            AdjoinRoot.of P2 (iterWildBasis q hq u₂ α₂ β₂ st2_0 s bTail) * (AdjoinRoot.root P2) ^ (b 0).val :=
          iterWildBasis_succ_apply' q hq u₂ α₂ β₂ st2_0 s b
        rw [hb1, hb2]
        change AdjoinRoot.lift fPrev y hy_root
            (AdjoinRoot.of P1 (iterWildBasis q hq u₁ α₁ β₁ st1_0 s bTail) * (AdjoinRoot.root P1) ^ (b 0).val) =
          g' (AdjoinRoot.of P2 (iterWildBasis q hq u₂ α₂ β₂ st2_0 s bTail) * (AdjoinRoot.root P2) ^ (b 0).val)
        rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
        exact congrArg (· * y ^ (b 0).val) (hfPrev_basis bTail)

/-- Pullback of ring homs across `affineTowerStage` preserving `affineTowerBasis` values verbatim. -/
theorem affineTower_pullback_hom {E B₁ B₂ L : Type*}
    [Field E] [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂] [CommRing L]
    (q : ℕ) (hq : 2 ≤ q)
    (x₁ : B₁) (c₁ : E →+* B₁) (u₁ : ℕ → B₁)
    (x₂ : B₂) (c₂ : E →+* B₂) (u₂ : ℕ → B₂)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (ψ₁ : B₁ →+* L) (ψ₂ : B₂ →+* L)
    (hx : ψ₁ x₁ = ψ₂ x₂) (hc : ∀ e : E, ψ₁ (c₁ e) = ψ₂ (c₂ e)) :
    ∀ (n : ℕ),
      (∀ i < n, ψ₁ (u₁ i) = ψ₂ (u₂ i)) →
      ∀ (g : (affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n).Ring →+* L),
        g.comp (affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n).baseMap = ψ₂ →
        ∃ f : (affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).Ring →+* L,
          f.comp (affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).baseMap = ψ₁ ∧
          ∀ I : AffineTowerIdx q ell places n,
            f (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n I) =
              g (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n I)
  | 0, _, g, hg => by
      have hg0 : g.comp (iterWildAlgebra q hq x₂ (fun k => c₂ (α_inf k))
          (fun k => c₂ (β_inf k)) (initPureWildStage B₂) ell).algebraMap = ψ₂ := by
        apply RingHom.ext; intro b
        exact (congrArg g (iterWildAlgebra_map_baseMap_bridge q hq x₂ (fun k => c₂ (α_inf k))
          (fun k => c₂ (β_inf k)) (initPureWildStage B₂) ell b)).trans (DFunLike.congr_fun hg b)
      obtain ⟨f, _, hf_base, _, hf_basis⟩ :=
        iterWildStage_pullback_hom q hq x₁ (fun k => c₁ (α_inf k)) (fun k => c₁ (β_inf k))
          (initPureWildStage B₁) rfl x₂ (fun k => c₂ (α_inf k)) (fun k => c₂ (β_inf k))
          (initPureWildStage B₂) rfl ψ₁ ψ₂ hx (fun k => hc (α_inf k)) (fun k => hc (β_inf k))
          ψ₁ ψ₂ rfl rfl ell g hg0
      exact ⟨f, hf_base, hf_basis⟩
  | n + 1, hu, g, hg => by
      let prev1 := affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n
      let prev2 := affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n
      let pl := places n
      let stKum1 := initKummerStage prev1.Ring q hq (prev1.baseMap (u₁ n)) (prev1.baseMap (c₁ pl.c₀))
      let stKum2 := initKummerStage prev2.Ring q hq (prev2.baseMap (u₂ n)) (prev2.baseMap (c₂ pl.c₀))
      let P0_1 : prev1.Ring[X] := stepPoly (q - 1) 0 (-prev1.baseMap (c₁ pl.c₀) * prev1.baseMap (u₁ n))
      let P0_2 : prev2.Ring[X] := stepPoly (q - 1) 0 (-prev2.baseMap (c₂ pl.c₀) * prev2.baseMap (u₂ n))
      let stW1 := iterWildStage q hq (prev1.baseMap (u₁ n))
        (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) stKum1 pl.depth
      let stW2 := iterWildStage q hq (prev2.baseMap (u₂ n))
        (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 pl.depth
      let gKum : stKum2.Ring →+* L :=
        g.comp (iterWildAlgebra q hq (prev2.baseMap (u₂ n))
          (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 pl.depth).algebraMap
      let gPrev : prev2.Ring →+* L := gKum.comp stKum2.baseMap
      have hgPrev_eq : gPrev = g.comp stW2.baseMap := by
        apply RingHom.ext; intro z
        change g ((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap (stKum2.baseMap z)) =
          g (stW2.baseMap z)
        have haux : ∀ (k : ℕ) (x : prev2.Ring),
            (iterWildAlgebra q hq (prev2.baseMap (u₂ n))
              (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 k).algebraMap
                (stKum2.baseMap x) =
              (iterWildStage q hq (prev2.baseMap (u₂ n))
                (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 k).baseMap x := by
          intro k; induction k with
          | zero => intro x; rfl
          | succ k ihk => intro x; change AdjoinRoot.of _ _ = AdjoinRoot.of _ _; congr 1; exact ihk x
        rw [haux pl.depth z]
      have hgPrev_base : gPrev.comp prev2.baseMap = ψ₂ := by
        apply RingHom.ext; intro c
        change gPrev (prev2.baseMap c) = ψ₂ c
        rw [hgPrev_eq]
        exact DFunLike.congr_fun hg c
      obtain ⟨fPrev, hfPrev_base, hfPrev_basis⟩ :=
        affineTower_pullback_hom q hq x₁ c₁ u₁ x₂ c₂ u₂ ell α_inf β_inf places ψ₁ ψ₂ hx hc n
          (fun i hi => hu i (Nat.lt_succ_of_lt hi)) gPrev hgPrev_base
      let gKum' : AdjoinRoot P0_2 →+* L := gKum
      let ζ : L := gKum' (AdjoinRoot.root P0_2)
      have hζ_root : eval₂ fPrev ζ P0_1 = 0 := by
        have h0 : eval₂ gPrev ζ P0_2 = 0 := by
          have h0' : gKum' (eval₂ (AdjoinRoot.of P0_2) (AdjoinRoot.root P0_2) P0_2) = 0 := by
            rw [AdjoinRoot.eval₂_root P0_2, map_zero]
          rw [Polynomial.hom_eval₂] at h0'
          exact h0'
        dsimp only [P0_1, P0_2, stepPoly] at h0 ⊢
        simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero,
          map_zero, zero_mul, sub_zero] at h0 ⊢
        rw [map_mul, map_neg] at h0 ⊢
        have hc1 : fPrev (prev1.baseMap (c₁ pl.c₀)) = gPrev (prev2.baseMap (c₂ pl.c₀)) :=
          (DFunLike.congr_fun hfPrev_base (c₁ pl.c₀)).trans
            ((hc pl.c₀).trans (DFunLike.congr_fun hgPrev_base (c₂ pl.c₀)).symm)
        have hu1 : fPrev (prev1.baseMap (u₁ n)) = gPrev (prev2.baseMap (u₂ n)) :=
          (DFunLike.congr_fun hfPrev_base (u₁ n)).trans
            ((hu n (Nat.lt_succ_self n)).trans (DFunLike.congr_fun hgPrev_base (u₂ n)).symm)
        rw [hc1, hu1]
        exact h0
      let fKum : stKum1.Ring →+* L := AdjoinRoot.lift fPrev ζ hζ_root
      have hfKum_base : fKum.comp stKum1.baseMap = fPrev := by
        apply RingHom.ext; intro z
        change AdjoinRoot.lift fPrev ζ hζ_root (AdjoinRoot.of P0_1 z) = fPrev z
        rw [AdjoinRoot.lift_of]
      obtain ⟨f, hf_alg, hf_base, _, hf_wbasis⟩ :=
        iterWildStage_pullback_hom q hq (prev1.baseMap (u₁ n))
          (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) stKum1 rfl
          (prev2.baseMap (u₂ n)) (fun k => prev2.baseMap (c₂ (pl.α k)))
          (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 rfl fPrev gPrev
          ((DFunLike.congr_fun hfPrev_base (u₁ n)).trans
            ((hu n (Nat.lt_succ_self n)).trans (DFunLike.congr_fun hgPrev_base (u₂ n)).symm))
          (fun k => (DFunLike.congr_fun hfPrev_base (c₁ (pl.α k))).trans
            ((hc (pl.α k)).trans (DFunLike.congr_fun hgPrev_base (c₂ (pl.α k))).symm))
          (fun k => (DFunLike.congr_fun hfPrev_base (c₁ (pl.β k))).trans
            ((hc (pl.β k)).trans (DFunLike.congr_fun hgPrev_base (c₂ (pl.β k))).symm))
          fKum gKum hfKum_base rfl pl.depth g rfl
      refine ⟨f, ?_, ?_⟩
      · change f.comp (stW1.baseMap.comp prev1.baseMap) = ψ₁
        rw [← RingHom.comp_assoc, hf_base, hfPrev_base]
      · rintro ⟨iPrev, ⟨jKum, wDig⟩⟩
        letI : Algebra B₁ prev1.Ring := affineTowerAlgebra q hq x₁ c₁ u₁ ell α_inf β_inf places n
        letI : Algebra B₂ prev2.Ring := affineTowerAlgebra q hq x₂ c₂ u₂ ell α_inf β_inf places n
        letI : Algebra prev1.Ring stW1.Ring :=
          twistedLangAlgebra prev1.Ring q hq (prev1.baseMap (u₁ n)) (prev1.baseMap (c₁ pl.c₀))
            (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) pl.depth
        letI : Algebra prev2.Ring stW2.Ring :=
          twistedLangAlgebra prev2.Ring q hq (prev2.baseMap (u₂ n)) (prev2.baseMap (c₂ pl.c₀))
            (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) pl.depth
        have hb1 : @id stW1.Ring (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))) =
            stW1.baseMap (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n iPrev) *
              (((iterWildAlgebra q hq _ _ _ stKum1 pl.depth).algebraMap
                  (@id stKum1.Ring (AdjoinRoot.root P0_1))) ^ jKum.val *
                iterWildBasis q hq _ _ _ stKum1 pl.depth wDig) := by
          change affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)) = _
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply']
          rfl
        have hb2 : @id stW2.Ring (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))) =
            stW2.baseMap (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n iPrev) *
              (((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap
                  (@id stKum2.Ring (AdjoinRoot.root P0_2))) ^ jKum.val *
                iterWildBasis q hq _ _ _ stKum2 pl.depth wDig) := by
          change affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)) = _
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply']
          rfl
        let gW2 : stW2.Ring →+* L := g
        change f (@id stW1.Ring (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)))) =
          gW2 (@id stW2.Ring (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))))
        rw [hb1, hb2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
        have hterm1 : f (stW1.baseMap (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n iPrev)) =
            gW2 (stW2.baseMap (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n iPrev)) :=
          (DFunLike.congr_fun hf_base _).trans
            ((hfPrev_basis iPrev).trans (DFunLike.congr_fun hgPrev_eq _))
        have hterm2 : f ((iterWildAlgebra q hq _ _ _ stKum1 pl.depth).algebraMap
              (@id stKum1.Ring (AdjoinRoot.root P0_1))) =
            gW2 ((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap
              (@id stKum2.Ring (AdjoinRoot.root P0_2))) :=
          (DFunLike.congr_fun hf_alg (@id stKum1.Ring (AdjoinRoot.root P0_1))).trans
            (AdjoinRoot.lift_root hζ_root)
        rw [hterm1, hterm2, hf_wbasis wDig]

/-- **Moved-infinity Laurent branch construction (`exists_movedInf_branches`)**:
given a split point `c` (`∀ i, c ≠ γ i`, full fibre cardinality at `c`), constructs `mTot`
`E`-algebra homomorphisms `brInf : AffineTowerIdx → (MovedTowerRing →ₐ[E] LaurentSeries E)`
extending `movedInfBaseMap c γ`, regular on the uncleared basis (`HasPoleLe 0`), and with nonzero
Laurent branch-matrix determinant (yielding the infinity norm decomposition). -/
theorem exists_movedInf_branches {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hc : ∀ i : Fin n, c ≠ (places i.val).center)
    (hInf_full : @Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell) = (p ^ f) ^ ell)
    (hFin_full : ∀ i : Fin n, @Fintype.card
      (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
        (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
      (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        (p ^ f - 1) * (p ^ f) ^ (places i.val).depth) :
    let γ : Fin n → E := fun i => (places i.val).center
    let st := movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places
    let b := affineTowerBasis (p ^ f) hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
    ∃ brInf : AffineTowerIdx (p ^ f) ell places n →
        @AlgHom E st.Ring (LaurentSeries E) _ _ _
          (movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places) _,
      (∀ β a, brInf β (st.baseMap a) = movedInfBaseMap c γ a) ∧
      (∀ β I, HasPoleLe 0 (brInf β (b I))) ∧
      (Matrix.of fun β I => brInf β (b I)).det ≠ 0 := by
  intro γ st b
  letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
  letI := affineTowerAlgebra (p ^ f) hq (movedX c γ) (movedConst c γ)
    (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
  let uPS : ℕ → PowerSeries E := fun k => if hk : k < n then movedInfUPS c γ hc ⟨k, hk⟩ else 0
  have huPS_const : ∀ i : Fin n, PowerSeries.constantCoeff (uPS i.val) = (c - γ i)⁻¹ := fun i => by
    dsimp only [uPS]; rw [dite_eq_left i.isLt]
    have hmul : (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
      movedInfUPS_mul c γ hc i
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero, map_one] at h0
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hc i)) (h0.trans (mul_inv_cancel₀ (sub_ne_zero.mpr (hc i))).symm)
  have hxPS_const : PowerSeries.constantCoeff (PowerSeries.C c + PowerSeries.X) = c := by
    rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  obtain ⟨σPS, τPS, hτPS_base, hτPS_const, _, hdetPS⟩ :=
    affineTower_split_branches p f hq ιF hcardF hfix (RingHom.id (PowerSeries E))
      (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS (fun _ => rfl)
      ell α_inf β_inf places
      ((@Fintype.card_congr _ _
        (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell)
        (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell)
        (Equiv.cast (by rw [RingHom.id_apply, hxPS_const]))).trans hInf_full) n
      (fun i => by rw [RingHom.id_apply, huPS_const i]; exact inv_ne_zero (sub_ne_zero.mpr (hc i)))
      (fun i =>
        (@Fintype.card_congr _ _
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - (places i.val).center)⁻¹)
            (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth)
          (Equiv.cast (by rw [RingHom.id_apply, huPS_const i]))).trans (hFin_full i))
  letI := affineTowerAlgebra (p ^ f) hq (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
    ell α_inf β_inf places n
  let bPS := affineTowerBasis (p ^ f) hq (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
    ell α_inf β_inf places n
  let ofPS : PowerSeries E →+* LaurentSeries E := HahnSeries.ofPowerSeries ℤ E
  have hpull : ∀ β : AffineTowerIdx (p ^ f) ell places n,
      ∃ fHom : st.Ring →+* LaurentSeries E,
        fHom.comp st.baseMap = movedInfBaseMap c γ ∧
        ∀ I : AffineTowerIdx (p ^ f) ell places n, fHom (b I) = ofPS (τPS β (bPS I)) := fun β =>
    affineTower_pullback_hom (p ^ f) hq
      (movedX c γ) (movedConst c γ) (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0)
      (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
      ell α_inf β_inf places (movedInfBaseMap c γ) ofPS
      (movedInfBaseMap_X c γ) (movedInfBaseMap_const c γ) n
      (fun i hi => by
        dsimp only [uPS]; rw [dite_eq_left hi, dite_eq_left hi]
        exact movedInfBaseMap_U c γ hc ⟨i, hi⟩)
      (ofPS.comp (τPS β))
      (by
        apply RingHom.ext; intro g
        change ofPS (τPS β ((affineTowerStage _ _ _ _ _ _ _ _ _ n).baseMap g)) = ofPS g
        rw [hτPS_base β g]; rfl)
  let brInf : AffineTowerIdx (p ^ f) ell places n → (st.Ring →ₐ[E] LaurentSeries E) := fun β =>
    { Classical.choose (hpull β) with
      commutes' := fun e => by
        change Classical.choose (hpull β) (st.baseMap (movedConst c γ e)) = algebraMap E (LaurentSeries E) e
        have h1 : Classical.choose (hpull β) (st.baseMap (movedConst c γ e)) =
            movedInfBaseMap c γ (movedConst c γ e) :=
          DFunLike.congr_fun (Classical.choose_spec (hpull β)).1 (movedConst c γ e)
        rw [h1, movedInfBaseMap_const]
        exact (laurent_algebraMap_eq_ofPowerSeries_C e).symm }
  refine ⟨brInf,
    fun β a => DFunLike.congr_fun (Classical.choose_spec (hpull β)).1 a,
    fun β I => by
      change HasPoleLe 0 (Classical.choose (hpull β) (b I))
      rw [(Classical.choose_spec (hpull β)).2 I]
      exact hasPoleLe_zero_ofPowerSeries _, ?_⟩
  have hmat : (Matrix.of fun β I => brInf β (b I)) =
      (Matrix.of fun β I => τPS β (bPS I)).map ofPS := by
    apply Matrix.ext; intro β I
    simp only [Matrix.of_apply, Matrix.map_apply]
    exact (Classical.choose_spec (hpull β)).2 I
  rw [hmat]
  have hd := RingHom.map_det ofPS (Matrix.of fun β I => τPS β (bPS I))
  change ofPS (Matrix.of fun β I => τPS β (bPS I)).det =
    ((Matrix.of fun β I => τPS β (bPS I)).map ofPS).det at hd
  rw [← hd]
  have hunitPS : IsUnit (Matrix.of fun β I => τPS β (bPS I)).det :=
    branchMatrix_det_isUnit bPS τPS (by
      have hconst : (Matrix.of fun β I => PowerSeries.constantCoeff (τPS β (bPS I))) =
          Matrix.of fun β I => σPS β (bPS I) := by
        apply Matrix.ext; intro β I; exact hτPS_const β (bPS I)
      rwa [hconst])
  exact (hunitPS.map ofPS).ne_zero

/-! ### 4. Additive clearing exponents, common `W_c(X)` integrality, pole bounds, and uniform `D` -/

/-- Additive clearing exponent across the `∞` wild tower and all `n` finite twisted Lang layers. -/
def affineTowerClearExp {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ, AffineTowerIdx q ell places n → ℕ
  | 0, b => wildClearExp q ell b
  | n + 1, (iPrev, dNew) =>
      affineTowerClearExp q ell places n iPrev + twistedClearExp q (places n).depth dNew

theorem affineTowerClearExp_le {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) :
    ∀ (n : ℕ) (I : AffineTowerIdx q ell places n),
      affineTowerClearExp q ell places n I ≤
        q * ell * ell + ∑ i : Fin n, (q + q * (places i.val).depth * (places i.val).depth)
  | 0, b => by
      simp only [affineTowerClearExp, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact wildClearExp_le q ell b
  | n + 1, (iPrev, dNew) => by
      have ih := affineTowerClearExp_le q ell places n iPrev
      have hnew := twistedClearExp_le q (places n).depth dNew
      change affineTowerClearExp q ell places n iPrev + twistedClearExp q (places n).depth dNew ≤ _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← add_assoc]
      exact Nat.add_le_add ih hnew

/-- Uniform maximum cleared-column pole bound at moved infinity:
`(n + 1) * (q * ell^2 + ∑_{i < n} (q + q * m_i^2))`. -/
def uniformClearMax {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) (n : ℕ) : ℕ :=
  (n + 1) * (q * ell * ell + ∑ i : Fin n, (q + q * (places i.val).depth * (places i.val).depth))

/-- Uniform `PointBoundData.D` parameter (depends ONLY on `q`, `ell`, `n`, and `(places i).depth`). -/
def uniformPointBound_D {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) (n : ℕ) : ℕ :=
  affineTowerDeg q ell places n * uniformClearMax q ell places n + 1

/-- Common-denominator integrality clearing across ALL layers of `affineTowerStage`:
if `w : A` is integral over `A₀`, `w * xA`, `w * uA i` (`i < n`), and `cA e` are integral over
`A₀`, then `baseMap (w ^ affineTowerClearExp ... I) * affineTowerBasis ... I` is integral over `A₀`! -/
theorem affineTowerBasis_cleared_integral {E : Type*} {A₀ A : Type u}
    [Field E] [CommRing A₀] [CommRing A] [Nontrivial A] [Algebra A₀ A]
    (q : ℕ) (hq : 2 ≤ q) (xA w : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hw : IsIntegral A₀ w) (hwx : IsIntegral A₀ (w * xA))
    (hcA : ∀ e : E, IsIntegral A₀ (cA e)) :
    ∀ (n : ℕ),
      (∀ i < n, IsIntegral A₀ (w * uA i)) →
      ∀ (I : AffineTowerIdx q ell places n),
        let st := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
        @IsIntegral A₀ st.Ring _ _
          (RingHom.toAlgebra (st.baseMap.comp (algebraMap A₀ A)))
          (st.baseMap (w ^ affineTowerClearExp q ell places n I) *
            affineTowerBasis q hq xA cA uA ell α_inf β_inf places n I)
  | 0, _, b =>
      pureWildBasis_cleared_integral q hq xA w (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) ell
        hw hwx (fun k => hcA (α_inf k)) (fun k => hcA (β_inf k)) b
  | n + 1, hwu, (iPrev, dNew) => by
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      let stW := iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth
      letI : Algebra A₀ prev.Ring := RingHom.toAlgebra (prev.baseMap.comp (algebraMap A₀ A))
      letI : Algebra A₀ stW.Ring := RingHom.toAlgebra ((stW.baseMap.comp prev.baseMap).comp (algebraMap A₀ A))
      let liftPrev : prev.Ring →ₐ[A₀] stW.Ring :=
        { stW.baseMap with commutes' := fun _ => rfl }
      have hPrev_int : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev)) *
          stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) := by
        have ih := affineTowerBasis_cleared_integral q hq xA w cA uA ell α_inf β_inf places hw hwx hcA n
          (fun i hi => hwu i (Nat.lt_succ_of_lt hi)) iPrev
        have h1 : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev) *
            affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) := ih.map liftPrev
        rwa [map_mul stW.baseMap] at h1
      have hmapA_int : ∀ a : A, IsIntegral A₀ a → IsIntegral A₀ (prev.baseMap a) := fun a ha =>
        ha.map ({ prev.baseMap with commutes' := fun _ => rfl } : A →ₐ[A₀] prev.Ring)
      have hNew_int : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) *
          twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
            (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew) := by
        have h1 := twistedLangBasis_cleared_integral (A₀ := A₀) (B := prev.Ring) q hq
          (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀)) (prev.baseMap w)
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
          (hmapA_int w hw)
          (by rw [← map_mul]; exact hmapA_int (w * uA n) (hwu n (Nat.lt_succ_self n)))
          (hmapA_int (cA pl.c₀) (hcA pl.c₀))
          (fun k => hmapA_int (cA (pl.α k)) (hcA (pl.α k)))
          (fun k => hmapA_int (cA (pl.β k)) (hcA (pl.β k))) dNew
        have hpw : stW.baseMap ((prev.baseMap w) ^ twistedClearExp q pl.depth dNew) =
            stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) := by
          rw [map_pow prev.baseMap]
        rwa [hpw] at h1
      letI : Algebra A prev.Ring := affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n
      letI : Algebra prev.Ring stW.Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
      have hbasis_eq :
          @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) =
            stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev) *
              twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew :=
        affineTowerBasis_succ_apply' q hq xA cA uA ell α_inf β_inf places n iPrev dNew
      have hfac :
          (stW.baseMap.comp prev.baseMap) (w ^ affineTowerClearExp q ell places (n + 1) (iPrev, dNew)) *
              @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) =
            (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev)) *
              stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) *
            (stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) *
              twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew) := by
        change stW.baseMap (prev.baseMap (w ^ (affineTowerClearExp q ell places n iPrev +
            twistedClearExp q pl.depth dNew))) *
            @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) = _
        rw [pow_add, map_mul, map_mul, hbasis_eq]
        ring
      change IsIntegral A₀
        ((stW.baseMap.comp prev.baseMap) (w ^ affineTowerClearExp q ell places (n + 1) (iPrev, dNew)) *
          @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)))
      rw [hfac]
      exact hPrev_int.mul hNew_int

/-- Pole bound `HasPoleLe P.natDegree (Polynomial.aeval (HahnSeries.single (-1) 1) P)` for any `P : E[X]`. -/
theorem hasPoleLe_poly_aeval_invX {E : Type*} [Field E] (P : E[X]) :
    HasPoleLe P.natDegree (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) P) := by
  intro j hj
  have hneg : ∃ d : ℕ, j = -(d : ℤ) ∧ P.natDegree < d := ⟨(-j).toNat, by omega, by omega⟩
  obtain ⟨d, rfl, hd⟩ := hneg
  rw [poly_aeval_invX_coeff_neg P d]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hd

private theorem isIntegral_of_algebraMap_eq {A₀ R : Type*} [CommRing A₀] [CommRing R]
    (alg₁ alg₂ : Algebra A₀ R) (h : ∀ a : A₀, alg₁.algebraMap a = alg₂.algebraMap a)
    {x : R} (hx : @IsIntegral A₀ R _ _ alg₁ x) : @IsIntegral A₀ R _ _ alg₂ x := by
  obtain ⟨f, hf_mon, hf_eval⟩ := hx
  refine ⟨f, hf_mon, ?_⟩
  have hhom : alg₁.algebraMap = alg₂.algebraMap := RingHom.ext h
  rwa [← hhom]

/-- Specialization of `affineTowerBasis_cleared_integral` to the moved-chart ring with common
denominator `W_c = movedDenom c γ` (`IsIntegral E[X]`). -/
theorem movedTowerBasis_cleared_integral {E : Type*} [Field E] {n : ℕ}
    (q : ℕ) (hq : 2 ≤ q) (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    let γ : Fin n → E := fun i => (places i.val).center
    let W : E[X] := movedDenom c γ
    let st := movedTowerStage (n := n) q hq c ell α_inf β_inf places
    let algM := affineTowerAlgebra q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
    let algP : Algebra E[X] st.Ring :=
      RingHom.toAlgebra (algM.algebraMap.comp (algebraMap E[X] (MovedBase E c γ)))
    ∀ I : AffineTowerIdx q ell places n,
      @IsIntegral E[X] st.Ring _ _ algP
        (algP.algebraMap (W ^ affineTowerClearExp q ell places n I) *
          @id st.Ring (affineTowerBasis q hq (movedX c γ) (movedConst c γ)
            (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n I)) := by
  intro γ W st algM algP I
  letI : Algebra (MovedBase E c γ) st.Ring := algM
  letI : Algebra E[X] st.Ring := algP
  let wA : MovedBase E c γ := algebraMap E[X] (MovedBase E c γ) W
  have hw : IsIntegral E[X] wA := isIntegral_algebraMap
  have hwx : IsIntegral E[X] (wA * movedX c γ) := by
    have hW : W = X * ∏ i : Fin n, (1 + C (c - γ i) * X) := rfl
    have heq : wA * movedX c γ = algebraMap E[X] (MovedBase E c γ)
        ((∏ i : Fin n, (1 + C (c - γ i) * X)) * (C c * X + 1)) := by
      dsimp only [wA]
      rw [hW, map_mul, map_mul, map_add, map_mul, map_one]
      have h1 := movedXc_mul_movedX c γ
      unfold movedXc movedConst at h1
      rw [RingHom.comp_apply] at h1
      calc
        algebraMap E[X] (MovedBase E c γ) X *
            algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) * movedX c γ
          = algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) *
              (algebraMap E[X] (MovedBase E c γ) X * movedX c γ) := by ring
        _ = algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) *
              (algebraMap E[X] (MovedBase E c γ) (C c) * algebraMap E[X] (MovedBase E c γ) X + 1) := by
              rw [h1]
    rw [heq]; exact isIntegral_algebraMap
  have hwu : ∀ i < n, IsIntegral E[X]
      (wA * (if hk : i < n then movedU c γ ⟨i, hk⟩ else 0)) := fun i hi => by
    rw [dite_eq_left hi]
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨qPoly, hqPoly⟩ : (1 + C (c - γ j) * X) ∣ W :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) X
    have heq : wA * movedU c γ j = algebraMap E[X] (MovedBase E c γ) (qPoly * X) := by
      dsimp only [wA]
      rw [hqPoly, map_mul, map_mul]
      calc
        algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ j) * X) *
            algebraMap E[X] (MovedBase E c γ) qPoly * movedU c γ j
          = algebraMap E[X] (MovedBase E c γ) qPoly *
              (algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ j) * X) * movedU c γ j) := by ring
        _ = algebraMap E[X] (MovedBase E c γ) qPoly * movedXc c γ := by rw [movedWi_mul_movedU c γ j]
        _ = algebraMap E[X] (MovedBase E c γ) qPoly * algebraMap E[X] (MovedBase E c γ) X := rfl
    rw [heq]; exact isIntegral_algebraMap
  have hcA : ∀ e : E, IsIntegral E[X] (movedConst c γ e) := fun e => isIntegral_algebraMap
  have hraw := affineTowerBasis_cleared_integral (A₀ := E[X]) q hq (movedX c γ) wA (movedConst c γ)
    (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places hw hwx hcA n hwu I
  have halg_eq : ∀ p : E[X],
      st.baseMap (algebraMap E[X] (MovedBase E c γ) p) =
        (algebraMap (MovedBase E c γ) st.Ring) (algebraMap E[X] (MovedBase E c γ) p) := fun p =>
    (affineTowerAlgebra_map_eq_baseMap q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
      (algebraMap E[X] (MovedBase E c γ) p)).symm
  have hraw' := isIntegral_of_algebraMap_eq
    (RingHom.toAlgebra (st.baseMap.comp (algebraMap E[X] (MovedBase E c γ))))
    (RingHom.toAlgebra ((algebraMap (MovedBase E c γ) st.Ring).comp (algebraMap E[X] (MovedBase E c γ))))
    halg_eq hraw
  have hpow_eq : st.baseMap (wA ^ affineTowerClearExp q ell places n I) =
      algebraMap E[X] st.Ring (W ^ affineTowerClearExp q ell places n I) := by
    dsimp only [wA]
    rw [← map_pow]
    exact halg_eq (W ^ affineTowerClearExp q ell places n I)
  change IsIntegral E[X] (st.baseMap (wA ^ affineTowerClearExp q ell places n I) *
    @id st.Ring (affineTowerBasis q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n I)) at hraw'
  rwa [hpow_eq] at hraw'

/-! ### 5. Good-fibre branches, complete `PointBoundData` construction, and final uniform split-Lang bound -/

/-- Good-point PowerSeries base lift `Φ_a : MovedBase E c γ →+* PowerSeries E` sending
`X_moved ↦ C a + X` for any `a : E` with `(movedDenom c γ).eval a ≠ 0`. -/
def movedGoodBaseLift {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    MovedBase E c γ →+* PowerSeries E :=
  let fPS : E[X] →+* PowerSeries E := (Polynomial.aeval (PowerSeries.C a + PowerSeries.X)).toRingHom
  have hunitW : IsUnit (fPS (movedDenom c γ)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hcomp : PowerSeries.constantCoeff.comp fPS = (Polynomial.aeval a).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro e
        change PowerSeries.constantCoeff (Polynomial.aeval _ (C e)) = Polynomial.aeval a (C e)
        rw [Polynomial.aeval_C, Polynomial.aeval_C]
        change PowerSeries.constantCoeff (PowerSeries.C e) = e
        exact PowerSeries.constantCoeff_C e
      · change PowerSeries.constantCoeff (Polynomial.aeval _ X) = Polynomial.aeval a X
        rw [Polynomial.aeval_X, Polynomial.aeval_X, map_add, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, add_zero]
    rw [show PowerSeries.constantCoeff (fPS (movedDenom c γ)) = (movedDenom c γ).eval a from
      DFunLike.congr_fun hcomp (movedDenom c γ)]
    exact isUnit_iff_ne_zero.mpr ha
  IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := fPS) fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
    rw [map_pow]; exact hunitW.pow k

theorem movedGoodBaseLift_xc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    movedGoodBaseLift c γ a ha (movedXc c γ) = PowerSeries.C a + PowerSeries.X := by
  unfold movedGoodBaseLift movedXc; dsimp only
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

theorem movedGoodBaseLift_const {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) (e : E) :
    movedGoodBaseLift c γ a ha (movedConst c γ e) = PowerSeries.C e := by
  unfold movedGoodBaseLift movedConst; dsimp only
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  exact Polynomial.aeval_C _ e

theorem movedGoodBaseLift_constComp {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    PowerSeries.constantCoeff.comp (movedGoodBaseLift c γ a ha) =
      (movedBaseEval c γ (movedGoodCoordEquiv c γ ⟨a, ha⟩)).toRingHom := by
  let xA := movedGoodCoordEquiv c γ ⟨a, ha⟩
  apply localizationAway_ringHom_ext (movedDenom c γ)
  have hcomp :
      (PowerSeries.constantCoeff.comp (movedGoodBaseLift c γ a ha)).comp (algebraMap E[X] _) =
        (movedBaseEval c γ xA).toRingHom.comp (algebraMap E[X] _) := by
    apply Polynomial.ringHom_ext
    · intro e
      change PowerSeries.constantCoeff (movedGoodBaseLift c γ a ha (movedConst c γ e)) =
        movedBaseEval c γ xA (algebraMap E[X] _ (C e))
      rw [movedGoodBaseLift_const, PowerSeries.constantCoeff_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ),
        (movedBaseEval c γ xA).commutes e]
      rfl
    · change PowerSeries.constantCoeff (movedGoodBaseLift c γ a ha (movedXc c γ)) =
        movedBaseEval c γ xA (movedXc c γ)
      rw [movedGoodBaseLift_xc, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, movedBaseEval_xc]
      exact (congrArg Subtype.val ((movedGoodCoordEquiv c γ).symm_apply_apply ⟨a, ha⟩)).symm
  exact fun p => DFunLike.congr_fun hcomp p

/-- **Complete Concrete `PointBoundData` Instantiation** on the moved-chart multi-place product tower
over a finite extension `ιF : F →+* E` (`|F| = p^f`) with a chosen split good point `c` (`∀ i, c ≠ γ i`). -/
theorem exists_movedTowerPointBoundData {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (c : E) (hc : ∀ i : Fin n, c ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (hsplit_c : 0 < splitLangCount p f γ m ell cTwist c hc)
    (hDom : let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
            let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
            let places := placeSpecOfTwists γ m cTwist.1
            IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring) :
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    let places := placeSpecOfTwists γ m cTwist.1
    let algE := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
    ∃ d : @PointBoundData E (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring _ _ _ algE,
      @PointBoundData.m E _ _ _ _ algE d = affineTowerDeg (p ^ f) ell places n ∧
      @PointBoundData.D E _ _ _ _ algE d = uniformPointBound_D (p ^ f) ell places n ∧
      @PointBoundData.Pts E _ _ _ _ algE d =
        @Finset.univ (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
          (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places) := by
  intro α_inf β_inf places algE
  letI := algE
  letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
  haveI : IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring := hDom
  have hplaces_eq : ∀ i : Fin n, places i.val =
      { center := γ i
        c₀ := constant E (m i) (cTwist.1 i).val
        hc₀ := ((cTwist.1 i).isUnit.map (constant E (m i))).ne_zero
        α := fun j => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val j
        β := fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)
        depth := m i } := fun i => by dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  have hγ_eq : (fun i : Fin n => (places i.val).center) = γ := funext fun i => by rw [hplaces_eq i]
  have hc' : ∀ i : Fin n, c ≠ (places i.val).center := fun i => by rw [hplaces_eq i]; exact hc i
  let γP : Fin n → E := fun i => (places i.val).center
  let A := MovedBase E c γP
  let st := movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places
  let R := st.Ring
  haveI : IsDomain R := hDom
  letI : Algebra A R := affineTowerAlgebra (p ^ f) hq (movedX c γP) (movedConst c γP)
    (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n
  letI : Algebra E[X] R := RingHom.toAlgebra ((algebraMap A R).comp (algebraMap E[X] A))
  have halgAR : ∀ a : A, algebraMap A R a = st.baseMap a := fun a =>
    affineTowerAlgebra_map_eq_baseMap (p ^ f) hq (movedX c γP) (movedConst c γP)
      (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n a
  haveI : IsScalarTower E[X] A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower E E[X] R := IsScalarTower.of_algebraMap_eq fun e => by
    change st.baseMap (movedConst c γP e) = algebraMap A R (movedConst c γP e)
    exact (halgAR (movedConst c γP e)).symm
  let b : Module.Basis (AffineTowerIdx (p ^ f) ell places n) A R :=
    affineTowerBasis (p ^ f) hq (movedX c γP) (movedConst c γP)
      (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n
  -- 1. Extract full fibre splitting at c from `0 < splitLangCount ... c`
  letI : Fintype (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E) :=
    instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell
  letI : ∀ i : Fin n, Fintype (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
      (constant E (m i) (cTwist.1 i).val)
      (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
      (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
    fun i => instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i)
  have hprod_pos : 0 < Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E) *
      ∏ i : Fin n, Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) := by
    rw [← splitLangCount_eq_prod_algHom p f hq γ m ell cTwist c hc]
    exact hsplit_c
  have hInf_c_full : @Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell) = (p ^ f) ^ ell :=
    card_pureWildLang_of_nonempty p f hq ιF hcardF hfix ell c cTwist.2
      (Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right hprod_pos))
  have hFin_c_full : ∀ i : Fin n, @Fintype.card
      (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
        (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
      (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        (p ^ f - 1) * (p ^ f) ^ (places i.val).depth := fun i => by
    have hi_pos : 0 < Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) := by
      have hpr := Nat.pos_of_mul_pos_left hprod_pos
      exact Nat.pos_of_ne_zero fun h0 => by
        have hmul0 : (∏ j : Fin n, Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ j)⁻¹)
            (constant E (m j) (cTwist.1 j).val)
            (fun k => truncCoeff (m j) (truncUnitEquiv E (m j) (cTwist.1 j)⁻¹).2.val.val k)
            (fun s => truncCoeff (m j) (truncUnitEquiv E (m j) (cTwist.1 j)⁻¹).2.val.val (s + 1)) (m j) →ₐ[E] E)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        omega
    have hcard_i := card_twistedLang_of_nonempty p f hq ιF hcardF hfix (m i) (hc i) (cTwist.1 i)
      (Fintype.card_pos_iff.mp hi_pos)
    have hcard_eq :
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
          (constant E (m i) (cTwist.1 i).val)
          (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
          (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i)) :=
      @Fintype.card_congr _ _
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
        (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i))
        (Equiv.cast (by rw [hplaces_eq i]))
    have hdepth : (places i.val).depth = m i := by rw [hplaces_eq i]
    exact (hcard_eq.trans hcard_i).trans (congrArg (fun d => (p ^ f - 1) * (p ^ f) ^ d) hdepth.symm)
  -- 2. Moved-infinity branches `brInf` and norm polynomial `normPoly`
  have hbrInf_ex := exists_movedInf_branches (n := n) p f hq ιF hcardF hfix c ell α_inf β_inf
    places hc' hInf_c_full hFin_c_full
  let brInf : AffineTowerIdx (p ^ f) ell places n → (R →ₐ[E] LaurentSeries E) :=
    Classical.choose hbrInf_ex
  have hbrInf_base : ∀ β a, brInf β (st.baseMap a) = movedInfBaseMap c γP a :=
    (Classical.choose_spec hbrInf_ex).1
  have hbrInf_reg : ∀ β I, HasPoleLe 0 (brInf β (b I)) :=
    (Classical.choose_spec hbrInf_ex).2.1
  have hbrInf_det : (Matrix.of fun β I => brInf β (b I)).det ≠ 0 :=
    (Classical.choose_spec hbrInf_ex).2.2
  have hbrInf_X : ∀ β, brInf β (algebraMap E[X] R X) = HahnSeries.single (-1 : ℤ) (1 : E) := fun β => by
    change brInf β (algebraMap A R (movedXc c γP)) = _
    rw [halgAR, hbrInf_base, movedInfBaseMap_xc]
  let np : R → E[X] := normPoly b (movedToFrac c γP) (movedToFrac_injective c γP)
  have hnp_ne : ∀ g : R, IsIntegral E[X] g → g ≠ 0 → np g ≠ 0 := fun g hg hne =>
    normPoly_ne_zero b (movedToFrac c γP) (movedToFrac_injective c γP) g hg hne
  let infAlg : A →ₐ[E] LaurentSeries E :=
    { movedInfBaseMap c γP with
      commutes' := fun e => by
        rw [IsScalarTower.algebraMap_apply E E[X] A, Polynomial.algebraMap_eq]
        change movedInfBaseMap c γP (movedConst c γP e) = algebraMap E (LaurentSeries E) e
        rw [movedInfBaseMap_const]
        exact (laurent_algebraMap_eq_ofPowerSeries_C e).symm }
  have hnp_inf : ∀ g : R, IsIntegral E[X] g →
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) (np g) =
        ∏ β : AffineTowerIdx (p ^ f) ell places n, brInf β g := fun g hg => by
    have haev := aeval_normPoly_eq_map_norm b (movedToFrac c γP) (movedToFrac_injective c γP) infAlg g hg
    have hX : infAlg (algebraMap E[X] A X) = HahnSeries.single (-1 : ℤ) (1 : E) := movedInfBaseMap_xc c γP
    rw [hX] at haev
    rw [haev]
    exact norm_map_eq_prod_branches_laurent b (movedInfBaseMap c γP)
      (fun β => (brInf β).toRingHom)
      (fun β a => by rw [halgAR]; exact hbrInf_base β a) hbrInf_det g
  -- 3. Good-fibre branches indexed cleanly by `a = φ xc` (ensuring fibre coherence!)
  let Pts : Finset (R →ₐ[E] E) := Finset.univ
  have hgood_branches : ∀ a : E,
      (∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a) →
      ∃ (haW : (movedDenom c γP).eval a ≠ 0)
        (σ : AffineTowerIdx (p ^ f) ell places n → (R →+* E))
        (τ : AffineTowerIdx (p ^ f) ell places n → (R →+* PowerSeries E)),
        (∀ idx x, τ idx (st.baseMap x) = movedGoodBaseLift c γP a haW x) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : R →+* E, ψ.comp st.baseMap =
          (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ => σ idx₁ (b idx₂)).det := fun a ⟨φ₀, hφ₀⟩ => by
    let x := (movedTowerPointsEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places φ₀).1
    have ha_eq : a = (x.val - c)⁻¹ := hφ₀.symm.trans (movedTowerPointsEquiv_xc _ _ _ _ _ _ _ φ₀)
    have haW : (movedDenom c γP).eval a ≠ 0 := by
      rw [ha_eq]; exact ((movedGoodCoordEquiv c γP).symm x).property
    have hx_eq : movedGoodCoordEquiv c γP ⟨a, haW⟩ = x := by
      apply Subtype.ext
      have h1 := congrArg Subtype.val ((movedGoodCoordEquiv c γP).apply_symm_apply x)
      change c + a⁻¹ = x.val
      rw [ha_eq]; exact h1
    let eF := movedTowerFibreEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places x
    let pair := eF ⟨φ₀, movedTowerPointsEquiv_xc _ _ _ _ _ _ _ φ₀⟩
    have hInf_x : @Fintype.card (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E)
        (instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell) = (p ^ f) ^ ell :=
      card_pureWildLang_of_nonempty p f hq ιF hcardF hfix ell x.val cTwist.2 ⟨pair.1⟩
    have hFin_x : ∀ i : Fin n, @Fintype.card
        (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
          (p ^ f - 1) * (p ^ f) ^ (places i.val).depth := fun i => by
      have hxγ : x.val ≠ γ i := by have := x.property.2 i; rwa [hplaces_eq i] at this
      have hne_i : Nonempty (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹)
          (constant E (m i) (cTwist.1 i).val)
          (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
          (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
        ⟨cast (by rw [hplaces_eq i]) (pair.2 i)⟩
      have hcard_i := card_twistedLang_of_nonempty p f hq ιF hcardF hfix (m i) hxγ (cTwist.1 i) hne_i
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
          (Equiv.cast (by rw [hplaces_eq i]))
      have hdepth : (places i.val).depth = m i := by rw [hplaces_eq i]
      exact (hcard_eq.trans hcard_i).trans (congrArg (fun d => (p ^ f - 1) * (p ^ f) ^ d) hdepth.symm)
    have hconstX : PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedX c γP)) = x.val := by
      have h1 := DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) (movedX c γP)
      change PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedX c γP)) =
        movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩) (movedX c γP) at h1
      rw [h1, hx_eq, movedBaseEval_X]
    have hconstU : ∀ i : Fin n, PowerSeries.constantCoeff
        (movedGoodBaseLift c γP a haW (if hk : i.val < n then movedU c γP ⟨i.val, hk⟩ else 0)) =
        (x.val - (places i.val).center)⁻¹ := fun i => by
      rw [dite_eq_left i.isLt]
      have h1 := DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) (movedU c γP i)
      change PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedU c γP i)) =
        movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩) (movedU c γP i) at h1
      rw [h1, hx_eq, movedBaseEval_U]
    obtain ⟨σ, τ, hτ_base, hτ_const, hσ_all, hdet⟩ :=
      affineTower_split_branches p f hq ιF hcardF hfix (movedGoodBaseLift c γP a haW)
        (movedX c γP) (movedConst c γP) (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0)
        (movedGoodBaseLift_const c γP a haW) ell α_inf β_inf places
        ((@Fintype.card_congr _ _
          (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell)
          (instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell)
          (Equiv.cast (by rw [hconstX]))).trans hInf_x) n
        (fun i => by rw [hconstU i]; exact inv_ne_zero (sub_ne_zero.mpr (x.property.2 i)))
        (fun i =>
          (@Fintype.card_congr _ _
            (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
            (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
              (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth)
            (Equiv.cast (by rw [hconstU i]))).trans (hFin_x i))
    refine ⟨haW, σ, τ, hτ_base, hτ_const, ?_, hdet⟩
    intro ψ hψ
    exact hσ_all ψ (hψ.trans (movedGoodBaseLift_constComp c γP a haW).symm)
  -- Define `br φ : R →ₐ[E] PowerSeries E` using the family at `a = φ xc`
  have hbr_of_φ : ∀ φ : R →ₐ[E] E,
      let a := φ (st.baseMap (movedXc c γP))
      let hex := hgood_branches a ⟨φ, rfl⟩
      let haW := Classical.choose hex
      let σ := Classical.choose (Classical.choose_spec hex)
      ∃! idx : AffineTowerIdx (p ^ f) ell places n, σ idx = φ.toRingHom := fun φ => by
    intro a hex haW σ
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    apply hspec.2.2.1 φ.toRingHom
    let xA := movedGoodCoordEquiv c γP ⟨a, haW⟩
    apply localizationAway_ringHom_ext (movedDenom c γP)
    have hcomp : (φ.toRingHom.comp st.baseMap).comp (algebraMap E[X] A) =
        (movedBaseEval c γP xA).toRingHom.comp (algebraMap E[X] A) := by
      apply Polynomial.ringHom_ext
      · intro e
        change φ (algebraMap E R e) = movedBaseEval c γP xA (algebraMap E[X] A (C e))
        rw [φ.commutes e, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] A,
          (movedBaseEval c γP xA).commutes e]
      · change φ (st.baseMap (movedXc c γP)) = movedBaseEval c γP xA (movedXc c γP)
        rw [movedBaseEval_xc]
        exact (congrArg Subtype.val ((movedGoodCoordEquiv c γP).symm_apply_apply ⟨a, haW⟩)).symm
    exact fun p => DFunLike.congr_fun hcomp p
  let movedBr : (R →ₐ[E] E) → (R →ₐ[E] PowerSeries E) := fun φ =>
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let idx := Classical.choose (hbr_of_φ φ)
    { τ idx with
      commutes' := fun e => by
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        change τ idx (st.baseMap (movedConst c γP e)) = PowerSeries.C e
        rw [hspec.1 idx (movedConst c γP e), movedGoodBaseLift_const] }
  have hbr_const : ∀ φ : R →ₐ[E] E, ∀ g : R, PowerSeries.constantCoeff (movedBr φ g) = φ g := by
    intro φ g
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let idx := Classical.choose (hbr_of_φ φ)
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hidx := (Classical.choose_spec (hbr_of_φ φ)).1
    change PowerSeries.constantCoeff (τ idx g) = φ g
    exact (hspec.2.1 idx g).trans (DFunLike.congr_fun hidx g)
  have hbr_x : ∀ φ : R →ₐ[E] E,
      movedBr φ (st.baseMap (movedXc c γP)) = PowerSeries.C (φ (st.baseMap (movedXc c γP))) + PowerSeries.X := by
    intro φ
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    change (Classical.choose (Classical.choose_spec (Classical.choose_spec hex))) _
      (st.baseMap (movedXc c γP)) = _
    rw [hspec.1, movedGoodBaseLift_xc]
  -- 4. Good-fibre norm decomposition `hnorm_good`
  have hnorm_good : ∀ g : R, IsIntegral E[X] g →
      ∀ a ∈ Pts.image (fun φ => φ (algebraMap E[X] R X)),
        (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) (np g)).order =
          ∑ φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a), (movedBr φ g).order := by
    intro g hg a ha
    have ha_ex : ∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a := by
      obtain ⟨φ, _, hφ⟩ := Finset.mem_image.mp ha
      refine ⟨φ, ?_⟩
      change φ (algebraMap A R (movedXc c γP)) = a at hφ
      rwa [halgAR] at hφ
    let hex := hgood_branches a ha_ex
    let haW := Classical.choose hex
    let σ := Classical.choose (Classical.choose_spec hex)
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    let liftAlg : A →ₐ[E] PowerSeries E :=
      { movedGoodBaseLift c γP a haW with
        commutes' := fun e => by
          rw [IsScalarTower.algebraMap_apply E E[X] A, Polynomial.algebraMap_eq]
          exact movedGoodBaseLift_const c γP a haW e }
    have haev := aeval_normPoly_eq_map_norm b (movedToFrac c γP) (movedToFrac_injective c γP) liftAlg g hg
    have hX : liftAlg (algebraMap E[X] A X) = PowerSeries.C a + PowerSeries.X :=
      movedGoodBaseLift_xc c γP a haW
    rw [hX] at haev
    rw [haev]
    have hord := order_norm_map_eq_sum_branches b (movedGoodBaseLift c γP a haW) τ
      (fun idx x => by rw [halgAR]; exact hspec.1 idx x)
      (isUnit_det_of_eq (by
        apply Matrix.ext; intro idx₁ idx₂
        exact hspec.2.1 idx₁ (b idx₂)) hspec.2.2.2) g
    change ((movedGoodBaseLift c γP a haW) (Algebra.norm A g)).order = _
    rw [hord]
    -- Biject AffineTowerIdx with Pts.filter (· xc = a), matching τ idx g = movedBr (σAlg idx) g!
    let σAlg : AffineTowerIdx (p ^ f) ell places n → (R →ₐ[E] E) := fun idx =>
      { σ idx with
        commutes' := fun e => by
          change σ idx (st.baseMap (movedConst c γP e)) = e
          rw [← hspec.2.1 idx, hspec.1 idx, movedGoodBaseLift_const, PowerSeries.constantCoeff_C] }
    have hσAlg_xc : ∀ idx, σAlg idx (algebraMap E[X] R X) = a := fun idx => by
      change σ idx (algebraMap A R (movedXc c γP)) = a
      rw [halgAR, ← hspec.2.1 idx, hspec.1 idx, movedGoodBaseLift_xc,
        map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    have hφ_comp : ∀ (φ : R →ₐ[E] E), φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a) →
        φ.toRingHom.comp st.baseMap =
          (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom := fun φ hφ => by
      have hφa : φ (st.baseMap (movedXc c γP)) = a := by
        have h1 := (Finset.mem_filter.mp hφ).2
        change φ (algebraMap A R (movedXc c γP)) = a at h1
        rwa [halgAR] at h1
      let xA := movedGoodCoordEquiv c γP ⟨a, haW⟩
      apply localizationAway_ringHom_ext (movedDenom c γP)
      have hcp : (φ.toRingHom.comp st.baseMap).comp (algebraMap E[X] A) =
          (movedBaseEval c γP xA).toRingHom.comp (algebraMap E[X] A) := by
        apply Polynomial.ringHom_ext
        · intro e
          change φ (algebraMap E R e) = movedBaseEval c γP xA (algebraMap E[X] A (C e))
          rw [φ.commutes e, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] A,
            (movedBaseEval c γP xA).commutes e]
        · change φ (st.baseMap (movedXc c γP)) = movedBaseEval c γP xA (movedXc c γP)
          rw [hφa, movedBaseEval_xc]
          exact (congrArg Subtype.val ((movedGoodCoordEquiv c γP).symm_apply_apply ⟨a, haW⟩)).symm
      exact fun p => DFunLike.congr_fun hcp p
    let eFib : AffineTowerIdx (p ^ f) ell places n ≃
        { φ : R →ₐ[E] E // φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a) } :=
      { toFun := fun idx => ⟨σAlg idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσAlg_xc idx⟩⟩
        invFun := fun ⟨φ, hφ⟩ => Classical.choose (hspec.2.2.1 φ.toRingHom (hφ_comp φ hφ))
        left_inv := fun idx => by
          dsimp only
          have hcomp : (σAlg idx).toRingHom.comp st.baseMap =
              (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom := by
            apply RingHom.ext; intro x
            change σ idx (st.baseMap x) = _
            rw [← hspec.2.1 idx, hspec.1 idx]
            exact DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) x
          exact ((Classical.choose_spec (hspec.2.2.1 (σAlg idx).toRingHom hcomp)).2 idx rfl).symm
        right_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext; apply AlgHom.toRingHom_injective
          exact (Classical.choose_spec (hspec.2.2.1 φ.toRingHom (hφ_comp φ hφ))).1 }
    rw [← Finset.sum_coe_sort (Pts.filter (fun φ => φ (algebraMap E[X] R X) = a))]
    refine Fintype.sum_equiv eFib _ _ fun idx => ?_
    refine congrArg PowerSeries.order ?_
    -- Show τ idx g = movedBr (σAlg idx) g (both use the SAME Classical.choose on `hgood_branches a`)
    have hxc_eq : (σAlg idx) (st.baseMap (movedXc c γP)) = a := by
      have h1 := hσAlg_xc idx
      change (σAlg idx) (algebraMap A R (movedXc c γP)) = a at h1
      rwa [halgAR] at h1
    have hbr_match : ∀ (a' : E) (hEq : a' = a) (hEx' : ∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a')
        (hidx' : ∃! j : AffineTowerIdx (p ^ f) ell places n,
          Classical.choose (Classical.choose_spec (hgood_branches a' hEx')) j = (σAlg idx).toRingHom),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hgood_branches a' hEx')))
          (Classical.choose hidx') g = τ idx g := by
      intro a' hEq hEx' hidx'
      subst hEq
      have hj : Classical.choose hidx' = idx := ((Classical.choose_spec hidx').2 idx rfl).symm
      rw [hj]
    exact (hbr_match _ hxc_eq ⟨σAlg idx, rfl⟩ (hbr_of_φ (σAlg idx))).symm
  -- 5. Assemble cleared basis `b'`, uniform `D`, and `PointBoundData`!
  let W : E[X] := movedDenom c γP
  let cExp : AffineTowerIdx (p ^ f) ell places n → ℕ := affineTowerClearExp (p ^ f) ell places n
  let b' : AffineTowerIdx (p ^ f) ell places n → R := fun I =>
    algebraMap E[X] R (W ^ cExp I) * b I
  let cPole : AffineTowerIdx (p ^ f) ell places n → ℕ := fun I => W.natDegree * cExp I
  have hb'_ind : LinearIndependent E[X] b' :=
    clearedBasis_linearIndependent b (movedToFrac c γP) (movedToFrac_injective c γP)
      (fun I => W ^ cExp I) (fun I => pow_ne_zero _ (movedDenom_ne_zero c γP))
  have hb'_mem : ∀ I, b' I ∈ intrinsicSpace (k := E) (R := R) brInf (cPole I) := fun I => by
    refine ⟨?_, fun β => ?_⟩
    · exact movedTowerBasis_cleared_integral (n := n) (p ^ f) hq c ell α_inf β_inf places I
    · dsimp only [b', cPole]
      rw [map_mul, map_pow, map_pow]
      have hW_eval : brInf β (algebraMap E[X] R W) =
          Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) W := by
        have hcomp : (brInf β).toRingHom.comp (algebraMap E[X] R) =
            (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E)).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro e
            change brInf β (algebraMap E[X] R (C e)) = Polynomial.aeval _ (C e)
            rw [Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply E E[X] R, (brInf β).commutes e]
          · change brInf β (algebraMap E[X] R X) = Polynomial.aeval _ X
            rw [Polynomial.aeval_X, hbrInf_X β]
        exact DFunLike.congr_fun hcomp W
      rw [hW_eval]
      have hW_pole : HasPoleLe (cExp I * W.natDegree)
          ((Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) W) ^ cExp I) :=
        hasPoleLe_pow (hasPoleLe_poly_aeval_invX W) (cExp I)
      have hmul := hasPoleLe_mul hW_pole (hbrInf_reg β I)
      rw [add_zero, mul_comm] at hmul
      exact hmul
  have hW_deg : W.natDegree ≤ n + 1 := movedDenom_natDegree_le c γP
  have hcPole_le_max : ∀ I, cPole I ≤ uniformClearMax (p ^ f) ell places n := fun I =>
    Nat.mul_le_mul hW_deg (affineTowerClearExp_le (p ^ f) ell places n I)
  have hm_pos : 1 ≤ affineTowerDeg (p ^ f) ell places n :=
    affineTowerDeg_pos hq ell places n
  have hcPole_le_D : ∀ I, cPole I ≤ uniformPointBound_D (p ^ f) ell places n := fun I => by
    unfold uniformPointBound_D
    calc
      cPole I ≤ uniformClearMax (p ^ f) ell places n := hcPole_le_max I
      _ = 1 * uniformClearMax (p ^ f) ell places n := (one_mul _).symm
      _ ≤ affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n :=
          Nat.mul_le_mul_right _ hm_pos
      _ ≤ affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n + 1 := Nat.le_succ _
  have hD_sum : (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I) + 1 ≤
      affineTowerDeg (p ^ f) ell places n + uniformPointBound_D (p ^ f) ell places n := by
    have hsum_le : (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I) ≤
        affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n := by
      calc
        (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I)
          ≤ ∑ _I : AffineTowerIdx (p ^ f) ell places n, uniformClearMax (p ^ f) ell places n :=
            Finset.sum_le_sum (f := cPole)
              (g := fun _ => uniformClearMax (p ^ f) ell places n) fun I _ => hcPole_le_max I
        _ = Fintype.card (AffineTowerIdx (p ^ f) ell places n) *
              uniformClearMax (p ^ f) ell places n := by simp
        _ = affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n := by
            rw [card_affineTowerIdx]
    unfold uniformPointBound_D; omega
  have hκ : Nonempty (AffineTowerIdx (p ^ f) ell places n) :=
    Fintype.card_pos_iff.mp (by rw [card_affineTowerIdx]; exact hm_pos)
  have hV_fin : ∀ L : ℕ, FiniteDimensional E (intrinsicSpace (k := E) (R := R) brInf L) := fun L =>
    intrinsicSpace_finiteDimensional hκ brInf np hnp_ne hnp_inf L
  exact
    ⟨{ m := affineTowerDeg (p ^ f) ell places n
       D := uniformPointBound_D (p ^ f) ell places n
       xc := st.baseMap (movedXc c γP)
       V := intrinsicSpace (k := E) (R := R) brInf
       V_fin := hV_fin
       V_mono := intrinsicSpace_mono brInf
       V_mul := intrinsicSpace_mul brInf
       V_dim := fun L hDL => by
         haveI := hV_fin L
         exact intrinsicSpace_finrank_ge brInf hbrInf_X (affineTowerDeg (p ^ f) ell places n)
           (uniformPointBound_D (p ^ f) ell places n) (card_affineTowerIdx (p ^ f) ell places n)
           b' hb'_ind cPole hb'_mem hcPole_le_D hD_sum L hDL
       Pts := Pts
       br := movedBr
       br_const := fun φ _ g => hbr_const φ g
       br_x := fun φ _ => hbr_x φ
       fibre := fun φ _ => by convert card_movedFibre_eq_mTot p f hq ιF hcardF hfix γ m ell cTwist c φ
       zero_count := fun L g hg hne =>
         intrinsicSpace_zero_count (affineTowerDeg (p ^ f) ell places n)
           (card_affineTowerIdx (p ^ f) ell places n) brInf Pts movedBr np hnp_ne hnp_inf
           hnorm_good L g hg hne },
     rfl, rfl, rfl⟩

/-- **Final Uniform Split-Lang Point-Count Bound (`sum_splitLang_le_of_isDomain`)**:
for any finite extension `ιF : F →+* E` (`|F| = p^f`, `|E| = S^2`, `S = ringChar E ^ e`), any
`n` split finite places `γ : Fin n → E`, depths `m : Fin n → ℕ`, infinity depth `ell : ℕ`, and
twists `cTwist`, provided the moved-chart product tower is an integral domain at any split good
point `c` (supplied by `ProductTowerDomain.affineProductTower_isDomain` via `movedMobiusToFrac`)
and `D ^ 2 + 6 * D + 5 ≤ S` (with uniform `D = uniformPointBound_D`, `mTot = affineTowerDeg`), proves:
`∑_{x good} splitLangCount p f γ m ell cTwist x ≤ S ^ 2 + (2 * D + 4) * S + 2 * mTot`. -/
theorem sum_splitLang_le_of_isDomain {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (S : ℕ) (hQ : Fintype.card E = S ^ 2) (hS : ∃ e, S = ringChar E ^ e)
    (hSD : let places := placeSpecOfTwists γ m cTwist.1
           (uniformPointBound_D (p ^ f) ell places n) ^ 2 + 6 * uniformPointBound_D (p ^ f) ell places n + 5 ≤ S)
    (hDom : ∀ (c : E), (∀ i : Fin n, c ≠ γ i) →
      let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
      let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
      let places := placeSpecOfTwists γ m cTwist.1
      IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring) :
    let places := placeSpecOfTwists γ m cTwist.1
    (∑ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property) ≤
      S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
        2 * affineTowerDeg (p ^ f) ell places n := by
  intro places
  by_cases hex : ∃ x : { x : E // ∀ i : Fin n, x ≠ γ i },
      0 < splitLangCount p f γ m ell cTwist x.val x.property
  · obtain ⟨⟨c, hc⟩, hc_pos⟩ := hex
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
    letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
    obtain ⟨d, hdm, hdD, hdPts⟩ :=
      exists_movedTowerPointBoundData p f hq ιF hcardF hfix γ m ell cTwist c hc hc_pos (hDom c hc)
    have hPointBound := rationalPointCount_le d S hQ hS (by rwa [hdD])
    have hsum := sum_splitLang_eq_movedPts_add_excluded p f hq γ m ell cTwist c hc
    have hexcl := splitLangCount_le_mTot p f hq ιF hcardF hfix γ m ell cTwist c hc
    rw [hsum, ← hdPts]
    rw [hdm, hdD] at hPointBound
    calc
      d.Pts.card + splitLangCount p f γ m ell cTwist c hc
        ≤ (S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
            affineTowerDeg (p ^ f) ell places n) +
            affineTowerDeg (p ^ f) ell places n := Nat.add_le_add hPointBound hexcl
      _ = S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
            2 * affineTowerDeg (p ^ f) ell places n := by ring
  · have hall0 : ∀ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property = 0 := fun x => by
      by_contra hne
      exact hex ⟨x, Nat.pos_of_ne_zero hne⟩
    rw [Finset.sum_eq_zero fun x _ => hall0 x]
    exact Nat.zero_le _

end
end HayesCharacters.MovedPointBound

#print axioms HayesCharacters.MovedPointBound.validWildSeq_extends_of_card_eq
#print axioms HayesCharacters.MovedPointBound.kummer_and_wild_split_of_card_eq
#print axioms HayesCharacters.MovedPointBound.affineTower_split_branches
#print axioms HayesCharacters.MovedPointBound.affineTower_pullback_hom
#print axioms HayesCharacters.MovedPointBound.exists_movedInf_branches
#print axioms HayesCharacters.MovedPointBound.affineTowerBasis_cleared_integral
#print axioms HayesCharacters.MovedPointBound.movedTowerBasis_cleared_integral
#print axioms HayesCharacters.MovedPointBound.exists_movedTowerPointBoundData
#print axioms HayesCharacters.MovedPointBound.sum_splitLang_le_of_isDomain
