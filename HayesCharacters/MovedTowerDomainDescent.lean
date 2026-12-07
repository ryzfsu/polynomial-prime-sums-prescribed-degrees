/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.ProductTowerStepMap
public import HayesCharacters.WildStageInjMaps
public import HayesCharacters.ProductTowerPointEquiv
public import HayesCharacters.MovedTowerPointBoundBridge

/-! # MovedTowerDomainDescent -/

@[expose] public section

open Polynomial HayesCharacters.LaurentTower HayesCharacters.ProductTower
  HayesCharacters.TowerPoints HayesCharacters.MovedPointBound HayesCharacters.LangFiberCorrespondence
  HayesCharacters.MomentBounds
open scoped BigOperators

namespace HayesCharacters.TowerDomainDescent

noncomputable section
open Classical

/-! ### 1. Functorial embedding across `affineTowerStage` and `AlgebraicClosure E` descent -/

/-- Push a `PlaceSpec E` forward along a field embedding `ι : E →+* E'`. -/
def mapPlaceSpec {E E' : Type*} [Field E] [Field E'] (ι : E →+* E') (pl : PlaceSpec E) : PlaceSpec E' where
  center := ι pl.center
  c₀ := ι pl.c₀
  hc₀ := fun h0 => pl.hc₀ (ι.injective (h0.trans (map_zero ι).symm))
  α := fun k => ι (pl.α k)
  β := fun k => ι (pl.β k)
  depth := pl.depth

/-- General injective base-change functoriality for `affineTowerStage` (simultaneously handling
field extension `ι : E →+* E'` and base ring embedding `φ : B₁ →+* B₂`). -/
theorem exists_affineTower_map_injective {E E' B₁ B₂ : Type u}
    [Field E] [Field E'] [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂]
    (ι : E →+* E') (φ : B₁ →+* B₂) (hφ : Function.Injective φ)
    (q : ℕ) (hq : 2 ≤ q)
    (x₁ : B₁) (c₁ : E →+* B₁) (u₁ : ℕ → B₁)
    (x₂ : B₂) (c₂ : E' →+* B₂) (u₂ : ℕ → B₂)
    (hx : φ x₁ = x₂) (hc : ∀ e : E, φ (c₁ e) = c₂ (ι e))
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ,
      (∀ i < n, φ (u₁ i) = u₂ i) →
      ∃ ψ : (affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).Ring →+*
          (affineTowerStage q hq x₂ c₂ u₂ ell (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
            (fun i => mapPlaceSpec ι (places i)) n).Ring,
        Function.Injective ψ ∧
        ∀ b : B₁, ψ ((affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).baseMap b) =
          (affineTowerStage q hq x₂ c₂ u₂ ell (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
            (fun i => mapPlaceSpec ι (places i)) n).baseMap (φ b)
  | 0, _ =>
      exists_pureWildTower_map_of_eq_fast φ hφ q hq
        x₁ (fun k => c₁ (α_inf k)) (fun k => c₁ (β_inf k))
        x₂ (fun k => c₂ (ι (α_inf k))) (fun k => c₂ (ι (β_inf k))) ell
        hx (fun k => hc (α_inf k)) (fun k => hc (β_inf k))
  | n + 1, hu => by
      obtain ⟨ψPrev, hψPrev_inj, hψPrev_base⟩ :=
        exists_affineTower_map_injective ι φ hφ q hq x₁ c₁ u₁ x₂ c₂ u₂ hx hc ell α_inf β_inf places n
          (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      let prev₁ := affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n
      let prev₂ := affineTowerStage q hq x₂ c₂ u₂ ell (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
        (fun i => mapPlaceSpec ι (places i)) n
      let pl := places n
      obtain ⟨ψ, hψ_inj, hψ_base⟩ :=
        exists_twistedLangTower_map_of_eq_fast ψPrev hψPrev_inj q hq
          (prev₁.baseMap (u₁ n)) (prev₁.baseMap (c₁ pl.c₀))
          (fun k => prev₁.baseMap (c₁ (pl.α k))) (fun k => prev₁.baseMap (c₁ (pl.β k)))
          (prev₂.baseMap (u₂ n)) (prev₂.baseMap (c₂ (ι pl.c₀)))
          (fun k => prev₂.baseMap (c₂ (ι (pl.α k)))) (fun k => prev₂.baseMap (c₂ (ι (pl.β k))))
          pl.depth
          (by rw [hψPrev_base, hu n (Nat.lt_succ_self n)])
          (by rw [hψPrev_base, hc pl.c₀])
          (fun k => by rw [hψPrev_base, hc (pl.α k)])
          (fun k => by rw [hψPrev_base, hc (pl.β k)])
      refine ⟨ψ, hψ_inj, fun b => ?_⟩
      change ψ ((iterWildStage _ _ _ _ _ _ _).baseMap (prev₁.baseMap b)) =
        (iterWildStage _ _ _ _ _ _ _).baseMap (prev₂.baseMap (φ b))
      rw [hψ_base (prev₁.baseMap b), hψPrev_base b]

/-- Generic product tower over `FractionRing (AlgebraicClosure E)[X]`, definitionally identical in
underlying ring carrier to `ProductTower.genericProductStage (AlgebraicClosure E)`. -/
def genericClosureStage (E : Type u) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) (n : ℕ) :
    AffineStage (FractionRing (AlgebraicClosure E)[X]) :=
  let Ebar := AlgebraicClosure E
  let ι : E →+* Ebar := algebraMap E Ebar
  let Kbar := FractionRing Ebar[X]
  affineTowerStage q hq
    (algebraMap Ebar[X] Kbar X)
    ((algebraMap Ebar[X] Kbar).comp C)
    (fun i => (algebraMap Ebar[X] Kbar (X - C (ι (places i).center)))⁻¹)
    ell (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
    (fun i => mapPlaceSpec ι (places i)) n

/-- Canonical field embedding `FractionRing E[X] →+* FractionRing (AlgebraicClosure E)[X]`. -/
def fracToClosureFrac (E : Type u) [Field E] :
    FractionRing E[X] →+* FractionRing (AlgebraicClosure E)[X] :=
  let Ebar := AlgebraicClosure E
  let ι : E →+* Ebar := algebraMap E Ebar
  let fPoly : E[X] →+* FractionRing Ebar[X] :=
    (algebraMap Ebar[X] (FractionRing Ebar[X])).comp (Polynomial.mapRingHom ι)
  IsLocalization.lift (M := nonZeroDivisors E[X]) (g := fPoly) fun ⟨P, hP⟩ => by
    have hP_ne : P ≠ 0 := nonZeroDivisors.ne_zero hP
    have hmap_ne : P.map ι ≠ 0 := fun h0 =>
      hP_ne (Polynomial.map_injective ι ι.injective (h0.trans (Polynomial.map_zero ι).symm))
    have hne : algebraMap Ebar[X] (FractionRing Ebar[X]) (P.map ι) ≠ 0 := fun h0 =>
      hmap_ne (IsFractionRing.injective Ebar[X] (FractionRing Ebar[X]) (h0.trans (map_zero _).symm))
    exact isUnit_iff_ne_zero.mpr hne

/-- Injective embedding `MovedBase E c γ →+* FractionRing (AlgebraicClosure E)[X]` combining
`movedMobiusToFrac c γ` with `fracToClosureFrac E`. -/
def movedToClosureFrac {E : Type u} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    MovedBase E c γ →+* FractionRing (AlgebraicClosure E)[X] :=
  (fracToClosureFrac E).comp (movedMobiusToFrac c γ)

theorem movedToClosureFrac_injective {E : Type u} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    Function.Injective (movedToClosureFrac c γ) :=
  (fracToClosureFrac E).injective.comp (movedMobiusToFrac_injective c γ)

theorem movedToClosureFrac_const {E : Type u} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (e : E) :
    movedToClosureFrac c γ (movedConst c γ e) =
      algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X])
        (C (algebraMap E (AlgebraicClosure E) e)) := by
  unfold movedToClosureFrac fracToClosureFrac
  dsimp only
  rw [RingHom.comp_apply, movedMobiusToFrac_const, IsLocalization.lift_eq]
  change algebraMap _ _ ((C e).map (algebraMap E (AlgebraicClosure E))) = _
  rw [Polynomial.map_C]

theorem movedToClosureFrac_X {E : Type u} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedToClosureFrac c γ (movedX c γ) =
      algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X]) X := by
  unfold movedToClosureFrac fracToClosureFrac
  dsimp only
  rw [RingHom.comp_apply, movedMobiusToFrac_X, IsLocalization.lift_eq]
  change algebraMap _ _ (X.map (algebraMap E (AlgebraicClosure E))) = _
  rw [Polynomial.map_X]

theorem movedToClosureFrac_U {E : Type u} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (i : Fin n) :
    movedToClosureFrac c γ (movedU c γ i) =
      (algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X])
        (X - C (algebraMap E (AlgebraicClosure E) (γ i))))⁻¹ := by
  unfold movedToClosureFrac fracToClosureFrac
  dsimp only
  rw [RingHom.comp_apply, movedMobiusToFrac_U, map_inv₀, IsLocalization.lift_eq]
  congr 1
  change algebraMap _ _ ((X - C (γ i)).map (algebraMap E (AlgebraicClosure E))) = _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- **Descent of `IsDomain` from `AlgebraicClosure E` to any field `E`**:
if the generic product tower over `FractionRing (AlgebraicClosure E)[X]` is an integral domain,
then `(movedTowerStage ...).Ring` over `MovedBase E c γ` is an integral domain for EVERY `c : E`! -/
theorem movedTower_isDomain_of_closureGeneric {E : Type u} [Field E] {n : ℕ}
    (q : ℕ) (hq : 2 ≤ q) (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hDom : IsDomain (genericClosureStage E q hq ell α_inf β_inf places n).Ring) :
    IsDomain (movedTowerStage (n := n) q hq c ell α_inf β_inf places).Ring := by
  let γ : Fin n → E := fun i => (places i.val).center
  obtain ⟨ψ, hψ_inj, _⟩ :=
    exists_affineTower_map_injective (algebraMap E (AlgebraicClosure E))
      (movedToClosureFrac c γ) (movedToClosureFrac_injective c γ) q hq
      (movedX c γ) (movedConst c γ) (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0)
      (algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X]) X)
      ((algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X])).comp C)
      (fun i => (algebraMap (AlgebraicClosure E)[X] (FractionRing (AlgebraicClosure E)[X])
        (X - C (algebraMap E (AlgebraicClosure E) (places i).center)))⁻¹)
      (movedToClosureFrac_X c γ) (movedToClosureFrac_const c γ) ell α_inf β_inf places n
      (fun i hi => by
        rw [dite_eq_left hi]
        exact movedToClosureFrac_U c γ ⟨i, hi⟩)
  let ψClosure : _ →+* (genericClosureStage E q hq ell α_inf β_inf places n).Ring := ψ
  letI : IsDomain (genericClosureStage E q hq ell α_inf β_inf places n).Ring := hDom
  exact isDomain_of_injective_ringHom ψClosure hψ_inj

/-- **Uniform Split-Lang Bound Descending Directly From `AlgebraicClosure E` Domain Hypothesis**:
eliminates `hDom` in `MovedTowerPointBoundBridge.sum_splitLang_le_of_isDomain` for all `c : E`. -/
theorem sum_splitLang_le_of_closureGeneric {F E : Type u}
    [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (S : ℕ) (hQ : Fintype.card E = S ^ 2) (hS : ∃ e, S = ringChar E ^ e)
    (hSD : let places := placeSpecOfTwists γ m cTwist.1
           (uniformPointBound_D (p ^ f) ell places n) ^ 2 + 6 * uniformPointBound_D (p ^ f) ell places n + 5 ≤ S)
    (hDomClosure :
      let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
      let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
      let places := placeSpecOfTwists γ m cTwist.1
      IsDomain (genericClosureStage E (p ^ f) hq ell α_inf β_inf places n).Ring) :
    let places := placeSpecOfTwists γ m cTwist.1
    (∑ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property) ≤
      S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
        2 * affineTowerDeg (p ^ f) ell places n :=
  sum_splitLang_le_of_isDomain p f hq ιF hcardF hfix γ m ell cTwist S hQ hS hSD
    (fun c _ => movedTower_isDomain_of_closureGeneric (p ^ f) hq c ell _ _ _ hDomClosure)

end
end HayesCharacters.TowerDomainDescent

#print axioms HayesCharacters.TowerDomainDescent.exists_affineTower_map_injective
#print axioms HayesCharacters.TowerDomainDescent.movedToClosureFrac_injective
#print axioms HayesCharacters.TowerDomainDescent.movedTower_isDomain_of_closureGeneric
#print axioms HayesCharacters.TowerDomainDescent.sum_splitLang_le_of_closureGeneric
