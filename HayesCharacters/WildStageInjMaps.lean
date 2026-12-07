/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.ProductTowerStepMap

@[expose] public section

open Polynomial HayesCharacters.LaurentTower HayesCharacters.ProductTower
open scoped BigOperators

namespace HayesCharacters.TowerDomainDescent

noncomputable section
open Classical

/-! ### 1. Direct `stepPolyMapEq` (zero `Eq.rec`, zero `RingEquiv`, zero `whnf` timeout) -/

/-- Direct functorial ring hom `AdjoinRoot (stepPoly d c₁ a₁) →+* AdjoinRoot (stepPoly d c₂ a₂)`
when `φ c₁ = c₂` and `φ a₁ = a₂`, avoiding `subst`/`Eq.rec` and `RingHom.comp` altogether. -/
def stepPolyMapEq {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c₁ a₁ : K) (c₂ a₂ : L) (hc : φ c₁ = c₂) (ha : φ a₁ = a₂) :
    AdjoinRoot (stepPoly d c₁ a₁) →+* AdjoinRoot (stepPoly d c₂ a₂) :=
  AdjoinRoot.lift ((AdjoinRoot.of (stepPoly d c₂ a₂)).comp φ)
    (AdjoinRoot.root (stepPoly d c₂ a₂)) (by
      rw [← Polynomial.eval₂_map]
      rw [show (stepPoly d c₁ a₁).map φ = stepPoly d c₂ a₂ by simp [stepPoly, hc, ha]]
      exact AdjoinRoot.eval₂_root _)

theorem stepPolyMapEq_of {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c₁ a₁ : K) (c₂ a₂ : L) (hc : φ c₁ = c₂) (ha : φ a₁ = a₂) (x : K) :
    stepPolyMapEq φ d c₁ a₁ c₂ a₂ hc ha (AdjoinRoot.of (stepPoly d c₁ a₁) x) =
      AdjoinRoot.of (stepPoly d c₂ a₂) (φ x) :=
  AdjoinRoot.lift_of _

theorem stepPolyMapEq_root {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c₁ a₁ : K) (c₂ a₂ : L) (hc : φ c₁ = c₂) (ha : φ a₁ = a₂) :
    stepPolyMapEq φ d c₁ a₁ c₂ a₂ hc ha (AdjoinRoot.root (stepPoly d c₁ a₁)) =
      AdjoinRoot.root (stepPoly d c₂ a₂) :=
  AdjoinRoot.lift_root _

theorem stepPolyMapEq_injective {K L : Type*} [CommRing K] [Nontrivial K]
    [CommRing L] [Nontrivial L] (φ : K →+* L) (hφ : Function.Injective φ)
    (d : ℕ) (hd : 1 ≤ d) (c₁ a₁ : K) (c₂ a₂ : L)
    (hc₁ : c₁ = 0 ∨ 2 ≤ d) (hc : φ c₁ = c₂) (ha : φ a₁ = a₂) :
    Function.Injective (stepPolyMapEq φ d c₁ a₁ c₂ a₂ hc ha) := by
  have hc₂ : c₂ = 0 ∨ 2 ≤ d := hc₁.imp (fun h => by rw [← hc, h, map_zero]) id
  let bA := stepBasis (R := K) hd c₁ a₁ hc₁
  let bB := stepBasis (R := L) hd c₂ a₂ hc₂
  refine free_extension_map_injective φ hφ bA bB (stepPolyMapEq φ d c₁ a₁ c₂ a₂ hc ha) ?_ ?_
  · intro x
    exact stepPolyMapEq_of φ d c₁ a₁ c₂ a₂ hc ha x
  · intro i
    dsimp only [bA, bB]
    rw [stepBasis_apply, stepBasis_apply, map_pow, stepPolyMapEq_root]

/-! ### 2. Opaque zero-`whnf` injective stage morphisms -/

/-- Opaque injective morphism between two `WildChainStage`s over a base hom `φ : B₁ →+* B₂`. -/
structure WildStageInjHom {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (φ : B₁ →+* B₂) (st₁ : WildChainStage B₁) (st₂ : WildChainStage B₂) (s : ℕ) where
  toRingHom : st₁.Ring →+* st₂.Ring
  injective : Function.Injective toRingHom
  map_base : ∀ b : B₁, toRingHom (st₁.baseMap b) = st₂.baseMap (φ b)
  map_w : ∀ t ≤ s, toRingHom (st₁.w t) = st₂.w t

/-- Opaque single-step functoriality for `nextWildStage` via direct `stepPolyMapEq`. -/
def nextWildStageInjHom {B₁ B₂ : Type u} [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂]
    (φ : B₁ →+* B₂) (q : ℕ) (hq : 2 ≤ q)
    (u₁ : B₁) (α₁ β₁ : ℕ → B₁) (u₂ : B₂) (α₂ β₂ : ℕ → B₂)
    (hu : φ u₁ = u₂) (hα : ∀ k, φ (α₁ k) = α₂ k) (hβ : ∀ k, φ (β₁ k) = β₂ k)
    (s : ℕ) (st₁ : WildChainStage B₁) (st₂ : WildChainStage B₂)
    (h : WildStageInjHom φ st₁ st₂ s) :
    WildStageInjHom φ (nextWildStage q hq u₁ α₁ β₁ s st₁) (nextWildStage q hq u₂ α₂ β₂ s st₂) (s + 1) := by
  let rhs₁ : st₁.Ring := -st₁.baseMap u₁ * st₁.w s + wildPerturb u₁ α₁ β₁ s st₁
  let rhs₂ : st₂.Ring := -st₂.baseMap u₂ * st₂.w s + wildPerturb u₂ α₂ β₂ s st₂
  have hrhs : h.toRingHom rhs₁ = rhs₂ := by
    dsimp only [rhs₁, rhs₂, wildPerturb]
    simp only [map_add, map_mul, map_neg, map_sum, h.map_base, hu, hβ, h.map_w s le_rfl]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    simp only [map_mul, map_sub, h.map_base, hu, hα, h.map_w (s + 1 - k) (by omega),
      h.map_w (s - k) (by omega)]
  let g : AdjoinRoot (stepPoly q 1 rhs₁) →+* AdjoinRoot (stepPoly q 1 rhs₂) :=
    stepPolyMapEq h.toRingHom q 1 rhs₁ 1 rhs₂ (map_one h.toRingHom) hrhs
  have hg_inj : Function.Injective g :=
    stepPolyMapEq_injective h.toRingHom h.injective q (by omega) 1 rhs₁ 1 rhs₂
      (Or.inr hq) (map_one h.toRingHom) hrhs
  refine
    { toRingHom := g
      injective := hg_inj
      map_base := fun b => by
        dsimp only [nextWildStage]
        change g (AdjoinRoot.of (stepPoly q 1 rhs₁) (st₁.baseMap b)) =
          AdjoinRoot.of (stepPoly q 1 rhs₂) (st₂.baseMap (φ b))
        rw [stepPolyMapEq_of, h.map_base]
      map_w := fun t ht => by
        dsimp only [nextWildStage]
        change g (if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root (stepPoly q 1 rhs₁)
              else AdjoinRoot.of (stepPoly q 1 rhs₁) (st₁.w t)) =
          if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root (stepPoly q 1 rhs₂)
            else AdjoinRoot.of (stepPoly q 1 rhs₂) (st₂.w t)
        by_cases ht0 : t = 0
        · subst ht0; rw [ite_eq_left rfl, ite_eq_left rfl, map_one]
        · rw [ite_eq_right ht0, ite_eq_right ht0]
          by_cases htop : t = s + 1
          · subst htop; rw [ite_eq_left rfl, ite_eq_left rfl]
            exact stepPolyMapEq_root h.toRingHom q 1 rhs₁ 1 rhs₂ (map_one h.toRingHom) hrhs
          · rw [ite_eq_right htop, ite_eq_right htop]
            rw [stepPolyMapEq_of, h.map_w t (by omega)] }

/-- Fast zero-`whnf` induction for `iterWildStage` injective morphisms. -/
def iterWildStageInjHom {B₁ B₂ : Type u} [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂]
    (φ : B₁ →+* B₂) (q : ℕ) (hq : 2 ≤ q)
    (u₁ : B₁) (α₁ β₁ : ℕ → B₁) (u₂ : B₂) (α₂ β₂ : ℕ → B₂)
    (hu : φ u₁ = u₂) (hα : ∀ k, φ (α₁ k) = α₂ k) (hβ : ∀ k, φ (β₁ k) = β₂ k)
    (st1_0 : WildChainStage B₁) (st2_0 : WildChainStage B₂)
    (h₀ : WildStageInjHom φ st1_0 st2_0 0) :
    ∀ s : ℕ, WildStageInjHom φ (iterWildStage q hq u₁ α₁ β₁ st1_0 s)
      (iterWildStage q hq u₂ α₂ β₂ st2_0 s) s
  | 0 => h₀
  | s + 1 =>
      nextWildStageInjHom φ q hq u₁ α₁ β₁ u₂ α₂ β₂ hu hα hβ s
        (iterWildStage q hq u₁ α₁ β₁ st1_0 s)
        (iterWildStage q hq u₂ α₂ β₂ st2_0 s)
        (iterWildStageInjHom φ q hq u₁ α₁ β₁ u₂ α₂ β₂ hu hα hβ st1_0 st2_0 h₀ s)

/-- Zero-`whnf` injective functoriality for `PureWildTower`. -/
theorem exists_pureWildTower_map_of_eq_fast {B₁ B₂ : Type u}
    [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂]
    (φ : B₁ →+* B₂) (hφ : Function.Injective φ) (q : ℕ) (hq : 2 ≤ q)
    (u₁ : B₁) (α₁ β₁ : ℕ → B₁) (u₂ : B₂) (α₂ β₂ : ℕ → B₂) (ell : ℕ)
    (hu : φ u₁ = u₂) (hα : ∀ k, φ (α₁ k) = α₂ k) (hβ : ∀ k, φ (β₁ k) = β₂ k) :
    ∃ ψ : PureWildTower B₁ q hq u₁ α₁ β₁ ell →+* PureWildTower B₂ q hq u₂ α₂ β₂ ell,
      Function.Injective ψ ∧
      ∀ b : B₁, ψ ((iterWildStage q hq u₁ α₁ β₁ (initPureWildStage B₁) ell).baseMap b) =
        (iterWildStage q hq u₂ α₂ β₂ (initPureWildStage B₂) ell).baseMap (φ b) := by
  let h₀ : WildStageInjHom φ (initPureWildStage B₁) (initPureWildStage B₂) 0 :=
    { toRingHom := φ
      injective := hφ
      map_base := fun _ => rfl
      map_w := fun _ _ => map_one φ }
  let res := iterWildStageInjHom φ q hq u₁ α₁ β₁ u₂ α₂ β₂ hu hα hβ
    (initPureWildStage B₁) (initPureWildStage B₂) h₀ ell
  exact ⟨res.toRingHom, res.injective, res.map_base⟩

/-- Zero-`whnf` injective functoriality for `TwistedLangTower`. -/
theorem exists_twistedLangTower_map_of_eq_fast {B₁ B₂ : Type u}
    [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂]
    (φ : B₁ →+* B₂) (hφ : Function.Injective φ) (q : ℕ) (hq : 2 ≤ q)
    (u₁ c₁ : B₁) (α₁ β₁ : ℕ → B₁) (u₂ c₂ : B₂) (α₂ β₂ : ℕ → B₂) (m : ℕ)
    (hu : φ u₁ = u₂) (hc : φ c₁ = c₂)
    (hα : ∀ k, φ (α₁ k) = α₂ k) (hβ : ∀ k, φ (β₁ k) = β₂ k) :
    ∃ ψ : TwistedLangTower B₁ q hq u₁ c₁ α₁ β₁ m →+* TwistedLangTower B₂ q hq u₂ c₂ α₂ β₂ m,
      Function.Injective ψ ∧
      ∀ b : B₁, ψ ((iterWildStage q hq u₁ α₁ β₁ (initKummerStage B₁ q hq u₁ c₁) m).baseMap b) =
        (iterWildStage q hq u₂ α₂ β₂ (initKummerStage B₂ q hq u₂ c₂) m).baseMap (φ b) := by
  have ha : φ (-c₁ * u₁) = -c₂ * u₂ := by rw [map_mul, map_neg, hc, hu]
  let g₀ : AdjoinRoot (stepPoly (q - 1) 0 (-c₁ * u₁)) →+* AdjoinRoot (stepPoly (q - 1) 0 (-c₂ * u₂)) :=
    stepPolyMapEq φ (q - 1) 0 (-c₁ * u₁) 0 (-c₂ * u₂) (map_zero φ) ha
  have hg₀_inj : Function.Injective g₀ :=
    stepPolyMapEq_injective φ hφ (q - 1) (by omega) 0 (-c₁ * u₁) 0 (-c₂ * u₂)
      (Or.inl rfl) (map_zero φ) ha
  let h₀ : WildStageInjHom φ (initKummerStage B₁ q hq u₁ c₁) (initKummerStage B₂ q hq u₂ c₂) 0 :=
    { toRingHom := g₀
      injective := hg₀_inj
      map_base := fun b => by
        dsimp only [initKummerStage]
        exact stepPolyMapEq_of φ (q - 1) 0 (-c₁ * u₁) 0 (-c₂ * u₂) (map_zero φ) ha b
      map_w := fun _ _ => map_one g₀ }
  let res := iterWildStageInjHom φ q hq u₁ α₁ β₁ u₂ α₂ β₂ hu hα hβ
    (initKummerStage B₁ q hq u₁ c₁) (initKummerStage B₂ q hq u₂ c₂) h₀ m
  exact ⟨res.toRingHom, res.injective, res.map_base⟩

end
end HayesCharacters.TowerDomainDescent

#print axioms HayesCharacters.TowerDomainDescent.stepPolyMapEq_injective
#print axioms HayesCharacters.TowerDomainDescent.exists_pureWildTower_map_of_eq_fast
#print axioms HayesCharacters.TowerDomainDescent.exists_twistedLangTower_map_of_eq_fast
