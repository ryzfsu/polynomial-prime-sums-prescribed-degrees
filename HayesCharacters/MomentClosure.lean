/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.WildStageInjMaps
public import HayesCharacters.ProductTowerDomain
public import HayesCharacters.MovedTowerDomainDescent
public import HayesCharacters.FullBoxMomentsClosure

/-! The geometric domain bridge and unconditional Weil–Hayes box moments. -/

@[expose] public section

open Polynomial HayesCharacters HayesCharacters.LaurentTower HayesCharacters.ProductTower
  HayesCharacters.TowerPoints HayesCharacters.TowerDomainDescent HayesCharacters.MomentAssembly
  HayesCharacters.MomentBounds

namespace HayesCharacters.MomentProof

noncomputable section
open Classical

/-- Convert a `TowerPoints.PlaceSpec E` along a field embedding `ι : E →+* E'` into a
`ProductTower.FinitePlaceSpec E'`. -/
def toFinitePlaceSpec {E E' : Type*} [Field E] [Field E'] (ι : E →+* E') (pl : PlaceSpec E) :
    FinitePlaceSpec E' where
  center := ι pl.center
  c₀ := ι pl.c₀
  hc₀ := fun h0 => pl.hc₀ (ι.injective (h0.trans (map_zero ι).symm))
  α := fun k => ι (pl.α k)
  β := fun k => ι (pl.β k)
  depth := pl.depth

/-- Explicit zero-`whnf` injective comparison embedding `genericClosureStage` (an `affineTowerStage`
specialization) into `ProductTower.genericProductStage (AlgebraicClosure E)` at every stage `n`. -/
theorem exists_genericClosureToProduct_injective (E : Type u) [Field E]
    (q : ℕ) (hq : 2 ≤ q) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ,
      ∃ ψ : (genericClosureStage E q hq ell α_inf β_inf places n).Ring →+*
          (genericProductStage (AlgebraicClosure E) q hq ell
            (fun k => algebraMap E (AlgebraicClosure E) (α_inf k))
            (fun k => algebraMap E (AlgebraicClosure E) (β_inf k))
            (fun i => toFinitePlaceSpec (algebraMap E (AlgebraicClosure E)) (places i)) n).Ring,
        Function.Injective ψ ∧
        ∀ b : FractionRing (AlgebraicClosure E)[X],
          ψ ((genericClosureStage E q hq ell α_inf β_inf places n).baseMap b) =
            (genericProductStage (AlgebraicClosure E) q hq ell
              (fun k => algebraMap E (AlgebraicClosure E) (α_inf k))
              (fun k => algebraMap E (AlgebraicClosure E) (β_inf k))
              (fun i => toFinitePlaceSpec (algebraMap E (AlgebraicClosure E)) (places i)) n).baseMap b
  | 0 =>
      let Ebar := AlgebraicClosure E
      let ι : E →+* Ebar := algebraMap E Ebar
      let Kbar := FractionRing Ebar[X]
      exists_pureWildTower_map_of_eq_fast (RingHom.id Kbar) Function.injective_id q hq
        (algebraMap Ebar[X] Kbar X)
        (fun k => ((algebraMap Ebar[X] Kbar).comp C) (ι (α_inf k)))
        (fun k => ((algebraMap Ebar[X] Kbar).comp C) (ι (β_inf k)))
        (algebraMap Ebar[X] Kbar X)
        (fun k => algebraMap Ebar[X] Kbar (C (ι (α_inf k))))
        (fun k => algebraMap Ebar[X] Kbar (C (ι (β_inf k)))) ell
        rfl
        (fun _ => by simp only [RingHom.id_apply, RingHom.comp_apply])
        (fun _ => by simp only [RingHom.id_apply, RingHom.comp_apply])
  | n + 1 => by
      let Ebar := AlgebraicClosure E
      let ι : E →+* Ebar := algebraMap E Ebar
      let Kbar := FractionRing Ebar[X]
      obtain ⟨ψPrev, hψPrev_inj, hψPrev_base⟩ :=
        exists_genericClosureToProduct_injective E q hq ell α_inf β_inf places n
      let prev₁ := genericClosureStage E q hq ell α_inf β_inf places n
      let prev₂ := genericProductStage Ebar q hq ell
        (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
        (fun i => toFinitePlaceSpec ι (places i)) n
      let pl := places n
      let uK : Kbar := (algebraMap Ebar[X] Kbar (X - C (ι pl.center)))⁻¹
      let cK : Kbar := algebraMap Ebar[X] Kbar (C (ι pl.c₀))
      let αK : ℕ → Kbar := fun k => algebraMap Ebar[X] Kbar (C (ι (pl.α k)))
      let βK : ℕ → Kbar := fun k => algebraMap Ebar[X] Kbar (C (ι (pl.β k)))
      obtain ⟨ψ, hψ_inj, hψ_base⟩ :=
        exists_twistedLangTower_map_of_eq_fast ψPrev hψPrev_inj q hq
          (prev₁.baseMap uK)
          (prev₁.baseMap (((algebraMap Ebar[X] Kbar).comp C) (ι pl.c₀)))
          (fun k => prev₁.baseMap (((algebraMap Ebar[X] Kbar).comp C) (ι (pl.α k))))
          (fun k => prev₁.baseMap (((algebraMap Ebar[X] Kbar).comp C) (ι (pl.β k))))
          (prev₂.baseMap uK) (prev₂.baseMap cK)
          (fun k => prev₂.baseMap (αK k)) (fun k => prev₂.baseMap (βK k))
          pl.depth
          (hψPrev_base uK)
          (by rw [RingHom.comp_apply]; exact hψPrev_base cK)
          (fun k => by rw [RingHom.comp_apply]; exact hψPrev_base (αK k))
          (fun k => by rw [RingHom.comp_apply]; exact hψPrev_base (βK k))
      refine ⟨ψ, hψ_inj, fun b => ?_⟩
      change ψ ((iterWildStage _ _ _ _ _ _ _).baseMap (prev₁.baseMap b)) =
        (iterWildStage _ _ _ _ _ _ _).baseMap (prev₂.baseMap b)
      rw [hψ_base (prev₁.baseMap b), hψPrev_base b]

/-- Unconditional discharge of `GenericClosureDomainHyp` via `ProductTower.genericProductTower_isDomain`. -/
theorem genericClosureDomainHyp_proved : GenericClosureDomainHyp := by
  intro E instField p f instCharP hp hf hq ell α_inf β_inf places n hdist
  let Ebar := AlgebraicClosure E
  let ι : E →+* Ebar := algebraMap E Ebar
  haveI : CharP Ebar p := charP_of_injective_algebraMap ι.injective p
  have hdistBar : ∀ i j : Fin n,
      (toFinitePlaceSpec ι (places i.val)).center =
        (toFinitePlaceSpec ι (places j.val)).center → i = j :=
    fun i j hij => hdist i j (ι.injective hij)
  haveI : IsDomain (genericProductStage Ebar (p ^ f) hq ell
      (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
      (fun i => toFinitePlaceSpec ι (places i)) n).Ring :=
    genericProductTower_isDomain Ebar p f hp hf hq ell
      (fun k => ι (α_inf k)) (fun k => ι (β_inf k))
      (fun i => toFinitePlaceSpec ι (places i)) n hdistBar
  obtain ⟨ψ, hψ_inj, _⟩ :=
    exists_genericClosureToProduct_injective E (p ^ f) hq ell α_inf β_inf places n
  exact isDomain_of_injective_ringHom ψ hψ_inj

/-- **Unconditional `FullBoxMomentsF3`** (every full-box moment bound over `F_3[t]`). -/
theorem unconditional_fullBoxMomentsF3 : FullBoxMomentsF3 :=
  fullBoxMomentsF3_of_genericClosureDomain genericClosureDomainHyp_proved

/-- **Unconditional `WeilHayesF3Le`**. -/
theorem weilHayes_bound_from_moments : WeilHayesF3Le :=
  weilHayesF3Le_of_genericClosureDomain genericClosureDomainHyp_proved

end
end HayesCharacters.MomentProof

#print axioms HayesCharacters.MomentProof.exists_genericClosureToProduct_injective
#print axioms HayesCharacters.MomentProof.genericClosureDomainHyp_proved
#print axioms HayesCharacters.MomentProof.unconditional_fullBoxMomentsF3
#print axioms HayesCharacters.MomentProof.weilHayes_bound_from_moments

namespace HayesCharacters

/--
Let M be any monic polynomial over F₃, let ℓ be any natural number,
and let χ be any nontrivial complex-valued character of the product
of the unit group of F₃[t]/(M) and the group of truncated leading
coefficients 1 + u F₃[u]/(u^(ℓ+1)). There exists a finite list of complex
numbers α of length at most deg M + ℓ − 1, with natural-number
subtraction, such that each |α| is at most √3. For every natural number
n, including zero, the coefficient of z^n in the product of (1 − αz)
over the list is the sum of the extended character values over all
monic polynomials P of degree n. The value is zero if the class of P
modulo M is a nonunit. Otherwise it is χ evaluated on that class and
the truncation modulo u^(ℓ+1) of u^n P(1/u).
-/
theorem weilHayes_moment_bound : MomentBounds.WeilHayesF3Le :=
  HayesCharacters.MomentProof.weilHayes_bound_from_moments

end HayesCharacters
