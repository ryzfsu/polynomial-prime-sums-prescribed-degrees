/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.F3MomentsAll
public import HayesCharacters.WildSplitCRTDict
public import HayesCharacters.LangTowerPointEquiv
public import HayesCharacters.ProductTowerPointEquiv
public import HayesCharacters.MovedTowerPointBoundBridge
public import HayesCharacters.MovedTowerDomainDescent

/-! Full-box moment bounds and the Weil–Hayes estimate from a generic domain hypothesis. -/

@[expose] public section

open Polynomial HayesCharacters HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence HayesCharacters.TowerPoints HayesCharacters.MovedPointBound
  HayesCharacters.TowerDomainDescent
open scoped BigOperators

namespace HayesCharacters.MomentAssembly

noncomputable section
open Classical

/-- The single remaining generic-domain hypothesis over `AlgebraicClosure E` (matches
`ProductTowerDomain.genericProductTower_isDomain (AlgebraicClosure E)` verbatim). -/
def GenericClosureDomainHyp : Prop :=
  ∀ (E : Type) [Field E] (p f : ℕ) [CharP E p] (hp : 2 ≤ p) (hf : 1 ≤ f) (hq : 2 ≤ p ^ f)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) (n : ℕ),
    (∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j) →
    IsDomain (genericClosureStage E (p ^ f) hq ell α_inf β_inf places n).Ring

private theorem charP_of_zmod3_alg' (E : Type*) [Field E] [Algebra (ZMod 3) E] : CharP E 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) E).injective 3

private theorem galoisField_card_eq' (n : ℕ) (hn : 0 < n) [Fintype (GaloisField 3 n)] :
    Fintype.card (GaloisField 3 n) = 3 ^ n :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 n hn.ne')

private theorem frobTruncUnitsHom_eq_frobTruncUnits (E : Type*) [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) (u : (Truncated E m)ˣ) :
    frobTruncUnitsHom E p f m u = frobTruncUnits E p f m u := by
  apply Units.ext
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective u.val
  change frobTruncRingHom E p f m u.val = frobTruncRing E p f m u.val
  rw [← hP]; rfl

private theorem frobTopHom_eq_frobTopEndo (E : Type*) [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ell : ℕ) (t : Top E ell) :
    frobTopHom E p f ell t = frobTopEndo E p f ell t :=
  Subtype.ext (frobTruncUnitsHom_eq_frobTruncUnits E p f ell t.val)

private def truncFintype' (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m) :=
  Fintype.ofEquiv (Fin ((X : K[X]) ^ (m + 1)).natDegree → K)
    (AdjoinRoot.powerBasisAux' (monic_X_pow (R := K) (m + 1))).equivFun.toEquiv.symm

private def truncUnitsFintype' (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m)ˣ := by
  letI := truncFintype' K m
  exact Fintype.ofFinite _

private def topFintype' (K : Type*) [Field K] [Fintype K] (ell : ℕ) :
    Fintype (Top K ell) := by
  letI := truncUnitsFintype' K ell
  exact Fintype.ofFinite _

private theorem nat_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      omega

/-- **Main Moment-Closure Theorem (`fullBoxMomentsF3_of_genericClosureDomain`)**:
derives `FullBoxMomentsF3` from `GenericClosureDomainHyp` by feeding
`MovedTowerDomainDescent.sum_splitLang_le_of_closureGeneric` directly into
`WildSplitCRTDict.fullBoxMomentsF3_of_split_lang_counts` (and checked `F3MomentAssembly` `148107`). -/
theorem fullBoxMomentsF3_of_genericClosureDomain (hDomAll : GenericClosureDomainHyp) :
    FullBoxMomentsF3 := by
  apply fullBoxMomentsF3_of_split_lang_counts
  intro M hM ell s F ι_F instF
  letI : Fintype F := instF
  have hs_pos : 0 < s := splitStride_pos M
  have hs_even : Even s := splitStride_even M
  obtain ⟨s₀, hs₀_eq⟩ := hs_even
  have hs_eq2 : s = 2 * s₀ := by omega
  have hs₀_pos : 1 ≤ s₀ := by omega
  have hF_card : Fintype.card F = 3 ^ s := galoisField_card_eq' s hs_pos
  have hq : 2 ≤ 3 ^ s := by
    have h1 : 3 ^ 1 ≤ 3 ^ s := Nat.pow_le_pow_right (by norm_num) hs_pos
    omega
  -- Uniform PointBound constants depending ONLY on `(M, ell)` (independent of `r`, `E`, `ι_FE`, `c_h`)!
  let I_M := { γ : F // γ ∈ (M.map ι_F).roots.toFinset }
  let n : ℕ := Fintype.card I_M
  let eI : I_M ≃ Fin n := Fintype.equivFin I_M
  let m_fin : Fin n → ℕ := fun i => splitRootTrunc ι_F M (eI.symm i)
  let mTot_M : ℕ := (3 ^ s) ^ ell * ∏ i : Fin n, (3 ^ s - 1) * (3 ^ s) ^ (m_fin i)
  let clearMax_M : ℕ := (n + 1) * (3 ^ s * ell * ell +
    ∑ i : Fin n, (3 ^ s + 3 ^ s * m_fin i * m_fin i))
  let D_M : ℕ := mTot_M * clearMax_M + 1
  let N : ℕ := D_M ^ 2 + 6 * D_M + 5
  let A : ℝ := (2 * D_M + 4 + 2 * mTot_M : ℕ)
  refine ⟨N, A, Nat.cast_nonneg _, ?_⟩
  intro r hrN hr_pos instE instCharE E ι_FE_alg instGE c_h bad
  letI : Fintype E := instE
  letI : CharP E 3 := instCharE
  letI : Fintype (SplitBoxGroupE F E ι_F M ell) := instGE
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let γ_fin : Fin n → E := fun i => ι_FE_alg (eI.symm i).val
  -- Match the uniform parameters with `affineTowerDeg` and `uniformPointBound_D`
  let eGroup : SplitBoxGroupE F E ι_F M ell ≃
      ((∀ i : Fin n, (Truncated E (m_fin i))ˣ) × Top E ell) :=
    Equiv.prodCongr
      (Equiv.piCongrLeft' (fun γ : I_M => (Truncated E (splitRootTrunc ι_F M γ))ˣ) eI)
      (Equiv.refl (Top E ell))
  let cTwist : (∀ i : Fin n, (Truncated E (m_fin i))ˣ) × Top E ell := eGroup c_h
  let places := placeSpecOfTwists γ_fin m_fin cTwist.1
  have hm_eq : affineTowerDeg (3 ^ s) ell places n = mTot_M := by
    unfold affineTowerDeg mTot_M
    refine congrArg ((3 ^ s) ^ ell * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have hd : (places i.val).depth = m_fin i := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    rw [hd]
  have hD_eq : uniformPointBound_D (3 ^ s) ell places n = D_M := by
    unfold uniformPointBound_D uniformClearMax D_M clearMax_M
    have hsum :
        (∑ i : Fin n, (3 ^ s + 3 ^ s * (places i.val).depth * (places i.val).depth)) =
          ∑ i : Fin n, (3 ^ s + 3 ^ s * m_fin i * m_fin i) :=
      Finset.sum_congr rfl fun i _ => by
        have hd : (places i.val).depth = m_fin i := by
          dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
        rw [hd]
    rw [hm_eq, hsum]
  -- Check field-size and `S = 3 ^ (s₀ * r)` arithmetic
  let S : ℕ := 3 ^ (s₀ * r)
  have hE_card : Fintype.card E = S ^ 2 := by
    rw [galoisField_card_eq' (s * r) (Nat.mul_pos hs_pos hr_pos)]
    dsimp only [S]
    rw [← pow_mul, hs_eq2]
    exact congrArg (3 ^ ·) (by ring)
  have hringChar : ringChar E = 3 := ringChar.eq_iff.mpr instCharE
  have hS_pow : ∃ e, S = ringChar E ^ e := ⟨s₀ * r, by rw [hringChar]⟩
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ 3 (by norm_num)
  have hSD : (uniformPointBound_D (3 ^ s) ell places n) ^ 2 + 6 * uniformPointBound_D (3 ^ s) ell places n + 5 ≤ S := by
    rw [hD_eq]
    calc
      D_M ^ 2 + 6 * D_M + 5 = N := rfl
      _ ≤ r := hrN
      _ = 1 * r := (one_mul r).symm
      _ ≤ s₀ * r := Nat.mul_le_mul_right r hs₀_pos
      _ ≤ 3 ^ (s₀ * r) := nat_le_three_pow (s₀ * r)
  have hfix : ∀ a : F, (ι_FE_alg.toRingHom a) ^ (3 ^ s) = ι_FE_alg.toRingHom a := fun a => by
    rw [← map_pow, ← hF_card, FiniteField.pow_card]
  have hdist : ∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j := by
    intro i j hij
    have hi : (places i.val).center = γ_fin i := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    have hj : (places j.val).center = γ_fin j := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left j.isLt]
    rw [hi, hj] at hij
    exact eI.symm.injective (Subtype.ext (ι_FE_alg.toRingHom.injective hij))
  have hDomClosure :
      let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
      let β_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val (k + 1)
      IsDomain (genericClosureStage E (3 ^ s) hq ell α_inf β_inf places n).Ring :=
    hDomAll E 3 s (by norm_num) hs_pos hq ell _ _ places n hdist
  -- Match the exact filtered product cardinality with `∑ x, splitLangCount ...`
  letI : ∀ i : Fin n, Fintype (Truncated E (m_fin i))ˣ := fun i => truncUnitsFintype' E (m_fin i)
  letI : Fintype (Top E ell) := topFintype' E ell
  have hbad_iff : ∀ x : E, x ∈ (Finset.univ \ bad) ↔ ∀ i : Fin n, x ≠ γ_fin i := fun x => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bad, Finset.mem_image]
    constructor
    · intro hnot i heq
      exact hnot ⟨(eI.symm i).val, (eI.symm i).property, heq.symm⟩
    · rintro hall ⟨γ, hγ, hγx⟩
      exact hall (eI ⟨γ, hγ⟩) (by
        dsimp only [γ_fin]
        rw [eI.symm_apply_apply]
        exact hγx.symm)
  have hcount_eq :
      (((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
        (fun p => langGroupHom 3 s ι_F M ell p.2 =
          localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card =
      ∑ x : { x : E // ∀ i : Fin n, x ≠ γ_fin i },
        splitLangCount 3 s γ_fin m_fin ell cTwist x.val x.property := by
    rw [Finset.card_filter, Finset.sum_product]
    have hsum_x :
        (∑ x ∈ Finset.univ \ bad, ∑ Y : SplitBoxGroupE F E ι_F M ell,
            if langGroupHom 3 s ι_F M ell Y = localTuple ι_F ι_FE_alg.toRingHom M ell x * c_h⁻¹
            then 1 else 0) =
        ∑ x ∈ Finset.univ \ bad,
          ((Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
            (fun Y => langGroupHom 3 s ι_F M ell Y =
              localTuple ι_F ι_FE_alg.toRingHom M ell x * c_h⁻¹)).card :=
      Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsum_x, ← Finset.sum_coe_sort (Finset.univ \ bad)]
    let eX : { x : E // x ∈ Finset.univ \ bad } ≃ { x : E // ∀ i : Fin n, x ≠ γ_fin i } :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, (hbad_iff x).mp hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (hbad_iff x).mpr hx⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    refine Fintype.sum_equiv eX _ _ fun ⟨x, hx⟩ => ?_
    have hx' : ∀ i : Fin n, x ≠ γ_fin i := (hbad_iff x).mp hx
    change ((Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
        (fun Y => langGroupHom 3 s ι_F M ell Y =
          localTuple ι_F ι_FE_alg.toRingHom M ell x * c_h⁻¹)).card =
      splitLangCount 3 s γ_fin m_fin ell cTwist x hx'
    unfold splitLangCount
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have heq_pred : ∀ Y : SplitBoxGroupE F E ι_F M ell,
        (langGroupHom 3 s ι_F M ell Y = localTuple ι_F ι_FE_alg.toRingHom M ell x * c_h⁻¹) ↔
          ((∀ i : Fin n, frobTruncUnits E 3 s (m_fin i) ((eGroup Y).1 i) * ((eGroup Y).1 i)⁻¹ =
            truncLinUnit (m_fin i) (hx' i) * (cTwist.1 i)⁻¹) ∧
           frobTopEndo E 3 s ell (eGroup Y).2 * (eGroup Y).2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * cTwist.2⁻¹) := fun Y => by
      constructor
      · intro hY
        have h1 := congrArg Prod.fst hY
        have h2 := congrArg Prod.snd hY
        refine ⟨fun i => ?_, ?_⟩
        · have hi := congrFun h1 (eI.symm i)
          change frobTruncUnitsHom E 3 s (m_fin i) (Y.1 (eI.symm i)) * (Y.1 (eI.symm i))⁻¹ =
            (localTuple ι_F ι_FE_alg.toRingHom M ell x).1 (eI.symm i) * (c_h.1 (eI.symm i))⁻¹ at hi
          rw [frobTruncUnitsHom_eq_frobTruncUnits] at hi
          have hloc : (localTuple ι_F ι_FE_alg.toRingHom M ell x).1 (eI.symm i) =
              truncLinUnit (m_fin i) (hx' i) := by
            have hg : x ≠ ι_FE_alg.toRingHom (eI.symm i).val := hx' i
            simp only [localTuple, truncLinUnit, dite_eq_left hg]
          rw [hloc] at hi
          exact hi
        · change frobTopHom E 3 s ell Y.2 * Y.2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * c_h.2⁻¹ at h2
          rwa [frobTopHom_eq_frobTopEndo] at h2
      · rintro ⟨h1, h2⟩
        apply Prod.ext
        · funext γ
          have hi := h1 (eI γ)
          have hsym : eI.symm (eI γ) = γ := eI.symm_apply_apply γ
          change frobTruncUnitsHom E 3 s (splitRootTrunc ι_F M γ) (Y.1 γ) * (Y.1 γ)⁻¹ =
            (localTuple ι_F ι_FE_alg.toRingHom M ell x).1 γ * (c_h.1 γ)⁻¹
          rw [frobTruncUnitsHom_eq_frobTruncUnits]
          have hcast : ∀ (γ' : I_M) (hEq : γ' = γ) (hxγ' : x ≠ ι_FE_alg γ'.val),
              frobTruncUnits E 3 s (splitRootTrunc ι_F M γ') (Y.1 γ') * (Y.1 γ')⁻¹ =
                truncLinUnit (splitRootTrunc ι_F M γ') hxγ' * (c_h.1 γ')⁻¹ →
              frobTruncUnits E 3 s (splitRootTrunc ι_F M γ) (Y.1 γ) * (Y.1 γ)⁻¹ =
                (localTuple ι_F ι_FE_alg.toRingHom M ell x).1 γ * (c_h.1 γ)⁻¹ := by
            intro γ' hEq hxγ' hEq'
            subst hEq
            have hloc : (localTuple ι_F ι_FE_alg.toRingHom M ell x).1 γ' =
                truncLinUnit (splitRootTrunc ι_F M γ') hxγ' := by
              have hg : x ≠ ι_FE_alg.toRingHom γ'.val := hxγ'
              simp only [localTuple, truncLinUnit, dite_eq_left hg]
            rwa [hloc]
          exact hcast (eI.symm (eI γ)) hsym (hx' (eI γ)) hi
        · change frobTopHom E 3 s ell Y.2 * Y.2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * c_h.2⁻¹
          rw [frobTopHom_eq_frobTopEndo]
          exact h2
    exact Fintype.card_congr (Equiv.subtypeEquiv eGroup heq_pred)
  -- Apply the uniform PointBound bound!
  have hnat_bound :=
    sum_splitLang_le_of_closureGeneric 3 s hq ι_FE_alg.toRingHom hF_card hfix γ_fin m_fin ell
      cTwist S hE_card hS_pow hSD hDomClosure
  change _ ≤ S ^ 2 + (2 * uniformPointBound_D (3 ^ s) ell places n + 4) * S +
    2 * affineTowerDeg (3 ^ s) ell places n at hnat_bound
  rw [hm_eq, hD_eq] at hnat_bound
  have hnat_total :
      (((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
        (fun p => langGroupHom 3 s ι_F M ell p.2 =
          localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card ≤
      Fintype.card E + (2 * D_M + 4 + 2 * mTot_M) * S := by
    rw [hcount_eq, hE_card]
    have h2m : 2 * mTot_M ≤ 2 * mTot_M * S := by
      calc
        2 * mTot_M = 2 * mTot_M * 1 := (mul_one _).symm
        _ ≤ 2 * mTot_M * S := Nat.mul_le_mul_left _ hS_pos
    calc
      (∑ x : { x : E // ∀ i : Fin n, x ≠ γ_fin i },
          splitLangCount 3 s γ_fin m_fin ell cTwist x.val x.property)
        ≤ S ^ 2 + (2 * D_M + 4) * S + 2 * mTot_M := hnat_bound
      _ ≤ S ^ 2 + (2 * D_M + 4) * S + 2 * mTot_M * S := Nat.add_le_add_left h2m _
      _ = S ^ 2 + (2 * D_M + 4 + 2 * mTot_M) * S := by ring
  have hsqrt : (Real.sqrt 3) ^ (s * r) = (S : ℝ) := by
    have hmul : s * r = 2 * (s₀ * r) := by rw [hs_eq2]; ring
    rw [hmul, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [S]
    push_cast; rfl
  rw [hsqrt]
  have hreal : ((((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
      (fun p => langGroupHom 3 s ι_F M ell p.2 =
        localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card : ℝ) ≤
      ((Fintype.card E + (2 * D_M + 4 + 2 * mTot_M) * S : ℕ) : ℝ) := by
    exact_mod_cast hnat_total
  simpa only [Nat.cast_add, Nat.cast_mul, A] using hreal

/-- **Weil–Hayes Closure**: `GenericClosureDomainHyp → WeilHayesF3Le`. -/
theorem weilHayesF3Le_of_genericClosureDomain (hDomAll : GenericClosureDomainHyp) :
    WeilHayesF3Le :=
  weilHayesF3Le_of_allMoments (fullBoxMomentsF3_of_genericClosureDomain hDomAll)

end
end HayesCharacters.MomentAssembly

#print axioms HayesCharacters.MomentAssembly.fullBoxMomentsF3_of_genericClosureDomain
#print axioms HayesCharacters.MomentAssembly.weilHayesF3Le_of_genericClosureDomain
