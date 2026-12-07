/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.WildStageInjMaps

@[expose] public section

open Module Polynomial HayesCharacters.LaurentTower HayesCharacters.PointBound HayesCharacters.TowerDomainDescent
open scoped BigOperators

namespace HayesCharacters.ProductTower
noncomputable section
open Classical

/-! ### 2. Rational-function embeddings into `LaurentField E` -/

/-- Shifted Taylor embedding `E[X] →+* PowerSeries E` sending `X ↦ C γ + X`. -/
def shiftEmbed {E : Type*} [Field E] (γ : E) : E[X] →+* PowerSeries E :=
  (Polynomial.aeval (PowerSeries.C γ + PowerSeries.X : PowerSeries E)).toRingHom

private theorem aeval_powerSeries_X_coeff {E : Type*} [Field E] (q : E[X]) (n : ℕ) :
    PowerSeries.coeff n (Polynomial.aeval (PowerSeries.X : PowerSeries E) q) = q.coeff n := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
  rw [map_sum, map_sum]
  have hterm : ∀ r : ℕ,
      PowerSeries.coeff n (Polynomial.aeval (PowerSeries.X : PowerSeries E) (C (q.coeff r) * X ^ r)) =
        if r = n then q.coeff r else 0 := by
    intro r
    rw [map_mul, aeval_C, map_pow, aeval_X]
    change PowerSeries.coeff n (PowerSeries.C (q.coeff r) * PowerSeries.X ^ r) = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hrn : r = n
    · subst hrn; simp
    · simp [hrn, Ne.symm hrn]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hrn; simp [hrn]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro r hr
      have hrlt : r < q.natDegree + 1 := Finset.mem_range.mp hr
      simp [show r ≠ n by omega]

theorem shiftEmbed_injective {E : Type*} [Field E] (γ : E) :
    Function.Injective (shiftEmbed γ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let q : E[X] := p.comp (X + C γ)
  have hcomp : q.comp (X - C γ) = p := by
    dsimp only [q]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  have hq0 : Polynomial.aeval (PowerSeries.X : PowerSeries E) q = 0 := by
    dsimp only [q]
    rw [Polynomial.aeval_comp]
    have hXγ : Polynomial.aeval (PowerSeries.X : PowerSeries E) (X + C γ) =
        PowerSeries.C γ + PowerSeries.X := by
      rw [map_add, aeval_X, aeval_C, add_comm]
      rfl
    rw [hXγ]
    exact hp
  have hq_zero : q = 0 := by
    ext n
    rw [Polynomial.coeff_zero, ← aeval_powerSeries_X_coeff q n, hq0, map_zero]
  rw [← hcomp, hq_zero, Polynomial.zero_comp]

/-- Generic rational-function embedding `FractionRing E[X] →+* LaurentField E` at finite `γ`. -/
def ratFuncToLaurent {E : Type*} [Field E] (γ : E) :
    FractionRing E[X] →+* LaurentField E :=
  IsLocalization.lift (M := nonZeroDivisors E[X])
    (g := (toLaurentField E).comp (shiftEmbed γ))
    (fun y => isUnit_iff_ne_zero.mpr (fun h0 => by
      have hy0 : y.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      have hps0 : shiftEmbed γ y.1 = 0 :=
        IsFractionRing.injective (PowerSeries E) (LaurentField E) (h0.trans (map_zero _).symm)
      exact hy0 (shiftEmbed_injective γ (hps0.trans (map_zero _).symm))))

theorem ratFuncToLaurent_algebraMap {E : Type*} [Field E] (γ : E) (p : E[X]) :
    ratFuncToLaurent γ (algebraMap E[X] (FractionRing E[X]) p) =
      toLaurentField E (shiftEmbed γ p) :=
  IsLocalization.lift_eq _ p

theorem ratFuncToLaurent_C {E : Type*} [Field E] (γ c : E) :
    ratFuncToLaurent γ (algebraMap E[X] (FractionRing E[X]) (C c)) =
      toLaurentField E (PowerSeries.C c) := by
  rw [ratFuncToLaurent_algebraMap]
  change toLaurentField E (Polynomial.aeval (PowerSeries.C γ + PowerSeries.X) (C c)) = _
  rw [aeval_C]
  rfl

theorem ratFuncToLaurent_X {E : Type*} [Field E] (γ : E) :
    ratFuncToLaurent γ (algebraMap E[X] (FractionRing E[X]) X) =
      toLaurentField E (PowerSeries.C γ + PowerSeries.X) := by
  rw [ratFuncToLaurent_algebraMap]
  change toLaurentField E (Polynomial.aeval (PowerSeries.C γ + PowerSeries.X) X) = _
  rw [aeval_X]

theorem ratFuncToLaurent_inv_sub_self {E : Type*} [Field E] (γ : E) :
    ratFuncToLaurent γ (algebraMap E[X] (FractionRing E[X]) (X - C γ))⁻¹ =
      laurentParamInv E := by
  rw [map_inv₀, ratFuncToLaurent_algebraMap]
  have hsub : shiftEmbed γ (X - C γ) = PowerSeries.X := by
    change Polynomial.aeval (PowerSeries.C γ + PowerSeries.X) (X - C γ) = PowerSeries.X
    rw [map_sub, aeval_X, aeval_C]
    exact add_sub_cancel_left (PowerSeries.C γ) PowerSeries.X
  rw [hsub]
  rfl

theorem exists_ratFuncToLaurent_inv_sub_ne {E : Type*} [Field E] {γ γ' : E} (hne : γ ≠ γ') :
    ∃ u : PowerSeries E,
      PowerSeries.constantCoeff u ≠ 0 ∧
      ratFuncToLaurent γ (algebraMap E[X] (FractionRing E[X]) (X - C γ'))⁻¹ =
        toLaurentField E u := by
  let v : PowerSeries E := PowerSeries.C (γ - γ') + PowerSeries.X
  have hv_const : PowerSeries.constantCoeff v = γ - γ' := by
    simp [v]
  have hv_unit : IsUnit v :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
      rw [hv_const]; exact sub_ne_zero.mpr hne))
  obtain ⟨w, hw⟩ := hv_unit
  refine ⟨(w⁻¹ : (PowerSeries E)ˣ).val, ?_, ?_⟩
  · intro h0
    have h1 := congrArg PowerSeries.constantCoeff w.inv_mul
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  · rw [map_inv₀, ratFuncToLaurent_algebraMap]
    have hshift : shiftEmbed γ (X - C γ') = v := by
      change Polynomial.aeval (PowerSeries.C γ + PowerSeries.X) (X - C γ') = v
      rw [map_sub, aeval_X, aeval_C]
      change PowerSeries.C γ + PowerSeries.X - PowerSeries.C γ' =
        PowerSeries.C (γ - γ') + PowerSeries.X
      rw [map_sub]
      ring
    rw [hshift, ← hw]
    have hmul : toLaurentField E (w⁻¹ : (PowerSeries E)ˣ).val * toLaurentField E w.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- Embedding `E[X] →+* LaurentField E` at infinity (`X ↦ laurentParamInv E`). -/
def inftyEmbed (E : Type*) [Field E] : E[X] →+* LaurentField E :=
  (Polynomial.aeval (laurentParamInv E)).toRingHom

theorem inftyEmbed_injective (E : Type*) [Field E] :
    Function.Injective (inftyEmbed E) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hpne
  let d := p.natDegree
  let v := laurentFieldIntWeightedDeg E
  have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
  have hterm_val : ∀ r : ℕ, p.coeff r ≠ 0 →
      v.val (inftyEmbed E (C (p.coeff r) * X ^ r)) = ((r : ℕ) : ℤ) := by
    intro r hr
    change v.val (Polynomial.aeval (laurentParamInv E) (C (p.coeff r) * X ^ r)) = _
    rw [map_mul, aeval_C, map_pow, aeval_X, v.val_mul]
    have hmap : algebraMap E (LaurentField E) (p.coeff r) =
        toLaurentField E (PowerSeries.C (p.coeff r)) :=
      IsScalarTower.algebraMap_apply E (PowerSeries E) (LaurentField E) (p.coeff r)
    have hC0 : v.val (algebraMap E (LaurentField E) (p.coeff r)) = 0 := by
      rw [hmap]
      have hcoef : PowerSeries.coeff (R := E) 0 (PowerSeries.C (p.coeff r)) ≠ 0 := by
        simpa using hr
      exact laurentVal_toLaurent_eq_zero hcoef
    have hpow : v.val (laurentParamInv E ^ r) = ((r : ℕ) : ℤ) := by
      simpa using v.val_pow_coe (laurentVal_paramInv E) r
    rw [hC0, hpow, zero_add]
  have hlt : v.val (∑ r ∈ Finset.range d, inftyEmbed E (C (p.coeff r) * X ^ r)) <
      v.val (inftyEmbed E (C (p.coeff d) * X ^ d)) := by
    rw [hterm_val d hlc]
    refine (v.val_finset_sum_le (Finset.range d) _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (d : ℤ))]
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    by_cases hcr : p.coeff r = 0
    · rw [hcr, map_zero, zero_mul, map_zero, v.val_zero]
      exact WithBot.bot_lt_coe (d : ℤ)
    · rw [hterm_val r hcr]
      exact WithBot.coe_lt_coe.mpr (by omega)
  have hdecomp : inftyEmbed E p =
      inftyEmbed E (C (p.coeff d) * X ^ d) +
        ∑ r ∈ Finset.range d, inftyEmbed E (C (p.coeff r) * X ^ r) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Finset.sum_range_succ, map_add, map_sum, add_comm]
  have hval_p : v.val (inftyEmbed E p) = ((d : ℕ) : ℤ) := by
    rw [hdecomp, v.val_add_eq_left_of_lt hlt, hterm_val d hlc]
  rw [hp, v.val_zero] at hval_p
  exact WithBot.bot_ne_coe hval_p

/-- Generic rational-function embedding `FractionRing E[X] →+* LaurentField E` at infinity. -/
def ratFuncToLaurentInfty (E : Type*) [Field E] :
    FractionRing E[X] →+* LaurentField E :=
  IsLocalization.lift (M := nonZeroDivisors E[X]) (g := inftyEmbed E)
    (fun y => isUnit_iff_ne_zero.mpr (fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2
        (inftyEmbed_injective E (h0.trans (map_zero _).symm))))

/-! ### 3. Hensel branch lifting over algebraically closed `E` -/

private theorem exists_root_artinSchreier_algClosed {E : Type*} [Field E] [IsAlgClosed E]
    (q : ℕ) (hq : 2 ≤ q) (c : E) :
    ∃ a : E, a ^ q - a = c := by
  let P : E[X] := X ^ q - X - C c
  have hdeg : P.natDegree = q := by
    dsimp only [P]
    have hlt1 : (X : E[X]).natDegree < (X ^ q : E[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; omega
    have hdeg1 : (X ^ q - X : E[X]).natDegree = q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
    have hlt2 : (C c : E[X]).natDegree < (X ^ q - X : E[X]).natDegree := by
      rw [natDegree_C, hdeg1]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt2, hdeg1]
  have hP_deg_ne : P.degree ≠ 0 := by
    intro h0
    have hnd : P.natDegree = 0 := by simp [Polynomial.natDegree, h0]
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hP_deg_ne
  refine ⟨a, ?_⟩
  rw [Polynomial.IsRoot.def] at ha
  simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
  exact ha

private theorem exists_root_kummer_algClosed {E : Type*} [Field E] [IsAlgClosed E]
    (d : ℕ) (hd : 1 ≤ d) {c : E} (hc : c ≠ 0) :
    ∃ a : E, a ≠ 0 ∧ a ^ d = c := by
  let P : E[X] := X ^ d - C c
  have hdeg : P.natDegree = d := by
    dsimp only [P]
    have hlt : (C c : E[X]).natDegree < (X ^ d : E[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hP_deg_ne : P.degree ≠ 0 := by
    intro h0
    have hnd : P.natDegree = 0 := by simp [Polynomial.natDegree, h0]
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hP_deg_ne
  rw [Polynomial.IsRoot.def] at ha
  simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
  have ha_ne : a ≠ 0 := fun h0 => hc (by rw [← ha, h0, zero_pow (by omega)])
  exact ⟨a, ha_ne, ha⟩

private theorem mem_range_toLaurent_sub {E : Type*} [Field E] {x y : LaurentField E}
    (hx : x ∈ Set.range (toLaurentField E)) (hy : y ∈ Set.range (toLaurentField E)) :
    x - y ∈ Set.range (toLaurentField E) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, map_sub _ _ _⟩

private theorem mem_range_toLaurent_add {E : Type*} [Field E] {x y : LaurentField E}
    (hx : x ∈ Set.range (toLaurentField E)) (hy : y ∈ Set.range (toLaurentField E)) :
    x + y ∈ Set.range (toLaurentField E) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add _ _ _⟩

private theorem mem_range_toLaurent_mul {E : Type*} [Field E] {x y : LaurentField E}
    (hx : x ∈ Set.range (toLaurentField E)) (hy : y ∈ Set.range (toLaurentField E)) :
    x * y ∈ Set.range (toLaurentField E) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul _ _ _⟩

private theorem mem_range_toLaurent_neg {E : Type*} [Field E] {x : LaurentField E}
    (hx : x ∈ Set.range (toLaurentField E)) :
    -x ∈ Set.range (toLaurentField E) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, map_neg _ _⟩

private theorem mem_range_toLaurent_finset_sum {E α : Type*} [Field E] (s : Finset α)
    (f : α → LaurentField E) (hf : ∀ i ∈ s, f i ∈ Set.range (toLaurentField E)) :
    ∑ i ∈ s, f i ∈ Set.range (toLaurentField E) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _⟩
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact mem_range_toLaurent_add (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Lift a `LaurentField E`-valued branch `τ₀` across all `s` Artin–Schreier layers of
`iterWildStage`, keeping every generator `w t` inside `Set.range (toLaurentField E)`. -/
theorem exists_iterWildStage_laurent_lift {E : Type*} [Field E] [IsAlgClosed E]
    (p r : ℕ) [CharP E p] (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : 2 ≤ p ^ r)
    {B : Type*} [CommRing B] [Nontrivial B]
    (u : B) (α β : ℕ → B) (st₀ : WildChainStage B)
    (τB : B →+* LaurentField E)
    (hu_reg : τB u ∈ Set.range (toLaurentField E))
    (hα_reg : ∀ k, τB (α k) ∈ Set.range (toLaurentField E))
    (hβ_reg : ∀ k, τB (β k) ∈ Set.range (toLaurentField E))
    (τ₀ : st₀.Ring →+* LaurentField E)
    (hτ₀_base : τ₀.comp st₀.baseMap = τB)
    (hτ₀_w : ∀ t, τ₀ (st₀.w t) ∈ Set.range (toLaurentField E)) :
    ∀ s : ℕ, ∃ τ : (iterWildStage (p ^ r) hq u α β st₀ s).Ring →+* LaurentField E,
      τ.comp (iterWildStage (p ^ r) hq u α β st₀ s).baseMap = τB ∧
      ∀ t, τ ((iterWildStage (p ^ r) hq u α β st₀ s).w t) ∈ Set.range (toLaurentField E)
  | 0 => ⟨τ₀, hτ₀_base, hτ₀_w⟩
  | s + 1 => by
      obtain ⟨τ, hτ_base, hτ_w⟩ :=
        exists_iterWildStage_laurent_lift p r hp hr hq u α β st₀ τB hu_reg hα_reg hβ_reg
          τ₀ hτ₀_base hτ₀_w s
      let prev := iterWildStage (p ^ r) hq u α β st₀ s
      let rhs : prev.Ring := -prev.baseMap u * prev.w s + wildPerturb u α β s prev
      have hτ_b : ∀ b : B, τ (prev.baseMap b) = τB b := fun b =>
        DFunLike.congr_fun hτ_base b
      have hrhs_reg : τ rhs ∈ Set.range (toLaurentField E) := by
        dsimp only [rhs, wildPerturb]
        simp only [map_add, map_mul, map_neg, map_sum, hτ_b]
        refine mem_range_toLaurent_add (mem_range_toLaurent_mul (mem_range_toLaurent_neg hu_reg)
          (hτ_w s)) (mem_range_toLaurent_add ?_ (hβ_reg s))
        refine mem_range_toLaurent_finset_sum _ _ fun k _ => ?_
        simp only [map_mul, map_sub, hτ_b]
        exact mem_range_toLaurent_mul (hα_reg k)
          (mem_range_toLaurent_sub (hτ_w _) (mem_range_toLaurent_mul hu_reg (hτ_w _)))
      obtain ⟨g, hg⟩ := hrhs_reg
      obtain ⟨a, ha⟩ := exists_root_artinSchreier_algClosed (p ^ r) hq (PowerSeries.constantCoeff g)
      obtain ⟨y, ⟨_, hy_eq⟩, _⟩ := hensel_branch_artinSchreier p r hp hr g a ha
      let P : prev.Ring[X] := stepPoly (p ^ r) 1 rhs
      have hroot : Polynomial.eval₂ τ (toLaurentField E y) P = 0 := by
        simp only [P, stepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, map_one, one_mul]
        rw [← hg, ← map_pow, ← map_sub, hy_eq, sub_self]
      let τ' : AdjoinRoot P →+* LaurentField E := AdjoinRoot.lift τ (toLaurentField E y) hroot
      refine ⟨τ', ?_, ?_⟩
      · apply RingHom.ext
        intro b
        change τ' (AdjoinRoot.of P (prev.baseMap b)) = τB b
        rw [AdjoinRoot.lift_of, hτ_b b]
      · intro t
        change τ' (if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root P
            else AdjoinRoot.of P (prev.w t)) ∈ Set.range (toLaurentField E)
        split_ifs
        · rw [map_one]; exact ⟨1, map_one _⟩
        · rw [AdjoinRoot.lift_root]; exact ⟨y, rfl⟩
        · rw [AdjoinRoot.lift_of]; exact hτ_w t

/-- Extend a regular branch `τB : B →+* LaurentField E` across `PureWildTower`. -/
theorem exists_pureWildTower_laurent_lift {E : Type*} [Field E] [IsAlgClosed E]
    (p r : ℕ) [CharP E p] (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : 2 ≤ p ^ r)
    {B : Type*} [CommRing B] [Nontrivial B]
    (u : B) (α β : ℕ → B) (ell : ℕ)
    (τB : B →+* LaurentField E)
    (hu_reg : τB u ∈ Set.range (toLaurentField E))
    (hα_reg : ∀ k, τB (α k) ∈ Set.range (toLaurentField E))
    (hβ_reg : ∀ k, τB (β k) ∈ Set.range (toLaurentField E)) :
    ∃ τ : PureWildTower B (p ^ r) hq u α β ell →+* LaurentField E,
      τ.comp (iterWildStage (p ^ r) hq u α β (initPureWildStage B) ell).baseMap = τB := by
  obtain ⟨τ, hbase, _⟩ :=
    exists_iterWildStage_laurent_lift p r hp hr hq u α β (initPureWildStage B) τB
      hu_reg hα_reg hβ_reg τB (by ext; rfl) (fun _ => ⟨1, (map_one (toLaurentField E)).trans (map_one τB).symm⟩) ell
  exact ⟨τ, hbase⟩

/-- Extend a regular branch `τB : B →+* LaurentField E` across `TwistedLangTower` when
`τB (-c₀ * u) = toLaurentField E g₀` with `PowerSeries.constantCoeff g₀ ≠ 0`. -/
theorem exists_twistedLangTower_laurent_lift {E : Type*} [Field E] [IsAlgClosed E]
    (p r : ℕ) [CharP E p] (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : 2 ≤ p ^ r)
    {B : Type*} [CommRing B] [Nontrivial B]
    (u c₀ : B) (α β : ℕ → B) (m : ℕ)
    (τB : B →+* LaurentField E)
    (hu_reg : τB u ∈ Set.range (toLaurentField E))
    (hα_reg : ∀ k, τB (α k) ∈ Set.range (toLaurentField E))
    (hβ_reg : ∀ k, τB (β k) ∈ Set.range (toLaurentField E))
    (hkum_unit : ∃ g₀ : PowerSeries E,
      PowerSeries.constantCoeff g₀ ≠ 0 ∧ τB (-c₀ * u) = toLaurentField E g₀) :
    ∃ τ : TwistedLangTower B (p ^ r) hq u c₀ α β m →+* LaurentField E,
      τ.comp (iterWildStage (p ^ r) hq u α β (initKummerStage B (p ^ r) hq u c₀) m).baseMap = τB := by
  obtain ⟨g₀, hg₀_ne, hg₀_eq⟩ := hkum_unit
  obtain ⟨a₀, ha₀_ne, ha₀_pow⟩ :=
    exists_root_kummer_algClosed (p ^ r - 1) (by omega) hg₀_ne
  have hqm1_ne : ((p ^ r - 1 : ℕ) : E) ≠ 0 := by
    have hq0 : ((p ^ r : ℕ) : E) = 0 := by
      push_cast
      rw [CharP.cast_eq_zero E p, zero_pow (by omega)]
    have hadd : ((p ^ r - 1 : ℕ) : E) + 1 = 0 := by
      calc
        ((p ^ r - 1 : ℕ) : E) + 1 = (((p ^ r - 1 : ℕ) + 1 : ℕ) : E) := by simp
        _ = 0 := by rw [Nat.sub_add_cancel (by omega), hq0]
    intro h0
    rw [h0, zero_add] at hadd
    exact one_ne_zero hadd
  obtain ⟨y₀, ⟨_, hy₀_eq⟩, _⟩ :=
    hensel_branch_kummer (p ^ r - 1) hqm1_ne g₀ a₀ ha₀_ne ha₀_pow
  let P₀ : B[X] := stepPoly (p ^ r - 1) 0 (-c₀ * u)
  have hroot₀ : Polynomial.eval₂ τB (toLaurentField E y₀) P₀ = 0 := by
    simp only [P₀, stepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_zero, zero_mul, sub_zero]
    rw [hg₀_eq, ← map_pow, hy₀_eq, sub_self]
  let τ₀ : (initKummerStage B (p ^ r) hq u c₀).Ring →+* LaurentField E :=
    AdjoinRoot.lift τB (toLaurentField E y₀) hroot₀
  have hτ₀_base : τ₀.comp (initKummerStage B (p ^ r) hq u c₀).baseMap = τB := by
    apply RingHom.ext
    intro b
    exact AdjoinRoot.lift_of hroot₀
  obtain ⟨τ, hbase, _⟩ :=
    exists_iterWildStage_laurent_lift p r hp hr hq u α β (initKummerStage B (p ^ r) hq u c₀) τB
      hu_reg hα_reg hβ_reg τ₀ hτ₀_base (fun _ => ⟨1, (map_one (toLaurentField E)).trans (map_one τ₀).symm⟩) m
  exact ⟨τ, hbase⟩

/-! ### 4. Concrete multi-place product tower & global `IsDomain` induction (`(Dom)`) -/

/-- Specification of one finite twisted Lang place (center `γ`, tame twist `c₀ ≠ 0`, wild
perturbation `α, β`, wild depth `depth`). -/
structure FinitePlaceSpec (E : Type*) [Zero E] where
  center : E
  c₀ : E
  hc₀ : c₀ ≠ 0
  α : ℕ → E
  β : ℕ → E
  depth : ℕ

/-- Stage carrier for the iterated product tower over a base ring `B`. -/
structure ProductStage (B : Type u) [CommRing B] where
  Ring : Type u
  commRing : CommRing Ring
  nontrivial : Nontrivial Ring
  baseMap : B →+* Ring

attribute [instance] ProductStage.commRing ProductStage.nontrivial

/-- Generic product tower over `K = FractionRing E[X]`:
stage `0` adjoins the `∞` pure-wild tower in `x`; stage `n + 1` adjoins the finite twisted Lang
tower at `(places n).center` in `u_n = (x - (places n).center)⁻¹`. -/
def genericProductStage (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → FinitePlaceSpec E) :
    ℕ → ProductStage (FractionRing E[X])
  | 0 =>
      let K := FractionRing E[X]
      let xK : K := algebraMap E[X] K X
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (α_inf k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (β_inf k))
      let st := iterWildStage q hq xK αK βK (initPureWildStage K) ell
      { Ring := st.Ring
        commRing := st.commRing
        nontrivial := st.nontrivial
        baseMap := st.baseMap }
  | n + 1 =>
      let K := FractionRing E[X]
      let prev := genericProductStage E q hq ell α_inf β_inf places n
      let pl := places n
      let uK : K := (algebraMap E[X] K (X - C pl.center))⁻¹
      let cK : K := algebraMap E[X] K (C pl.c₀)
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (pl.α k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (pl.β k))
      let st := iterWildStage q hq (prev.baseMap uK) (fun k => prev.baseMap (αK k))
        (fun k => prev.baseMap (βK k))
        (initKummerStage prev.Ring q hq (prev.baseMap uK) (prev.baseMap cK)) pl.depth
      { Ring := st.Ring
        commRing := st.commRing
        nontrivial := st.nontrivial
        baseMap := st.baseMap.comp prev.baseMap }

/-- Recursive `K`-algebra structure on each `genericProductStage`, definitionally compatible with
`pureWildAlgebra` at `0` and `twistedLangAlgebra` at each step `n + 1`. -/
def genericProductAlgebra (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → FinitePlaceSpec E) :
    ∀ n : ℕ, Algebra (FractionRing E[X])
      (genericProductStage E q hq ell α_inf β_inf places n).Ring
  | 0 =>
      let K := FractionRing E[X]
      pureWildAlgebra K q hq (algebraMap E[X] K X)
        (fun k => algebraMap E[X] K (C (α_inf k)))
        (fun k => algebraMap E[X] K (C (β_inf k))) ell
  | n + 1 =>
      let K := FractionRing E[X]
      let prev := genericProductStage E q hq ell α_inf β_inf places n
      letI : Algebra K prev.Ring :=
        genericProductAlgebra E q hq ell α_inf β_inf places n
      let pl := places n
      let uK : K := (algebraMap E[X] K (X - C pl.center))⁻¹
      let cK : K := algebraMap E[X] K (C pl.c₀)
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (pl.α k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (pl.β k))
      letI : Algebra prev.Ring
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap uK) (prev.baseMap cK)
          (fun k => prev.baseMap (αK k)) (fun k => prev.baseMap (βK k)) pl.depth
      RingHom.toAlgebra
        ((algebraMap prev.Ring
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring).comp
            (algebraMap K prev.Ring))

theorem genericProductStage_finiteDimensional (E : Type*) [Field E] (q : ℕ) (hq : 2 ≤ q)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → FinitePlaceSpec E) :
    ∀ n : ℕ,
      letI := genericProductAlgebra E q hq ell α_inf β_inf places n
      FiniteDimensional (FractionRing E[X])
        (genericProductStage E q hq ell α_inf β_inf places n).Ring
  | 0 => by
      let K := FractionRing E[X]
      let xK : K := algebraMap E[X] K X
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (α_inf k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (β_inf k))
      letI := genericProductAlgebra E q hq ell α_inf β_inf places 0
      exact Module.Finite.of_basis (pureWildBasis K q hq xK αK βK ell)
  | n + 1 => by
      let K := FractionRing E[X]
      let prev := genericProductStage E q hq ell α_inf β_inf places n
      letI : Algebra K prev.Ring :=
        genericProductAlgebra E q hq ell α_inf β_inf places n
      haveI : Module.Finite K prev.Ring :=
        genericProductStage_finiteDimensional E q hq ell α_inf β_inf places n
      let pl := places n
      let uK : K := (algebraMap E[X] K (X - C pl.center))⁻¹
      let cK : K := algebraMap E[X] K (C pl.c₀)
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (pl.α k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (pl.β k))
      letI : Algebra prev.Ring
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap uK) (prev.baseMap cK)
          (fun k => prev.baseMap (αK k)) (fun k => prev.baseMap (βK k)) pl.depth
      haveI : Module.Finite prev.Ring
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring :=
        Module.Finite.of_basis (twistedLangBasis prev.Ring q hq (prev.baseMap uK) (prev.baseMap cK)
          (fun k => prev.baseMap (αK k)) (fun k => prev.baseMap (βK k)) pl.depth)
      letI : Algebra K
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring :=
        genericProductAlgebra E q hq ell α_inf β_inf places (n + 1)
      haveI : IsScalarTower K prev.Ring
          (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact Module.Finite.trans prev.Ring
        (genericProductStage E q hq ell α_inf β_inf places (n + 1)).Ring

/-- **Main inductive theorem (`genericProductStage_isDomain_and_branches`)**:
for pairwise distinct finite centers `places 0, ..., places (n - 1)` over algebraically closed `E`
of characteristic `p` (`q = p ^ r`), the generic product tower at stage `n` is an integral domain
and admits a `LaurentField E`-valued branch at every finite `γ ∉ {places 0, ..., places (n - 1)}`. -/
theorem genericProductStage_isDomain_and_branches (E : Type*) [Field E] [IsAlgClosed E]
    (p r : ℕ) [CharP E p] (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : 2 ≤ p ^ r)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → FinitePlaceSpec E) :
    ∀ n : ℕ,
      (∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j) →
      IsDomain (genericProductStage E (p ^ r) hq ell α_inf β_inf places n).Ring ∧
      ∀ γ : E, (∀ i : Fin n, γ ≠ (places i.val).center) →
        ∃ τ : (genericProductStage E (p ^ r) hq ell α_inf β_inf places n).Ring →+*
            LaurentField E,
          τ.comp (genericProductStage E (p ^ r) hq ell α_inf β_inf places n).baseMap =
            ratFuncToLaurent γ
  | 0, _ => by
      let K := FractionRing E[X]
      let xK : K := algebraMap E[X] K X
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (α_inf k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (β_inf k))
      constructor
      · -- Base case IsDomain via `ratFuncToLaurentInfty` + `pureWildTower_laurent_isDomain`
        let φ := ratFuncToLaurentInfty E
        have hφ_inj : Function.Injective φ := φ.injective
        obtain ⟨ψ, hψ_inj, _⟩ :=
          exists_pureWildTower_map_of_eq_fast φ hφ_inj (p ^ r) hq xK αK βK
            (φ xK) (fun k => φ (αK k)) (fun k => φ (βK k)) ell rfl (fun _ => rfl) (fun _ => rfl)
        have hφ_x : φ xK = laurentParamInv E := by
          dsimp only [φ, xK, ratFuncToLaurentInfty]
          rw [IsLocalization.lift_eq]
          change Polynomial.aeval (laurentParamInv E) X = laurentParamInv E
          exact aeval_X _
        have hφ_α : (fun k => φ (αK k)) = fun k => toLaurentField E (PowerSeries.C (α_inf k)) := by
          funext k
          dsimp only [φ, αK, ratFuncToLaurentInfty]
          rw [IsLocalization.lift_eq]
          change Polynomial.aeval (laurentParamInv E) (C (α_inf k)) = _
          rw [aeval_C]
          exact IsScalarTower.algebraMap_apply E (PowerSeries E) (LaurentField E) (α_inf k)
        have hφ_β : (fun k => φ (βK k)) = fun k => toLaurentField E (PowerSeries.C (β_inf k)) := by
          funext k
          dsimp only [φ, βK, ratFuncToLaurentInfty]
          rw [IsLocalization.lift_eq]
          change Polynomial.aeval (laurentParamInv E) (C (β_inf k)) = _
          rw [aeval_C]
          exact IsScalarTower.algebraMap_apply E (PowerSeries E) (LaurentField E) (β_inf k)
        haveI hDomTarget : IsDomain (PureWildTower (LaurentField E) (p ^ r) hq
            (φ xK) (fun k => φ (αK k)) (fun k => φ (βK k)) ell) := by
          rw [hφ_x, hφ_α, hφ_β]
          exact pureWildTower_laurent_isDomain E (p ^ r) hq
            (fun k => PowerSeries.C (α_inf k)) (fun k => PowerSeries.C (β_inf k)) ell
        exact isDomain_of_injective_ringHom ψ hψ_inj
      · -- Base case branches at every finite `γ : E`
        intro γ _
        exact exists_pureWildTower_laurent_lift p r hp hr hq xK αK βK ell (ratFuncToLaurent γ)
          ⟨PowerSeries.C γ + PowerSeries.X, (ratFuncToLaurent_X γ).symm⟩
          (fun k => ⟨PowerSeries.C (α_inf k), (ratFuncToLaurent_C γ (α_inf k)).symm⟩)
          (fun k => ⟨PowerSeries.C (β_inf k), (ratFuncToLaurent_C γ (β_inf k)).symm⟩)
  | n + 1, hdist => by
      let K := FractionRing E[X]
      have hdist_prev : ∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j := by
        intro i j hij
        have h := hdist ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij
        exact Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) h)
      obtain ⟨hDomPrev, hBrPrev⟩ :=
        genericProductStage_isDomain_and_branches E p r hp hr hq ell α_inf β_inf places n hdist_prev
      let prev := genericProductStage E (p ^ r) hq ell α_inf β_inf places n
      let pl := places n
      let uK : K := (algebraMap E[X] K (X - C pl.center))⁻¹
      let cK : K := algebraMap E[X] K (C pl.c₀)
      let αK : ℕ → K := fun k => algebraMap E[X] K (C (pl.α k))
      let βK : ℕ → K := fun k => algebraMap E[X] K (C (pl.β k))
      have hcenter_fresh : ∀ i : Fin n, pl.center ≠ (places i.val).center := by
        intro i heq
        have h := hdist ⟨n, Nat.lt_succ_self n⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ heq
        have hv : n = i.val := congrArg Fin.val h
        omega
      constructor
      · -- Step IsDomain: generic field branch at `pl.center` + `laurentTower_isDomain`
        obtain ⟨τ, hτ_base⟩ := hBrPrev pl.center hcenter_fresh
        letI : Algebra K prev.Ring :=
          genericProductAlgebra E (p ^ r) hq ell α_inf β_inf places n
        haveI : IsDomain prev.Ring := hDomPrev
        haveI : FiniteDimensional K prev.Ring :=
          genericProductStage_finiteDimensional E (p ^ r) hq ell α_inf β_inf places n
        letI : Field prev.Ring :=
          (isField_of_isDomain_finiteDimensional (K := K) (L := prev.Ring)).toField
        have hτ_inj : Function.Injective τ := τ.injective
        obtain ⟨ψ, hψ_inj, _⟩ :=
          exists_twistedLangTower_map_of_eq_fast τ hτ_inj (p ^ r) hq
            (prev.baseMap uK) (prev.baseMap cK)
            (fun k => prev.baseMap (αK k)) (fun k => prev.baseMap (βK k))
            (τ (prev.baseMap uK)) (τ (prev.baseMap cK))
            (fun k => τ (prev.baseMap (αK k))) (fun k => τ (prev.baseMap (βK k)))
            pl.depth rfl rfl (fun _ => rfl) (fun _ => rfl)
        have hτ_b : ∀ x : K, τ (prev.baseMap x) = ratFuncToLaurent pl.center x := fun x =>
          DFunLike.congr_fun hτ_base x
        have hτ_u : τ (prev.baseMap uK) = laurentParamInv E := by
          rw [hτ_b uK]
          exact ratFuncToLaurent_inv_sub_self pl.center
        have hτ_c : τ (prev.baseMap cK) = toLaurentField E (PowerSeries.C pl.c₀) := by
          rw [hτ_b cK]
          exact ratFuncToLaurent_C pl.center pl.c₀
        have hτ_α : (fun k => τ (prev.baseMap (αK k))) =
            fun k => toLaurentField E (PowerSeries.C (pl.α k)) := by
          funext k; rw [hτ_b (αK k)]; exact ratFuncToLaurent_C pl.center (pl.α k)
        have hτ_β : (fun k => τ (prev.baseMap (βK k))) =
            fun k => toLaurentField E (PowerSeries.C (pl.β k)) := by
          funext k; rw [hτ_b (βK k)]; exact ratFuncToLaurent_C pl.center (pl.β k)
        have hc0_coeff : PowerSeries.coeff (R := E) 0 (PowerSeries.C pl.c₀) ≠ 0 := by
          simpa using pl.hc₀
        haveI hDomTarget : IsDomain (TwistedLangTower (LaurentField E) (p ^ r) hq
            (τ (prev.baseMap uK)) (τ (prev.baseMap cK))
            (fun k => τ (prev.baseMap (αK k))) (fun k => τ (prev.baseMap (βK k))) pl.depth) := by
          rw [hτ_u, hτ_c, hτ_α, hτ_β]
          exact laurentTower_isDomain E (p ^ r) hq (PowerSeries.C pl.c₀) hc0_coeff
            (fun k => PowerSeries.C (pl.α k)) (fun k => PowerSeries.C (pl.β k)) pl.depth
        exact isDomain_of_injective_ringHom ψ hψ_inj
      · -- Step branch extension at any `γ ∉ {places 0, ..., places n}`
        intro γ hγ
        have hγ_prev : ∀ i : Fin n, γ ≠ (places i.val).center :=
          fun i => hγ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hγ_curr : γ ≠ pl.center := hγ ⟨n, Nat.lt_succ_self n⟩
        obtain ⟨τ_prev, hτ_prev⟩ := hBrPrev γ hγ_prev
        have hτ_b : ∀ x : K, τ_prev (prev.baseMap x) = ratFuncToLaurent γ x := fun x =>
          DFunLike.congr_fun hτ_prev x
        obtain ⟨u_ps, hu_ps_ne, hu_ps_eq⟩ := exists_ratFuncToLaurent_inv_sub_ne hγ_curr
        have hu_reg : τ_prev (prev.baseMap uK) ∈ Set.range (toLaurentField E) :=
          ⟨u_ps, by rw [hτ_b uK, hu_ps_eq]⟩
        have hα_reg : ∀ k, τ_prev (prev.baseMap (αK k)) ∈ Set.range (toLaurentField E) :=
          fun k => ⟨PowerSeries.C (pl.α k), by rw [hτ_b (αK k), ratFuncToLaurent_C]⟩
        have hβ_reg : ∀ k, τ_prev (prev.baseMap (βK k)) ∈ Set.range (toLaurentField E) :=
          fun k => ⟨PowerSeries.C (pl.β k), by rw [hτ_b (βK k), ratFuncToLaurent_C]⟩
        have hkum_unit : ∃ g₀ : PowerSeries E,
            PowerSeries.constantCoeff g₀ ≠ 0 ∧
            τ_prev (-(prev.baseMap cK) * prev.baseMap uK) = toLaurentField E g₀ := by
          refine ⟨PowerSeries.C (-pl.c₀) * u_ps, ?_, ?_⟩
          · rw [map_mul, PowerSeries.constantCoeff_C]
            exact mul_ne_zero (neg_ne_zero.mpr pl.hc₀) hu_ps_ne
          · rw [map_mul, map_neg, hτ_b cK, hτ_b uK, ratFuncToLaurent_C, hu_ps_eq,
              map_mul, map_neg, map_neg]
        obtain ⟨τ, hτ_ext⟩ :=
          exists_twistedLangTower_laurent_lift p r hp hr hq
            (prev.baseMap uK) (prev.baseMap cK)
            (fun k => prev.baseMap (αK k)) (fun k => prev.baseMap (βK k)) pl.depth
            τ_prev hu_reg hα_reg hβ_reg hkum_unit
        refine ⟨τ, ?_⟩
        change (τ.comp _).comp prev.baseMap = ratFuncToLaurent γ
        rw [hτ_ext, hτ_prev]

/-- **Concrete generic `productTower_isDomain`**: over an algebraically closed field `E` of
characteristic `p` (`q = p ^ r`), the generic multi-place product tower (infinity wild tower plus
`n` finite twisted Lang towers at pairwise distinct centers) is an integral domain. -/
theorem genericProductTower_isDomain (E : Type*) [Field E] [IsAlgClosed E]
    (p r : ℕ) [CharP E p] (hp : 2 ≤ p) (hr : 1 ≤ r) (hq : 2 ≤ p ^ r)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → FinitePlaceSpec E) (n : ℕ)
    (hdist : ∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j) :
    IsDomain (genericProductStage E (p ^ r) hq ell α_inf β_inf places n).Ring :=
  (genericProductStage_isDomain_and_branches E p r hp hr hq ell α_inf β_inf places n hdist).1

end
end HayesCharacters.ProductTower
#print axioms HayesCharacters.ProductTower.genericProductTower_isDomain
