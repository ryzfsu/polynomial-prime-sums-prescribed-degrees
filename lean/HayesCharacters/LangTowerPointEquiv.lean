/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.FullBoxModel
public import HayesCharacters.WildNormSurjAndDict

/-! # LangTowerPointEquiv -/

@[expose] public section

open Polynomial HayesCharacters.LaurentTower HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence
open scoped BigOperators

namespace HayesCharacters.LangFiberCorrespondence

noncomputable section
open Classical

/-! ### 1. Truncated-ring coefficients, Frobenius endomorphisms, and `(Truncated E m)ˣ ≃* Eˣ × Top E m` -/

private theorem adjoinRoot_ringHom_ext {R S : Type*} [CommRing R] [CommRing S] {P : R[X]}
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

theorem isUnit_truncMk_iff_c0 {K : Type*} [Field K] [Fintype K] (m : ℕ) (P : Poly K) :
    IsUnit (truncMk K m P) ↔ P.coeff 0 ≠ 0 := by
  constructor
  · intro hu h0
    have hu0 : IsUnit (constant K m (truncMk K m P)) := hu.map (constant K m)
    rw [constant_mk, h0] at hu0
    exact not_isUnit_zero hu0
  · intro hne
    let Q : Poly K := C (P.coeff 0)⁻¹ * P
    have hQ0 : (Q - 1).coeff 0 = 0 := by
      dsimp only [Q]
      rw [coeff_sub, coeff_C_mul, inv_mul_cancel₀ hne, coeff_one_zero, sub_self]
    obtain ⟨G, hG⟩ := Polynomial.X_dvd_iff.mpr hQ0
    have hnil : IsNilpotent (truncMk K m Q - 1) := by
      refine ⟨m + 1, ?_⟩
      rw [← map_one (truncMk K m), ← map_sub, hG, map_mul, mul_pow, ← map_pow]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]
    have huQ : IsUnit (truncMk K m Q) := by
      simpa using hnil.isUnit_add_right_of_commute (isUnit_one : IsUnit (1 : Truncated K m))
        (Commute.all _ _)
    have hP_eq : P = C (P.coeff 0) * Q := by
      dsimp only [Q]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
    have huC : IsUnit (truncMk K m (C (P.coeff 0))) :=
      ((isUnit_iff_ne_zero.mpr hne).map C).map (truncMk K m)
    rw [hP_eq, map_mul]
    exact huC.mul huQ

/-- Canonical `k`-th coefficient of an element of `Truncated K m = K[X] / (X^(m+1))`. -/
def truncCoeff {K : Type*} [Field K] [Fintype K] (m : ℕ) (z : Truncated K m) (k : ℕ) : K :=
  (Classical.choose (Ideal.Quotient.mk_surjective z)).coeff k

theorem truncCoeff_mk {K : Type*} [Field K] [Fintype K] (m : ℕ) (P : Poly K) {k : ℕ}
    (hk : k ≤ m) : truncCoeff m (truncMk K m P) k = P.coeff k := by
  unfold truncCoeff
  set Q := Classical.choose (Ideal.Quotient.mk_surjective (truncMk K m P))
  have hQ : truncMk K m Q = truncMk K m P :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (truncMk K m P))
  have hdiv : (X : K[X]) ^ (m + 1) ∣ Q - P :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hQ, sub_self]))
  have h0 := Polynomial.X_pow_dvd_iff.mp hdiv k (by omega)
  rw [coeff_sub, sub_eq_zero] at h0
  exact h0

theorem truncCoeff_zero {K : Type*} [Field K] [Fintype K] (m : ℕ) (z : Truncated K m) :
    truncCoeff m z 0 = constant K m z := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [truncCoeff_mk m P (Nat.zero_le m), constant_mk]

/-- Polynomial representative `∑_{k ≤ m} a_k X^k` of a coefficient sequence `a : ℕ → K`. -/
def truncPoly {K : Type*} [Field K] (m : ℕ) (a : ℕ → K) : Poly K :=
  ∑ k ∈ Finset.range (m + 1), C (a k) * X ^ k

theorem coeff_truncPoly {K : Type*} [Field K] (m : ℕ) (a : ℕ → K) (k : ℕ) :
    (truncPoly m a).coeff k = if k ≤ m then a k else 0 := by
  unfold truncPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j : ℕ, (C (a j) * X ^ j).coeff k = if j = k then a j else 0 := fun j => by
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  change (∑ j ∈ Finset.range (m + 1), if j = k then a j else 0) = if k ≤ m then a k else 0
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro j hj
    have hjlt : j < m + 1 := Finset.mem_range.mp hj
    simp [show j ≠ k by omega]

theorem truncMk_truncPoly_coeffs {K : Type*} [Field K] [Fintype K] (m : ℕ) (z : Truncated K m) :
    truncMk K m (truncPoly m (truncCoeff m z)) = z := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro k hk
  have hkle : k ≤ m := by omega
  rw [coeff_sub, coeff_truncPoly, ite_eq_left hkle, truncCoeff_mk m P hkle, sub_self]

theorem truncMk_eq_iff_coeffs {K : Type*} [Field K] [Fintype K] (m : ℕ) (P Q : Poly K) :
    truncMk K m P = truncMk K m Q ↔ ∀ k ≤ m, P.coeff k = Q.coeff k := by
  constructor
  · intro h k hk
    rw [← truncCoeff_mk m P hk, ← truncCoeff_mk m Q hk, h]
  · intro h
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub, h k (by omega), sub_self]

/-- Helper constructing an element of `Top K m` from a polynomial with constant term `1`. -/
def topOfPoly {K : Type*} [Field K] [Fintype K] (m : ℕ) (P : Poly K) (hP0 : P.coeff 0 = 1) :
    Top K m :=
  ⟨((isUnit_truncMk_iff_c0 m P).mpr (by rw [hP0]; exact one_ne_zero)).unit,
   Units.ext (by
     change constant K m (truncMk K m P) = 1
     rw [constant_mk, hP0])⟩

@[simp] theorem topOfPoly_val {K : Type*} [Field K] [Fintype K] (m : ℕ) (P : Poly K)
    (hP0 : P.coeff 0 = 1) :
    ((topOfPoly m P hP0).val : Truncated K m) = truncMk K m P := rfl

/-- Coefficientwise `q`-Frobenius ring endomorphism on `Truncated E m`. -/
def frobTruncRing (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) :
    Truncated E m →+* Truncated E m :=
  Ideal.Quotient.lift (Ideal.span {(X : E[X]) ^ (m + 1)})
    ((truncMk E m).comp (Polynomial.mapRingHom (frobPowHom E p f 1))) (by
      intro P hP
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

def frobTruncUnits (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) :
    (Truncated E m)ˣ →* (Truncated E m)ˣ :=
  Units.map (frobTruncRing E p f m).toMonoidHom

def frobTopEndo (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (ell : ℕ) :
    Top E ell →* Top E ell where
  toFun u := ⟨frobTruncUnits E p f ell u.val, by
    show Units.map (constant E ell).toMonoidHom (frobTruncUnits E p f ell u.val) = 1
    apply Units.ext
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective u.val.val
    have hP0 : P.coeff 0 = 1 := by
      have h1 : constant E ell (truncMk E ell P) = 1 := by rw [hP]; exact congrArg Units.val u.property
      rwa [constant_mk] at h1
    change constant E ell (frobTruncRing E p f ell u.val.val) = 1
    rw [← hP]
    change constant E ell (truncMk E ell (P.map (frobPowHom E p f 1))) = 1
    rw [constant_mk, Polynomial.coeff_map, hP0, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

/-- Direct-product splitting `(Truncated K m)ˣ ≃* Kˣ × Top K m`. -/
def truncUnitEquiv (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    (Truncated K m)ˣ ≃* Kˣ × Top K m where
  toFun u :=
    let c : Kˣ := Units.map (constant K m).toMonoidHom u
    let cEmb : (Truncated K m)ˣ :=
      Units.map ((truncMk K m).comp C).toMonoidHom c⁻¹
    (c, ⟨cEmb * u, by
      show Units.map (constant K m).toMonoidHom (cEmb * u) = 1
      rw [map_mul]
      apply Units.ext
      change constant K m (truncMk K m (C (c⁻¹ : Kˣ).val)) * constant K m u.val = 1
      rw [constant_mk, coeff_C_zero]
      change (c⁻¹ : Kˣ).val * c.val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩)
  invFun p := Units.map ((truncMk K m).comp C).toMonoidHom p.1 * p.2.val
  left_inv u := by
    apply Units.ext
    let c : Kˣ := Units.map (constant K m).toMonoidHom u
    change truncMk K m (C c.val) * (truncMk K m (C (c⁻¹ : Kˣ).val) * u.val) = u.val
    rw [← mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one, map_one, one_mul]
  right_inv p := by
    have hconst : constant K m (truncMk K m (C p.1.val) * p.2.val.val) = p.1.val := by
      have hp2 : constant K m p.2.val.val = 1 := congrArg Units.val p.2.property
      rw [map_mul, constant_mk, coeff_C_zero, hp2, mul_one]
    apply Prod.ext
    · apply Units.ext; exact hconst
    · apply Subtype.ext; apply Units.ext
      let u : (Truncated K m)ˣ := Units.map ((truncMk K m).comp C).toMonoidHom p.1 * p.2.val
      let c : Kˣ := Units.map (constant K m).toMonoidHom u
      have hc : c = p.1 := Units.ext hconst
      change truncMk K m (C (c⁻¹ : Kˣ).val) * (truncMk K m (C p.1.val) * p.2.val.val) = p.2.val.val
      rw [hc, ← mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        map_one, map_one, one_mul]
  map_mul' u v := by
    apply Prod.ext
    · exact map_mul _ u v
    · apply Subtype.ext; apply Units.ext
      change truncMk K m (C ((Units.map (constant K m).toMonoidHom (u * v))⁻¹ : Kˣ).val) *
          (u.val * v.val) =
        (truncMk K m (C ((Units.map (constant K m).toMonoidHom u)⁻¹ : Kˣ).val) * u.val) *
        (truncMk K m (C ((Units.map (constant K m).toMonoidHom v)⁻¹ : Kˣ).val) * v.val)
      rw [map_mul, mul_inv, Units.val_mul, map_mul, map_mul]
      ring

theorem truncUnitEquiv_frob {E : Type*} [Field E] [Fintype E] (p f : ℕ)
    [Fact p.Prime] [CharP E p] (m : ℕ) (u : (Truncated E m)ˣ) :
    truncUnitEquiv E m (frobTruncUnits E p f m u) =
      ((truncUnitEquiv E m u).1 ^ (p ^ f), frobTopEndo E p f m (truncUnitEquiv E m u).2) := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective u.val
  have hconst_frob : constant E m (frobTruncRing E p f m u.val) = (constant E m u.val) ^ (p ^ f) := by
    rw [← hP]
    change constant E m (truncMk E m (P.map (frobPowHom E p f 1))) = (constant E m (truncMk E m P)) ^ (p ^ f)
    rw [constant_mk, constant_mk, Polynomial.coeff_map, frobPowHom_apply, pow_one]
  apply Prod.ext
  · apply Units.ext
    change constant E m (frobTruncRing E p f m u.val) = ((constant E m u.val) ^ (p ^ f))
    exact hconst_frob
  · apply Subtype.ext; apply Units.ext
    let cF : Eˣ := Units.map (constant E m).toMonoidHom (frobTruncUnits E p f m u)
    let cU : Eˣ := Units.map (constant E m).toMonoidHom u
    change truncMk E m (C (cF⁻¹ : Eˣ).val) * frobTruncRing E p f m u.val =
      frobTruncRing E p f m (truncMk E m (C (cU⁻¹ : Eˣ).val) * u.val)
    have hcF_val : (cF⁻¹ : Eˣ).val = ((cU⁻¹ : Eˣ).val) ^ (p ^ f) := by
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow]
      exact congrArg Inv.inv hconst_frob
    rw [map_mul, hcF_val]
    congr 1
    change truncMk E m (C (((cU⁻¹ : Eˣ).val) ^ (p ^ f))) =
      truncMk E m ((C (cU⁻¹ : Eˣ).val).map (frobPowHom E p f 1))
    rw [Polynomial.map_C, frobPowHom_apply, pow_one]

/-! ### 2. Opaque single-step `iterWildStage` homomorphism characterization (zero `whnf` blowup) -/

/-- Ring homomorphisms `st.Ring →+* E` splitting `st.baseMap`. -/
abbrev StageSection {E : Type*} [Field E] (st : WildChainStage E) :=
  { φ : st.Ring →+* E // φ.comp st.baseMap = RingHom.id E }

/-- Opaque single-step equivalence for `nextWildStage`: avoids recursive `commRing` unfolding. -/
def nextWildStageSectionEquiv {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (s : ℕ) (st : WildChainStage E) :
    StageSection (nextWildStage q hq u α β s st) ≃
      { p : StageSection st × E //
        p.2 ^ q - p.2 =
          -u * p.1.val (st.w s) +
            (∑ k ∈ Finset.Icc 1 s, α k * (p.1.val (st.w (s + 1 - k)) - u * p.1.val (st.w (s - k)))) +
            β s } := by
  let rhs : st.Ring := -st.baseMap u * st.w s + wildPerturb u α β s st
  let P : st.Ring[X] := stepPoly q 1 rhs
  have hrhs_eval : ∀ (φ : StageSection st),
      φ.val rhs =
        -u * φ.val (st.w s) +
          (∑ k ∈ Finset.Icc 1 s, α k * (φ.val (st.w (s + 1 - k)) - u * φ.val (st.w (s - k)))) +
          β s := fun φ => by
    have hbase : ∀ c : E, φ.val (st.baseMap c) = c := fun c =>
      DFunLike.congr_fun φ.property c
    dsimp only [rhs, wildPerturb]
    simp only [map_add, map_mul, map_neg, map_sum, hbase]
    rw [add_assoc]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, map_sub, hbase]
  have hroot_of : ∀ (φ : StageSection st) (y : E),
      y ^ q - y =
        -u * φ.val (st.w s) +
          (∑ k ∈ Finset.Icc 1 s, α k * (φ.val (st.w (s + 1 - k)) - u * φ.val (st.w (s - k)))) +
          β s →
      eval₂ φ.val y P = 0 := fun φ y hy => by
    dsimp only [P, stepPoly]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul]
    rw [hrhs_eval φ]
    exact sub_eq_zero.mpr hy
  refine
    { toFun := fun ψ =>
        let φ0 : st.Ring →+* E := ψ.val.comp (AdjoinRoot.of P)
        let y : E := ψ.val (AdjoinRoot.root P)
        ⟨(⟨φ0, ψ.property⟩, y), by
          have hroot0 : eval₂ φ0 y P = 0 := by
            let ψ' : AdjoinRoot P →+* E := ψ.val
            have h1 : ψ' (eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) P) = 0 := by
              rw [AdjoinRoot.eval₂_root P, map_zero]
            have h2 : ψ' (eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) P) = eval₂ φ0 y P := by
              rw [Polynomial.hom_eval₂]; rfl
            rwa [h2] at h1
          dsimp only [P, stepPoly] at hroot0
          simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul] at hroot0
          rw [sub_eq_zero, hrhs_eval ⟨φ0, ψ.property⟩] at hroot0
          exact hroot0⟩
      invFun := fun ⟨⟨φ, y⟩, hy⟩ =>
        ⟨AdjoinRoot.lift φ.val y (hroot_of φ y hy), by
          apply RingHom.ext; intro c
          change AdjoinRoot.lift φ.val y (hroot_of φ y hy) (AdjoinRoot.of P (st.baseMap c)) = c
          rw [AdjoinRoot.lift_of]
          exact DFunLike.congr_fun φ.property c⟩
      left_inv := fun ψ => by
        apply Subtype.ext
        apply adjoinRoot_ringHom_ext
        · intro r; dsimp only; rw [AdjoinRoot.lift_of]; rfl
        · dsimp only; rw [AdjoinRoot.lift_root]; rfl
      right_inv := fun ⟨⟨φ, y⟩, hy⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply RingHom.ext; intro r
          dsimp only
          exact AdjoinRoot.lift_of (hroot_of φ y hy)
        · dsimp only
          exact AdjoinRoot.lift_root (hroot_of φ y hy) }

/-- Explicit description of sections of `iterWildStage` as sequences `y : Fin s → E`
satisfying the triangular Artin–Schreier equations, paired with a section of `st0`. -/
def ValidWildSeq {E : Type*} [Field E] (q : ℕ) (u : E) (α β : ℕ → E) (s : ℕ) (y : Fin s → E) : Prop :=
  let w : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ s then y ⟨t - 1, by omega⟩ else 1
  ∀ j : Fin s,
    w (j.val + 1) ^ q - w (j.val + 1) =
      -u * w j.val +
        (∑ k ∈ Finset.Icc 1 j.val, α k * (w (j.val + 1 - k) - u * w (j.val - k))) +
        β j.val

private theorem iterWildStage_w_zero {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (st0 : WildChainStage E) (h0 : st0.w 0 = 1) :
    ∀ s : ℕ, (iterWildStage q hq u α β st0 s).w 0 = 1
  | 0 => h0
  | _ + 1 => by
      dsimp only [iterWildStage, nextWildStage]
      exact ite_eq_left rfl

def wildCons {E : Type*} (s : ℕ) (y : Fin s → E) (ynew : E) (i : Fin (s + 1)) : E :=
  if hi : i.val < s then y ⟨i.val, hi⟩ else ynew

private theorem validWildSeq_wildCons_iff {E : Type*} [Field E] (q : ℕ)
    (u : E) (α β : ℕ → E) (s : ℕ) (y : Fin s → E) (ynew : E) :
    (ValidWildSeq q u α β s y ∧
      ynew ^ q - ynew =
        -u * (if hs : 1 ≤ s then y ⟨s - 1, by omega⟩ else 1) +
          (∑ k ∈ Finset.Icc 1 s,
            α k *
              ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then y ⟨s + 1 - k - 1, by omega⟩ else 1) -
                u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then y ⟨s - k - 1, by omega⟩ else 1))) +
          β s) ↔
    ValidWildSeq q u α β (s + 1) (wildCons s y ynew) := by
  let wS : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ s then y ⟨t - 1, by omega⟩ else 1
  let wS1 : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ s + 1 then wildCons s y ynew ⟨t - 1, by omega⟩ else 1
  have hw_agree : ∀ t ≤ s, wS1 t = wS t := fun t ht => by
    dsimp only [wS1, wS, wildCons]
    by_cases h1 : 1 ≤ t
    · rw [dite_eq_left ⟨h1, by omega⟩, dite_eq_left (by omega : t - 1 < s), dite_eq_left ⟨h1, ht⟩]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hw_top : wS1 (s + 1) = ynew := by
    dsimp only [wS1, wildCons]
    rw [dite_eq_left ⟨by omega, le_rfl⟩, dite_eq_right (by omega)]
  have hw_s : wS s = (if hs : 1 ≤ s then y ⟨s - 1, by omega⟩ else 1) := by
    dsimp only [wS]
    by_cases hs : 1 ≤ s
    · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
    · rw [dite_eq_right (by omega), dite_eq_right hs]
  constructor
  · rintro ⟨hy, hnew⟩ j
    change wS1 (j.val + 1) ^ q - wS1 (j.val + 1) =
      -u * wS1 j.val +
        (∑ k ∈ Finset.Icc 1 j.val, α k * (wS1 (j.val + 1 - k) - u * wS1 (j.val - k))) +
        β j.val
    by_cases hj : j.val < s
    · have h1 := hy ⟨j.val, hj⟩
      change wS (j.val + 1) ^ q - wS (j.val + 1) =
        -u * wS j.val +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (wS (j.val + 1 - k) - u * wS (j.val - k))) +
          β j.val at h1
      rw [hw_agree (j.val + 1) (by omega), hw_agree j.val (by omega)]
      have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wS1 (j.val + 1 - k) - u * wS1 (j.val - k))) =
          ∑ k ∈ Finset.Icc 1 j.val, α k * (wS (j.val + 1 - k) - u * wS (j.val - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (j.val + 1 - k) (by omega), hw_agree (j.val - k) (by omega)]
      rw [hsum]
      exact h1
    · have hjeq : j.val = s := by have := j.isLt; omega
      rw [hjeq, hw_top, hw_agree s le_rfl, hw_s]
      have hsum : (∑ k ∈ Finset.Icc 1 s, α k * (wS1 (s + 1 - k) - u * wS1 (s - k))) =
          ∑ k ∈ Finset.Icc 1 s, α k * (wS (s + 1 - k) - u * wS (s - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (s + 1 - k) (by omega), hw_agree (s - k) (by omega)]
      rw [hsum]
      exact hnew
  · intro hall
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hall ⟨j.val, by have := j.isLt; omega⟩
      change wS1 (j.val + 1) ^ q - wS1 (j.val + 1) =
        -u * wS1 j.val +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (wS1 (j.val + 1 - k) - u * wS1 (j.val - k))) +
          β j.val at h1
      change wS (j.val + 1) ^ q - wS (j.val + 1) =
        -u * wS j.val +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (wS (j.val + 1 - k) - u * wS (j.val - k))) +
          β j.val
      have hjlt : j.val < s := j.isLt
      rw [hw_agree (j.val + 1) (by omega), hw_agree j.val (by omega)] at h1
      have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wS1 (j.val + 1 - k) - u * wS1 (j.val - k))) =
          ∑ k ∈ Finset.Icc 1 j.val, α k * (wS (j.val + 1 - k) - u * wS (j.val - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (j.val + 1 - k) (by omega), hw_agree (j.val - k) (by omega)]
      rw [hsum] at h1
      exact h1
    · have h1 := hall ⟨s, Nat.lt_succ_self s⟩
      change wS1 (s + 1) ^ q - wS1 (s + 1) =
        -u * wS1 s +
          (∑ k ∈ Finset.Icc 1 s, α k * (wS1 (s + 1 - k) - u * wS1 (s - k))) +
          β s at h1
      rw [hw_top, hw_agree s le_rfl, hw_s] at h1
      have hsum : (∑ k ∈ Finset.Icc 1 s, α k * (wS1 (s + 1 - k) - u * wS1 (s - k))) =
          ∑ k ∈ Finset.Icc 1 s, α k * (wS (s + 1 - k) - u * wS (s - k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_agree (s + 1 - k) (by omega), hw_agree (s - k) (by omega)]
      rw [hsum] at h1
      exact h1

theorem validWildSeq_split {E : Type*} [Field E] (q : ℕ)
    (u : E) (α β : ℕ → E) (s : ℕ) (yAll : Fin (s + 1) → E)
    (hyAll : ValidWildSeq q u α β (s + 1) yAll) :
    ValidWildSeq q u α β s (fun i : Fin s => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
    (yAll ⟨s, Nat.lt_succ_self s⟩) ^ q - yAll ⟨s, Nat.lt_succ_self s⟩ =
      -u * (if hs : 1 ≤ s then yAll ⟨s - 1, by omega⟩ else 1) +
        (∑ k ∈ Finset.Icc 1 s,
          α k *
            ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then yAll ⟨s + 1 - k - 1, by omega⟩ else 1) -
              u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then yAll ⟨s - k - 1, by omega⟩ else 1))) +
        β s := by
  let yPrev : Fin s → E := fun i => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let ynew : E := yAll ⟨s, Nat.lt_succ_self s⟩
  have hseq_eq : wildCons s yPrev ynew = yAll := by
    funext i
    dsimp only [wildCons, yPrev, ynew]
    by_cases hi : i.val < s
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]; congr 1; exact Fin.ext (by dsimp only; have := i.isLt; omega)
  exact (validWildSeq_wildCons_iff q u α β s yPrev ynew).mpr (hseq_eq.symm ▸ hyAll)

def wildStageStepEquiv {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (st0 : WildChainStage E) (s : ℕ)
    (ePrev : StageSection (iterWildStage q hq u α β st0 s) ≃
      StageSection st0 × {y : Fin s → E // ValidWildSeq q u α β s y})
    (hw_prev : ∀ (φ : StageSection (iterWildStage q hq u α β st0 s)) (t : ℕ), t ≤ s →
      φ.val ((iterWildStage q hq u α β st0 s).w t) =
        if ht : 1 ≤ t ∧ t ≤ s then (ePrev φ).2.val ⟨t - 1, by omega⟩ else 1)
    (eStep : StageSection (nextWildStage q hq u α β s (iterWildStage q hq u α β st0 s)) ≃
      { p : StageSection (iterWildStage q hq u α β st0 s) × E //
        p.2 ^ q - p.2 = -u * p.1.val ((iterWildStage q hq u α β st0 s).w s) +
          (∑ k ∈ Finset.Icc 1 s, α k *
            (p.1.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
              u * p.1.val ((iterWildStage q hq u α β st0 s).w (s - k)))) +
          β s }) :
    StageSection (nextWildStage q hq u α β s (iterWildStage q hq u α β st0 s)) ≃
      StageSection st0 × {y : Fin (s + 1) → E // ValidWildSeq q u α β (s + 1) y} where
  toFun ψ :=
    ((ePrev (eStep ψ).1.1).1,
     ⟨wildCons s (ePrev (eStep ψ).1.1).2.val (eStep ψ).1.2, by
       refine (validWildSeq_wildCons_iff q u α β s (ePrev (eStep ψ).1.1).2.val (eStep ψ).1.2).mp
         ⟨(ePrev (eStep ψ).1.1).2.property, ?_⟩
       have hynew := (eStep ψ).2
       have hws : (eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w s) =
           (if hs : 1 ≤ s then (ePrev (eStep ψ).1.1).2.val ⟨s - 1, by omega⟩ else 1) := by
         rw [hw_prev (eStep ψ).1.1 s le_rfl]
         by_cases hs : 1 ≤ s
         · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
         · rw [dite_eq_right (by omega), dite_eq_right hs]
       rw [hws] at hynew
       have hsum :
           (∑ k ∈ Finset.Icc 1 s, α k *
             ((eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
               u * (eStep ψ).1.1.val ((iterWildStage q hq u α β st0 s).w (s - k)))) =
           ∑ k ∈ Finset.Icc 1 s,
             α k *
               ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then
                   (ePrev (eStep ψ).1.1).2.val ⟨s + 1 - k - 1, by omega⟩ else 1) -
                 u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then
                   (ePrev (eStep ψ).1.1).2.val ⟨s - k - 1, by omega⟩ else 1)) :=
         Finset.sum_congr rfl fun k hk => by
           have hk1 := (Finset.mem_Icc.mp hk).1
           rw [hw_prev (eStep ψ).1.1 (s + 1 - k) (by omega), hw_prev (eStep ψ).1.1 (s - k) (by omega)]
       rwa [hsum] at hynew⟩)
  invFun p :=
    let yPrev : Fin s → E := fun i => p.2.val ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let ynew : E := p.2.val ⟨s, Nat.lt_succ_self s⟩
    let φ : StageSection (iterWildStage q hq u α β st0 s) :=
      ePrev.symm (p.1, ⟨yPrev, (validWildSeq_split q u α β s p.2.val p.2.property).1⟩)
    eStep.symm ⟨(φ, ynew), by
      have hprev_eq : (ePrev φ).2.val = yPrev := by rw [ePrev.apply_symm_apply]
      have hws : φ.val ((iterWildStage q hq u α β st0 s).w s) =
          (if hs : 1 ≤ s then yPrev ⟨s - 1, by omega⟩ else 1) := by
        rw [hw_prev φ s le_rfl, hprev_eq]
        by_cases hs : 1 ≤ s
        · rw [dite_eq_left ⟨hs, le_rfl⟩, dite_eq_left hs]
        · rw [dite_eq_right (by omega), dite_eq_right hs]
      rw [hws]
      have hsum :
          (∑ k ∈ Finset.Icc 1 s, α k *
            (φ.val ((iterWildStage q hq u α β st0 s).w (s + 1 - k)) -
              u * φ.val ((iterWildStage q hq u α β st0 s).w (s - k)))) =
          ∑ k ∈ Finset.Icc 1 s,
            α k *
              ((if h1 : 1 ≤ s + 1 - k ∧ s + 1 - k ≤ s then yPrev ⟨s + 1 - k - 1, by omega⟩ else 1) -
                u * (if h2 : 1 ≤ s - k ∧ s - k ≤ s then yPrev ⟨s - k - 1, by omega⟩ else 1)) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [hw_prev φ (s + 1 - k) (by omega), hw_prev φ (s - k) (by omega), hprev_eq]
      rw [hsum]
      exact (validWildSeq_split q u α β s p.2.val p.2.property).2⟩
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
        dsimp only [wildCons]
        rw [dite_eq_left i.isLt]
    · dsimp only [wildCons]
      rw [dite_eq_right (lt_irrefl s)]
  right_inv p := by
    dsimp only
    simp only [eStep.apply_symm_apply]
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst (ePrev.apply_symm_apply _)
    · apply Subtype.ext
      funext i
      dsimp only [wildCons]
      by_cases hi : i.val < s
      · rw [dite_eq_left hi]
        have h2 : (ePrev (ePrev.symm (p.1, ⟨fun j : Fin s => p.2.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
            (validWildSeq_split q u α β s p.2.val p.2.property).1⟩))).2.val =
            fun j : Fin s => p.2.val ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
          congrArg (fun z => z.2.val) (ePrev.apply_symm_apply _)
        rw [h2]
      · rw [dite_eq_right hi]
        change p.2.val ⟨s, Nat.lt_succ_self s⟩ = p.2.val i
        have hi_eq : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = i :=
          Fin.ext (show s = i.val by have := i.isLt; omega)
        rw [hi_eq]

/-- Inductive bijection `StageSection (iterWildStage ... st0 s) ≃ StageSection st0 × {y // ValidWildSeq ... y}`
assuming `st0.w 0 = 1`. -/
def iterWildStageSectionEquiv {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (st0 : WildChainStage E) (h0 : st0.w 0 = 1) :
    ∀ s : ℕ,
      { e : StageSection (iterWildStage q hq u α β st0 s) ≃
          StageSection st0 × {y : Fin s → E // ValidWildSeq q u α β s y} //
        ∀ (ψ : StageSection (iterWildStage q hq u α β st0 s)) (t : ℕ),
          t ≤ s →
          ψ.val ((iterWildStage q hq u α β st0 s).w t) =
            if ht : 1 ≤ t ∧ t ≤ s then (e ψ).2.val ⟨t - 1, by omega⟩ else 1 }
  | 0 =>
      ⟨{ toFun := fun ψ => (ψ, ⟨Fin.elim0, fun j => Fin.elim0 j⟩)
         invFun := fun p => p.1
         left_inv := fun _ => rfl
         right_inv := fun ⟨φ, ⟨y, hy⟩⟩ => Prod.ext rfl (Subtype.ext (funext fun j => Fin.elim0 j)) },
       fun ψ t ht => by
         have ht0 : t = 0 := by omega
         subst ht0
         rw [dite_eq_right (by omega)]
         let ψ' : st0.Ring →+* E := ψ.val
         change ψ' (st0.w 0) = 1
         rw [h0, map_one]⟩
  | s + 1 =>
      let prev := iterWildStage q hq u α β st0 s
      let prevRes := iterWildStageSectionEquiv q hq u α β st0 h0 s
      let eStep := nextWildStageSectionEquiv q hq u α β s prev
      ⟨wildStageStepEquiv q hq u α β st0 s prevRes.1 prevRes.2 eStep, fun ψ t ht => by
        let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
        let ψ' : AdjoinRoot P →+* E := ψ.val
        change ψ' (if t = 0 then 1 else if t = s + 1 then AdjoinRoot.root P else AdjoinRoot.of P (prev.w t)) = _
        by_cases ht0 : t = 0
        · subst ht0
          rw [ite_eq_left rfl, map_one, dite_eq_right (by omega)]
        · rw [ite_eq_right ht0]
          by_cases htop : t = s + 1
          · subst htop
            rw [ite_eq_left rfl, dite_eq_left ⟨by omega, le_rfl⟩]
            change (eStep ψ).1.2 = wildCons s (prevRes.1 (eStep ψ).1.1).2.val (eStep ψ).1.2 ⟨s, Nat.lt_succ_self s⟩
            dsimp only [wildCons]; rw [dite_eq_right (lt_irrefl s)]
          · rw [ite_eq_right htop]
            have htle : t ≤ s := by omega
            have h1 : ψ' (AdjoinRoot.of P (prev.w t)) = (eStep ψ).1.1.val (prev.w t) := rfl
            rw [h1, prevRes.2 (eStep ψ).1.1 t htle, dite_eq_left ⟨by omega, htle⟩, dite_eq_left ⟨by omega, ht⟩]
            change (prevRes.1 (eStep ψ).1.1).2.val ⟨t - 1, by omega⟩ =
              wildCons s (prevRes.1 (eStep ψ).1.1).2.val (eStep ψ).1.2 ⟨t - 1, by omega⟩
            dsimp only [wildCons]; rw [dite_eq_left (by omega)]⟩

private theorem iterWildAlgebra_map_baseMap {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (st0 : WildChainStage E) :
    ∀ (s : ℕ) (c : E),
      (iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c) =
        (iterWildStage q hq u α β st0 s).baseMap c
  | 0, _ => rfl
  | s + 1, c => by
      let prev := iterWildStage q hq u α β st0 s
      let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      change AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c)) =
        AdjoinRoot.of P (prev.baseMap c)
      congr 1
      exact iterWildAlgebra_map_baseMap q hq u α β st0 s c

private theorem pureWildAlgebra_map_eq_baseMap {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (ell : ℕ) (c : E) :
    algebraMap E (PureWildTower E q hq u α β ell) c =
      (iterWildStage q hq u α β (initPureWildStage E) ell).baseMap c :=
  iterWildAlgebra_map_baseMap q hq u α β (initPureWildStage E) ell c

private theorem twistedLangAlgebra_map_eq_baseMap {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u c₀ : E) (α β : ℕ → E) (m : ℕ) (c : E) :
    algebraMap E (TwistedLangTower E q hq u c₀ α β m) c =
      (iterWildStage q hq u α β (initKummerStage E q hq u c₀) m).baseMap c :=
  iterWildAlgebra_map_baseMap q hq u α β (initKummerStage E q hq u c₀) m c

/-- Exact equivalence `(PureWildTower E q hq u α β ell →ₐ[E] E) ≃ {y : Fin ell → E // ValidWildSeq q u α β ell y}`. -/
def pureWildAlgHomEquiv {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u : E) (α β : ℕ → E) (ell : ℕ) :
    (PureWildTower E q hq u α β ell →ₐ[E] E) ≃
      {y : Fin ell → E // ValidWildSeq q u α β ell y} :=
  let eSec : (PureWildTower E q hq u α β ell →ₐ[E] E) ≃
      StageSection (iterWildStage q hq u α β (initPureWildStage E) ell) :=
    { toFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun c => by
        change φ ((iterWildStage q hq u α β (initPureWildStage E) ell).baseMap c) = c
        rw [← pureWildAlgebra_map_eq_baseMap q hq u α β ell c]
        exact φ.commutes c⟩
      invFun := fun ψ =>
        { ψ.val with
          commutes' := fun c => by
            rw [pureWildAlgebra_map_eq_baseMap q hq u α β ell c]
            exact DFunLike.congr_fun ψ.property c }
      left_inv := fun φ => by ext x; rfl
      right_inv := fun ψ => by apply Subtype.ext; apply RingHom.ext; intro x; rfl }
  let eWild := (iterWildStageSectionEquiv q hq u α β (initPureWildStage E) rfl ell).1
  let eDrop : StageSection (initPureWildStage E) ×
      {y : Fin ell → E // ValidWildSeq q u α β ell y} ≃
      {y : Fin ell → E // ValidWildSeq q u α β ell y} :=
    { toFun := Prod.snd
      invFun := fun y => (⟨RingHom.id E, rfl⟩, y)
      left_inv := fun ⟨φ0, y⟩ =>
        Prod.ext (Subtype.ext ((RingHom.comp_id φ0.val).symm.trans φ0.property).symm) rfl
      right_inv := fun _ => rfl }
  (eSec.trans eWild).trans eDrop

/-- Exact equivalence `(TwistedLangTower E q hq u c₀ α β m →ₐ[E] E) ≃
`{ζ : E // ζ ^ (q - 1) = -c₀ * u} × {y : Fin m → E // ValidWildSeq q u α β m y}`. -/
def twistedLangAlgHomEquiv {E : Type*} [Field E] (q : ℕ) (hq : 2 ≤ q)
    (u c₀ : E) (α β : ℕ → E) (m : ℕ) :
    (TwistedLangTower E q hq u c₀ α β m →ₐ[E] E) ≃
      {ζ : E // ζ ^ (q - 1) = -c₀ * u} × {y : Fin m → E // ValidWildSeq q u α β m y} :=
  let st0 := initKummerStage E q hq u c₀
  let P0 : E[X] := stepPoly (q - 1) 0 (-c₀ * u)
  let eSec : (TwistedLangTower E q hq u c₀ α β m →ₐ[E] E) ≃
      StageSection (iterWildStage q hq u α β st0 m) :=
    { toFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun c => by
        change φ ((iterWildStage q hq u α β st0 m).baseMap c) = c
        rw [← twistedLangAlgebra_map_eq_baseMap q hq u c₀ α β m c]
        exact φ.commutes c⟩
      invFun := fun ψ =>
        { ψ.val with
          commutes' := fun c => by
            rw [twistedLangAlgebra_map_eq_baseMap q hq u c₀ α β m c]
            exact DFunLike.congr_fun ψ.property c }
      left_inv := fun φ => by ext x; rfl
      right_inv := fun ψ => by apply Subtype.ext; apply RingHom.ext; intro x; rfl }
  let eWild := (iterWildStageSectionEquiv q hq u α β st0 rfl m).1
  let hroot_kum : ∀ (ζ : E), ζ ^ (q - 1) = -c₀ * u → eval₂ (RingHom.id E) ζ P0 = 0 := fun ζ hζ => by
    dsimp only [P0, stepPoly]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply,
      zero_mul, sub_zero]
    exact sub_eq_zero.mpr hζ
  let eKum : StageSection st0 ≃ {ζ : E // ζ ^ (q - 1) = -c₀ * u} :=
    { toFun := fun φ0 => ⟨φ0.val (AdjoinRoot.root P0), by
        have hroot0 : eval₂ (RingHom.id E) (φ0.val (AdjoinRoot.root P0)) P0 = 0 := by
          let φ0' : AdjoinRoot P0 →+* E := φ0.val
          have h1 : φ0' (eval₂ (AdjoinRoot.of P0) (AdjoinRoot.root P0) P0) = 0 := by
            rw [AdjoinRoot.eval₂_root P0, map_zero]
          rw [Polynomial.hom_eval₂] at h1
          have hcomp : φ0'.comp (AdjoinRoot.of P0) = RingHom.id E := φ0.property
          rwa [hcomp] at h1
        dsimp only [P0, stepPoly] at hroot0
        simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply,
          zero_mul, sub_zero] at hroot0
        exact sub_eq_zero.mp hroot0⟩
      invFun := fun ⟨ζ, hζ⟩ =>
        ⟨AdjoinRoot.lift (RingHom.id E) ζ (hroot_kum ζ hζ), by
          apply RingHom.ext; intro c
          change AdjoinRoot.lift (RingHom.id E) ζ (hroot_kum ζ hζ) (AdjoinRoot.of P0 c) = c
          rw [AdjoinRoot.lift_of]; rfl⟩
      left_inv := fun φ0 => by
        apply Subtype.ext
        apply adjoinRoot_ringHom_ext
        · intro r; dsimp only; rw [AdjoinRoot.lift_of]; exact (DFunLike.congr_fun φ0.property r).symm
        · dsimp only; rw [AdjoinRoot.lift_root]; rfl
      right_inv := fun ⟨ζ, hζ⟩ => Subtype.ext (by dsimp only; exact AdjoinRoot.lift_root (hroot_kum ζ hζ)) }
  (eSec.trans eWild).trans (Equiv.prodCongr eKum (Equiv.refl _))

/-! ### 3. Exact pure-wild (infinity) & finite-place twisted Lang bijections -/

theorem top_lang_coeff_iff {E : Type*} [Field E] [Fintype E] (p f : ℕ)
    [Fact p.Prime] [CharP E p] (ell : ℕ) (u : E) (c : Top E ell) (Y : Top E ell) :
    let α : ℕ → E := fun k => truncCoeff ell c.val.val k
    let y : Fin ell → E := fun i => truncCoeff ell Y.val.val (i.val + 1)
    (frobTopEndo E p f ell Y * Y⁻¹ =
      topOfPoly ell (1 - C u * X) (by simp) * c) ↔
    ValidWildSeq (p ^ f) u α (fun s => α (s + 1)) ell y := by
  intro α y
  have hY0 : truncCoeff ell Y.val.val 0 = 1 := by
    rw [truncCoeff_zero]; exact congrArg Units.val Y.property
  have hc0 : α 0 = 1 := by
    dsimp only [α]; rw [truncCoeff_zero]; exact congrArg Units.val c.property
  let PY : E[X] := truncPoly ell (truncCoeff ell Y.val.val)
  let PC : E[X] := truncPoly ell α
  have hPY : truncMk E ell PY = Y.val.val := truncMk_truncPoly_coeffs ell Y.val.val
  have hPC : truncMk E ell PC = c.val.val := truncMk_truncPoly_coeffs ell c.val.val
  have heq_mul :
      (frobTopEndo E p f ell Y * Y⁻¹ = topOfPoly ell (1 - C u * X) (by simp) * c) ↔
        truncMk E ell (PY.map (frobPowHom E p f 1)) = truncMk E ell (PY * (1 - C u * X) * PC) := by
    constructor
    · intro h
      have h1 : frobTopEndo E p f ell Y = Y * (topOfPoly ell (1 - C u * X) (by simp) * c) := by
        rw [← h, mul_comm Y, inv_mul_cancel_right]
      have h2 := congrArg (fun z : Top E ell => (z.val : Truncated E ell)) h1
      change frobTruncRing E p f ell Y.val.val =
          Y.val.val * (truncMk E ell (1 - C u * X) * c.val.val) at h2
      rw [← hPY, ← hPC] at h2
      change truncMk E ell (PY.map (frobPowHom E p f 1)) =
          truncMk E ell PY * (truncMk E ell (1 - C u * X) * truncMk E ell PC) at h2
      rw [map_mul, map_mul, mul_assoc]
      exact h2
    · intro h
      apply mul_inv_eq_iff_eq_mul.mpr
      apply Subtype.ext; apply Units.ext
      change frobTruncRing E p f ell Y.val.val =
        (truncMk E ell (1 - C u * X) * c.val.val) * Y.val.val
      rw [← hPY, ← hPC]
      change truncMk E ell (PY.map (frobPowHom E p f 1)) =
        (truncMk E ell (1 - C u * X) * truncMk E ell PC) * truncMk E ell PY
      rw [h, map_mul, map_mul]
      ring
  rw [heq_mul, truncMk_eq_iff_coeffs]
  let w : ℕ → E := fun t => if ht : 1 ≤ t ∧ t ≤ ell then y ⟨t - 1, by omega⟩ else 1
  have hPY_coeff : ∀ t ≤ ell, PY.coeff t = w t := fun t ht => by
    dsimp only [PY, w, y]
    rw [coeff_truncPoly, ite_eq_left ht]
    by_cases ht0 : t = 0
    · subst ht0; rw [dite_eq_right (by omega)]; exact hY0
    · rw [dite_eq_left ⟨by omega, ht⟩]
      congr 1; omega
  have hA_coeff : ∀ t ≤ ell, (PY * (1 - C u * X)).coeff t =
      if t = 0 then 1 else w t - u * w (t - 1) := fun t ht => by
    have hmul : PY * (1 - C u * X) = PY - C u * (PY * X) := by ring
    rw [hmul, coeff_sub, coeff_C_mul]
    by_cases ht0 : t = 0
    · subst ht0; rw [ite_eq_left rfl, coeff_mul_X_zero, mul_zero, sub_zero, hPY_coeff 0 (Nat.zero_le _)]
      dsimp only [w]; rw [dite_eq_right (by omega)]
    · rw [ite_eq_right ht0, hPY_coeff t ht]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [coeff_mul_X, Nat.succ_sub_one, hPY_coeff r (by omega)]
  have hprod_coeff : ∀ j : Fin ell,
      (PY * (1 - C u * X) * PC).coeff (j.val + 1) =
        (w (j.val + 1) - u * w j.val) +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (w (j.val + 1 - k) - u * w (j.val - k))) +
          α (j.val + 1) := by
    intro j
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    -- Reindex (a, b) = (j + 1 - k, k) by k ↦ j + 1 - k
    have hrev :
        (∑ k ∈ Finset.range (j.val + 2),
            (PY * (1 - C u * X)).coeff k * PC.coeff (j.val + 1 - k)) =
        ∑ k ∈ Finset.range (j.val + 2),
            PC.coeff k * (PY * (1 - C u * X)).coeff (j.val + 1 - k) := by
      refine Finset.sum_bij (fun k _ => j.val + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; have hklt : k < j.val + 2 := Finset.mem_range.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ hEq
        have h1 : k₁ < j.val + 2 := Finset.mem_range.mp hk₁
        have h2 : k₂ < j.val + 2 := Finset.mem_range.mp hk₂
        omega
      · intro k hk
        have hklt : k < j.val + 2 := Finset.mem_range.mp hk
        exact ⟨j.val + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hklt : k < j.val + 2 := Finset.mem_range.mp hk
        rw [Nat.sub_sub_self (by omega), mul_comm]
    rw [hrev, Finset.sum_range_succ, Finset.sum_range_succ']
    have hjlt : j.val < ell := j.isLt
    have hPC_k : ∀ k ≤ ell, PC.coeff k = α k := fun k hk => by
      dsimp only [PC]; rw [coeff_truncPoly, ite_eq_left hk]
    rw [hPC_k 0 (Nat.zero_le _), hc0, one_mul, Nat.sub_zero, hA_coeff (j.val + 1) (by omega),
      ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      hPC_k (j.val + 1) (by omega), Nat.sub_self, hA_coeff 0 (Nat.zero_le _), ite_eq_left rfl, mul_one]
    have hmid :
        (∑ k ∈ Finset.range j.val, PC.coeff (k + 1) * (PY * (1 - C u * X)).coeff (j.val + 1 - (k + 1))) =
        ∑ k ∈ Finset.Icc 1 j.val, α k * (w (j.val + 1 - k) - u * w (j.val - k)) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; have hklt : k < j.val := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ hEq; omega
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hklt : k < j.val := Finset.mem_range.mp hk
        rw [hPC_k (k + 1) (by omega), hA_coeff (j.val + 1 - (k + 1)) (by omega),
          ite_eq_right (by omega)]
        have hsub : j.val + 1 - (k + 1) - 1 = j.val - (k + 1) := by omega
        rw [hsub]
    rw [hmid]
    ring
  constructor
  · intro hall j
    have hjlt : j.val < ell := j.isLt
    have h1 := hall (j.val + 1) (by omega)
    rw [Polynomial.coeff_map, frobPowHom_apply, pow_one, hPY_coeff (j.val + 1) (by omega),
      hprod_coeff j] at h1
    change w (j.val + 1) ^ (p ^ f) - w (j.val + 1) =
      -u * w j.val +
        (∑ k ∈ Finset.Icc 1 j.val, α k * (w (j.val + 1 - k) - u * w (j.val - k))) +
        α (j.val + 1)
    linear_combination h1
  · intro hvalid k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [Polynomial.coeff_map, frobPowHom_apply, pow_one, hPY_coeff 0 (Nat.zero_le _),
        Polynomial.mul_coeff_zero, hA_coeff 0 (Nat.zero_le _), ite_eq_left rfl, one_mul]
      dsimp only [w, PC]
      rw [dite_eq_right (by omega), one_pow, coeff_truncPoly, ite_eq_left (Nat.zero_le _), hc0]
    · obtain ⟨jval, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hj := hvalid ⟨jval, by omega⟩
      change w (jval + 1) ^ (p ^ f) - w (jval + 1) =
        -u * w jval +
          (∑ k ∈ Finset.Icc 1 jval, α k * (w (jval + 1 - k) - u * w (jval - k))) +
          α (jval + 1) at hj
      rw [Polynomial.coeff_map, frobPowHom_apply, pow_one, hPY_coeff (jval + 1) hk,
        hprod_coeff ⟨jval, by omega⟩]
      linear_combination hj

/-- **Exact Pure-Wild (infinity) Lang-solution ↔ `PureWildTower` point bijection**:
for any `x : E` and any constant twist `c : Top E ell`,
`{Y : Top E ell // σ(Y) * Y⁻¹ = topClass E ell (X - C x) _ * c⁻¹}` is in exact bijection with
`PureWildTower E (p ^ f) hq x α β ell →ₐ[E] E` (where `α k = truncCoeff ell c⁻¹.val.val k`,
`β s = α (s + 1)`). -/
def pureWildLangEquiv (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hq : 2 ≤ p ^ f) (ell : ℕ) (x : E) (c : Top E ell) :
    {Y : Top E ell //
      frobTopEndo E p f ell Y * Y⁻¹ =
        topClass E ell (X - C x) (monic_X_sub_C x) * c⁻¹} ≃
      (PureWildTower E (p ^ f) hq x
        (fun k => truncCoeff ell c⁻¹.val.val k)
        (fun s => truncCoeff ell c⁻¹.val.val (s + 1)) ell →ₐ[E] E) :=
  let α : ℕ → E := fun k => truncCoeff ell c⁻¹.val.val k
  have htop_eq : topClass E ell (X - C x) (monic_X_sub_C x) = topOfPoly ell (1 - C x * X) (by simp) := by
    apply Subtype.ext; apply Units.ext
    have hrev : (X - C x : E[X]).reverse = 1 - C x * X := by
      have h1 := infinity_principal_jet_identity (E := E) 1 1 x
      simp only [Finset.prod_range_one, pow_zero, pow_one] at h1
      rw [Polynomial.reverse, natDegree_X_sub_C]
      exact h1
    change ((topClass E ell (X - C x) (monic_X_sub_C x)).val : Truncated E ell) = truncMk E ell (1 - C x * X)
    rw [← hrev]
    simp only [topClass]; rfl
  let eTopSeq : {Y : Top E ell //
      frobTopEndo E p f ell Y * Y⁻¹ = topClass E ell (X - C x) (monic_X_sub_C x) * c⁻¹} ≃
      {y : Fin ell → E // ValidWildSeq (p ^ f) x α (fun s => α (s + 1)) ell y} :=
    { toFun := fun ⟨Y, hY⟩ =>
        ⟨fun i => truncCoeff ell Y.val.val (i.val + 1),
         (top_lang_coeff_iff p f ell x c⁻¹ Y).mp (by rwa [← htop_eq])⟩
      invFun := fun ⟨y, hy⟩ =>
        let a : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ ell then y ⟨k - 1, by omega⟩ else 1
        let Y : Top E ell := topOfPoly ell (truncPoly ell a) (by
          rw [coeff_truncPoly, ite_eq_left (Nat.zero_le _)]; dsimp only [a]; rw [dite_eq_right (by omega)])
        ⟨Y, by
          have hyY : (fun i : Fin ell => truncCoeff ell Y.val.val (i.val + 1)) = y := by
            funext i
            dsimp only [Y]
            rw [topOfPoly_val, truncCoeff_mk ell _ (by have := i.isLt; omega),
              coeff_truncPoly, ite_eq_left (by have := i.isLt; omega)]
            dsimp only [a]
            rw [dite_eq_left ⟨by omega, by have := i.isLt; omega⟩]
            exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1))
          rw [htop_eq]; exact (top_lang_coeff_iff p f ell x c⁻¹ Y).mpr (hyY.symm ▸ hy)⟩
      left_inv := fun ⟨Y, hY⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Units.ext
        dsimp only
        rw [topOfPoly_val]
        conv_rhs => rw [← truncMk_truncPoly_coeffs ell Y.val.val]
        rw [truncMk_eq_iff_coeffs]
        intro k hk
        rw [coeff_truncPoly, ite_eq_left hk, coeff_truncPoly, ite_eq_left hk]
        by_cases hk0 : k = 0
        · subst hk0; rw [dite_eq_right (by omega), truncCoeff_zero]; exact (congrArg Units.val Y.property).symm
        · rw [dite_eq_left ⟨by omega, hk⟩]; congr 1; omega
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        funext i
        dsimp only
        rw [topOfPoly_val, truncCoeff_mk ell _ (by have := i.isLt; omega),
          coeff_truncPoly, ite_eq_left (by have := i.isLt; omega),
          dite_eq_left ⟨by omega, by have := i.isLt; omega⟩]
        exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1)) }
  eTopSeq.trans (pureWildAlgHomEquiv (p ^ f) hq x α (fun s => α (s + 1)) ell).symm

/-- Linear local unit `[X + C (γ - x)] ∈ (Truncated E m)ˣ` for `x ≠ γ`. -/
def truncLinUnit {E : Type*} [Field E] [Fintype E] (m : ℕ) {x γ : E} (hx : x ≠ γ) :
    (Truncated E m)ˣ :=
  ((isUnit_truncMk_iff_c0 m (X + C (γ - x))).mpr (by
    rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    exact sub_ne_zero.mpr hx.symm)).unit

/-- **Exact Finite-Place Twisted-Lang bijection**:
for `x ≠ γ` (`u = (x - γ)⁻¹`) and any constant twist `c : (Truncated E m)ˣ`, setting
`c₀ = constant E m c.val` and `α k = truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val k`,
`{Y : (Truncated E m)ˣ // σ(Y) * Y⁻¹ = [X + C (γ - x)] * c⁻¹}` is in exact bijection with
`TwistedLangTower E (p ^ f) hq ((x - γ)⁻¹) c₀ α (fun s => α (s + 1)) m →ₐ[E] E`. -/
def twistedLangEquiv (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hq : 2 ≤ p ^ f) (m : ℕ) {x γ : E} (hx : x ≠ γ) (c : (Truncated E m)ˣ) :
    {Y : (Truncated E m)ˣ //
      frobTruncUnits E p f m Y * Y⁻¹ = truncLinUnit m hx * c⁻¹} ≃
      (TwistedLangTower E (p ^ f) hq ((x - γ)⁻¹) (constant E m c.val)
        (fun k => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val k)
        (fun s => truncCoeff m (truncUnitEquiv E m c⁻¹).2.val.val (s + 1)) m →ₐ[E] E) := by
  let u : E := (x - γ)⁻¹
  have hxy : x - γ ≠ 0 := sub_ne_zero.mpr hx
  have hu_ne : u ≠ 0 := inv_ne_zero hxy
  let c₀ : E := constant E m c.val
  have hc₀_ne : c₀ ≠ 0 := (c.isUnit.map (constant E m)).ne_zero
  let cInvPrinc : Top E m := (truncUnitEquiv E m c⁻¹).2
  let α : ℕ → E := fun k => truncCoeff m cInvPrinc.val.val k
  have hlin_split :
      truncUnitEquiv E m (truncLinUnit m hx) =
        (Units.mk0 (-(x - γ)) (neg_ne_zero.mpr hxy), topOfPoly m (1 - C u * X) (by simp)) := by
    have hfac : (X + C (γ - x) : E[X]) = C (-(x - γ)) * (1 - C u * X) := by
      dsimp only [u]
      have hcu : C (-(x - γ)) * C (x - γ)⁻¹ = (-1 : E[X]) := by
        rw [← map_mul, neg_mul, mul_inv_cancel₀ hxy, map_neg, map_one]
      have hcneg : C (γ - x) = C (-(x - γ)) := by rw [neg_sub]
      rw [mul_sub, mul_one, ← mul_assoc, hcu, hcneg]
      ring
    apply (truncUnitEquiv E m).symm.injective
    rw [(truncUnitEquiv E m).symm_apply_apply]
    apply Units.ext
    change (truncLinUnit m hx : Truncated E m) =
      truncMk E m (C (-(x - γ))) * truncMk E m (1 - C u * X)
    rw [← map_mul, ← hfac]
    rfl
  have hcInv_c0 : ((truncUnitEquiv E m c⁻¹).1 : E) = c₀⁻¹ := by
    have h1 : (truncUnitEquiv E m c⁻¹).1 = ((truncUnitEquiv E m c).1)⁻¹ :=
      congrArg Prod.fst (map_inv (truncUnitEquiv E m) c)
    rw [h1, Units.val_inv_eq_inv_val]
    rfl
  have heq_split : ∀ Y : (Truncated E m)ˣ,
      (frobTruncUnits E p f m Y * Y⁻¹ = truncLinUnit m hx * c⁻¹) ↔
        (((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val ^ (p ^ f - 1) = -c₀ * u ∧
         frobTopEndo E p f m (truncUnitEquiv E m Y).2 * ((truncUnitEquiv E m Y).2)⁻¹ =
           topOfPoly m (1 - C u * X) (by simp) * cInvPrinc) := by
    intro Y
    rw [← (truncUnitEquiv E m).injective.eq_iff, map_mul, map_inv, map_mul,
      truncUnitEquiv_frob p f m Y, hlin_split, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hη, ht⟩
      refine ⟨?_, ht⟩
      have hη_val := congrArg Units.val hη
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val] at hη_val
      change ((truncUnitEquiv E m Y).1 : E) ^ (p ^ f) * ((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val =
        -(x - γ) * ((truncUnitEquiv E m c⁻¹).1 : E) at hη_val
      rw [hcInv_c0] at hη_val
      have hpow : ((truncUnitEquiv E m Y).1 : E) ^ (p ^ f - 1) = -(x - γ) * c₀⁻¹ := by
        have h1 : p ^ f = (p ^ f - 1) + 1 := by omega
        rw [h1, pow_succ, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hη_val
        exact hη_val
      have hmul1 : (((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val ^ (p ^ f - 1)) *
          ((truncUnitEquiv E m Y).1 : E) ^ (p ^ f - 1) = 1 := by
        rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
      rw [hpow] at hmul1
      have hinv : (-(x - γ) * c₀⁻¹) * (-c₀ * u) = 1 := by
        dsimp only [u]
        calc
          (-(x - γ) * c₀⁻¹) * (-c₀ * (x - γ)⁻¹)
            = ((x - γ) * (x - γ)⁻¹) * (c₀⁻¹ * c₀) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hxy, inv_mul_cancel₀ hc₀_ne, mul_one]
      have hne_rhs : -(x - γ) * c₀⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hxy) (inv_ne_zero hc₀_ne)
      exact mul_right_cancel₀ hne_rhs (hmul1.trans (by rw [mul_comm, hinv]))
    · rintro ⟨hζ, ht⟩
      refine ⟨Units.ext ?_, ht⟩
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
      change ((truncUnitEquiv E m Y).1 : E) ^ (p ^ f) * ((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val =
        -(x - γ) * ((truncUnitEquiv E m c⁻¹).1 : E)
      rw [hcInv_c0]
      have h1 : p ^ f = (p ^ f - 1) + 1 := by omega
      rw [h1, pow_succ, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hmul1 : (((truncUnitEquiv E m Y).1 : E) ^ (p ^ f - 1)) *
          (((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val ^ (p ^ f - 1)) = 1 := by
        rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
      rw [hζ] at hmul1
      have hinv : (-(x - γ) * c₀⁻¹) * (-c₀ * u) = 1 := by
        dsimp only [u]
        calc
          (-(x - γ) * c₀⁻¹) * (-c₀ * (x - γ)⁻¹)
            = ((x - γ) * (x - γ)⁻¹) * (c₀⁻¹ * c₀) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hxy, inv_mul_cancel₀ hc₀_ne, mul_one]
      have hne_rhs : -c₀ * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc₀_ne) hu_ne
      exact mul_right_cancel₀ hne_rhs (hmul1.trans hinv.symm)
  have hζ_ne : ∀ ζ : E, ζ ^ (p ^ f - 1) = -c₀ * u → ζ ≠ 0 := fun ζ hζ h0 => by
    rw [h0, zero_pow (by omega)] at hζ
    exact mul_ne_zero (neg_ne_zero.mpr hc₀_ne) hu_ne hζ.symm
  let eKumTop : {Y : (Truncated E m)ˣ // frobTruncUnits E p f m Y * Y⁻¹ = truncLinUnit m hx * c⁻¹} ≃
      {ζ : E // ζ ^ (p ^ f - 1) = -c₀ * u} ×
        {y : Fin m → E // ValidWildSeq (p ^ f) u α (fun s => α (s + 1)) m y} :=
    { toFun := fun ⟨Y, hY⟩ =>
        let hsp := (heq_split Y).mp hY
        (⟨((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val, hsp.1⟩,
         ⟨fun i => truncCoeff m (truncUnitEquiv E m Y).2.val.val (i.val + 1),
          (top_lang_coeff_iff p f m u cInvPrinc (truncUnitEquiv E m Y).2).mp hsp.2⟩)
      invFun := fun ⟨⟨ζ, hζ⟩, ⟨y, hy⟩⟩ =>
        let η : Eˣ := (Units.mk0 ζ (hζ_ne ζ hζ))⁻¹
        let a : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ m then y ⟨k - 1, by omega⟩ else 1
        let Yp : Top E m := topOfPoly m (truncPoly m a) (by
          rw [coeff_truncPoly, ite_eq_left (Nat.zero_le _)]; dsimp only [a]; rw [dite_eq_right (by omega)])
        let Y : (Truncated E m)ˣ := (truncUnitEquiv E m).symm (η, Yp)
        ⟨Y, by
          have hyYp : (fun i : Fin m => truncCoeff m Yp.val.val (i.val + 1)) = y := by
            funext i; dsimp only [Yp]
            rw [topOfPoly_val, truncCoeff_mk m _ (by have := i.isLt; omega),
              coeff_truncPoly, ite_eq_left (by have := i.isLt; omega)]
            dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := i.isLt; omega⟩]
            exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1))
          have hYp_eq : truncUnitEquiv E m Y = (η, Yp) := (truncUnitEquiv E m).apply_symm_apply (η, Yp)
          exact (heq_split Y).mpr ⟨by
            rw [hYp_eq]; change ((η⁻¹ : Eˣ).val) ^ (p ^ f - 1) = -c₀ * u
            rw [inv_inv]; exact hζ, by
            rw [hYp_eq]; exact (top_lang_coeff_iff p f m u cInvPrinc Yp).mpr (hyYp.symm ▸ hy)⟩⟩
      left_inv := fun ⟨Y, hY⟩ => by
        apply Subtype.ext
        apply (truncUnitEquiv E m).injective
        dsimp only
        rw [(truncUnitEquiv E m).apply_symm_apply]
        apply Prod.ext
        · apply Units.ext
          rw [Units.val_inv_eq_inv_val]
          change (((truncUnitEquiv E m Y).1⁻¹ : Eˣ).val)⁻¹ = ((truncUnitEquiv E m Y).1 : E)
          rw [Units.val_inv_eq_inv_val, inv_inv]
        · apply Subtype.ext; apply Units.ext
          rw [topOfPoly_val]
          conv_rhs => rw [← truncMk_truncPoly_coeffs m (truncUnitEquiv E m Y).2.val.val]
          rw [truncMk_eq_iff_coeffs]
          intro k hk
          rw [coeff_truncPoly, ite_eq_left hk, coeff_truncPoly, ite_eq_left hk]
          by_cases hk0 : k = 0
          · subst hk0; rw [dite_eq_right (by omega), truncCoeff_zero]
            exact (congrArg Units.val (truncUnitEquiv E m Y).2.property).symm
          · rw [dite_eq_left ⟨by omega, hk⟩]; congr 1; omega
      right_inv := fun ⟨⟨ζ, hζ⟩, ⟨y, hy⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [(truncUnitEquiv E m).apply_symm_apply]
          dsimp only
          rw [inv_inv]
          rfl
        · apply Subtype.ext; funext i
          dsimp only
          rw [(truncUnitEquiv E m).apply_symm_apply]
          dsimp only
          rw [topOfPoly_val, truncCoeff_mk m _ (by have := i.isLt; omega),
            coeff_truncPoly, ite_eq_left (by have := i.isLt; omega),
            dite_eq_left ⟨by omega, by have := i.isLt; omega⟩]
          exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val 1)) }
  exact eKumTop.trans (twistedLangAlgHomEquiv (p ^ f) hq u c₀ α (fun s => α (s + 1)) m).symm

/-! ### 4. Multi-place product cardinality identity -/

/-- Exact product cardinality identity: for any finite index set `ι` of split centers `γ : ι → E`
with truncation depths `m : ι → ℕ`, infinity depth `ell : ℕ`, good point `x : E` (`∀ i, x ≠ γ i`),
and constant twist `c : (∀ i, (Truncated E (m i))ˣ) × Top E ell`, the number of multi-place Lang
solutions `Y` equals the product of the `PureWildTower` and `TwistedLangTower` `E`-point counts. -/
theorem card_productLang_eq_prod_algHom {ι : Type*} [Fintype ι]
    (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f)
    (γ : ι → E) (m : ι → ℕ) (ell : ℕ) (x : E) (hx : ∀ i : ι, x ≠ γ i)
    (c : (∀ i : ι, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : ι, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    [Fintype (PureWildTower E (p ^ f) hq x
      (fun k => truncCoeff ell c.2⁻¹.val.val k)
      (fun s => truncCoeff ell c.2⁻¹.val.val (s + 1)) ell →ₐ[E] E)]
    [∀ i : ι, Fintype (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹) (constant E (m i) (c.1 i).val)
      (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val k)
      (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)] :
    ((Finset.univ : Finset ((∀ i : ι, (Truncated E (m i))ˣ) × Top E ell)).filter
      (fun Y =>
        (∀ i : ι, frobTruncUnits E p f (m i) (Y.1 i) * (Y.1 i)⁻¹ =
          truncLinUnit (m i) (hx i) * (c.1 i)⁻¹) ∧
        frobTopEndo E p f ell Y.2 * Y.2⁻¹ =
          topClass E ell (X - C x) (monic_X_sub_C x) * c.2⁻¹)).card =
      Fintype.card (PureWildTower E (p ^ f) hq x
        (fun k => truncCoeff ell c.2⁻¹.val.val k)
        (fun s => truncCoeff ell c.2⁻¹.val.val (s + 1)) ell →ₐ[E] E) *
      ∏ i : ι, Fintype.card (TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹)
        (constant E (m i) (c.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val (s + 1))
        (m i) →ₐ[E] E) := by
  let eProd :
      {Y : (∀ i : ι, (Truncated E (m i))ˣ) × Top E ell //
        (∀ i : ι, frobTruncUnits E p f (m i) (Y.1 i) * (Y.1 i)⁻¹ =
          truncLinUnit (m i) (hx i) * (c.1 i)⁻¹) ∧
        frobTopEndo E p f ell Y.2 * Y.2⁻¹ =
          topClass E ell (X - C x) (monic_X_sub_C x) * c.2⁻¹} ≃
      (PureWildTower E (p ^ f) hq x
        (fun k => truncCoeff ell c.2⁻¹.val.val k)
        (fun s => truncCoeff ell c.2⁻¹.val.val (s + 1)) ell →ₐ[E] E) ×
      (∀ i : ι, TwistedLangTower E (p ^ f) hq ((x - γ i)⁻¹) (constant E (m i) (c.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (c.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
    { toFun := fun ⟨⟨Yf, Yt⟩, ⟨hf, ht⟩⟩ =>
        (pureWildLangEquiv E p f hq ell x c.2 ⟨Yt, ht⟩,
         fun i => twistedLangEquiv E p f hq (m i) (hx i) (c.1 i) ⟨Yf i, hf i⟩)
      invFun := fun ⟨φinf, φfin⟩ =>
        ⟨(fun i => ((twistedLangEquiv E p f hq (m i) (hx i) (c.1 i)).symm (φfin i)).1,
          ((pureWildLangEquiv E p f hq ell x c.2).symm φinf).1),
         ⟨fun i => ((twistedLangEquiv E p f hq (m i) (hx i) (c.1 i)).symm (φfin i)).2,
          ((pureWildLangEquiv E p f hq ell x c.2).symm φinf).2⟩⟩
      left_inv := fun ⟨⟨Yf, Yt⟩, ⟨hf, ht⟩⟩ => by
        apply Subtype.ext; apply Prod.ext
        · funext i
          exact congrArg Subtype.val ((twistedLangEquiv E p f hq (m i) (hx i) (c.1 i)).symm_apply_apply _)
        · exact congrArg Subtype.val ((pureWildLangEquiv E p f hq ell x c.2).symm_apply_apply _)
      right_inv := fun ⟨φinf, φfin⟩ => by
        apply Prod.ext
        · exact (pureWildLangEquiv E p f hq ell x c.2).apply_symm_apply φinf
        · funext i
          exact (twistedLangEquiv E p f hq (m i) (hx i) (c.1 i)).apply_symm_apply (φfin i) }
  rw [← Fintype.card_subtype, Fintype.card_congr eProd, Fintype.card_prod, Fintype.card_pi]

end
end HayesCharacters.LangFiberCorrespondence

#print axioms HayesCharacters.LangFiberCorrespondence.truncUnitEquiv
#print axioms HayesCharacters.LangFiberCorrespondence.pureWildAlgHomEquiv
#print axioms HayesCharacters.LangFiberCorrespondence.twistedLangAlgHomEquiv
#print axioms HayesCharacters.LangFiberCorrespondence.pureWildLangEquiv
#print axioms HayesCharacters.LangFiberCorrespondence.twistedLangEquiv
#print axioms HayesCharacters.LangFiberCorrespondence.card_productLang_eq_prod_algHom
