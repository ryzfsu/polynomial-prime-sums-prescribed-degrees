/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.F3MomentAssembly
public import HayesCharacters.WildQuotientNormSurj

/-! # WildSplitCRTDict -/

@[expose] public section

open Polynomial UniqueFactorizationMonoid HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence
open scoped BigOperators

namespace HayesCharacters.LangFiberCorrespondence

noncomputable section
open Classical

private theorem charP_of_zmod3_alg (E : Type*) [Field E] [Algebra (ZMod 3) E] : CharP E 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) E).injective 3

private theorem galoisField_card_eq_wild (n : ℕ) (hn : 0 < n) [Fintype (GaloisField 3 n)] :
    Fintype.card (GaloisField 3 n) = 3 ^ n :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 n hn.ne')

private theorem dvd_of_map_dvd_wild {F E : Type*} [Field F] [Field E] (ι : F →+* E)
    (M Q : F[X]) (h : M.map ι ∣ Q.map ι) : M ∣ Q := by
  by_cases hM : M = 0
  · subst hM
    rw [Polynomial.map_zero, zero_dvd_iff] at h
    exact ⟨0, by rw [mul_zero]; exact Polynomial.map_injective ι ι.injective (by simpa using h)⟩
  · have hmod := Polynomial.modByMonic_add_div Q (C M.leadingCoeff⁻¹ * M)
    have hMmon : (C M.leadingCoeff⁻¹ * M).Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hM)]
    have hmap_dvd : (C M.leadingCoeff⁻¹ * M).map ι ∣ (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι := by
      have hd1 : (C M.leadingCoeff⁻¹ * M).map ι ∣ Q.map ι := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        obtain ⟨W, hW⟩ := h
        exact ⟨C (ι M.leadingCoeff) * W, by
          rw [← mul_assoc, mul_comm (C (ι M.leadingCoeff⁻¹)) (M.map ι), mul_assoc (M.map ι),
            ← map_mul, ← map_mul,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hM), map_one, map_one, mul_one, hW]⟩
      have hd2 : (C M.leadingCoeff⁻¹ * M).map ι ∣
          ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι := by
        rw [show ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι = _ from
          Polynomial.map_mul ι]
        exact dvd_mul_right _ _
      have hsub : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι =
          Q.map ι - ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι := by
        rw [← Polynomial.map_sub]; congr 1; linear_combination hmod
      rw [hsub]
      exact dvd_sub hd1 hd2
    have hrem0 : Q %ₘ (C M.leadingCoeff⁻¹ * M) = 0 := by
      by_contra hne
      have hmap_ne : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι ≠ 0 := fun h0 =>
        hne (Polynomial.map_injective ι ι.injective (by simpa using h0))
      have hle := Polynomial.natDegree_le_of_dvd hmap_dvd hmap_ne
      rw [hMmon.natDegree_map ι] at hle
      have hlt_deg := Polynomial.degree_modByMonic_lt Q hMmon
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hMmon.ne_zero] at hlt_deg
      have hlt_nat : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).natDegree < (C M.leadingCoeff⁻¹ * M).natDegree :=
        WithBot.coe_lt_coe.mp hlt_deg
      have hle_map := Polynomial.natDegree_map_le (f := ι) (p := Q %ₘ (C M.leadingCoeff⁻¹ * M))
      omega
    rw [hrem0, zero_add] at hmod
    exact ⟨C M.leadingCoeff⁻¹ * (Q /ₘ (C M.leadingCoeff⁻¹ * M)), by linear_combination -hmod⟩

theorem isUnit_truncMk_iff_ne {K : Type*} [Field K] [Fintype K] (m : ℕ) (P : Poly K) :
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

private theorem isUnit_residue_mk_iff {K : Type*} [Field K] (M P : Poly K) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) ↔ IsCoprime M P := by
  constructor
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Residue K M)ˣ).val
    have hmul : Ideal.Quotient.mk (Ideal.span {M}) (P * Q - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu_eq, hQ, Units.mul_inv, sub_self]
    obtain ⟨A, hA⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul)
    exact ⟨-A, Q, by linear_combination hA⟩
  · rintro ⟨A, B, hAB⟩
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {M}) B, ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-A, by linear_combination hAB⟩

private theorem group_card_eq_range_mul_ker {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card G = Fintype.card f.range * Fintype.card f.ker := by
  let g : G → f.range := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hpart : Fintype.card G = ∑ y : f.range, (Finset.univ.filter (fun x : G => g x = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset f.range)) (f := g) (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  have hfib : ∀ y : f.range, (Finset.univ.filter (fun x : G => g x = y)).card = Fintype.card f.ker := by
    intro y
    obtain ⟨x₀, hx₀⟩ := y.property
    have hset : Finset.univ.filter (fun x : G => g x = y) =
        (Finset.univ : Finset f.ker).image (fun k => x₀ * k.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hgx
        have hfx : f x = f x₀ := (congrArg Subtype.val hgx).trans hx₀.symm
        have hmem : x₀⁻¹ * x ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hfx, inv_mul_cancel]
        exact ⟨⟨x₀⁻¹ * x, hmem⟩, mul_inv_cancel_left x₀ x⟩
      · rintro ⟨k, rfl⟩
        apply Subtype.ext
        change f (x₀ * k.val) = y.val
        rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one, hx₀]
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (mul_left_cancel hab)),
      Finset.card_univ]
  rw [Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem natCard_eq_range_mul_ker {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact group_card_eq_range_mul_ker f

private theorem subgroup_eq_of_le_of_natCard_eq {G : Type*} [Group G] [Fintype G]
    {A B : Subgroup G} (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  apply le_antisymm hle
  intro x hx
  by_contra hxA
  have hlt : Nat.card A < Nat.card B := by
    let f : A ↪ B := ⟨fun y => ⟨y.1, hle y.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → G) h)⟩
    have hnot : (⟨x, hx⟩ : B) ∉ Set.range f := by
      rintro ⟨y, hy⟩
      have hy' : y.1 = x := congrArg (Subtype.val : B → G) hy
      exact hxA (hy' ▸ y.2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset A).image f ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnot ?_⟩
      have hmem : (⟨x, hx⟩ : B) ∈ (Finset.univ : Finset A).image f := heq ▸ Finset.mem_univ _
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      exact ⟨y, hy⟩
    have hlt_fin := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ] at hlt_fin
  omega

/-! ### 1. Polynomial shift equivalence, reverse commutation, and `topNormHom_topClass` -/

/-- Ring automorphism of `K[X]` sending `X ↦ X + C γ` and fixing constants. -/
def shiftPolyEquiv {K : Type*} [Field K] (γ : K) : K[X] ≃+* K[X] where
  toFun := Polynomial.eval₂RingHom C (X + C γ)
  invFun := Polynomial.eval₂RingHom C (X - C γ)
  left_inv P := by
    have hcomp :
        (Polynomial.eval₂RingHom C (X - C γ)).comp (Polynomial.eval₂RingHom C (X + C γ)) =
          RingHom.id K[X] := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    exact DFunLike.congr_fun hcomp P
  right_inv P := by
    have hcomp :
        (Polynomial.eval₂RingHom C (X + C γ)).comp (Polynomial.eval₂RingHom C (X - C γ)) =
          RingHom.id K[X] := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    exact DFunLike.congr_fun hcomp P
  map_mul' := map_mul (Polynomial.eval₂RingHom C (X + C γ))
  map_add' := map_add (Polynomial.eval₂RingHom C (X + C γ))

@[simp] theorem shiftPolyEquiv_C {K : Type*} [Field K] (γ a : K) :
    shiftPolyEquiv γ (C a) = C a := by
  change Polynomial.eval₂RingHom C (X + C γ) (C a) = C a
  simp

@[simp] theorem shiftPolyEquiv_X {K : Type*} [Field K] (γ : K) :
    shiftPolyEquiv γ X = X + C γ := by
  change Polynomial.eval₂RingHom C (X + C γ) X = X + C γ
  simp

@[simp] theorem shiftPolyEquiv_X_sub_C {K : Type*} [Field K] (γ : K) :
    shiftPolyEquiv γ (X - C γ) = X := by
  rw [map_sub, shiftPolyEquiv_X, shiftPolyEquiv_C, add_sub_cancel_right]

@[simp] theorem shiftPolyEquiv_symm_X {K : Type*} [Field K] (γ : K) :
    (shiftPolyEquiv γ).symm X = X - C γ := by
  change Polynomial.eval₂RingHom C (X - C γ) X = X - C γ
  simp

theorem shiftPolyEquiv_map {F E : Type*} [Field F] [Field E] (ι : F →+* E) (γ : F) (P : F[X]) :
    (shiftPolyEquiv γ P).map ι = shiftPolyEquiv (ι γ) (P.map ι) := by
  have hcomp :
      (Polynomial.mapRingHom ι).comp (shiftPolyEquiv γ).toRingHom =
        (shiftPolyEquiv (ι γ)).toRingHom.comp (Polynomial.mapRingHom ι) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  exact DFunLike.congr_fun hcomp P

theorem shiftPolyEquiv_polyFrobNormF {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (γ : F) (P : E[X]) :
    shiftPolyEquiv γ (polyFrobNormF p f r ι hq hcard P) =
      polyFrobNormF p f r ι hq hcard (shiftPolyEquiv (ι γ) P) := by
  apply Polynomial.map_injective ι ι.injective
  rw [shiftPolyEquiv_map, polyFrobNormF_map, polyFrobNormF_map]
  unfold polyFrobNorm
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [shiftPolyEquiv_map]
  have hfix : ∀ k : ℕ, frobPowHom E p f k (ι γ) = ι γ := fun k => by
    rw [frobPowHom_apply]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ← hq, ← map_pow, FiniteField.pow_card γ]
  rw [hfix i]

/-- Local quotient ring isomorphism `K[X] / ((X - C γ)^(m+1)) ≃+* Truncated K m`. -/
def shiftTruncEquiv {K : Type*} [Field K] [Fintype K] (γ : K) (m : ℕ) :
    Residue K ((X - C γ) ^ (m + 1)) ≃+* Truncated K m :=
  let fwd : Residue K ((X - C γ) ^ (m + 1)) →+* Truncated K m :=
    Ideal.Quotient.lift (Ideal.span {(X - C γ) ^ (m + 1)})
      ((truncMk K m).comp (shiftPolyEquiv γ).toRingHom) (by
        intro P hP
        obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          map_mul, map_pow, shiftPolyEquiv_X_sub_C]
        rw [← map_pow (truncMk K m),
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])
  let bwd : Truncated K m →+* Residue K ((X - C γ) ^ (m + 1)) :=
    Ideal.Quotient.lift (Ideal.span {(X : Poly K) ^ (m + 1)})
      ((Ideal.Quotient.mk (Ideal.span {(X - C γ) ^ (m + 1)})).comp
        (shiftPolyEquiv γ).symm.toRingHom) (by
        intro P hP
        obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          map_mul, map_pow, shiftPolyEquiv_symm_X]
        rw [← map_pow (Ideal.Quotient.mk (Ideal.span {(X - C γ) ^ (m + 1)})),
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])
  { toFun := fwd
    invFun := bwd
    left_inv := fun z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk (Ideal.span {(X - C γ) ^ (m + 1)})
        ((shiftPolyEquiv γ).symm (shiftPolyEquiv γ P)) = _
      rw [(shiftPolyEquiv γ).symm_apply_apply]
    right_inv := fun z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
      change truncMk K m (shiftPolyEquiv γ ((shiftPolyEquiv γ).symm P)) = _
      rw [(shiftPolyEquiv γ).apply_symm_apply]
    map_mul' := map_mul fwd
    map_add' := map_add fwd }

theorem shiftTruncEquiv_mk {K : Type*} [Field K] [Fintype K] (γ : K) (m : ℕ) (P : Poly K) :
    shiftTruncEquiv γ m (Ideal.Quotient.mk (Ideal.span {(X - C γ) ^ (m + 1)}) P) =
      truncMk K m (shiftPolyEquiv γ P) := rfl

private theorem reverse_map_of_injective {F E : Type*} [Field F] [Field E] (ι : F →+* E)
    (P : F[X]) : (P.map ι).reverse = P.reverse.map ι := by
  have hdeg : (P.map ι).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ι.injective P
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_map]

theorem reverse_X_sub_C {E : Type*} [Field E] (x : E) :
    (X - C x : E[X]).reverse = 1 - C x * X := by
  have hdeg : (X - C x : E[X]).natDegree = 1 := natDegree_X_sub_C x
  have h1 := infinity_principal_jet_identity (E := E) 1 1 x
  simp only [Finset.prod_range_one, pow_zero, pow_one] at h1
  rw [Polynomial.reverse, hdeg]
  exact h1

private theorem reverse_one_field {E : Type*} [Field E] : (1 : E[X]).reverse = 1 := by
  have hX : (X : E[X]).reverse = 1 := by
    have h0 := reverse_X_sub_C (0 : E)
    simpa only [map_zero, sub_zero, zero_mul] using h0
  have h1 : (1 : E[X]).reverse * (X : E[X]).reverse = (X : E[X]).reverse := by
    rw [← Polynomial.reverse_mul_of_domain, one_mul]
  rwa [hX, mul_one] at h1

private theorem reverse_finset_prod {E α : Type*} [Field E]
    (s : Finset α) (f : α → E[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, reverse_one_field]
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih]

theorem polyFrobNormF_monic {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    {P : E[X]} (hP : P.Monic) :
    (polyFrobNormF p f r ι hq hcard P).Monic := by
  have hmap_mon : ((polyFrobNormF p f r ι hq hcard P).map ι).Monic := by
    rw [polyFrobNormF_map]
    unfold polyFrobNorm
    exact Polynomial.monic_prod_of_monic _ _ fun i _ => hP.map (frobPowHom E p f i)
  have hdeg := Polynomial.natDegree_map_eq_of_injective ι.injective
    (polyFrobNormF p f r ι hq hcard P)
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map] at hmap_mon
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff]
  exact ι.injective (hmap_mon.trans (map_one ι).symm)

theorem polyFrobNormF_reverse {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (P : E[X]) :
    (polyFrobNormF p f r ι hq hcard P).reverse =
      polyFrobNormF p f r ι hq hcard P.reverse := by
  apply Polynomial.map_injective ι ι.injective
  rw [← reverse_map_of_injective ι, polyFrobNormF_map, polyFrobNormF_map]
  unfold polyFrobNorm
  rw [reverse_finset_prod]
  refine Finset.prod_congr rfl fun i _ => reverse_map_of_injective (frobPowHom E p f i) P

/-- Exact compatibility of `topNormHom` with `FullBoxModel.topClass`:
`topNormHom (topClass E ell P hP) = topClass F ell (polyFrobNormF P) _`. -/
theorem topNormHom_topClass {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (ell : ℕ) (P : E[X]) (hP : P.Monic) :
    topNormHom p f r ι hq hcard ell (topClass E ell P hP) =
      topClass F ell (polyFrobNormF p f r ι hq hcard P)
        (polyFrobNormF_monic p f r ι hq hcard hP) := by
  apply Subtype.ext
  apply Units.ext
  have hXmap : ((X : F[X]) ^ (ell + 1)).map ι = (X : E[X]) ^ (ell + 1) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let eR : Residue E (((X : F[X]) ^ (ell + 1)).map ι) ≃+* Truncated E ell :=
    Ideal.quotEquivOfEq (by rw [hXmap])
  let u' : (Residue E (((X : F[X]) ^ (ell + 1)).map ι))ˣ :=
    (Units.mapEquiv eR.toMulEquiv).symm (topClass E ell P hP).val
  have htopE : ((topClass E ell P hP).val : Truncated E ell) = truncMk E ell P.reverse := by
    simp only [topClass]; rfl
  have htopF : ((topClass F ell (polyFrobNormF p f r ι hq hcard P)
      (polyFrobNormF_monic p f r ι hq hcard hP)).val : Truncated F ell) =
      truncMk F ell (polyFrobNormF p f r ι hq hcard P).reverse := by
    simp only [topClass]; rfl
  have hu' : Ideal.Quotient.mk (Ideal.span {((X : F[X]) ^ (ell + 1)).map ι}) P.reverse = u'.val := by
    apply eR.injective
    change truncMk E ell P.reverse = eR u'.val
    rw [← htopE]
    exact (eR.apply_symm_apply (topClass E ell P hP).val.val).symm
  change (residueNormHom p f r ι hq hcard ((X : F[X]) ^ (ell + 1)) u' : Truncated F ell) = _
  rw [residueNormHom_mk p f r ι hq hcard _ P.reverse u' hu', htopF,
    polyFrobNormF_reverse p f r ι hq hcard P]

/-! ### 2. Splitting monic `M : Poly (ZMod 3)` over `F = GaloisField 3 s` & Split-CRT isomorphism -/

/-- Even splitting stride `s = 2 * ∏ P ∈ (normalizedFactors M).toFinset, P.natDegree`. -/
def splitStride (M : Poly (ZMod 3)) : ℕ :=
  2 * ∏ P ∈ (normalizedFactors M).toFinset, P.natDegree

theorem splitStride_pos (M : Poly (ZMod 3)) : 0 < splitStride M := by
  unfold splitStride
  apply Nat.mul_pos (by norm_num)
  apply Finset.prod_pos
  intro P hP
  exact ArithmeticEuler.irreducible_natDegree_pos
    (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP))

theorem splitStride_even (M : Poly (ZMod 3)) : Even (splitStride M) :=
  ⟨∏ P ∈ (normalizedFactors M).toFinset, P.natDegree, by unfold splitStride; ring⟩

theorem dvd_splitStride_of_mem_normalizedFactors (M P : Poly (ZMod 3))
    (hP : P ∈ normalizedFactors M) : P.natDegree ∣ splitStride M := by
  unfold splitStride
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr hP)) 2

private theorem exists_root_of_dvd_s_wild {F : Type*} [Field F] [Fintype F]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hF_card : Fintype.card F = 3 ^ s)
    (P : Poly (ZMod 3)) (hP_mon : P.Monic) (hP_irr : Irreducible P) (hdvd : P.natDegree ∣ s) :
    ∃ γ₀ : F, (P.map ι).eval γ₀ = 0 := by
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  letI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv (Fin P.natDegree → ZMod 3)
      (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv.symm
  have hKP_card : Fintype.card (AdjoinRoot P) = 3 ^ P.natDegree := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  let α : AdjoinRoot P := AdjoinRoot.root P
  have hα_d : α ^ (3 ^ P.natDegree) = α := by rw [← hKP_card]; exact FiniteField.pow_card α
  obtain ⟨k, hk⟩ := hdvd
  have hα_mul : ∀ t : ℕ, α ^ (3 ^ (P.natDegree * t)) = α := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα_d]
  have hα_s : α ^ (3 ^ s) = α := by rw [hk]; exact hα_mul k
  have hPdvd : P ∣ (X ^ (3 ^ s) - X : Poly (ZMod 3)) := by
    have hmk0 : AdjoinRoot.mk P (X ^ (3 ^ s) - X : Poly (ZMod 3)) = 0 := by
      rw [map_sub, map_pow]
      change α ^ (3 ^ s) - α = 0
      exact sub_eq_zero.mpr hα_s
    exact Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk (Ideal.span {P}) _ = 0 from hmk0))
  obtain ⟨Q, hPQ⟩ := hPdvd
  have hmap_eq : (X ^ (3 ^ s) - X : F[X]) = P.map ι * Q.map ι := by
    have h1 := congrArg (Polynomial.map ι) hPQ
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul] using h1
  have h3s_gt1 : 1 < 3 ^ s := lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hs)
  have hX_ne : (X ^ (3 ^ s) - X : F[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : F[X] => p.coeff (3 ^ s)) h0
    rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ 3 ^ s by omega),
      sub_zero, coeff_zero] at h1
    exact one_ne_zero h1
  have hX_deg : (X ^ (3 ^ s) - X : F[X]).natDegree = 3 ^ s := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (3 ^ s)
    · rw [natDegree_X, natDegree_X_pow]; omega
  have hPm_ne : P.map ι ≠ 0 := fun h0 => hX_ne (by rw [h0, zero_mul] at hmap_eq; exact hmap_eq)
  have hQm_ne : Q.map ι ≠ 0 := fun h0 => hX_ne (by rw [h0, mul_zero] at hmap_eq; exact hmap_eq)
  have hP_pos : 0 < P.natDegree := ArithmeticEuler.irreducible_natDegree_pos hP_irr
  have hQm_deg : (Q.map ι).natDegree < 3 ^ s := by
    have hsum : (P.map ι).natDegree + (Q.map ι).natDegree = 3 ^ s := by
      rw [← Polynomial.natDegree_mul hPm_ne hQm_ne, ← hmap_eq, hX_deg]
    rw [hP_mon.natDegree_map ι] at hsum
    omega
  by_contra hno
  have hall_Q : ∀ y : F, y ∈ (Q.map ι).roots.toFinset := by
    intro y
    rw [Multiset.mem_toFinset, mem_roots hQm_ne, Polynomial.IsRoot.def]
    have h0 : (X ^ (3 ^ s) - X : F[X]).eval y = 0 := by
      rw [eval_sub, eval_pow, eval_X, ← hF_card, FiniteField.pow_card y, sub_self]
    rw [hmap_eq, eval_mul] at h0
    rcases mul_eq_zero.mp h0 with hPy | hQy
    · exact absurd ⟨y, hPy⟩ hno
    · exact hQy
  have hle1 : Fintype.card F ≤ (Q.map ι).roots.toFinset.card := by
    rw [← Finset.card_univ]; exact Finset.card_le_card fun y _ => hall_Q y
  have hle2 : (Q.map ι).roots.toFinset.card ≤ (Q.map ι).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (Q.map ι))
  rw [hF_card] at hle1
  omega

private theorem irred_map_splits_multiset {F : Type*} [Field F] [Fintype F] [CharP F 3]
    [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (P : Poly (ZMod 3)) (hP_mon : P.Monic) (hP_irr : Irreducible P) (hdvd : P.natDegree ∣ s) :
    ∃ L : Multiset F, P.map ι = (L.map (fun a => X - C a)).prod := by
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  let d := P.natDegree
  have hd_pos : 0 < d := ArithmeticEuler.irreducible_natDegree_pos hP_irr
  obtain ⟨γ₀, hγ₀_root⟩ := exists_root_of_dvd_s_wild ι s hs hF_card P hP_mon hP_irr hdvd
  letI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv (Fin d → ZMod 3)
      (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv.symm
  have hKP_card : Fintype.card (AdjoinRoot P) = 3 ^ d := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card, ZMod.card, d]
  have hγ₀_eval₂ : Polynomial.eval₂ ι γ₀ P = 0 := by rwa [← Polynomial.eval_map]
  let emb : AdjoinRoot P →+* F := AdjoinRoot.lift ι γ₀ hγ₀_eval₂
  have hemb_mk : ∀ R : Poly (ZMod 3), emb (AdjoinRoot.mk P R) = (R.map ι).eval γ₀ := fun R => by
    simp only [emb, AdjoinRoot.lift_mk, Polynomial.eval_map]
  have hγ₀_d : γ₀ ^ (3 ^ d) = γ₀ := by
    have h1 : emb (AdjoinRoot.root P) = γ₀ := AdjoinRoot.lift_root hγ₀_eval₂
    rw [← h1, ← map_pow, ← hKP_card, FiniteField.pow_card]
  have hγ₀_mod : ∀ k : ℕ, γ₀ ^ (3 ^ k) = γ₀ ^ (3 ^ (k % d)) := by
    intro k
    have hdiv := Nat.div_add_mod k d
    have hpow_mul : ∀ t : ℕ, γ₀ ^ (3 ^ (d * t)) = γ₀ := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hγ₀_d]
    calc
      γ₀ ^ (3 ^ k) = γ₀ ^ (3 ^ (d * (k / d) + k % d)) := by rw [hdiv]
      _ = (γ₀ ^ (3 ^ (d * (k / d)))) ^ (3 ^ (k % d)) := by rw [pow_add, pow_mul]
      _ = γ₀ ^ (3 ^ (k % d)) := by rw [hpow_mul]
  let γ : Fin d → F := fun b => γ₀ ^ (3 ^ b.val)
  have hmap_frob : ∀ (R : Poly (ZMod 3)) (j : ℕ),
      (R.map ι).map (frobPowHom F 3 1 j) = R.map ι := fun R j => by
    rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro c
    simp only [RingHom.comp_apply, frobPowHom_apply, pow_one]
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, pow_mul, ih, ← map_pow]
        congr 1
        have hc3 : c ^ Fintype.card (ZMod 3) = c := FiniteField.pow_card c
        rw [ZMod.card 3] at hc3
        exact hc3
  have hγ_ne : ∀ b : Fin d, b.val ≠ 0 → γ₀ ≠ γ b := by
    intro b hb heq
    have hfix : ∀ x : AdjoinRoot P, (emb x) ^ (3 ^ b.val) = emb x := by
      intro x
      obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hemb_mk]
      have h2 := Polynomial.eval_map_apply (f := frobPowHom F 3 1 b.val) (p := R.map ι) (x := γ₀)
      simp only [hmap_frob R b.val, frobPowHom_apply, pow_one] at h2
      rw [← h2]
      exact congrArg (fun z => (R.map ι).eval z) heq.symm
    let polyFix : F[X] := X ^ (3 ^ b.val) - X
    have hgt1 : 1 < 3 ^ b.val := lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hne0 : polyFix ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : F[X] => p.coeff (3 ^ b.val)) h0
      dsimp only [polyFix] at h1
      rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ 3 ^ b.val by omega),
        sub_zero, coeff_zero] at h1
      exact one_ne_zero h1
    have hdeg_fix : polyFix.natDegree = 3 ^ b.val := by
      dsimp only [polyFix]
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · rw [natDegree_X, natDegree_X_pow]; omega
    let img : Finset F := Finset.univ.image emb
    have himg_card : img.card = 3 ^ d := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, hKP_card]
    have hsub : img ⊆ polyFix.roots.toFinset := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne0, Polynomial.IsRoot.def]
      dsimp only [polyFix]; rw [eval_sub, eval_pow, eval_X, hfix x, sub_self]
    have hle : 3 ^ d ≤ 3 ^ b.val := calc
      3 ^ d = img.card := himg_card.symm
      _ ≤ polyFix.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ polyFix.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ = 3 ^ b.val := hdeg_fix
    have hlt : 3 ^ b.val < 3 ^ d := Nat.pow_lt_pow_right (by norm_num) b.isLt
    omega
  have hPsplit : P.map ι = ∏ b : Fin d, (X - C (γ b)) := by
    have hdvd_prod : (∏ b : Fin d, (X - C (γ b))) ∣ P.map ι := by
      apply Finset.prod_dvd_of_coprime
      · intro b₁ _ b₂ _ hne
        have hγ_diff : γ b₁ ≠ γ b₂ := by
          intro heq
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have hdiff := congrArg (fun z => z ^ (3 ^ (d - b₁.val))) heq
            dsimp only [γ] at hdiff
            rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₁.isLt.le, hγ₀_d,
              ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
            have hmod_eq : (b₂.val + (d - b₁.val)) % d = b₂.val - b₁.val := by
              have : b₂.val + (d - b₁.val) = d + (b₂.val - b₁.val) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
            rw [hmod_eq] at hdiff
            exact hγ_ne ⟨b₂.val - b₁.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
              (Nat.sub_ne_zero_of_lt hlt) hdiff
          · have hdiff := congrArg (fun z => z ^ (3 ^ (d - b₂.val))) heq.symm
            dsimp only [γ] at hdiff
            rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₂.isLt.le, hγ₀_d,
              ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
            have hmod_eq : (b₁.val + (d - b₂.val)) % d = b₁.val - b₂.val := by
              have : b₁.val + (d - b₂.val) = d + (b₁.val - b₂.val) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
            rw [hmod_eq] at hdiff
            exact hγ_ne ⟨b₁.val - b₂.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
              (Nat.sub_ne_zero_of_lt hgt) hdiff
        refine ⟨C (γ b₂ - γ b₁)⁻¹, -C (γ b₂ - γ b₁)⁻¹, ?_⟩
        have hne' : γ b₂ - γ b₁ ≠ 0 := sub_ne_zero.mpr hγ_diff.symm
        calc
          C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₁)) + -C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₂))
            = C ((γ b₂ - γ b₁)⁻¹ * (γ b₂ - γ b₁)) := by rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
      · intro b _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        have h2 := Polynomial.eval_map_apply (f := frobPowHom F 3 1 b.val) (p := P.map ι) (x := γ₀)
        rw [hmap_frob P b.val, hγ₀_root, map_zero, frobPowHom_apply, pow_one] at h2
        exact h2
    have hmon_prod : (∏ b : Fin d, (X - C (γ b))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _
    have hmon_P : (P.map ι).Monic := hP_mon.map ι
    obtain ⟨W, hW⟩ := hdvd_prod
    have hW_ne : W ≠ 0 := fun h0 => hmon_P.ne_zero (by rw [hW, h0, mul_zero])
    have hdeg_prod : (∏ b : Fin d, (X - C (γ b))).natDegree = d := by
      have h1 : ∀ s' : Finset (Fin d), (∏ b ∈ s', (X - C (γ b))).natDegree = s'.card := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            have hmt : (∏ b ∈ t, (X - C (γ b))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _
            rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
              Polynomial.natDegree_X_sub_C, ih, add_comm]
      simpa using h1 Finset.univ
    have hW_deg : W.natDegree = 0 := by
      have hdeg_eq : (P.map ι).natDegree = d + W.natDegree := by
        rw [hW, Polynomial.natDegree_mul hmon_prod.ne_zero hW_ne, hdeg_prod]
      rw [hP_mon.natDegree_map ι] at hdeg_eq
      omega
    have hW_mon : W.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hW
      rw [hmon_P.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_prod.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hW, Polynomial.eq_one_of_monic_natDegree_zero hW_mon hW_deg, mul_one]
  refine ⟨(Finset.univ : Finset (Fin d)).val.map γ, ?_⟩
  rw [hPsplit, Multiset.map_map]
  rfl

private theorem roots_prod_linear_multiset {F : Type*} [Field F] (L : Multiset F) :
    ((L.map (fun a => (X - C a : F[X]))).prod).roots = L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hmon_t : ((t.map (fun b => (X - C b : F[X]))).prod).Monic := by
        clear ih a
        induction t using Multiset.induction_on with
        | empty => simp
        | cons b u ihu =>
            rw [Multiset.map_cons, Multiset.prod_cons]
            exact (Polynomial.monic_X_sub_C b).mul ihu
      have hmul_ne : (X - C a) * (t.map (fun b => (X - C b : F[X]))).prod ≠ 0 :=
        ((Polynomial.monic_X_sub_C a).mul hmon_t).ne_zero
      rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private theorem multiset_prod_nsmul_singleton {R : Type*} [CommMonoid R] (p : R) (n : ℕ) :
    ((n • ({p} : Multiset R)).prod) = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.prod_add, Multiset.prod_singleton, ih, pow_succ]

/-- Complete linear factorization of `M.map ι` over any splitting field `F` of cardinality `3 ^ s`. -/
theorem monic_map_splits_prod {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    M.map ι =
      ∏ γ ∈ (M.map ι).roots.toFinset, (X - C γ) ^ ((M.map ι).roots.count γ) ∧
    (M.map ι).roots.toFinset.card ≤ M.natDegree := by
  have hM_prod : (normalizedFactors M).prod = M := by
    simpa [hM.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors M
  have hexists_L : ∃ L : Multiset F, M.map ι = (L.map (fun a => X - C a)).prod := by
    have haux : ∀ S : Multiset (Poly (ZMod 3)),
        (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree ∣ s) →
        ∃ L : Multiset F, S.prod.map ι = (L.map (fun a => X - C a)).prod := by
      intro S hS
      induction S using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons P t ih =>
          have hP := hS P (Multiset.mem_cons_self P t)
          obtain ⟨LP, hLP⟩ := irred_map_splits_multiset ι s hs hq3 hF_card P hP.1 hP.2.1 hP.2.2
          obtain ⟨Lt, hLt⟩ := ih fun Q hQ => hS Q (Multiset.mem_cons_of_mem hQ)
          refine ⟨LP + Lt, ?_⟩
          rw [Multiset.prod_cons, Polynomial.map_mul, hLP, hLt, Multiset.map_add, Multiset.prod_add]
    rw [← hM_prod]
    exact haux (normalizedFactors M) fun P hP =>
      ⟨((Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp hP).2.1,
       irreducible_of_normalized_factor P hP, hdvd P hP⟩
  obtain ⟨L, hL⟩ := hexists_L
  have hroots_eq : (M.map ι).roots = L := by rw [hL, roots_prod_linear_multiset L]
  refine ⟨?_, ?_⟩
  · have hcount : (∏ γ ∈ L.toFinset, (X - C γ) ^ (L.count γ)) =
        (L.map (fun a => (X - C a : F[X]))).prod := by
      conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq L]
      have hgen : ∀ (S : Finset F),
          (∏ γ ∈ S, (X - C γ : F[X]) ^ (L.count γ)) =
            ((∑ γ ∈ S, L.count γ • ({γ} : Multiset F)).map (fun a => (X - C a : F[X]))).prod := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
              Multiset.map_nsmul, Multiset.map_singleton, multiset_prod_nsmul_singleton, ih]
      exact hgen L.toFinset
    rw [hroots_eq, hL, hcount]
  · calc
      (M.map ι).roots.toFinset.card ≤ (M.map ι).roots.card := Multiset.toFinset_card_le _
      _ ≤ (M.map ι).natDegree := Polynomial.card_roots' (M.map ι)
      _ = M.natDegree := hM.natDegree_map ι

/-- Distinct roots of `M.map ι` as a finite index type. -/
abbrev SplitRoots {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3)) :=
  ↥((M.map ι).roots.toFinset)

/-- Multiplicity `e γ ≥ 1` of each split root `γ`. -/
def splitRootMult {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3))
    (γ : SplitRoots ι M) : ℕ :=
  (M.map ι).roots.count γ.val

theorem splitRootMult_pos {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3))
    (γ : SplitRoots ι M) : 1 ≤ splitRootMult ι M γ :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp γ.property)

/-- Truncation index `m γ = e γ - 1` so that `m γ + 1 = e γ`. -/
def splitRootTrunc {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3))
    (γ : SplitRoots ι M) : ℕ :=
  splitRootMult ι M γ - 1

theorem splitRootTrunc_succ {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3))
    (γ : SplitRoots ι M) : splitRootTrunc ι M γ + 1 = splitRootMult ι M γ :=
  Nat.sub_add_cancel (splitRootMult_pos ι M γ)

abbrev splitRootIdeal {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3))
    (γ : SplitRoots ι M) : Ideal F[X] :=
  Ideal.span {(X - C γ.val) ^ (splitRootTrunc ι M γ + 1)}

theorem splitRootIdeal_coprime {F : Type*} [Field F] (ι : ZMod 3 →+* F) (M : Poly (ZMod 3)) :
    Pairwise (Function.onFun IsCoprime (splitRootIdeal ι M)) := by
  intro γ₁ γ₂ hne
  have hne_val : γ₁.val ≠ γ₂.val := fun h => hne (Subtype.ext h)
  have hcop_lin : IsCoprime (X - C γ₁.val) (X - C γ₂.val) := by
    refine ⟨C (γ₂.val - γ₁.val)⁻¹, -C (γ₂.val - γ₁.val)⁻¹, ?_⟩
    have hsub_ne : γ₂.val - γ₁.val ≠ 0 := sub_ne_zero.mpr hne_val.symm
    calc
      C (γ₂.val - γ₁.val)⁻¹ * (X - C γ₁.val) + -C (γ₂.val - γ₁.val)⁻¹ * (X - C γ₂.val)
        = C ((γ₂.val - γ₁.val)⁻¹ * (γ₂.val - γ₁.val)) := by rw [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
  have hcop_pow :
      IsCoprime ((X - C γ₁.val) ^ (splitRootTrunc ι M γ₁ + 1))
        ((X - C γ₂.val) ^ (splitRootTrunc ι M γ₂ + 1)) :=
    hcop_lin.pow_left.pow_right
  obtain ⟨U, V, hUV⟩ := hcop_pow
  change IsCoprime (splitRootIdeal ι M γ₁) (splitRootIdeal ι M γ₂)
  rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
  have h1 : (X - C γ₁.val) ^ (splitRootTrunc ι M γ₁ + 1) * U ∈ splitRootIdeal ι M γ₁ :=
    Ideal.mem_span_singleton.mpr ⟨U, rfl⟩
  have h2 : (X - C γ₂.val) ^ (splitRootTrunc ι M γ₂ + 1) * V ∈ splitRootIdeal ι M γ₂ :=
    Ideal.mem_span_singleton.mpr ⟨V, rfl⟩
  have hsum := Submodule.add_mem_sup h1 h2
  have hsum1 : (X - C γ₁.val) ^ (splitRootTrunc ι M γ₁ + 1) * U +
      (X - C γ₂.val) ^ (splitRootTrunc ι M γ₂ + 1) * V = 1 := by linear_combination hUV
  simpa only [Ideal.add_eq_sup, hsum1] using hsum

theorem splitRootIdeal_iInf {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    (⨅ γ : SplitRoots ι M, splitRootIdeal ι M γ) = Ideal.span {M.map ι} := by
  have hp : (∏ γ : SplitRoots ι M, splitRootIdeal ι M γ) =
      ⨅ γ : SplitRoots ι M, splitRootIdeal ι M γ := by
    have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := (Finset.univ : Finset (SplitRoots ι M))) (J := splitRootIdeal ι M)
      (fun _ _ _ _ hne => splitRootIdeal_coprime ι M hne)
    simpa only [Finset.mem_univ, iInf_pos] using h
  rw [← hp]
  simp_rw [splitRootIdeal]
  rw [Ideal.prod_span_singleton]
  have hprod_eq : (∏ γ : SplitRoots ι M, (X - C γ.val) ^ (splitRootTrunc ι M γ + 1)) = M.map ι := by
    have hsplit := (monic_map_splits_prod ι s hs hq3 hF_card M hM hdvd).1
    have h1 : (∏ γ : SplitRoots ι M, (X - C γ.val) ^ (splitRootTrunc ι M γ + 1)) =
        ∏ γ : SplitRoots ι M, (X - C γ.val) ^ ((M.map ι).roots.count γ.val) :=
      Finset.prod_congr rfl fun γ _ => by rw [splitRootTrunc_succ]; rfl
    exact (h1.trans (Finset.prod_coe_sort (M.map ι).roots.toFinset
      (fun γ => (X - C γ) ^ ((M.map ι).roots.count γ)))).trans hsplit.symm
  rw [hprod_eq]

def piRingEquiv {ι : Type*} {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Semiring (B i)] (e : ∀ i, A i ≃+* B i) :
    (∀ i, A i) ≃+* (∀ i, B i) where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i => (e i).symm_apply_apply (f i)
  right_inv g := funext fun i => (e i).apply_symm_apply (g i)
  map_mul' a b := funext fun i => map_mul (e i) (a i) (b i)
  map_add' a b := funext fun i => map_add (e i) (a i) (b i)

def splitCRTPiShiftEquiv {F : Type*} [Field F] [Fintype F]
    (ι : ZMod 3 →+* F) (M : Poly (ZMod 3)) :
    (∀ γ : SplitRoots ι M, F[X] ⧸ splitRootIdeal ι M γ) ≃+*
      (∀ γ : SplitRoots ι M, Truncated F (splitRootTrunc ι M γ)) :=
  piRingEquiv fun γ => shiftTruncEquiv γ.val (splitRootTrunc ι M γ)

/-- Split-CRT ring isomorphism
`Residue F (M.map ι) ≃+* ∀ γ : SplitRoots ι M, Truncated F (splitRootTrunc ι M γ)`. -/
def splitCRTRingEquiv {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    Residue F (M.map ι) ≃+*
      (∀ γ : SplitRoots ι M, Truncated F (splitRootTrunc ι M γ)) :=
  ((Ideal.quotEquivOfEq (splitRootIdeal_iInf ι s hs hq3 hF_card M hM hdvd).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (splitRootIdeal ι M) (splitRootIdeal_coprime ι M))).trans
    (splitCRTPiShiftEquiv ι M)

theorem splitCRTRingEquiv_mk {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (Q : F[X]) (γ : SplitRoots ι M) :
    splitCRTRingEquiv ι s hs hq3 hF_card M hM hdvd
        (Ideal.Quotient.mk (Ideal.span {M.map ι}) Q) γ =
      truncMk F (splitRootTrunc ι M γ) (shiftPolyEquiv γ.val Q) :=
  shiftTruncEquiv_mk γ.val (splitRootTrunc ι M γ) Q

/-- Split-CRT unit group isomorphism
`(Residue F (M.map ι))ˣ ≃* ∀ γ : SplitRoots ι M, (Truncated F (splitRootTrunc ι M γ))ˣ`. -/
def splitCRTUnitEquiv {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hF_card : Fintype.card F = 3 ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    (Residue F (M.map ι))ˣ ≃*
      (∀ γ : SplitRoots ι M, (Truncated F (splitRootTrunc ι M γ))ˣ) :=
  (Units.mapEquiv (splitCRTRingEquiv ι s hs hq3 hF_card M hM hdvd).toMulEquiv).trans
    MulEquiv.piUnits

/-! ### 3. Split product group `SplitBoxGroup`, pullback character, and Lang torsor exactness -/

/-- The split-place target group over `F`:
`(∏_{γ ∈ rootsM} (Truncated F (e γ - 1))ˣ) × Top F ell`. -/
abbrev SplitBoxGroup (F : Type*) [Field F] [Fintype F]
    (ι : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :=
  (∀ γ : SplitRoots ι M, (Truncated F (splitRootTrunc ι M γ))ˣ) × Top F ell

/-- The split-place deck group over an extension `E / F`. -/
abbrev SplitBoxGroupE (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    (ι : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :=
  (∀ γ : SplitRoots ι M, (Truncated E (splitRootTrunc ι M γ))ˣ) × Top E ell

noncomputable def truncFintype (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m) :=
  Fintype.ofEquiv (Fin ((X : K[X]) ^ (m + 1)).natDegree → K)
    (AdjoinRoot.powerBasisAux' (monic_X_pow (R := K) (m + 1))).equivFun.toEquiv.symm

noncomputable def truncUnitsFintype (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m)ˣ := by
  letI := truncFintype K m
  exact Fintype.ofFinite _

noncomputable def topFintype (K : Type*) [Field K] [Fintype K] (ell : ℕ) :
    Fintype (Top K ell) := by
  letI := truncUnitsFintype K ell
  exact Fintype.ofFinite _

/-- Full surjective norm homomorphism `SplitBoxGroup F ι M ell →* (Residue (ZMod 3) M)ˣ × Top (ZMod 3) ell`. -/
def fullBoxNormHom {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card F = (3 ^ 1) ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    SplitBoxGroup F ι M ell →* (Residue (ZMod 3) M)ˣ × Top (ZMod 3) ell :=
  let hF3 : Fintype.card F = 3 ^ s := by simpa [pow_one] using hcardF
  let eU := splitCRTUnitEquiv ι s hs hq3 hF3 M hM hdvd
  { toFun := fun g => (residueNormHom 3 1 s ι hq3 hcardF M (eU.symm g.1),
      topNormHom 3 1 s ι hq3 hcardF ell g.2)
    map_one' := Prod.ext
      (by change residueNormHom 3 1 s ι hq3 hcardF M (eU.symm 1) = 1; rw [map_one, map_one])
      (map_one _)
    map_mul' := fun a b => Prod.ext
      (by change residueNormHom 3 1 s ι hq3 hcardF M (eU.symm (a.1 * b.1)) = _; rw [map_mul, map_mul]; rfl)
      (map_mul _ _ _) }

theorem fullBoxNormHom_surjective {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card F = (3 ^ 1) ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    Function.Surjective (fullBoxNormHom ι s hs hq3 hcardF M hM ell hdvd) := by
  intro ⟨u, t⟩
  obtain ⟨uF, huF⟩ := residueNormHom_surjective_of_dvd_s ι s hs hq3 hcardF M hM hdvd u
  obtain ⟨tF, htF⟩ := topNormHom_surjective 3 1 s ι hq3 hcardF hs ell t
  let hF3 : Fintype.card F = 3 ^ s := by simpa [pow_one] using hcardF
  let eU := splitCRTUnitEquiv ι s hs hq3 hF3 M hM hdvd
  refine ⟨(eU uF, tF), Prod.ext ?_ htF⟩
  change residueNormHom 3 1 s ι hq3 hcardF M (eU.symm (eU uF)) = u
  rw [eU.symm_apply_apply, huF]

/-- Pullback character `weight : SplitBoxGroup F ι M ell → ℂ` along `fullBoxNormHom`. -/
def pullbackWeight {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card F = (3 ^ 1) ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar (ZMod 3) M ell) :
    SplitBoxGroup F ι M ell →* ℂ where
  toFun h := χ (Additive.ofMul (fullBoxNormHom ι s hs hq3 hcardF M hM ell hdvd h))
  map_one' := by
    rw [map_one]
    exact AddChar.map_zero_eq_one χ
  map_mul' a b := by
    rw [map_mul]
    exact AddChar.map_add_eq_mul χ _ _

theorem pullbackWeight_sum_eq_zero {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card F = (3 ^ 1) ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar (ZMod 3) M ell) (hχ : χ ≠ 1)
    [Fintype (SplitBoxGroup F ι M ell)] :
    (∑ h : SplitBoxGroup F ι M ell,
      pullbackWeight ι s hs hq3 hcardF M hM ell hdvd χ h) = 0 := by
  let w := pullbackWeight ι s hs hq3 hcardF M hM ell hdvd χ
  have hex : ∃ h₀ : SplitBoxGroup F ι M ell, w h₀ ≠ 1 := by
    by_contra hall
    apply hχ
    ext a
    obtain ⟨p, rfl⟩ : ∃ p : (Residue (ZMod 3) M)ˣ × Top (ZMod 3) ell, Additive.ofMul p = a :=
      ⟨Additive.toMul a, rfl⟩
    obtain ⟨h₀, hh₀⟩ := fullBoxNormHom_surjective ι s hs hq3 hcardF M hM ell hdvd p
    have h1 : w h₀ = 1 := by
      by_contra hne
      exact hall ⟨h₀, hne⟩
    change χ (Additive.ofMul p) = 1
    rw [← hh₀]
    exact h1
  obtain ⟨h₀, hh₀⟩ := hex
  have hmul : w h₀ * (∑ h : SplitBoxGroup F ι M ell, w h) =
      ∑ h : SplitBoxGroup F ι M ell, w h := by
    rw [Finset.mul_sum]
    calc
      (∑ h, w h₀ * w h) = ∑ h, w (h₀ * h) :=
        Finset.sum_congr rfl fun h _ => (map_mul w h₀ h).symm
      _ = ∑ h, w h := Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun _ => rfl)
  have hfac : (w h₀ - 1) * (∑ h : SplitBoxGroup F ι M ell, w h) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hh₀)

theorem pullbackWeight_norm_le_one {F : Type*} [Field F] [Fintype F] [CharP F 3] [Fact (Nat.Prime 3)]
    (ι : ZMod 3 →+* F) (s : ℕ) (hs : 0 < s) (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card F = (3 ^ 1) ^ s)
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar (ZMod 3) M ell) [Fintype (SplitBoxGroup F ι M ell)]
    (h : SplitBoxGroup F ι M ell) :
    ‖pullbackWeight ι s hs hq3 hcardF M hM ell hdvd χ h‖ ≤ 1 := by
  let w := pullbackWeight ι s hs hq3 hcardF M hM ell hdvd χ
  let n := Fintype.card (SplitBoxGroup F ι M ell)
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpow1 : w h ^ n = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hnorm_pow : ‖w h‖ ^ n = 1 := by
    rw [← norm_pow, hpow1, norm_one]
  have hnorm_eq : ‖w h‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖w h‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg _) hn_pos.ne'
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
    · have : 1 ^ n < ‖w h‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn_pos.ne'
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
  exact hnorm_eq.le

/-- Relative norm on a single truncated unit group `(Truncated E m)ˣ →* (Truncated F m)ˣ`. -/
def truncNormHom {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (m : ℕ) : (Truncated E m)ˣ →* (Truncated F m)ˣ :=
  let hXmap : ((X : F[X]) ^ (m + 1)).map ι = (X : E[X]) ^ (m + 1) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let eR : Residue E (((X : F[X]) ^ (m + 1)).map ι) ≃+* Truncated E m :=
    Ideal.quotEquivOfEq (by rw [hXmap])
  (residueNormHom p f r ι hq hcard ((X : F[X]) ^ (m + 1))).comp
    (Units.mapEquiv eR.toMulEquiv).symm.toMonoidHom

theorem truncNormHom_mk {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (m : ℕ) (P : E[X]) (u : (Truncated E m)ˣ) (hu : truncMk E m P = u.val) :
    ((truncNormHom p f r ι hq hcard m u : (Truncated F m)ˣ) : Truncated F m) =
      truncMk F m (polyFrobNormF p f r ι hq hcard P) := by
  have hXmap : ((X : F[X]) ^ (m + 1)).map ι = (X : E[X]) ^ (m + 1) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let eR : Residue E (((X : F[X]) ^ (m + 1)).map ι) ≃+* Truncated E m :=
    Ideal.quotEquivOfEq (by rw [hXmap])
  let u' : (Residue E (((X : F[X]) ^ (m + 1)).map ι))ˣ :=
    (Units.mapEquiv eR.toMulEquiv).symm u
  have hu' : Ideal.Quotient.mk (Ideal.span {((X : F[X]) ^ (m + 1)).map ι}) P = u'.val := by
    apply eR.injective
    change truncMk E m P = eR u'.val
    rw [hu]
    exact (eR.apply_symm_apply u.val).symm
  exact residueNormHom_mk p f r ι hq hcard ((X : F[X]) ^ (m + 1)) P u' hu'

theorem truncNormHom_surj {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (m : ℕ) :
    Function.Surjective (truncNormHom p f r ι hq hcard m) :=
  let hXmap : ((X : F[X]) ^ (m + 1)).map ι = (X : E[X]) ^ (m + 1) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let eR : Residue E (((X : F[X]) ^ (m + 1)).map ι) ≃+* Truncated E m :=
    Ideal.quotEquivOfEq (by rw [hXmap])
  (truncNormHom_surjective p f r ι hq hcard hr m).comp (Units.mapEquiv eR.toMulEquiv).symm.surjective

theorem topNormHom_mk {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (ell : ℕ) (P : E[X]) (u : Top E ell) (hu : truncMk E ell P = u.val.val) :
    ((topNormHom p f r ι hq hcard ell u).val : Truncated F ell) =
      truncMk F ell (polyFrobNormF p f r ι hq hcard P) := by
  have hXmap : ((X : F[X]) ^ (ell + 1)).map ι = (X : E[X]) ^ (ell + 1) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let eR : Residue E (((X : F[X]) ^ (ell + 1)).map ι) ≃+* Truncated E ell :=
    Ideal.quotEquivOfEq (by rw [hXmap])
  let u' : (Residue E (((X : F[X]) ^ (ell + 1)).map ι))ˣ :=
    (Units.mapEquiv eR.toMulEquiv).symm u.val
  have hu' : Ideal.Quotient.mk (Ideal.span {((X : F[X]) ^ (ell + 1)).map ι}) P = u'.val := by
    apply eR.injective
    change truncMk E ell P = eR u'.val
    rw [hu]
    exact (eR.apply_symm_apply u.val.val).symm
  exact residueNormHom_mk p f r ι hq hcard ((X : F[X]) ^ (ell + 1)) P u' hu'

/-- Coordinatewise relative norm `relNormHom : SplitBoxGroupE F E ι M ell →* SplitBoxGroup F ι M ell`. -/
def relNormHom {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (M : Poly (ZMod 3)) (ell : ℕ) :
    SplitBoxGroupE F E ι_F M ell →* SplitBoxGroup F ι_F M ell where
  toFun g :=
    (fun γ => truncNormHom p f r ι_FE hq hcard (splitRootTrunc ι_F M γ) (g.1 γ),
     topNormHom p f r ι_FE hq hcard ell g.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' a b := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

theorem relNormHom_surjective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (M : Poly (ZMod 3)) (ell : ℕ) :
    Function.Surjective (relNormHom p f r ι_F ι_FE hq hcard M ell) := by
  intro ⟨u, t⟩
  have hu : ∀ γ : SplitRoots ι_F M,
      ∃ v, truncNormHom p f r ι_FE hq hcard (splitRootTrunc ι_F M γ) v = u γ :=
    fun γ => truncNormHom_surj p f r ι_FE hq hcard hr (splitRootTrunc ι_F M γ) (u γ)
  obtain ⟨tE, htE⟩ := topNormHom_surjective p f r ι_FE hq hcard hr ell t
  refine ⟨(fun γ => Classical.choose (hu γ), tE), Prod.ext ?_ htE⟩
  funext γ
  exact Classical.choose_spec (hu γ)

/-- Ring endomorphism of `Truncated E m` induced by coefficientwise `q`-Frobenius `frobPowHom E p f 1`. -/
def frobTruncRingHom (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) :
    Truncated E m →+* Truncated E m :=
  Ideal.Quotient.lift (Ideal.span {(X : E[X]) ^ (m + 1)})
    ((truncMk E m).comp (Polynomial.mapRingHom (frobPowHom E p f 1))) (by
      intro P hP
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

/-- Group endomorphism on `(Truncated E m)ˣ` induced by `frobTruncRingHom`. -/
def frobTruncUnitsHom (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) :
    (Truncated E m)ˣ →* (Truncated E m)ˣ :=
  Units.map (frobTruncRingHom E p f m).toMonoidHom

/-- Group endomorphism on `Top E ell` induced by `frobTruncRingHom`. -/
def frobTopHom (E : Type*) [Field E] [Fintype E] (p f : ℕ) [Fact p.Prime] [CharP E p] (ell : ℕ) :
    Top E ell →* Top E ell where
  toFun u := ⟨frobTruncUnitsHom E p f ell u.val, by
    show Units.map (constant E ell).toMonoidHom (frobTruncUnitsHom E p f ell u.val) = 1
    apply Units.ext
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective u.val.val
    have hP0 : P.coeff 0 = 1 := by
      have h1 : constant E ell (truncMk E ell P) = 1 := by rw [hP]; exact congrArg Units.val u.property
      rwa [constant_mk] at h1
    change constant E ell (frobTruncRingHom E p f ell u.val.val) = 1
    rw [← hP]
    change constant E ell (truncMk E ell (P.map (frobPowHom E p f 1))) = 1
    rw [constant_mk, Polynomial.coeff_map, hP0, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

/-- Coordinatewise `q`-Frobenius endomorphism on `SplitBoxGroupE`. -/
def frobGroupEndo {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι_F : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :
    SplitBoxGroupE F E ι_F M ell →* SplitBoxGroupE F E ι_F M ell where
  toFun g := (fun γ => frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (g.1 γ),
    frobTopHom E p f ell g.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' a b := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

/-- Lang homomorphism `Y ↦ σ(Y) * Y⁻¹` on the commutative group `SplitBoxGroupE`. -/
def langGroupHom {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι_F : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :
    SplitBoxGroupE F E ι_F M ell →* SplitBoxGroupE F E ι_F M ell where
  toFun Y := frobGroupEndo p f ι_F M ell Y * Y⁻¹
  map_one' := by simp
  map_mul' a b := by
    apply Prod.ext
    · funext γ
      change frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ * b.1 γ) * (a.1 γ * b.1 γ)⁻¹ =
        (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ) * (a.1 γ)⁻¹) *
        (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ) * (b.1 γ)⁻¹)
      rw [map_mul, mul_inv_rev]
      calc
        frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ) *
            frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ) *
            ((b.1 γ)⁻¹ * (a.1 γ)⁻¹)
          = frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ) *
              (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ) *
                ((a.1 γ)⁻¹ * (b.1 γ)⁻¹)) := by rw [mul_assoc, mul_comm (b.1 γ)⁻¹]
        _ = frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ) *
              ((a.1 γ)⁻¹ * (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ) *
                (b.1 γ)⁻¹)) := by
          rw [mul_left_comm (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ))]
        _ = (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (a.1 γ) * (a.1 γ)⁻¹) *
              (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (b.1 γ) * (b.1 γ)⁻¹) := by
          rw [← mul_assoc]
    · apply Subtype.ext
      change (frobTopHom E p f ell (a.2 * b.2) * (a.2 * b.2)⁻¹).val =
        ((frobTopHom E p f ell a.2 * a.2⁻¹) * (frobTopHom E p f ell b.2 * b.2⁻¹)).val
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_inv_rev]
      calc
        (frobTopHom E p f ell a.2).val * (frobTopHom E p f ell b.2).val *
            (b.2.val⁻¹ * a.2.val⁻¹)
          = (frobTopHom E p f ell a.2).val *
              ((frobTopHom E p f ell b.2).val * (a.2.val⁻¹ * b.2.val⁻¹)) := by
            rw [mul_assoc, mul_comm b.2.val⁻¹]
        _ = (frobTopHom E p f ell a.2).val *
              (a.2.val⁻¹ * ((frobTopHom E p f ell b.2).val * b.2.val⁻¹)) := by
          rw [mul_left_comm (frobTopHom E p f ell b.2).val]
        _ = ((frobTopHom E p f ell a.2).val * a.2.val⁻¹) *
              ((frobTopHom E p f ell b.2).val * b.2.val⁻¹) := by rw [← mul_assoc]

/-- Inclusion of `Truncated F m` into `Truncated E m` along `ι_FE : F →+* E`. -/
def embTruncRingHom {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_FE : F →+* E) (m : ℕ) : Truncated F m →+* Truncated E m :=
  Ideal.Quotient.lift (Ideal.span {(X : F[X]) ^ (m + 1)})
    ((truncMk E m).comp (Polynomial.mapRingHom ι_FE)) (by
      intro P hP
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

private theorem embTruncRingHom_injective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_FE : F →+* E) (m : ℕ) : Function.Injective (embTruncRingHom ι_FE m) := by
  intro a b hab
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h0 : truncMk E m ((P - Q).map ι_FE) = 0 := by
    rw [Polynomial.map_sub, map_sub]
    exact sub_eq_zero.mpr hab
  have hdvdE : ((X : F[X]) ^ (m + 1)).map ι_FE ∣ (P - Q).map ι_FE := by
    rw [Polynomial.map_pow, Polynomial.map_X]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdvdF : (X : F[X]) ^ (m + 1) ∣ P - Q := dvd_of_map_dvd_wild ι_FE _ _ hdvdE
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvdF))

/-- Group inclusion `SplitBoxGroup F ι_F M ell →* SplitBoxGroupE F E ι_F M ell`. -/
def embSplitGroup {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E) (M : Poly (ZMod 3)) (ell : ℕ) :
    SplitBoxGroup F ι_F M ell →* SplitBoxGroupE F E ι_F M ell where
  toFun g :=
    (fun γ => Units.map (embTruncRingHom ι_FE (splitRootTrunc ι_F M γ)).toMonoidHom (g.1 γ),
     ⟨Units.map (embTruncRingHom ι_FE ell).toMonoidHom g.2.val, by
       show Units.map (constant E ell).toMonoidHom _ = 1
       apply Units.ext
       obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective g.2.val.val
       have hP0 : P.coeff 0 = 1 := by
         have h1 : constant F ell (truncMk F ell P) = 1 := by
           rw [hP]; exact congrArg Units.val g.2.property
         rwa [constant_mk] at h1
       change constant E ell (embTruncRingHom ι_FE ell g.2.val.val) = 1
       rw [← hP]
       change constant E ell (truncMk E ell (P.map ι_FE)) = 1
       rw [constant_mk, Polynomial.coeff_map, hP0, map_one]⟩)
  map_one' := Prod.ext (funext fun _ => map_one _) (Subtype.ext (map_one _))
  map_mul' a b := Prod.ext (funext fun _ => map_mul _ _ _) (Subtype.ext (map_mul _ _ _))

private theorem embSplitGroup_injective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E) (M : Poly (ZMod 3)) (ell : ℕ) :
    Function.Injective (embSplitGroup ι_F ι_FE M ell) := by
  intro a b hab
  apply Prod.ext
  · funext γ
    apply Units.ext
    have hγ := congrArg (fun p : SplitBoxGroupE F E ι_F M ell => (p.1 γ).val) hab
    exact embTruncRingHom_injective ι_FE _ hγ
  · apply Subtype.ext; apply Units.ext
    have ht := congrArg (fun p : SplitBoxGroupE F E ι_F M ell => (p.2.val : Truncated E ell)) hab
    exact embTruncRingHom_injective ι_FE ell ht

private theorem trunc_fixed_iff_mem_range {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p]
    (ι_FE : F →+* E) (hq : Fintype.card F = p ^ f) (m : ℕ) (u : (Truncated E m)ˣ) :
    frobTruncUnitsHom E p f m u = u ↔
      ∃ v : (Truncated F m)ˣ, Units.map (embTruncRingHom ι_FE m).toMonoidHom v = u := by
  constructor
  · intro hfix
    obtain ⟨P₀, hP₀⟩ := Ideal.Quotient.mk_surjective u.val
    let P : E[X] := ∑ k ∈ Finset.range (m + 1), C (P₀.coeff k) * X ^ k
    have hP_coeff : ∀ k < m + 1, P.coeff k = P₀.coeff k := fun k hk => by
      dsimp only [P]
      rw [finsetSum_coeff]
      have hterm : ∀ j : ℕ, (C (P₀.coeff j) * X ^ j).coeff k = if j = k then P₀.coeff j else 0 :=
        fun j => by
          rw [coeff_C_mul, coeff_X_pow]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Ne.symm hjk]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      change (∑ j ∈ Finset.range (m + 1), if j = k then P₀.coeff j else 0) = P₀.coeff k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
    have hP_mk : truncMk E m P = u.val := by
      rw [← hP₀]
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [coeff_sub, hP_coeff k hk, sub_self]
    have hfix_val : truncMk E m (P.map (frobPowHom E p f 1)) = truncMk E m P := by
      have h1 := congrArg Units.val hfix
      change frobTruncRingHom E p f m u.val = u.val at h1
      rw [← hP_mk] at h1
      exact h1
    have hdiv : (X : E[X]) ^ (m + 1) ∣ P.map (frobPowHom E p f 1) - P :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, hfix_val, sub_self]))
    have hcmem : ∀ k < m + 1, P.coeff k ∈ Set.range ι_FE := fun k hk => by
      rw [range_ringHom_eq_fixed ι_FE, Set.mem_ofPred_eq, hq]
      have h0 := Polynomial.X_pow_dvd_iff.mp hdiv k hk
      rw [coeff_sub, Polynomial.coeff_map, frobPowHom_apply, pow_one, sub_eq_zero] at h0
      exact h0
    let Q : F[X] := ∑ k ∈ Finset.range (m + 1),
      if hk : k < m + 1 then C (Classical.choose (hcmem k hk)) * X ^ k else 0
    have hQ_map : Q.map ι_FE = P := by
      dsimp only [Q, P]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      rw [dite_eq_left hklt, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Classical.choose_spec (hcmem k hklt), hP_coeff k hklt]
    have hQ0_ne : Q.coeff 0 ≠ 0 := by
      intro h0
      have hP0_zero : P.coeff 0 = 0 := by
        rw [← hQ_map, Polynomial.coeff_map, h0, map_zero]
      exact (isUnit_truncMk_iff_ne m P).mp (by rw [hP_mk]; exact u.isUnit) hP0_zero
    have hQu : IsUnit (truncMk F m Q) := (isUnit_truncMk_iff_ne m Q).mpr hQ0_ne
    refine ⟨hQu.unit, Units.ext ?_⟩
    change embTruncRingHom ι_FE m (truncMk F m Q) = u.val
    change truncMk E m (Q.map ι_FE) = u.val
    rw [hQ_map, hP_mk]
  · rintro ⟨v, rfl⟩
    apply Units.ext
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective v.val
    change frobTruncRingHom E p f m (embTruncRingHom ι_FE m v.val) = embTruncRingHom ι_FE m v.val
    rw [← hQ]
    change truncMk E m ((Q.map ι_FE).map (frobPowHom E p f 1)) = truncMk E m (Q.map ι_FE)
    congr 1
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, frobPowHom_apply, pow_one, ← hq, ← map_pow, FiniteField.pow_card]

private theorem polyFrobNormF_frob_invar {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_FE : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (P : E[X]) :
    polyFrobNormF p f r ι_FE hq hcard (P.map (frobPowHom E p f 1)) =
      polyFrobNormF p f r ι_FE hq hcard P := by
  apply Polynomial.map_injective ι_FE ι_FE.injective
  rw [polyFrobNormF_map, polyFrobNormF_map]
  unfold polyFrobNorm
  have hcomp : ∀ i : ℕ, (P.map (frobPowHom E p f 1)).map (frobPowHom E p f i) =
      P.map (frobPowHom E p f (i + 1)) := fun i => by
    rw [Polynomial.map_map]
    congr 1; apply RingHom.ext; intro z
    rw [RingHom.comp_apply, frobPowHom_apply, frobPowHom_apply, frobPowHom_apply, pow_one,
      ← pow_mul z (p ^ f), ← pow_succ']
  rw [Finset.prod_congr rfl fun i _ => hcomp i]
  have hr_id : P.map (frobPowHom E p f r) = P.map (frobPowHom E p f 0) := by
    congr 1; apply RingHom.ext; intro z
    simp only [frobPowHom_apply, pow_zero, pow_one, ← hcard, FiniteField.pow_card]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have h1 := Finset.prod_range_succ' (fun i => P.map (frobPowHom E p f i)) r
    have h2 := Finset.prod_range_succ (fun i => P.map (frobPowHom E p f i)) r
    have h3 : (∏ i ∈ Finset.range r, P.map (frobPowHom E p f (i + 1))) *
          P.map (frobPowHom E p f 0) =
        (∏ i ∈ Finset.range r, P.map (frobPowHom E p f i)) *
          P.map (frobPowHom E p f r) := by rw [← h1, h2]
    rw [hr_id] at h3
    by_cases hP0 : P = 0
    · subst hP0
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp),
        Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp)]
    · have hP0_ne : P.map (frobPowHom E p f 0) ≠ 0 := by
        intro h0; apply hP0; ext n
        have hn := congrArg (fun q : E[X] => q.coeff n) h0
        rw [Polynomial.coeff_map, frobPowHom_apply, pow_zero, pow_one, coeff_zero] at hn
        exact hn
      exact mul_right_cancel₀ hP0_ne h3

/-- **Exact finite-group Hilbert 90 (Lang torsor theorem)**:
`range (langGroupHom p f ι_F M ell) = ker (relNormHom p f r ι_F ι_FE hq hcard M ell)`. -/
theorem range_langGroupHom_eq_ker_relNormHom {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r) (hr : 0 < r)
    (M : Poly (ZMod 3)) (ell : ℕ) :
    (langGroupHom p f ι_F M ell).range =
      (relNormHom p f r ι_F ι_FE hq hcard M ell).ker := by
  letI : ∀ γ : SplitRoots ι_F M, Fintype (Truncated F (splitRootTrunc ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype F (splitRootTrunc ι_F M γ)
  letI : ∀ γ : SplitRoots ι_F M, Fintype (Truncated E (splitRootTrunc ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype E (splitRootTrunc ι_F M γ)
  letI : Fintype (Top F ell) := topFintype F ell
  letI : Fintype (Top E ell) := topFintype E ell
  let N := relNormHom p f r ι_F ι_FE hq hcard M ell
  let L := langGroupHom (E := E) p f ι_F M ell
  let E_emb := embSplitGroup ι_F ι_FE M ell
  -- 1. range L ≤ ker N
  have hle : L.range ≤ N.ker := by
    rintro _ ⟨Y, rfl⟩
    rw [MonoidHom.mem_ker]
    change N (frobGroupEndo p f ι_F M ell Y * Y⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    apply Prod.ext
    · funext γ
      apply Units.ext
      change ((truncNormHom p f r ι_FE hq hcard (splitRootTrunc ι_F M γ)
          (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (Y.1 γ)) :
          (Truncated F (splitRootTrunc ι_F M γ))ˣ) : Truncated F (splitRootTrunc ι_F M γ)) =
        ((truncNormHom p f r ι_FE hq hcard (splitRootTrunc ι_F M γ) (Y.1 γ) :
          (Truncated F (splitRootTrunc ι_F M γ))ˣ) : Truncated F (splitRootTrunc ι_F M γ))
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (Y.1 γ).val
      have hPfrob : truncMk E (splitRootTrunc ι_F M γ) (P.map (frobPowHom E p f 1)) =
          (frobTruncUnitsHom E p f (splitRootTrunc ι_F M γ) (Y.1 γ)).val := by
        change _ = frobTruncRingHom E p f _ (Y.1 γ).val
        rw [← hP]; rfl
      rw [truncNormHom_mk p f r ι_FE hq hcard _ (P.map (frobPowHom E p f 1)) _ hPfrob,
        truncNormHom_mk p f r ι_FE hq hcard _ P (Y.1 γ) hP,
        polyFrobNormF_frob_invar p f r ι_FE hq hcard P]
    · apply Subtype.ext; apply Units.ext
      change ((topNormHom p f r ι_FE hq hcard ell (frobTopHom E p f ell Y.2)).val : Truncated F ell) =
        ((topNormHom p f r ι_FE hq hcard ell Y.2).val : Truncated F ell)
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective Y.2.val.val
      have hPfrob : truncMk E ell (P.map (frobPowHom E p f 1)) = (frobTopHom E p f ell Y.2).val.val := by
        change _ = frobTruncRingHom E p f ell Y.2.val.val
        rw [← hP]; rfl
      rw [topNormHom_mk p f r ι_FE hq hcard ell (P.map (frobPowHom E p f 1)) _ hPfrob,
        topNormHom_mk p f r ι_FE hq hcard ell P Y.2 hP,
        polyFrobNormF_frob_invar p f r ι_FE hq hcard P]
  -- 2. ker L = range E_emb
  have hkerL : L.ker = E_emb.range := by
    ext Y
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    change frobGroupEndo p f ι_F M ell Y * Y⁻¹ = 1 ↔ ∃ v, E_emb v = Y
    rw [mul_inv_eq_one]
    constructor
    · intro hfix
      have h1 : ∀ γ : SplitRoots ι_F M,
          ∃ v : (Truncated F (splitRootTrunc ι_F M γ))ˣ,
            Units.map (embTruncRingHom ι_FE (splitRootTrunc ι_F M γ)).toMonoidHom v = Y.1 γ :=
        fun γ => (trunc_fixed_iff_mem_range p f ι_FE hq _ (Y.1 γ)).mp
          (congrArg (fun p : SplitBoxGroupE F E ι_F M ell => p.1 γ) hfix)
      have h2_unit : ∃ v : (Truncated F ell)ˣ,
          Units.map (embTruncRingHom ι_FE ell).toMonoidHom v = Y.2.val :=
        (trunc_fixed_iff_mem_range p f ι_FE hq ell Y.2.val).mp
          (congrArg (fun p : SplitBoxGroupE F E ι_F M ell => p.2.val) hfix)
      obtain ⟨vTop, hvTop⟩ := h2_unit
      have hvTop_one : vTop ∈ TopGroup F ell := by
        show Units.map (constant F ell).toMonoidHom vTop = 1
        apply Units.ext
        obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective vTop.val
        change constant F ell vTop.val = 1
        rw [← hQ, constant_mk]
        apply ι_FE.injective
        rw [← Polynomial.coeff_map, map_one]
        have hY2 : constant E ell Y.2.val.val = 1 := congrArg Units.val Y.2.property
        have hY2' : truncMk E ell (Q.map ι_FE) = Y.2.val.val := by
          have := congrArg Units.val hvTop
          change embTruncRingHom ι_FE ell vTop.val = Y.2.val.val at this
          rw [← hQ] at this; exact this
        rw [← hY2', constant_mk] at hY2
        exact hY2
      refine ⟨(fun γ => Classical.choose (h1 γ), ⟨vTop, hvTop_one⟩), Prod.ext ?_ (Subtype.ext hvTop)⟩
      funext γ
      exact Classical.choose_spec (h1 γ)
    · rintro ⟨v, rfl⟩
      apply Prod.ext
      · funext γ
        exact (trunc_fixed_iff_mem_range p f ι_FE hq _ _).mpr ⟨v.1 γ, rfl⟩
      · apply Subtype.ext
        exact (trunc_fixed_iff_mem_range p f ι_FE hq ell _).mpr ⟨v.2.val, rfl⟩
  -- 3. Cardinality equality |L.range| = |N.ker| via generic Nat.card helpers (zero Fintype/whnf issues)
  have hcard_E_L : Nat.card (SplitBoxGroupE F E ι_F M ell) = Nat.card L.range * Nat.card L.ker :=
    natCard_eq_range_mul_ker L
  have hcard_E_N : Nat.card (SplitBoxGroupE F E ι_F M ell) = Nat.card N.range * Nat.card N.ker :=
    natCard_eq_range_mul_ker N
  have hcard_Lker : Nat.card L.ker = Nat.card (SplitBoxGroup F ι_F M ell) :=
    Nat.card_congr
      (Equiv.ofBijective (fun v : SplitBoxGroup F ι_F M ell =>
          (⟨E_emb v, (SetLike.ext_iff.mp hkerL (E_emb v)).mpr ⟨v, rfl⟩⟩ : L.ker))
        ⟨fun a b h => embSplitGroup_injective ι_F ι_FE M ell (congrArg Subtype.val h),
         fun ⟨y, hy⟩ => by
           obtain ⟨v, hv⟩ := (SetLike.ext_iff.mp hkerL y).mp hy
           exact ⟨v, Subtype.ext hv⟩⟩).symm
  have hcard_Nrange : Nat.card N.range = Nat.card (SplitBoxGroup F ι_F M ell) := by
    have hsurj := relNormHom_surjective p f r ι_F ι_FE hq hcard hr M ell
    exact Nat.card_congr
      (Equiv.ofBijective (fun y : N.range => y.val)
        ⟨fun a b h => Subtype.ext h, fun z => let ⟨x, hx⟩ := hsurj z; ⟨⟨z, x, hx⟩, rfl⟩⟩)
  have hH_pos : 0 < Nat.card (SplitBoxGroup F ι_F M ell) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_eq : Nat.card L.range = Nat.card N.ker := by
    rw [hcard_Lker] at hcard_E_L
    rw [hcard_Nrange] at hcard_E_N
    exact Nat.eq_of_mul_eq_mul_right hH_pos (by linarith)
  exact subgroup_eq_of_le_of_natCard_eq hle hcard_eq

/-- Exact fibre-cardinality identity for the Lang equation `langGroupHom Y = B * c_h⁻¹`:
the number of solutions `Y ∈ SplitBoxGroupE` is `|SplitBoxGroup F|` if `relNormHom B = h`,
and `0` otherwise. -/
theorem card_lang_fibre_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r) (hr : 0 < r)
    (M : Poly (ZMod 3)) (ell : ℕ)
    [Fintype (SplitBoxGroup F ι_F M ell)] [Fintype (SplitBoxGroupE F E ι_F M ell)]
    (h : SplitBoxGroup F ι_F M ell) (c_h : SplitBoxGroupE F E ι_F M ell)
    (hc_h : relNormHom p f r ι_F ι_FE hq hcard M ell c_h = h)
    (B : SplitBoxGroupE F E ι_F M ell) :
    ((Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
      (fun Y => langGroupHom p f ι_F M ell Y = B * c_h⁻¹)).card =
      if relNormHom p f r ι_F ι_FE hq hcard M ell B = h
      then Fintype.card (SplitBoxGroup F ι_F M ell) else 0 := by
  let N := relNormHom p f r ι_F ι_FE hq hcard M ell
  let L := langGroupHom (E := E) p f ι_F M ell
  let E_emb := embSplitGroup ι_F ι_FE M ell
  have hrange := range_langGroupHom_eq_ker_relNormHom p f r ι_F ι_FE hq hcard hr M ell
  by_cases hBh : N B = h
  · rw [ite_eq_left hBh]
    have hmem_ker : B * c_h⁻¹ ∈ N.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hBh, hc_h, mul_inv_cancel]
    have hmem_range : B * c_h⁻¹ ∈ L.range := by rwa [hrange]
    obtain ⟨Y₀, hY₀⟩ := hmem_range
    have hker_eq : ∀ Y : SplitBoxGroupE F E ι_F M ell,
        L Y = B * c_h⁻¹ ↔ ∃ v : SplitBoxGroup F ι_F M ell, Y = Y₀ * E_emb v := by
      intro Y
      rw [← hY₀]
      constructor
      · intro hLY
        have hker : Y * Y₀⁻¹ ∈ L.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hLY, mul_inv_cancel]
        have hfix : frobGroupEndo p f ι_F M ell (Y * Y₀⁻¹) = Y * Y₀⁻¹ :=
          mul_inv_eq_one.mp hker
        have h1 : ∀ γ : SplitRoots ι_F M,
            ∃ v : (Truncated F (splitRootTrunc ι_F M γ))ˣ,
              Units.map (embTruncRingHom ι_FE (splitRootTrunc ι_F M γ)).toMonoidHom v =
                (Y * Y₀⁻¹).1 γ :=
          fun γ => (trunc_fixed_iff_mem_range p f ι_FE hq _ ((Y * Y₀⁻¹).1 γ)).mp
            (congrArg (fun p : SplitBoxGroupE F E ι_F M ell => p.1 γ) hfix)
        obtain ⟨vTop, hvTop⟩ :=
          (trunc_fixed_iff_mem_range p f ι_FE hq ell (Y * Y₀⁻¹).2.val).mp
            (congrArg (fun p : SplitBoxGroupE F E ι_F M ell => p.2.val) hfix)
        have hvTop_one : vTop ∈ TopGroup F ell := by
          show Units.map (constant F ell).toMonoidHom vTop = 1
          apply Units.ext
          obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective vTop.val
          change constant F ell vTop.val = 1
          rw [← hQ, constant_mk]
          apply ι_FE.injective
          rw [← Polynomial.coeff_map, map_one]
          have hY2 : constant E ell (Y * Y₀⁻¹).2.val.val = 1 :=
            congrArg Units.val (Y * Y₀⁻¹).2.property
          have hY2' : truncMk E ell (Q.map ι_FE) = (Y * Y₀⁻¹).2.val.val := by
            have := congrArg Units.val hvTop
            change embTruncRingHom ι_FE ell vTop.val = (Y * Y₀⁻¹).2.val.val at this
            rw [← hQ] at this; exact this
          rw [← hY2', constant_mk] at hY2
          exact hY2
        let v : SplitBoxGroup F ι_F M ell := (fun γ => Classical.choose (h1 γ), ⟨vTop, hvTop_one⟩)
        have hv : E_emb v = Y * Y₀⁻¹ := Prod.ext (funext fun γ => Classical.choose_spec (h1 γ))
          (Subtype.ext hvTop)
        refine ⟨v, ?_⟩
        rw [hv]
        apply Prod.ext
        · funext γ
          change Y.1 γ = Y₀.1 γ * (Y.1 γ * (Y₀.1 γ)⁻¹)
          rw [mul_comm (Y.1 γ), mul_inv_cancel_left]
        · apply Subtype.ext
          change Y.2.val = Y₀.2.val * (Y.2.val * (Y₀.2.val)⁻¹)
          rw [mul_comm Y.2.val, mul_inv_cancel_left]
      · rintro ⟨v, rfl⟩
        rw [map_mul]
        have hEv_ker : L (E_emb v) = 1 := by
          change frobGroupEndo p f ι_F M ell (E_emb v) * (E_emb v)⁻¹ = 1
          rw [mul_inv_eq_one]
          apply Prod.ext
          · funext γ
            exact (trunc_fixed_iff_mem_range p f ι_FE hq _ _).mpr ⟨v.1 γ, rfl⟩
          · apply Subtype.ext
            exact (trunc_fixed_iff_mem_range p f ι_FE hq ell _).mpr ⟨v.2.val, rfl⟩
        rw [hEv_ker, mul_one]
    have hset : (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
        (fun Y => L Y = B * c_h⁻¹) =
        (Finset.univ : Finset (SplitBoxGroup F ι_F M ell)).image (fun v => Y₀ * E_emb v) := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hLY
        obtain ⟨v, rfl⟩ := (hker_eq Y).mp hLY
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact (hker_eq _).mpr ⟨v, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b hab =>
      embSplitGroup_injective ι_F ι_FE M ell (mul_left_cancel hab)), Finset.card_univ]
  · rw [ite_eq_right hBh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Y _ hLY
    have hmem_range : B * c_h⁻¹ ∈ L.range := ⟨Y, hLY⟩
    have hmem_ker : B * c_h⁻¹ ∈ N.ker := by rwa [← hrange]
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc_h, mul_inv_eq_one] at hmem_ker
    exact hBh hmem_ker

/-! ### 4. Norm transitivity, local reciprocal/infinity tuple, and `FullBoxMomentsF3` assembly -/

private theorem map_normLinear_eq_frobenius_prod_wild {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] [CharP E 3] [Fact (Nat.Prime 3)]
    (n : ℕ) (hE_finrank : Module.finrank (ZMod 3) E = n)
    (hE_card : Fintype.card E = (3 ^ 1) ^ n) (x : E) :
    (ArithmeticEuler.normLinear (K := ZMod 3) x).map (algebraMap (ZMod 3) E) =
      ∏ i ∈ Finset.range n, (X - C (x ^ (3 ^ i))) := by
  let ι_E : ZMod 3 →+* E := algebraMap (ZMod 3) E
  have hq3 : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  let Q : Poly (ZMod 3) := polyFrobNormF 3 1 n ι_E hq3 hE_card (X - C x)
  have hQ_map : Q.map ι_E = ∏ i ∈ Finset.range n, (X - C (x ^ (3 ^ i))) := by
    dsimp only [Q]
    rw [polyFrobNormF_map]
    unfold polyFrobNorm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobPowHom_apply, pow_one]
  have hQ_mon : Q.Monic := polyFrobNormF_monic 3 1 n ι_E hq3 hE_card (monic_X_sub_C x)
  have hQ_deg : Q.natDegree = n := by
    rw [← hQ_mon.natDegree_map ι_E, hQ_map]
    have hdeg_s : ∀ s : Finset ℕ, (∏ i ∈ s, (X - C (x ^ (3 ^ i)))).natDegree = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hmt : (∏ i ∈ t, (X - C (x ^ (3 ^ i)))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
            Polynomial.natDegree_X_sub_C, ih, add_comm]
    rw [hdeg_s (Finset.range n), Finset.card_range]
  let P : Poly (ZMod 3) := minpoly (ZMod 3) x
  have hx_int : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral x
  have hP_mon : P.Monic := minpoly.monic hx_int
  have hP_irr : Irreducible P := minpoly.irreducible hx_int
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hP_mon hd0]; exact isUnit_one)
  have hmap_frob : ∀ (R : Poly (ZMod 3)) (k : ℕ),
      (R.map ι_E).map (frobPowHom E 3 1 k) = R.map ι_E := fun R k => by
    rw [Polynomial.map_map]
    congr 1; apply RingHom.ext; intro c
    rw [RingHom.comp_apply, frobPowHom_apply, pow_one, ← map_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_mul, ih]
        have hc3 := FiniteField.pow_card c
        rw [ZMod.card 3] at hc3
        exact hc3
  have hall_eq : ∀ R ∈ normalizedFactors Q, R = P := by
    intro R hR
    have hR_mem := (Polynomial.mem_normalizedFactors_iff hQ_mon.ne_zero).mp hR
    have hR_mon : R.Monic := hR_mem.2.1
    have hR_dvd : R ∣ Q := hR_mem.2.2
    have hR_irr : Irreducible R := irreducible_of_normalized_factor R hR
    have hR_deg_pos : 0 < R.natDegree := by
      by_contra h0
      have hd0 : R.natDegree = 0 := by omega
      exact hR_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hR_mon hd0]; exact isUnit_one)
    have hR_root : ∃ i ∈ Finset.range n, (R.map ι_E).eval (x ^ (3 ^ i)) = 0 := by
      by_contra hno
      have hcop : ∀ i ∈ Finset.range n, IsCoprime (X - C (x ^ (3 ^ i))) (R.map ι_E) := by
        intro i hi
        have hne : (R.map ι_E).eval (x ^ (3 ^ i)) ≠ 0 := fun hz => hno ⟨i, hi, hz⟩
        have hdiv : (X - C (x ^ (3 ^ i))) ∣ (R.map ι_E - C ((R.map ι_E).eval (x ^ (3 ^ i)))) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_C, sub_self]
        obtain ⟨G, hG⟩ := hdiv
        refine ⟨-C ((R.map ι_E).eval (x ^ (3 ^ i)))⁻¹ * G,
          C ((R.map ι_E).eval (x ^ (3 ^ i)))⁻¹, ?_⟩
        have h1 : C ((R.map ι_E).eval (x ^ (3 ^ i)))⁻¹ *
            (R.map ι_E - (X - C (x ^ (3 ^ i))) * G) = 1 := by
          have hsub : R.map ι_E - (X - C (x ^ (3 ^ i))) * G =
              C ((R.map ι_E).eval (x ^ (3 ^ i))) := by linear_combination hG
          rw [hsub, ← map_mul, inv_mul_cancel₀ hne, map_one]
        linear_combination h1
      have hcop_prod : IsCoprime (Q.map ι_E) (R.map ι_E) := by
        rw [hQ_map]
        exact IsCoprime.prod_left hcop
      obtain ⟨U, V, hUV⟩ := hcop_prod
      obtain ⟨W, hW⟩ := Polynomial.map_dvd ι_E hR_dvd
      have hinv : R.map ι_E * (U * W + V) = 1 := by linear_combination hUV - U * hW
      have hdeg0 : (R.map ι_E).natDegree = 0 := by
        have hmul_ne : U * W + V ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
        have hd := congrArg Polynomial.natDegree hinv
        rw [Polynomial.natDegree_mul (hR_mon.map ι_E).ne_zero hmul_ne, Polynomial.natDegree_one] at hd
        omega
      rw [hR_mon.natDegree_map ι_E] at hdeg0
      omega
    obtain ⟨i, hi, hev⟩ := hR_root
    have hilt : i < n := Finset.mem_range.mp hi
    have hR_aeval : Polynomial.aeval x R = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      have h1 := Polynomial.eval_map_apply (f := frobPowHom E 3 1 (n - i)) (p := R.map ι_E) (x := x ^ (3 ^ i))
      rw [hmap_frob R (n - i), hev, map_zero, frobPowHom_apply, pow_one, ← pow_mul, ← pow_add,
        Nat.add_sub_of_le hilt.le] at h1
      have hxn : x ^ (3 ^ n) = x := by
        have hxcard := FiniteField.pow_card x
        rw [hE_card, pow_one] at hxcard
        exact hxcard
      rw [hxn] at h1
      exact h1
    obtain ⟨U, hU⟩ := minpoly.dvd (ZMod 3) x hR_aeval
    rcases hR_irr.isUnit_or_isUnit hU with hP_u | hU_u
    · exact absurd hP_u hP_irr.not_isUnit
    · obtain ⟨V, hUV⟩ := hU_u.exists_right_inv
      have hU_ne : U ≠ 0 := fun h0 => by rw [h0, zero_mul] at hUV; exact zero_ne_one hUV
      have hV_ne : V ≠ 0 := fun h0 => by rw [h0, mul_zero] at hUV; exact zero_ne_one hUV
      have hU_deg : U.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hUV
        rw [Polynomial.natDegree_mul hU_ne hV_ne, Polynomial.natDegree_one] at hd
        omega
      have hU_mon : U.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hU
        rw [hR_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      rw [hU, Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg, mul_one]
  have hQ_prod : (normalizedFactors Q).prod = Q := by
    simpa [hQ_mon.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors Q
  have hQ_pow : Q = P ^ (normalizedFactors Q).card := by
    have hrep : normalizedFactors Q = Multiset.replicate (normalizedFactors Q).card P :=
      Multiset.eq_replicate.mpr ⟨rfl, hall_eq⟩
    calc
      Q = (normalizedFactors Q).prod := hQ_prod.symm
      _ = (Multiset.replicate (normalizedFactors Q).card P).prod := congrArg Multiset.prod hrep
      _ = P ^ (normalizedFactors Q).card := Multiset.prod_replicate _ _
  have hpow_deg : ∀ k : ℕ, (P ^ k).natDegree = k * P.natDegree := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Polynomial.natDegree_mul (hP_mon.pow k).ne_zero hP_mon.ne_zero, ih]
        ring
  have hcard_eq : (normalizedFactors Q).card = n / P.natDegree := by
    have hd : n = (normalizedFactors Q).card * P.natDegree := by
      calc
        n = Q.natDegree := hQ_deg.symm
        _ = (P ^ (normalizedFactors Q).card).natDegree := congrArg Polynomial.natDegree hQ_pow
        _ = (normalizedFactors Q).card * P.natDegree := hpow_deg _
    rw [hd, Nat.mul_div_cancel _ hP_deg_pos]
  have hQ_nl : ArithmeticEuler.normLinear (K := ZMod 3) x = Q := by
    unfold ArithmeticEuler.normLinear
    rw [hE_finrank]
    change P ^ (n / P.natDegree) = Q
    rw [← hcard_eq, ← hQ_pow]
  rw [hQ_nl, hQ_map]

/-- Exact norm transitivity:
`ArithmeticEuler.normLinear (K := ZMod 3) x = polyFrobNormF_{F/F₃} (polyFrobNormF_{E/F} (X - C x))`. -/
theorem normLinear_eq_polyFrobNormF_relNorm {s r : ℕ} (hs : 0 < s) (hr : 0 < r)
    [Fintype (GaloisField 3 s)] [Fintype (GaloisField 3 (s * r))]
    [CharP (GaloisField 3 s) 3] [CharP (GaloisField 3 (s * r)) 3]
    (ι_FE_alg : GaloisField 3 s →ₐ[ZMod 3] GaloisField 3 (s * r))
    (hq3 : Fintype.card (ZMod 3) = 3 ^ 1)
    (hcardF : Fintype.card (GaloisField 3 s) = (3 ^ 1) ^ s)
    (hcardF' : Fintype.card (GaloisField 3 s) = 3 ^ s)
    (hcardE : Fintype.card (GaloisField 3 (s * r)) = (3 ^ s) ^ r)
    (x : GaloisField 3 (s * r)) :
    ArithmeticEuler.normLinear (K := ZMod 3) x =
      polyFrobNormF 3 1 s (algebraMap (ZMod 3) (GaloisField 3 s)) hq3 hcardF
        (polyFrobNormF 3 s r ι_FE_alg.toRingHom hcardF' hcardE (X - C x)) := by
  let F := GaloisField 3 s
  let E := GaloisField 3 (s * r)
  let ι_F : ZMod 3 →+* F := algebraMap (ZMod 3) F
  let ι_E : ZMod 3 →+* E := algebraMap (ZMod 3) E
  let ι_FE : F →+* E := ι_FE_alg.toRingHom
  have hcomp_ι : ι_FE.comp ι_F = ι_E := ι_FE_alg.comp_algebraMap
  apply Polynomial.map_injective ι_E ι_E.injective
  have hE_finrank : Module.finrank (ZMod 3) E = s * r :=
    GaloisField.finrank 3 (Nat.mul_pos hs hr).ne'
  have hcardE_3 : Fintype.card E = (3 ^ 1) ^ (s * r) := by
    simpa [pow_one, pow_mul] using hcardE
  rw [map_normLinear_eq_frobenius_prod_wild (s * r) hE_finrank hcardE_3 x]
  rw [← hcomp_ι, ← Polynomial.map_map, polyFrobNormF_map]
  unfold polyFrobNorm
  rw [Polynomial.map_prod]
  have hcomm : ∀ a : ℕ,
      ((polyFrobNormF 3 s r ι_FE hcardF' hcardE (X - C x)).map (frobPowHom F 3 1 a)).map ι_FE =
        ((polyFrobNormF 3 s r ι_FE hcardF' hcardE (X - C x)).map ι_FE).map (frobPowHom E 3 1 a) :=
    fun a => by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro z
      simp only [RingHom.comp_apply, frobPowHom_apply, pow_one, map_pow]
  rw [Finset.prod_congr rfl fun a _ => hcomm a]
  simp_rw [polyFrobNormF_map]
  unfold polyFrobNorm
  have hinner : ∀ a : ℕ,
      (∏ j ∈ Finset.range r, (X - C x).map (frobPowHom E 3 s j)).map (frobPowHom E 3 1 a) =
        ∏ j ∈ Finset.range r, (X - C (x ^ (3 ^ (a + s * j)))) := fun a => by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      frobPowHom_apply, frobPowHom_apply, pow_one, ← pow_mul x, ← pow_mul 3 s j, ← pow_add 3,
      Nat.add_comm (s * j) a]
  rw [Finset.prod_congr rfl fun a _ => hinner a]
  rw [← Fin.prod_univ_eq_prod_range
    (fun a : ℕ => ∏ j ∈ Finset.range r, (X - C (x ^ (3 ^ (a + s * j))))) s]
  have hinner_fin : ∀ a : Fin s,
      (∏ j ∈ Finset.range r, (X - C (x ^ (3 ^ (a.val + s * j))))) =
        ∏ j : Fin r, (X - C (x ^ (3 ^ (a.val + s * j.val)))) := fun a =>
    (Fin.prod_univ_eq_prod_range (fun j : ℕ => (X - C (x ^ (3 ^ (a.val + s * j))))) r).symm
  rw [Finset.prod_congr rfl fun a _ => hinner_fin a,
    ← Fintype.prod_prod_type (f := fun aj : Fin s × Fin r => (X - C (x ^ (3 ^ (aj.1.val + s * aj.2.val)))))]
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => (X - C (x ^ (3 ^ i)))) (s * r)]
  let eIdx : Fin s × Fin r ≃ Fin (s * r) :=
    { toFun := fun aj => ⟨aj.1.val + s * aj.2.val, by
        have h1 := aj.1.isLt
        have h2 := aj.2.isLt
        have h3 : s * aj.2.val + s ≤ s * r := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left s h2
        omega⟩
      invFun := fun k =>
        ⟨⟨k.val % s, Nat.mod_lt k.val hs⟩,
         ⟨k.val / s, by
           have hk := k.isLt
           exact (Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_lt_of_eq hk (mul_comm s r))⟩⟩
      left_inv := fun ⟨a, j⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (a.val + s * j.val) % s = a.val
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        · change (a.val + s * j.val) / s = j.val
          rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt a.isLt, zero_add]
      right_inv := fun k => Fin.ext (by
        change k.val % s + s * (k.val / s) = k.val
        rw [Nat.add_comm]; exact Nat.div_add_mod k.val s) }
  exact (Fintype.prod_equiv eIdx _ _ (fun _ => rfl)).symm

/-- Local evaluation tuple `B(x) ∈ SplitBoxGroupE` at a good point `x ∉ bad`:
- finite place `γ`: `[X + C (ι_FE γ - x)] = [C (-(x - ι_FE γ)) * (1 - C (x - ι_FE γ)⁻¹ * X)]`,
- infinity place: `topClass E ell (X - C x) (monic_X_sub_C x) = [1 - C x * X]`. -/
def localTuple {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : ZMod 3 →+* F) (ι_FE : F →+* E) (M : Poly (ZMod 3)) (ell : ℕ) (x : E) :
    SplitBoxGroupE F E ι_F M ell :=
  (fun γ =>
    if hx : x ≠ ι_FE γ.val then
      ((isUnit_truncMk_iff_ne (splitRootTrunc ι_F M γ) (X + C (ι_FE γ.val - x))).mpr (by
        rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
        exact sub_ne_zero.mpr hx.symm)).unit
    else 1,
   topClass E ell (X - C x) (monic_X_sub_C x))

/-- Exact reciprocal-jet identity on each finite coordinate of `localTuple`:
`X + C (ι_FE γ - x) = C (-(x - ι_FE γ)) * (1 - C ((x - ι_FE γ)⁻¹) * X)` for `x ≠ ι_FE γ`. -/
theorem localTuple_finite_reciprocal_jet {E : Type*} [Field E] {x γ : E} (hx : x ≠ γ) :
    (X + C (γ - x) : E[X]) = C (-(x - γ)) * (1 - C ((x - γ)⁻¹) * X) := by
  have hy : x - γ ≠ 0 := sub_ne_zero.mpr hx
  have hcu : C (-(x - γ)) * C ((x - γ)⁻¹) = (-1 : E[X]) := by
    rw [← map_mul, neg_mul, mul_inv_cancel₀ hy, map_neg, map_one]
  have hcneg : C (γ - x) = C (-(x - γ)) := by rw [neg_sub]
  rw [mul_sub, mul_one, ← mul_assoc, hcu, hcneg]
  ring

/-- Canonical `Fintype` instance on `SplitBoxGroup F ι_F M ell`. -/
def splitBoxGroupFintype (F : Type*) [Field F] [Fintype F]
    (ι_F : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :
    Fintype (SplitBoxGroup F ι_F M ell) :=
  letI : ∀ γ : SplitRoots ι_F M, Fintype (Truncated F (splitRootTrunc ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype F (splitRootTrunc ι_F M γ)
  letI : Fintype (Top F ell) := topFintype F ell
  inferInstance

/-- Canonical `Fintype` instance on `SplitBoxGroupE F E ι_F M ell`. -/
def splitBoxGroupEFintype (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : ZMod 3 →+* F) (M : Poly (ZMod 3)) (ell : ℕ) :
    Fintype (SplitBoxGroupE F E ι_F M ell) :=
  letI : ∀ γ : SplitRoots ι_F M, Fintype (Truncated E (splitRootTrunc ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype E (splitRootTrunc ι_F M γ)
  letI : Fintype (Top E ell) := topFintype E ell
  inferInstance

/-- **Main Split-CRT + Lang-Torsor Dictionary Theorem (`wild_split_crt_dictionary`)**:
for ANY monic `M : Poly (ZMod 3)`, ANY `ell : ℕ`, and ANY nontrivial
`χ : FullBoxChar (ZMod 3) M ell`, produces the even splitting stride `s = splitStride M > 0`,
finite abelian group `H = SplitBoxGroup (GaloisField 3 s) ι_F M ell`, and nontrivial character
`weight : H → ℂ` (`∑ weight = 0`, `∀ h, ‖weight h‖ ≤ 1`), such that for every `r ≥ 1` with
`E = GaloisField 3 (s * r)` (under any `Fintype E` and `CharP E 3` instances) and embedding
`ι_FE : F →ₐ[ZMod 3] E`, letting `bad := (M.map ι_F).roots.toFinset.image ι_FE.toRingHom`:
1. `bad.card ≤ M.natDegree`;
2. `∀ x ∈ bad, fullBoxValue (ZMod 3) χ (normLinear x) = 0`;
3. `∀ x ∉ bad, fullBoxValue (ZMod 3) χ (normLinear x) = weight (label x)`;
4. For every `h : H`, choosing `c_h` with `relNormHom c_h = h`,
   `Fintype.card H * ((Finset.univ \ bad).filter (fun x => label x = h)).card =
     (((Finset.univ \ bad) ×ˢ Finset.univ).filter (fun p => langGroupHom p.2 = localTuple p.1 * c_h⁻¹)).card`. -/
theorem wild_split_crt_dictionary
    (M : Poly (ZMod 3)) (hM : M.Monic) (ell : ℕ)
    (χ : FullBoxChar (ZMod 3) M ell) (hχ : χ ≠ 1)
    [Fintype (GaloisField 3 (splitStride M))] :
    let s := splitStride M
    let F := GaloisField 3 s
    let ι_F : ZMod 3 →+* F := algebraMap (ZMod 3) F
    ∃ (weight : SplitBoxGroup F ι_F M ell → ℂ),
      0 < s ∧ Even s ∧
      0 < @Fintype.card (SplitBoxGroup F ι_F M ell) (splitBoxGroupFintype F ι_F M ell) ∧
      (@Finset.univ (SplitBoxGroup F ι_F M ell) (splitBoxGroupFintype F ι_F M ell)).sum weight = 0 ∧
      (∀ h, ‖weight h‖ ≤ 1) ∧
      ∀ (r : ℕ) (hr : 0 < r) [Fintype (GaloisField 3 (s * r))] [CharP (GaloisField 3 (s * r)) 3],
        let E := GaloisField 3 (s * r)
        ∃ (ι_FE_alg : F →ₐ[ZMod 3] E)
          (label : E → SplitBoxGroup F ι_F M ell),
          let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE_alg.toRingHom
          bad.card ≤ M.natDegree ∧
          (∀ x ∈ bad, fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x) = 0) ∧
          (∀ x ∉ bad, fullBoxValue (ZMod 3) χ (ArithmeticEuler.normLinear (K := ZMod 3) x) =
            weight (label x)) ∧
          (∀ h : SplitBoxGroup F ι_F M ell,
            ∃ c_h : SplitBoxGroupE F E ι_F M ell,
              @Fintype.card (SplitBoxGroup F ι_F M ell) (splitBoxGroupFintype F ι_F M ell) *
                ((Finset.univ \ bad).filter (fun x => label x = h)).card =
                (((Finset.univ \ bad) ×ˢ
                    (@Finset.univ (SplitBoxGroupE F E ι_F M ell) (splitBoxGroupEFintype F E ι_F M ell))).filter
                  (fun p => langGroupHom 3 s ι_F M ell p.2 =
                    localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card) := by
  intro s F ι_F
  have hs : 0 < s := splitStride_pos M
  have hs_even : Even s := splitStride_even M
  haveI : CharP F 3 := charP_of_zmod3_alg F
  have hq3 : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hcardF' : Fintype.card F = 3 ^ s := galoisField_card_eq_wild s hs
  have hcardF : Fintype.card F = (3 ^ 1) ^ s := by simpa [pow_one] using hcardF'
  have hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s :=
    fun P hP => dvd_splitStride_of_mem_normalizedFactors M P hP
  letI : Fintype (SplitBoxGroup F ι_F M ell) := splitBoxGroupFintype F ι_F M ell
  let weight : SplitBoxGroup F ι_F M ell → ℂ :=
    fun h => pullbackWeight ι_F s hs hq3 hcardF M hM ell hdvd χ h
  refine ⟨weight, hs, hs_even, Fintype.card_pos_iff.mpr ⟨1⟩,
    pullbackWeight_sum_eq_zero ι_F s hs hq3 hcardF M hM ell hdvd χ hχ,
    pullbackWeight_norm_le_one ι_F s hs hq3 hcardF M hM ell hdvd χ, ?_⟩
  intro r hr instE instCharE E
  letI : Fintype E := instE
  letI : CharP E 3 := instCharE
  have hsr_pos : 0 < s * r := Nat.mul_pos hs hr
  have hF_finrank : Module.finrank (ZMod 3) F = s := GaloisField.finrank 3 hs.ne'
  have hE_finrank : Module.finrank (ZMod 3) E = s * r := GaloisField.finrank 3 hsr_pos.ne'
  have hcardE : Fintype.card E = (3 ^ s) ^ r := by
    rw [galoisField_card_eq_wild (s * r) hsr_pos, pow_mul]
  have hFE_nonempty : Nonempty (F →ₐ[ZMod 3] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hF_finrank, hE_finrank]
    exact dvd_mul_right s r
  let ι_FE_alg : F →ₐ[ZMod 3] E := Classical.choice hFE_nonempty
  let ι_FE : F →+* E := ι_FE_alg.toRingHom
  letI : Fintype (SplitBoxGroupE F E ι_F M ell) := splitBoxGroupEFintype F E ι_F M ell
  let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE
  let relN := relNormHom 3 s r ι_F ι_FE hcardF' hcardE M ell
  let label : E → SplitBoxGroup F ι_F M ell := fun x => relN (localTuple ι_F ι_FE M ell x)
  have hsplit := monic_map_splits_prod ι_F s hs hq3 hcardF' M hM hdvd
  have hbad_card : bad.card ≤ M.natDegree := (Finset.card_image_le).trans hsplit.2
  refine ⟨ι_FE_alg, label, hbad_card, ?_, ?_, ?_⟩
  · -- Vanishing on x ∈ bad
    intro x hx
    obtain ⟨γ, hγ_mem, rfl⟩ := Finset.mem_image.mp hx
    have hM_ne : M.map ι_F ≠ 0 := (hM.map ι_F).ne_zero
    have hM_rootF : (M.map ι_F).eval γ = 0 :=
      (Polynomial.mem_roots hM_ne).mp (Multiset.mem_toFinset.mp hγ_mem)
    have hcomp_ι : ι_FE.comp ι_F = algebraMap (ZMod 3) E := ι_FE_alg.comp_algebraMap
    have hM_rootE : (M.map (algebraMap (ZMod 3) E)).eval (ι_FE γ) = 0 := by
      rw [← hcomp_ι, ← Polynomial.map_map, Polynomial.eval_map_apply, hM_rootF, map_zero]
    have hNL_rootE :
        ((ArithmeticEuler.normLinear (K := ZMod 3) (ι_FE γ)).map (algebraMap (ZMod 3) E)).eval (ι_FE γ) = 0 := by
      have hcardE_3 : Fintype.card E = (3 ^ 1) ^ (s * r) := by
        simpa [pow_one, pow_mul] using hcardE
      rw [map_normLinear_eq_frobenius_prod_wild (s * r) hE_finrank hcardE_3 (ι_FE γ),
        Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hsr_pos)
      simp
    have hnot_unit : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {M})
        (ArithmeticEuler.normLinear (K := ZMod 3) (ι_FE γ))) := by
      intro hu
      obtain ⟨A, B, hAB⟩ := (isUnit_residue_mk_iff M _).mp hu
      have hmap1 := congrArg (fun p : Poly (ZMod 3) => (p.map (algebraMap (ZMod 3) E)).eval (ι_FE γ)) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        eval_add, eval_mul, eval_one, hM_rootE, hNL_rootE, mul_zero, add_zero] at hmap1
      exact zero_ne_one hmap1
    unfold fullBoxValue
    dsimp only
    by_cases hm : (ArithmeticEuler.normLinear (K := ZMod 3) (ι_FE γ)).Monic
    · rw [dite_eq_left hm, dite_eq_right hnot_unit]
    · rw [dite_eq_right hm]
  · -- Exact evaluation on x ∉ bad
    intro x hx
    have hx_ne : ∀ γ : SplitRoots ι_F M, x ≠ ι_FE γ.val := fun γ heq =>
      hx (Finset.mem_image.mpr ⟨γ.val, γ.property, heq.symm⟩)
    let Q_F : F[X] := polyFrobNormF 3 s r ι_FE hcardF' hcardE (X - C x)
    have hQF_mon : Q_F.Monic := polyFrobNormF_monic 3 s r ι_FE hcardF' hcardE (monic_X_sub_C x)
    have hNL_eq : ArithmeticEuler.normLinear (K := ZMod 3) x =
        polyFrobNormF 3 1 s ι_F hq3 hcardF Q_F :=
      normLinear_eq_polyFrobNormF_relNorm hs hr ι_FE_alg hq3 hcardF hcardF' hcardE x
    have hNL_mon : (ArithmeticEuler.normLinear (K := ZMod 3) x).Monic := by
      rw [hNL_eq]; exact polyFrobNormF_monic 3 1 s ι_F hq3 hcardF hQF_mon
    let eR := splitCRTRingEquiv ι_F s hs hq3 hcardF' M hM hdvd
    let eU := splitCRTUnitEquiv ι_F s hs hq3 hcardF' M hM hdvd
    have hcoord : ∀ γ : SplitRoots ι_F M,
        eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F) γ = ((label x).1 γ : Truncated F _) := by
      intro γ
      rw [splitCRTRingEquiv_mk]
      dsimp only [Q_F]
      rw [shiftPolyEquiv_polyFrobNormF 3 s r ι_FE hcardF' hcardE γ.val (X - C x)]
      have hshift_lin : shiftPolyEquiv (ι_FE γ.val) (X - C x) = X + C (ι_FE γ.val - x) := by
        rw [map_sub, shiftPolyEquiv_X, shiftPolyEquiv_C, map_sub]
        ring
      rw [hshift_lin]
      have hmk_loc : truncMk E (splitRootTrunc ι_F M γ) (X + C (ι_FE γ.val - x)) =
          ((localTuple ι_F ι_FE M ell x).1 γ : Truncated E _) := by
        dsimp only [localTuple]
        rw [dite_eq_left (hx_ne γ)]
        rfl
      exact (truncNormHom_mk 3 s r ι_FE hcardF' hcardE (splitRootTrunc ι_F M γ)
        (X + C (ι_FE γ.val - x)) ((localTuple ι_F ι_FE M ell x).1 γ) hmk_loc).symm
    have hQF_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F) := by
      have hpi_unit : IsUnit (eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F)) := by
        refine ⟨⟨eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F),
          fun γ => (((label x).1 γ)⁻¹ : (Truncated F _)ˣ).val, ?_, ?_⟩, rfl⟩
        · funext γ; change eR _ γ * _ = 1; rw [hcoord γ]; exact Units.mul_inv _
        · funext γ; change _ * eR _ γ = 1; rw [hcoord γ]; exact Units.inv_mul _
      simpa using hpi_unit.map eR.symm.toRingHom
    have hQF_eU : eU hQF_unit.unit = (label x).1 := by
      funext γ; apply Units.ext
      change eR hQF_unit.unit.val γ = ((label x).1 γ : Truncated F _)
      rw [IsUnit.unit_spec hQF_unit]
      exact hcoord γ
    have hNL_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {M})
        (ArithmeticEuler.normLinear (K := ZMod 3) x)) := by
      rw [hNL_eq]
      exact isUnit_polyFrobNormF_of_isUnit 3 1 s ι_F hq3 hcardF M Q_F hQF_unit
    have hres_eq :
        residueNormHom 3 1 s ι_F hq3 hcardF M (eU.symm (label x).1) = hNL_unit.unit := by
      rw [← hQF_eU, eU.symm_apply_apply]
      apply Units.ext
      rw [residueNormHom_mk 3 1 s ι_F hq3 hcardF M Q_F hQF_unit.unit (IsUnit.unit_spec hQF_unit),
        IsUnit.unit_spec hNL_unit, hNL_eq]
    have htop_eq :
        topNormHom 3 1 s ι_F hq3 hcardF ell (label x).2 =
          topClass (ZMod 3) ell (ArithmeticEuler.normLinear (K := ZMod 3) x) hNL_mon := by
      change topNormHom 3 1 s ι_F hq3 hcardF ell
        (topNormHom 3 s r ι_FE hcardF' hcardE ell (topClass E ell (X - C x) (monic_X_sub_C x))) = _
      rw [topNormHom_topClass 3 s r ι_FE hcardF' hcardE ell (X - C x) (monic_X_sub_C x)]
      rw [topNormHom_topClass 3 1 s ι_F hq3 hcardF ell Q_F hQF_mon]
      rw [topClass_eq_iff]
      intro i _
      rw [hNL_eq]
    unfold fullBoxValue
    dsimp only
    rw [dite_eq_left hNL_mon, dite_eq_left hNL_unit]
    change χ (Additive.ofMul (hNL_unit.unit, topClass (ZMod 3) ell _ hNL_mon)) =
      χ (Additive.ofMul (fullBoxNormHom ι_F s hs hq3 hcardF M hM ell hdvd (label x)))
    congr 2
    exact Prod.ext hres_eq.symm htop_eq.symm
  · -- Exact Lang torsor point-count identity for every label h
    intro h
    obtain ⟨c_h, hc_h⟩ := relNormHom_surjective 3 s r ι_F ι_FE hcardF' hcardE hr M ell h
    refine ⟨c_h, ?_⟩
    let U : Finset E := Finset.univ \ bad
    have hsum_card :
        ((U ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
          (fun p => langGroupHom 3 s ι_F M ell p.2 = localTuple ι_F ι_FE M ell p.1 * c_h⁻¹)).card =
        ∑ x ∈ U, ((Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
          (fun Y => langGroupHom 3 s ι_F M ell Y = localTuple ι_F ι_FE M ell x * c_h⁻¹)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsum_card]
    have hterm : ∀ x ∈ U,
        ((Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell)).filter
          (fun Y => langGroupHom 3 s ι_F M ell Y = localTuple ι_F ι_FE M ell x * c_h⁻¹)).card =
        if label x = h then Fintype.card (SplitBoxGroup F ι_F M ell) else 0 :=
      fun x _ => card_lang_fibre_eq 3 s r ι_F ι_FE hcardF' hcardE hr M ell h c_h hc_h
        (localTuple ι_F ι_FE M ell x)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Direct reduction of `FullBoxMomentsF3` to a uniform square-root upper bound on the
Lang-system point counts `|{(x, Y) ∈ (E \ bad) × G_E | σ(Y) / Y = B(x) / c_h}| ≤ |E| + A * (√3)^(s*r)`,
wired straight into checked `F3MomentAssembly.fullBoxMomentsF3_of_label_counts` (148107). -/
theorem fullBoxMomentsF3_of_split_lang_counts
    (hlang : ∀ (M : Poly (ZMod 3)), M.Monic → ∀ (ell : ℕ),
      let s := splitStride M
      let F := GaloisField 3 s
      let ι_F : ZMod 3 →+* F := algebraMap (ZMod 3) F
      ∀ [Fintype F],
      ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
        ∀ (r : ℕ), N ≤ r → 0 < r → ∀ [Fintype (GaloisField 3 (s * r))] [CharP (GaloisField 3 (s * r)) 3],
          let E := GaloisField 3 (s * r)
          ∀ (ι_FE_alg : F →ₐ[ZMod 3] E)
            [Fintype (SplitBoxGroupE F E ι_F M ell)]
            (c_h : SplitBoxGroupE F E ι_F M ell),
            let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE_alg.toRingHom
            ((((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
              (fun p => langGroupHom 3 s ι_F M ell p.2 =
                localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card : ℝ) ≤
              (Fintype.card E : ℝ) + A * (Real.sqrt 3) ^ (s * r)) :
    FullBoxMomentsF3 := by
  apply fullBoxMomentsF3_of_label_counts
  intro M hM ell χ hχ
  let s := splitStride M
  let F := GaloisField 3 s
  let ι_F : ZMod 3 →+* F := algebraMap (ZMod 3) F
  letI : Fintype F := Fintype.ofFinite _
  obtain ⟨weight, hs, _, hH_pos, hw_sum, hw_norm, hdict⟩ :=
    wild_split_crt_dictionary M hM ell χ hχ
  obtain ⟨N, A, hA, hbound⟩ := hlang M hM ell
  refine ⟨s, max N 1, M.natDegree, A, hs, hA, ?_⟩
  intro r hr
  have hrN : N ≤ r := le_trans (le_max_left N 1) hr
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hr)
  let E := GaloisField 3 (s * r)
  letI : Fintype E := Fintype.ofFinite _
  haveI : CharP E 3 := charP_of_zmod3_alg E
  obtain ⟨ι_FE_alg, label, hbad_card, hbad_zero, hgood_eq, hfibre_eq⟩ :=
    hdict r hr_pos
  letI : Fintype (SplitBoxGroup F ι_F M ell) := splitBoxGroupFintype F ι_F M ell
  letI : Fintype (SplitBoxGroupE F E ι_F M ell) := splitBoxGroupEFintype F E ι_F M ell
  let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE_alg.toRingHom
  refine ⟨SplitBoxGroup F ι_F M ell,
    splitBoxGroupFintype F ι_F M ell, bad, label, weight, hH_pos, hw_sum, hw_norm,
    hbad_card, hbad_zero, hgood_eq, ?_⟩
  intro h
  obtain ⟨c_h, hcard_lang⟩ := hfibre_eq h
  have hcast :
      (Fintype.card (SplitBoxGroup F ι_F M ell) : ℝ) *
      (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) =
      ((((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupE F E ι_F M ell))).filter
        (fun p => langGroupHom 3 s ι_F M ell p.2 =
          localTuple ι_F ι_FE_alg.toRingHom M ell p.1 * c_h⁻¹)).card : ℝ) := by
    exact_mod_cast hcard_lang
  have hgoal_ours :
      (Fintype.card (SplitBoxGroup F ι_F M ell) : ℝ) *
      (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) ≤
      (Fintype.card E : ℝ) + A * (Real.sqrt 3) ^ (s * r) := by
    rw [hcast]
    exact hbound r hrN hr_pos ι_FE_alg c_h
  have hle_of_eq : ∀ {a b c d : ℝ}, a = c → b = d → c ≤ d → a ≤ b := fun hac hbd hcd => by
    rwa [hac, hbd]
  refine hle_of_eq
    (congrArg (fun k : ℕ => (Fintype.card (SplitBoxGroup F ι_F M ell) : ℝ) * (k : ℝ))
      (congrArg Finset.card (by ext x; simp)))
    (congrArg (fun k : ℕ => (k : ℝ) + A * (Real.sqrt 3) ^ (s * r))
      (Fintype.card_congr (Equiv.refl E)))
    hgoal_ours

end
end HayesCharacters.LangFiberCorrespondence

#print axioms HayesCharacters.LangFiberCorrespondence.topNormHom_topClass
#print axioms HayesCharacters.LangFiberCorrespondence.monic_map_splits_prod
#print axioms HayesCharacters.LangFiberCorrespondence.fullBoxNormHom_surjective
#print axioms HayesCharacters.LangFiberCorrespondence.range_langGroupHom_eq_ker_relNormHom
#print axioms HayesCharacters.LangFiberCorrespondence.wild_split_crt_dictionary
#print axioms HayesCharacters.LangFiberCorrespondence.fullBoxMomentsF3_of_split_lang_counts
