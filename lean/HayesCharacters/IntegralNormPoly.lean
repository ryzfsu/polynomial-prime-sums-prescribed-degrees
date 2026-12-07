/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # IntegralNormPoly -/

@[expose] public section

open Module Polynomial
open scoped BigOperators

namespace HayesCharacters.TowerPointBound

noncomputable section
open Classical

/-! ### 1. Elementary integral closure of `k[X]` in `FractionRing k[X]` -/

private theorem exists_irreducible_dvd_aux {k : Type*} [Field k] :
    ∀ (n : ℕ) (Q : k[X]), 0 < Q.natDegree → Q.natDegree ≤ n →
      ∃ π : k[X], Irreducible π ∧ π ∣ Q
  | 0, _, hpos, hle => by omega
  | n + 1, Q, hpos, hle => by
      have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hpos
      by_cases hirr : Irreducible Q
      · exact ⟨Q, hirr, dvd_refl Q⟩
      · have hnotU : ¬ IsUnit Q := fun hu => by
          obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp hu
          have hUne : U ≠ 0 := fun h0 => one_ne_zero (by rw [← hU, h0, mul_zero])
          have hsum : Q.natDegree + U.natDegree = 0 := by
            rw [← Polynomial.natDegree_mul hQne hUne, hU, Polynomial.natDegree_one]
          omega
        have hfac : ∃ A B : k[X], Q = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          by_contra hall
          apply hirr
          refine ⟨hnotU, fun A B hAB => ?_⟩
          by_contra hnot
          exact hall ⟨A, B, hAB, fun hA => hnot (Or.inl hA), fun hB => hnot (Or.inr hB)⟩
        obtain ⟨A, B, rfl, hAnU, hBnU⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hQne (by simp [h0])
        have hBne : B ≠ 0 := fun h0 => hQne (by simp [h0])
        have hApos : 0 < A.natDegree := by
          by_contra h0
          have hd0 : A.natDegree = 0 := by omega
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
          have hc : c ≠ 0 := fun h => hAne (by simp [h])
          exact hAnU (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hBpos : 0 < B.natDegree := by
          by_contra h0
          have hd0 : B.natDegree = 0 := by omega
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
          have hc : c ≠ 0 := fun h => hBne (by simp [h])
          exact hBnU (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hdeg_add : (A * B).natDegree = A.natDegree + B.natDegree :=
          Polynomial.natDegree_mul hAne hBne
        obtain ⟨π, hπ_irr, hπ_dvd⟩ := exists_irreducible_dvd_aux n A hApos (by omega)
        exact ⟨π, hπ_irr, dvd_mul_of_dvd_left hπ_dvd B⟩

private theorem poly_dvd_of_isIntegral_div_aux {k : Type*} [Field k] :
    ∀ (n : ℕ) (P Q : k[X]), Q ≠ 0 → Q.natDegree ≤ n →
      IsIntegral k[X] (algebraMap k[X] (FractionRing k[X]) P /
        algebraMap k[X] (FractionRing k[X]) Q) →
      Q ∣ P
  | n, P, Q, hQ, hdeg, hint => by
      by_cases hQdeg : Q.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hQdeg
        have hc : c ≠ 0 := fun h0 => hQ (by simp [h0])
        exact ⟨C c⁻¹ * P, by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]⟩
      · have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQdeg
        obtain ⟨π, hπ_irr, hπ_dvd_Q⟩ := exists_irreducible_dvd_aux Q.natDegree Q hQpos le_rfl
        have hπ_pos : 0 < π.natDegree := by
          by_contra h0
          have hd0 : π.natDegree = 0 := by omega
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
          have hc : c ≠ 0 := fun h => hπ_irr.ne_zero (by simp [h])
          exact hπ_irr.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        by_cases hπP : π ∣ P
        · obtain ⟨P', rfl⟩ := hπP
          obtain ⟨Q', rfl⟩ := hπ_dvd_Q
          have hQ'_ne : Q' ≠ 0 := fun h0 => hQ (by rw [h0, mul_zero])
          have hQ'_deg : Q'.natDegree < (π * Q').natDegree := by
            rw [Polynomial.natDegree_mul hπ_irr.ne_zero hQ'_ne]; omega
          have hn_pred : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          obtain ⟨m, rfl⟩ := hn_pred
          have hπ_map_ne : algebraMap k[X] (FractionRing k[X]) π ≠ 0 := fun h0 =>
            hπ_irr.ne_zero (IsFractionRing.injective k[X] (FractionRing k[X])
              (h0.trans (map_zero _).symm))
          have hdiv_eq :
              algebraMap k[X] (FractionRing k[X]) (π * P') /
                algebraMap k[X] (FractionRing k[X]) (π * Q') =
              algebraMap k[X] (FractionRing k[X]) P' /
                algebraMap k[X] (FractionRing k[X]) Q' := by
            rw [map_mul, map_mul, mul_div_mul_left _ _ hπ_map_ne]
          rw [hdiv_eq] at hint
          have hdvd' := poly_dvd_of_isIntegral_div_aux m P' Q' hQ'_ne (by omega) hint
          exact mul_dvd_mul_left π hdvd'
        · exfalso
          obtain ⟨f, hf_mon, hf_eval⟩ := hint
          let d := f.natDegree
          let K := FractionRing k[X]
          let ι := algebraMap k[X] K
          have hQ_map_ne : ι Q ≠ 0 := fun h0 =>
            hQ (IsFractionRing.injective k[X] K (h0.trans (map_zero _).symm))
          have hmul_zero : (ι Q) ^ d * Polynomial.eval₂ ι (ι P / ι Q) f = 0 := by
            rw [hf_eval, mul_zero]
          have hsum_eq :
              (ι Q) ^ d * Polynomial.eval₂ ι (ι P / ι Q) f =
                ι (P ^ d + ∑ i ∈ Finset.range d, f.coeff i * P ^ i * Q ^ (d - i)) := by
            rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
              map_add, map_pow, map_sum, add_comm]
            congr 1
            · have hlc : f.coeff d = 1 := hf_mon.leadingCoeff
              rw [hlc, map_one, one_mul, div_pow, mul_div_cancel₀ _ (pow_ne_zero d hQ_map_ne)]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hilt : i < d := Finset.mem_range.mp hi
              rw [map_mul, map_mul, map_pow, map_pow, div_pow]
              have hqpow : ι Q ^ d = ι Q ^ (d - i) * ι Q ^ i := by
                rw [← pow_add, Nat.sub_add_cancel hilt.le]
              rw [hqpow]
              have hqi_ne : ι Q ^ i ≠ 0 := pow_ne_zero i hQ_map_ne
              calc
                ι Q ^ (d - i) * ι Q ^ i * (ι (f.coeff i) * (ι P ^ i / ι Q ^ i))
                  = ι (f.coeff i) * ι P ^ i * ι Q ^ (d - i) * (ι Q ^ i / ι Q ^ i) := by ring
                _ = ι (f.coeff i) * ι P ^ i * ι Q ^ (d - i) := by rw [div_self hqi_ne, mul_one]
          rw [hsum_eq] at hmul_zero
          have hpoly0 : P ^ d + ∑ i ∈ Finset.range d, f.coeff i * P ^ i * Q ^ (d - i) = 0 :=
            IsFractionRing.injective k[X] K (hmul_zero.trans (map_zero ι).symm)
          have hQ_dvd_sum : Q ∣ ∑ i ∈ Finset.range d, f.coeff i * P ^ i * Q ^ (d - i) := by
            apply Finset.dvd_sum
            intro i hi
            have hilt : i < d := Finset.mem_range.mp hi
            exact dvd_mul_of_dvd_right (dvd_pow_self Q (by omega)) _
          have hπ_dvd_Pd : π ∣ P ^ d := by
            have h1 : P ^ d = -(∑ i ∈ Finset.range d, f.coeff i * P ^ i * Q ^ (d - i)) :=
              eq_neg_of_add_eq_zero_left hpoly0
            rw [h1]
            exact dvd_neg.mpr (hπ_dvd_Q.trans hQ_dvd_sum)
          have hcop : IsCoprime π P := (hπ_irr.isCoprime_or_dvd P).resolve_right hπP
          have hcop_pow : IsCoprime π (P ^ d) := hcop.pow_right
          obtain ⟨a, b, hab⟩ := hcop_pow
          obtain ⟨c, hc⟩ := hπ_dvd_Pd
          exact hπ_irr.not_isUnit (isUnit_iff_dvd_one.mpr ⟨a + b * c, by rw [← hab, hc]; ring⟩)

/-- Elementary integral closure of `k[X]` in `FractionRing k[X]`:
if `z : FractionRing k[X]` is integral over `k[X]`, then `z ∈ Set.range (algebraMap k[X] _)`. -/
theorem poly_integrally_closed {k : Type*} [Field k] (z : FractionRing k[X])
    (hz : IsIntegral k[X] z) :
    ∃ p : k[X], algebraMap k[X] (FractionRing k[X]) p = z := by
  obtain ⟨⟨P, Q⟩, hQ⟩ := IsLocalization.surj (nonZeroDivisors k[X]) z
  have hQ_ne : (Q : k[X]) ≠ 0 := nonZeroDivisors.ne_zero Q.property
  have hz_eq : z = algebraMap k[X] (FractionRing k[X]) P /
      algebraMap k[X] (FractionRing k[X]) (Q : k[X]) := by
    have hQm_ne : algebraMap k[X] (FractionRing k[X]) (Q : k[X]) ≠ 0 := fun h0 =>
      hQ_ne (IsFractionRing.injective k[X] (FractionRing k[X]) (h0.trans (map_zero _).symm))
    exact eq_div_of_mul_eq hQm_ne hQ
  rw [hz_eq] at hz
  obtain ⟨R, hR⟩ := poly_dvd_of_isIntegral_div_aux (Q : k[X]).natDegree P (Q : k[X]) hQ_ne le_rfl hz
  refine ⟨R, ?_⟩
  rw [hz_eq, hR, map_mul]
  have hQm_ne : algebraMap k[X] (FractionRing k[X]) (Q : k[X]) ≠ 0 := fun h0 =>
    hQ_ne (IsFractionRing.injective k[X] (FractionRing k[X]) (h0.trans (map_zero _).symm))
  rw [mul_div_cancel_left₀ _ hQm_ne]

/-! ### 2. Eigenvalue integrality for matrix determinants -/

def scalarMatHom (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] :
    R →+* Matrix ι ι R where
  toFun r := Matrix.diagonal (fun _ => r)
  map_one' := by
    apply Matrix.ext; intro i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' a b := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · rw [ite_eq_right hij, Finset.sum_eq_zero]
      intro r _
      by_cases hir : i = r
      · subst hir; simp [hij]
      · simp [hir]
  map_zero' := by
    apply Matrix.ext; intro i j
    simp [Matrix.diagonal_apply]
  map_add' a b := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, hij]

private def matMapRingHom (ι : Type*) [Fintype ι] [DecidableEq ι] {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) : Matrix ι ι R →+* Matrix ι ι S where
  toFun M := M.map f
  map_one' := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.map_apply, Matrix.one_apply]
    · simp [Matrix.map_apply, Matrix.one_apply, hij]
  map_mul' A B := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by
    apply Matrix.ext; intro i j; simp [Matrix.map_apply]
  map_add' A B := by
    apply Matrix.ext; intro i j; simp [Matrix.map_apply, map_add]

private def charPolyMat {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) : Matrix ι ι L[X] :=
  Matrix.diagonal (fun _ : ι => (X : L[X])) - M.map C

private def charPolyElem {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) : L[X] :=
  (charPolyMat M).det

private theorem charPolyElem_eval {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (x : L) :
    (charPolyElem M).eval x = (Matrix.diagonal (fun _ : ι => x) - M).det := by
  unfold charPolyElem
  have hd := RingHom.map_det (Polynomial.evalRingHom x) (charPolyMat M)
  change (charPolyMat M).det.eval x = ((charPolyMat M).map (Polynomial.evalRingHom x)).det at hd
  rw [hd]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, charPolyMat, Matrix.sub_apply, Matrix.diagonal_apply, map_sub]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem charPolyElem_eval_zero {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) :
    (charPolyElem M).eval 0 = (-1 : L) ^ Fintype.card ι * M.det := by
  rw [charPolyElem_eval]
  have hneg : Matrix.diagonal (fun _ : ι => (0 : L)) - M = (-1 : L) • M := by
    apply Matrix.ext; intro i j
    simp [Matrix.diagonal_apply]
  rw [hneg, Matrix.det_smul]

private theorem charPolyElem_monic_and_deg {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) :
    (charPolyElem M).Monic ∧ (charPolyElem M).natDegree = Fintype.card ι := by
  unfold charPolyElem
  rw [Matrix.det_apply]
  have hdiag : (∏ i : ι, charPolyMat M ((1 : Equiv.Perm ι) i) i) = ∏ i : ι, (X - C (M i i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [charPolyMat, Matrix.diagonal_apply]
  have hmain_mon : (∏ i : ι, (X - C (M i i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hmain_deg : (∏ i : ι, (X - C (M i i))).natDegree = Fintype.card ι := by
    have haux : ∀ S : Finset ι, (∏ i ∈ S, (X - C (M i i))).natDegree = S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hmt : (∏ i ∈ t, (X - C (M i i))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
            Polynomial.natDegree_X_sub_C, ih, add_comm]
    simpa using haux Finset.univ
  have hsplit :
      (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i) =
        (∏ i : ι, (X - C (M i i))) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
          Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
    rw [map_one, one_smul, hdiag]
  rw [hsplit]
  set rest := ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
    Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i
  by_cases hrest0 : rest = 0
  · rw [hrest0, add_zero]; exact ⟨hmain_mon, hmain_deg⟩
  · have hrest_lt : rest.natDegree < Fintype.card ι := by
      have hterm_lt : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
          (Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i).natDegree < Fintype.card ι := by
        intro σ hσ
        have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
        have hex : ∃ i₀ : ι, σ i₀ ≠ i₀ := by
          by_contra hall
          apply hσ_ne
          ext i
          by_contra hne
          exact hall ⟨i, hne⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have hsign_deg : (Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i).natDegree =
            (∏ i : ι, charPolyMat M (σ i) i).natDegree := by
          rw [Units.smul_def]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
          · rw [h1, Units.val_one]; simp
          · rw [h1, Units.val_neg, Units.val_one]; simp [Polynomial.natDegree_neg]
        rw [hsign_deg]
        have hprod_le : (∏ i : ι, charPolyMat M (σ i) i).natDegree ≤
            ∑ i : ι, (charPolyMat M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
        have hi0_deg : (charPolyMat M (σ i₀) i₀).natDegree = 0 := by
          have hval : charPolyMat M (σ i₀) i₀ = -C (M (σ i₀) i₀) := by
            simp [charPolyMat, Matrix.diagonal_apply, hi₀]
          rw [hval, Polynomial.natDegree_neg, Polynomial.natDegree_C]
        have hle1 : ∀ i : ι, (charPolyMat M (σ i) i).natDegree ≤ 1 := fun i => by
          by_cases hi : σ i = i
          · have hval : charPolyMat M (σ i) i = X - C (M i i) := by
              simp [charPolyMat, Matrix.diagonal_apply, hi]
            rw [hval, Polynomial.natDegree_X_sub_C]
          · have hval : charPolyMat M (σ i) i = -C (M (σ i) i) := by
              simp [charPolyMat, Matrix.diagonal_apply, hi]
            rw [hval, Polynomial.natDegree_neg, Polynomial.natDegree_C]; omega
        have hsum_lt : (∑ i : ι, (charPolyMat M (σ i) i).natDegree) < Fintype.card ι := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi0_deg, zero_add]
          calc
            (∑ i ∈ Finset.univ.erase i₀, (charPolyMat M (σ i) i).natDegree)
              ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ => hle1 i
            _ = (Finset.univ.erase i₀).card := by simp
            _ = Fintype.card ι - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
            _ < Fintype.card ι := by
                have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
                omega
        exact lt_of_le_of_lt hprod_le hsum_lt
      have haux : ∀ S : Finset (Equiv.Perm ι),
          (∀ σ ∈ S, (Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i).natDegree < Fintype.card ι) →
          (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i).natDegree < Fintype.card ι ∨
            (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : ι, charPolyMat M (σ i) i) = 0 := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact Or.inr (by simp)
        | insert a t ha ih =>
            left
            rw [Finset.sum_insert ha]
            have ha_lt := hS a (Finset.mem_insert_self a t)
            rcases ih fun σ hσ => hS σ (Finset.mem_insert_of_mem hσ) with ht_lt | ht0
            · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha_lt ht_lt)
            · rw [ht0, add_zero]; exact ha_lt
      exact (haux _ hterm_lt).resolve_right hrest0
    have hadd_deg : ((∏ i : ι, (X - C (M i i))) + rest).natDegree = Fintype.card ι := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact hrest_lt),
        hmain_deg]
    have hadd_mon : ((∏ i : ι, (X - C (M i i))) + rest).Monic := by
      change ((∏ i : ι, (X - C (M i i))) + rest).coeff
        ((∏ i : ι, (X - C (M i i))) + rest).natDegree = 1
      rw [hadd_deg, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hrest_lt,
        add_zero, ← hmain_deg]
      exact hmain_mon.leadingCoeff
    exact ⟨hadd_mon, hadd_deg⟩

private theorem monic_splits_over_algClosed {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ (d : ℕ) (Q : L[X]), Q.Monic → Q.natDegree = d →
      ∃ Lr : Multiset L, Lr.card = d ∧ Q = (Lr.map (fun r => X - C r)).prod
  | 0, Q, hQmon, hQdeg =>
      ⟨0, rfl, by rw [Multiset.map_zero, Multiset.prod_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hQmon hQdeg⟩
  | d + 1, Q, hQmon, hQdeg => by
      have hdeg_ne : Q.degree ≠ 0 := by
        intro h0
        have h1 : (Q.degree : WithBot ℕ) = (1 : L[X]).degree := by rw [h0, Polynomial.degree_one]
        rw [Polynomial.degree_eq_natDegree hQmon.ne_zero, Polynomial.degree_eq_natDegree one_ne_zero,
          Polynomial.natDegree_one, hQdeg] at h1
        have h2 : d + 1 = 0 := WithBot.coe_injective h1
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hdeg_ne
      obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hQ'_mon : Q'.Monic := by
        have hlc : (X - C r).leadingCoeff * Q'.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hQ', hQmon.leadingCoeff]
        rw [(Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hlc
        exact hlc
      have hQ'_deg : Q'.natDegree = d := by
        have h1 : Q.natDegree = (X - C r).natDegree + Q'.natDegree := by
          rw [hQ', Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQ'_mon.ne_zero]
        rw [hQdeg, Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨Lr', hcard', hprod'⟩ := monic_splits_over_algClosed d Q' hQ'_mon hQ'_deg
      refine ⟨r ::ₘ Lr', by simp [hcard'], ?_⟩
      rw [hQ', hprod', Multiset.map_cons, Multiset.prod_cons]

private theorem exists_eigenvector_of_det_zero {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (x : L) (hdet : (Matrix.diagonal (fun _ : ι => x) - M).det = 0) :
    ∃ v : ι → L, v ≠ 0 ∧ M.mulVec v = x • v := by
  let A : Matrix ι ι L := Matrix.diagonal (fun _ : ι => x) - M
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin A) := by
    intro hinj
    have hsurj : Function.Surjective (Matrix.mulVecLin A) :=
      LinearMap.injective_iff_surjective.mp hinj
    have hcol : ∀ j : ι, ∃ v : ι → L, A.mulVec v = Pi.single j 1 := fun j => hsurj (Pi.single j 1)
    let N : Matrix ι ι L := Matrix.of fun i j => Classical.choose (hcol j) i
    have hAN : A * N = 1 := by
      apply Matrix.ext; intro i j
      have hmul : (A * N) i j = A.mulVec (Classical.choose (hcol j)) i := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
      rw [hmul, Classical.choose_spec (hcol j), Pi.single_apply, Matrix.one_apply]
    have h1 : A.det * N.det = 1 := by rw [← Matrix.det_mul, hAN, Matrix.det_one]
    rw [hdet, zero_mul] at h1
    exact zero_ne_one h1
  have hker : ∃ v : ι → L, v ≠ 0 ∧ A.mulVec v = 0 := by
    by_contra hall
    apply hnot_inj
    intro v₁ v₂ hEq
    have h0 : A.mulVec (v₁ - v₂) = 0 := by
      change A.mulVec v₁ = A.mulVec v₂ at hEq
      rw [Matrix.mulVec_sub, hEq, sub_self]
    by_contra hne
    exact hall ⟨v₁ - v₂, sub_ne_zero.mpr hne, h0⟩
  obtain ⟨v, hv_ne, hv0⟩ := hker
  refine ⟨v, hv_ne, ?_⟩
  funext i
  have hi := congrFun hv0 i
  change (∑ j : ι, (Matrix.diagonal (fun _ : ι => x) i j - M i j) * v j) = 0 at hi
  have hsplit : (∑ j : ι, (Matrix.diagonal (fun _ : ι => x) i j - M i j) * v j) =
      x * v i - M.mulVec v i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsplit] at hi
  exact (sub_eq_zero.mp hi).symm

private theorem mulVec_eval₂_of_eigenvector {B L ι : Type*} [CommRing B] [Field L]
    [Fintype ι] [DecidableEq ι] (ψ : B →+* L) (M : Matrix ι ι L) (x : L) (v : ι → L)
    (hv : M.mulVec v = x • v) (f : B[X]) :
    (Polynomial.eval₂ ((scalarMatHom ι).comp ψ) M f).mulVec v =
      Polynomial.eval₂ ψ x f • v := by
  have hone : (1 : Matrix ι ι L).mulVec v = v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hsmul : ∀ (c : L), M.mulVec (c • v) = c • M.mulVec v := fun c => by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hadd : ∀ (A B : Matrix ι ι L), (A + B).mulVec v = A.mulVec v + B.mulVec v := fun A B => by
    funext i
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  have hpow : ∀ n : ℕ, (M ^ n).mulVec v = x ^ n • v := fun n => by
    induction n with
    | zero => simpa using hone
    | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hsmul, hv, smul_smul, ← pow_succ]
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, hadd, ihp, ihq, add_smul]
  | monomial n b =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, ← Matrix.mulVec_mulVec, hpow n]
      change (Matrix.diagonal (fun _ : ι => ψ b)).mulVec (x ^ n • v) = (ψ b * x ^ n) • v
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [mul_assoc]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- **Eigenvalue integrality theorem for matrix determinants**:
if a matrix `M : Matrix ι ι K` over a field `K` is annihilated by a monic polynomial `f : B[X]`,
then `IsIntegral B M.det`. -/
theorem matrix_det_isIntegral_of_poly_zero {B K ι : Type*} [CommRing B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (f : B[X]) (hf : f.Monic)
    (hMf : Polynomial.eval₂ ((scalarMatHom ι).comp (algebraMap B K)) M f = 0) :
    IsIntegral B M.det := by
  let L := AlgebraicClosure K
  let ι_KL : K →+* L := algebraMap K L
  let M_L : Matrix ι ι L := M.map ι_KL
  have hML_f : Polynomial.eval₂ ((scalarMatHom ι).comp (algebraMap B L)) M_L f = 0 := by
    let mapM : Matrix ι ι K →+* Matrix ι ι L := matMapRingHom ι ι_KL
    have hcomp : mapM.comp ((scalarMatHom ι).comp (algebraMap B K)) =
        (scalarMatHom ι).comp (algebraMap B L) := by
      apply RingHom.ext; intro b
      apply Matrix.ext; intro i j
      simp only [RingHom.comp_apply, mapM, matMapRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.map_apply, scalarMatHom, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_eq_left rfl, ι_KL]
        exact (IsScalarTower.algebraMap_apply B K L b).symm
      · simp [hij]
    have h1 := congrArg mapM hMf
    rw [map_zero, Polynomial.hom_eval₂, hcomp] at h1
    exact h1
  obtain ⟨hmon, hdeg⟩ := charPolyElem_monic_and_deg M_L
  obtain ⟨Lr, hcard, hprod⟩ := monic_splits_over_algClosed (Fintype.card ι) (charPolyElem M_L) hmon hdeg
  have hdet_eq : M_L.det = Lr.prod := by
    have h0 := congrArg (fun p : L[X] => p.eval 0) hprod
    rw [charPolyElem_eval_zero] at h0
    have hrhs : ((Lr.map (fun r => (X - C r : L[X]))).prod).eval 0 = (-1 : L) ^ Lr.card * Lr.prod := by
      clear h0 hprod hcard
      induction Lr using Multiset.induction_on with
      | empty => simp
      | cons r t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
            ih, Multiset.card_cons, Multiset.prod_cons, pow_succ]
          ring
    rw [hrhs, hcard] at h0
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  have hroot_int : ∀ r ∈ Lr, IsIntegral B r := by
    intro r hr
    have hcp0 : (charPolyElem M_L).eval r = 0 := by
      rw [hprod]
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr
      rw [ht, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, sub_self,
        zero_mul]
    rw [charPolyElem_eval] at hcp0
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_det_zero M_L r hcp0
    have h0 := mulVec_eval₂_of_eigenvector (algebraMap B L) M_L r v hv_eig f
    have h0mv : (0 : Matrix ι ι L).mulVec v = 0 := by
      funext i; simp [Matrix.mulVec, dotProduct]
    rw [hML_f, h0mv] at h0
    have hval0 : Polynomial.eval₂ (algebraMap B L) r f = 0 :=
      (smul_eq_zero.mp h0.symm).resolve_right hv_ne
    exact ⟨f, hf, hval0⟩
  have hprod_int : IsIntegral B Lr.prod := by
    have haux : ∀ S : Multiset L, (∀ r ∈ S, IsIntegral B r) → IsIntegral B S.prod := by
      intro S hS
      induction S using Multiset.induction_on with
      | empty => simp [isIntegral_one]
      | cons r t ih =>
          rw [Multiset.prod_cons]
          exact (hS r (Multiset.mem_cons_self r t)).mul
            (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    exact haux Lr hroot_int
  have hML_det_int : IsIntegral B M_L.det := hdet_eq ▸ hprod_int
  have hML_det_eq : M_L.det = ι_KL M.det := by
    have hd := RingHom.map_det ι_KL M
    change ι_KL M.det = M_L.det at hd
    exact hd.symm
  rw [hML_det_eq] at hML_det_int
  obtain ⟨q, hq_mon, hq_eval⟩ := hML_det_int
  refine ⟨q, hq_mon, ?_⟩
  apply ι_KL.injective
  rw [map_zero, Polynomial.hom_eval₂]
  have hcomp : ι_KL.comp (algebraMap B K) = algebraMap B L := by
    apply RingHom.ext; intro b; exact (IsScalarTower.algebraMap_apply B K L b).symm
  rwa [hcomp]

/-! ### 3. Integral norm polynomial descent `normPoly` and cleared-basis independence -/

/-- **Integral norm polynomial descent (`exists_unique_normPoly`)**:
given a `k[X]`-algebra `A` embedding injectively into `FractionRing k[X]` and a finite free
`A`-algebra `R` with basis `b : Basis ι A R`, every `g : R` integral over `k[X]` has a unique
polynomial `p : k[X]` with `algebraMap k[X] A p = Algebra.norm A g`. -/
theorem exists_unique_normPoly {k A R ι : Type*} [Field k] [CommRing A] [CommRing R]
    [Algebra k[X] A] [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (g : R) (hg : IsIntegral k[X] g) :
    ∃! p : k[X], algebraMap k[X] A p = Algebra.norm A g := by
  letI : Module.Free A R := Module.Free.of_basis b
  letI : Module.Finite A R := Module.Finite.of_basis b
  obtain ⟨f, hf_mon, hf_eval⟩ := hg
  let K := FractionRing k[X]
  let M : Matrix ι ι K := (Algebra.leftMulMatrix b g).map toFrac.toRingHom
  have hMf : Polynomial.eval₂ ((scalarMatHom ι).comp (algebraMap k[X] K)) M f = 0 := by
    let φ : R →+* Matrix ι ι K :=
      (matMapRingHom ι toFrac.toRingHom).comp (Algebra.leftMulMatrix b).toRingHom
    have hcomp : φ.comp (algebraMap k[X] R) = (scalarMatHom ι).comp (algebraMap k[X] K) := by
      apply RingHom.ext; intro p
      apply Matrix.ext; intro i j
      have hscal : Algebra.leftMulMatrix b (algebraMap k[X] R p) =
          Matrix.diagonal (fun _ : ι => algebraMap k[X] A p) := by
        rw [IsScalarTower.algebraMap_apply k[X] A R]
        apply Matrix.ext; intro r c
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        change b.repr (algebraMap A R (algebraMap k[X] A p) * b c) r =
          Matrix.diagonal (fun _ : ι => algebraMap k[X] A p) r c
        rw [← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
        by_cases hrc : r = c
        · subst hrc; simp
        · simp [hrc, Ne.symm hrc]
      change ((Algebra.leftMulMatrix b (algebraMap k[X] R p)).map toFrac.toRingHom) i j =
        Matrix.diagonal (fun _ : ι => algebraMap k[X] K p) i j
      rw [hscal, Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_eq_left rfl, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        exact toFrac.commutes p
      · simp [hij]
    have h1 := congrArg φ hf_eval
    rw [map_zero, Polynomial.hom_eval₂, hcomp] at h1
    exact h1
  have hM_int : IsIntegral k[X] M.det := matrix_det_isIntegral_of_poly_zero M f hf_mon hMf
  have hM_eq : M.det = toFrac (Algebra.norm A g) := by
    rw [Algebra.norm_eq_matrix_det b g]
    have hd := RingHom.map_det toFrac.toRingHom (Algebra.leftMulMatrix b g)
    change toFrac (Algebra.leftMulMatrix b g).det = M.det at hd
    exact hd.symm
  rw [hM_eq] at hM_int
  obtain ⟨p, hp⟩ := poly_integrally_closed (toFrac (Algebra.norm A g)) hM_int
  refine ⟨p, ?_, ?_⟩
  · apply htf
    rw [toFrac.commutes, hp]
  · intro q hq
    apply IsFractionRing.injective k[X] K
    rw [← toFrac.commutes, hq, ← hp, ← toFrac.commutes]

/-- The descended norm polynomial `normPoly b toFrac g : k[X]` for `IsIntegral k[X] g`. -/
def normPoly {k A R ι : Type*} [Field k] [CommRing A] [CommRing R]
    [Algebra k[X] A] [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (g : R) : k[X] :=
  if hg : IsIntegral k[X] g then
    Classical.choose (exists_unique_normPoly b toFrac htf g hg)
  else 0

theorem algebraMap_normPoly {k A R ι : Type*} [Field k] [CommRing A] [CommRing R]
    [Algebra k[X] A] [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (g : R) (hg : IsIntegral k[X] g) :
    algebraMap k[X] A (normPoly b toFrac htf g) = Algebra.norm A g := by
  unfold normPoly
  rw [dite_eq_left hg]
  exact (Classical.choose_spec (exists_unique_normPoly b toFrac htf g hg)).1

/-- Nonvanishing of `normPoly` for any nonzero integral `g` in a domain `R`. -/
theorem normPoly_ne_zero {k A R ι : Type*} [Field k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k[X] A] [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (g : R) (hg : IsIntegral k[X] g) (hne : g ≠ 0) :
    normPoly b toFrac htf g ≠ 0 := by
  letI : Module.Free A R := Module.Free.of_basis b
  letI : Module.Finite A R := Module.Finite.of_basis b
  intro h0
  have hnorm0 : Algebra.norm A g = 0 := by
    rw [← algebraMap_normPoly b toFrac htf g hg, h0, map_zero]
  let K := FractionRing k[X]
  let M : Matrix ι ι K := (Algebra.leftMulMatrix b g).map toFrac.toRingHom
  have hdet0 : M.det = 0 := by
    have h1 : M.det = toFrac (Algebra.norm A g) := by
      rw [Algebra.norm_eq_matrix_det b g]
      have hd := RingHom.map_det toFrac.toRingHom (Algebra.leftMulMatrix b g)
      change toFrac (Algebra.leftMulMatrix b g).det = M.det at hd
      exact hd.symm
    rw [h1, hnorm0, map_zero]
  have hM0 : (Matrix.diagonal (fun _ : ι => (0 : K)) - M).det = 0 := by
    have hneg : Matrix.diagonal (fun _ : ι => (0 : K)) - M = (-1 : K) • M := by
      apply Matrix.ext; intro i j
      rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · rw [ite_eq_left hij]; ring
      · rw [ite_eq_right hij]; ring
    rw [hneg, Matrix.det_smul, hdet0, mul_zero]
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_det_zero M 0 hM0
  have hMv0 : M.mulVec v = 0 := by
    rw [hv_eig, zero_smul]
  -- Clear denominators of v : ι → FractionRing k[X] by a single nonzero d : k[X]
  have hv_frac : ∀ I : ι, ∃ (n d : k[X]), d ≠ 0 ∧
      v I * algebraMap k[X] K d = algebraMap k[X] K n := fun I => by
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors k[X]) (v I)
    exact ⟨n, d.val, nonZeroDivisors.ne_zero d.property, hd⟩
  let dI : ι → k[X] := fun I => Classical.choose (Classical.choose_spec (hv_frac I))
  have hdI_ne : ∀ I : ι, dI I ≠ 0 := fun I =>
    (Classical.choose_spec (Classical.choose_spec (hv_frac I))).1
  have hdI_eq : ∀ I : ι,
      v I * algebraMap k[X] K (dI I) = algebraMap k[X] K (Classical.choose (hv_frac I)) :=
    fun I => (Classical.choose_spec (Classical.choose_spec (hv_frac I))).2
  let dAll : k[X] := ∏ I : ι, dI I
  have hdAll_ne : dAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ => hdI_ne I
  have hclear : ∀ I : ι, ∃ wI : k[X], algebraMap k[X] K wI = algebraMap k[X] K dAll * v I := fun I => by
    have hdI_dvd : dI I ∣ dAll := Finset.dvd_prod_of_mem dI (Finset.mem_univ I)
    obtain ⟨qI, hqI⟩ := hdI_dvd
    refine ⟨qI * Classical.choose (hv_frac I), ?_⟩
    rw [map_mul, ← hdI_eq I, hqI, map_mul]
    ring
  let w : ι → A := fun I => algebraMap k[X] A (Classical.choose (hclear I))
  have hw_eq : ∀ I : ι, toFrac (w I) = algebraMap k[X] K dAll * v I := fun I => by
    dsimp only [w]; rw [toFrac.commutes]; exact Classical.choose_spec (hclear I)
  have hw_ne : ∃ I : ι, w I ≠ 0 := by
    obtain ⟨I, hI⟩ : ∃ I, v I ≠ 0 := by
      by_contra hall; apply hv_ne; funext I; by_contra h; exact hall ⟨I, h⟩
    refine ⟨I, fun h0 => ?_⟩
    have h1 := hw_eq I
    rw [h0, map_zero] at h1
    have hd_map_ne : algebraMap k[X] K dAll ≠ 0 := fun hz =>
      hdAll_ne (IsFractionRing.injective k[X] K (hz.trans (map_zero _).symm))
    exact mul_ne_zero hd_map_ne hI h1.symm
  let y : R := ∑ I : ι, w I • b I
  have hy_ne : y ≠ 0 := by
    intro hy0
    obtain ⟨I, hI⟩ := hw_ne
    have hcoeff := congrArg (fun z => b.repr z I) hy0
    rw [map_zero, map_sum] at hcoeff
    simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.finsetSum_apply, Finsupp.single_apply] at hcoeff
    have hsingle : (∑ J : ι, if J = I then w J else 0) = w I := by
      rw [Finset.sum_eq_single I]
      · simp
      · intro J _ hJI; simp [hJI]
      · intro hmem; exact absurd (Finset.mem_univ I) hmem
    rw [hsingle] at hcoeff
    exact hI hcoeff
  have hgy0 : g * y = 0 := by
    have hrepr0 : ∀ I : ι, b.repr (g * y) I = 0 := fun I => by
      apply htf
      rw [map_zero]
      have hgy_expand : b.repr (g * y) I = ∑ J : ι, Algebra.leftMulMatrix b g I J * w J := by
        dsimp only [y]
        rw [Finset.mul_sum, map_sum]
        simp only [Algebra.mul_smul_comm, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun J _ => by
          rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
          change w J * b.repr (g * b J) I = b.repr (g * b J) I * w J
          exact mul_comm _ _
      rw [hgy_expand, map_sum]
      have hterm : ∀ J : ι, toFrac (Algebra.leftMulMatrix b g I J * w J) =
          algebraMap k[X] K dAll * (M I J * v J) := fun J => by
        rw [map_mul, hw_eq J]
        change M I J * (algebraMap k[X] K dAll * v J) = _
        ring
      rw [Finset.sum_congr rfl fun J _ => hterm J, ← Finset.mul_sum]
      have hrow0 : (∑ J : ι, M I J * v J) = 0 := by
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hMv0 I
      rw [hrow0, mul_zero]
    rw [← b.sum_repr (g * y)]
    apply Finset.sum_eq_zero
    intro I _
    rw [hrepr0 I, zero_smul]
  exact hne ((mul_eq_zero.mp hgy0).resolve_right hy_ne)

/-- Evaluation compatibility `aeval (Φ (algebraMap k[X] A X)) (normPoly b toFrac htf g) = Φ (Algebra.norm A g)`
for any `k`-algebra homomorphism `Φ : A →ₐ[k] S`. -/
theorem aeval_normPoly_eq_map_norm {k A R S ι : Type*} [Field k] [CommRing A] [CommRing R] [CommRing S]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Algebra k S] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (Φ : A →ₐ[k] S) (g : R) (hg : IsIntegral k[X] g) :
    Polynomial.aeval (Φ (algebraMap k[X] A X)) (normPoly b toFrac htf g) =
      Φ (Algebra.norm A g) := by
  rw [← algebraMap_normPoly b toFrac htf g hg]
  have hcomp : Φ.toRingHom.comp (algebraMap k[X] A) =
      (Polynomial.aeval (Φ (algebraMap k[X] A X))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change Φ (algebraMap k[X] A (C c)) = Polynomial.aeval (Φ (algebraMap k[X] A X)) (C c)
      rw [Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k k[X] A, Φ.commutes]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_X]
  exact (DFunLike.congr_fun hcomp (normPoly b toFrac htf g)).symm

/-- Scaling a free `A`-basis `b : Basis ι A R` by nonzero polynomials `p : ι → k[X]`
produces a `k[X]`-linearly independent family in `R`. -/
theorem clearedBasis_linearIndependent {k A R ι : Type*} [Field k] [CommRing A] [CommRing R]
    [Algebra k[X] A] [Algebra A R] [Algebra k[X] R] [IsScalarTower k[X] A R]
    [Fintype ι] (b : Module.Basis ι A R)
    (toFrac : A →ₐ[k[X]] FractionRing k[X]) (htf : Function.Injective toFrac)
    (p : ι → k[X]) (hp : ∀ I : ι, p I ≠ 0) :
    LinearIndependent k[X] (fun I : ι => algebraMap k[X] R (p I) * b I) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc I
  have hcA : (∑ J : ι, (algebraMap k[X] A (c J * p J)) • b J) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      IsScalarTower.algebraMap_apply k[X] A R (c J),
      IsScalarTower.algebraMap_apply k[X] A R (p J), mul_assoc]
  have hzeroA : algebraMap k[X] A (c I * p I) = 0 := by
    have h1 := congrArg (fun z => b.repr z I) hcA
    rw [map_zero, map_sum] at h1
    simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.finsetSum_apply, Finsupp.single_apply] at h1
    have hsingle : (∑ J : ι, if J = I then algebraMap k[X] A (c J * p J) else 0) =
        algebraMap k[X] A (c I * p I) := by
      rw [Finset.sum_eq_single I]
      · simp
      · intro J _ hJI; simp [hJI]
      · intro hmem; exact absurd (Finset.mem_univ I) hmem
    rwa [hsingle] at h1
  have hmul0 : c I * p I = 0 := by
    apply IsFractionRing.injective k[X] (FractionRing k[X])
    rw [← toFrac.commutes, hzeroA, map_zero, map_zero]
  exact (mul_eq_zero.mp hmul0).resolve_right (hp I)

end
end HayesCharacters.TowerPointBound

#print axioms HayesCharacters.TowerPointBound.poly_integrally_closed
#print axioms HayesCharacters.TowerPointBound.matrix_det_isIntegral_of_poly_zero
#print axioms HayesCharacters.TowerPointBound.exists_unique_normPoly
#print axioms HayesCharacters.TowerPointBound.normPoly_ne_zero
#print axioms HayesCharacters.TowerPointBound.aeval_normPoly_eq_map_norm
#print axioms HayesCharacters.TowerPointBound.clearedBasis_linearIndependent
