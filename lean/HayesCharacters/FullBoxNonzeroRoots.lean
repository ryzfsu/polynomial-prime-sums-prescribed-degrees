/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxDegree
public import HayesCharacters.BoxEuler

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters
private theorem poly_inverse_roots (p : Polynomial ℂ) (h0 : p.coeff 0 = 1) :
    ∃ xs : List ℂ, xs.length = p.natDegree ∧ (∀ z ∈ xs, z ≠ 0) ∧ p = inverseRootPolynomial xs := by
  classical
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hsplit : p.Splits := IsAlgClosed.splits p
  let rs := p.roots.toList
  have he : p = C p.leadingCoeff * (rs.map (fun x => X - C x)).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    have hcoerce : ((rs.map (fun x => X - C x) : List (Polynomial ℂ)) :
        Multiset (Polynomial ℂ)) = p.roots.map (fun x => X - C x) := by
      conv_rhs => rw [← Multiset.coe_toList p.roots]
      rfl
    rw [← hcoerce, Multiset.prod_coe]
  have hnz : ∀ r ∈ rs, r ≠ 0 := by
    intro r hr hz
    subst r
    have hh := (mem_roots hp).mp (by simpa [rs] using hr)
    simp [IsRoot, ← coeff_zero_eq_eval_zero, h0] at hh
  have hfac : ∀ r ∈ rs, X - C r = C (-r) * (1 - C (r⁻¹) * X) := by
    intro r hr
    have hh : (-r) * r⁻¹ = (-1 : ℂ) := by simp [hnz r hr]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hh]
    simp only [map_neg, map_one]
    ring
  refine ⟨rs.map Inv.inv, ?_, ?_, ?_⟩
  · simpa [rs] using hsplit.natDegree_eq_card_roots.symm
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    exact inv_ne_zero (hnz r hr)
  ·
    let c := p.leadingCoeff * (rs.map (fun r => -r)).prod
    have hscaled : p = C c * inverseRootPolynomial (rs.map Inv.inv) := by
      rw [he]
      unfold c inverseRootPolynomial
      rw [List.map_map]
      have hmap := List.map_congr_left (l := rs) hfac
      rw [hmap, List.prod_map_mul, ← mul_assoc]
      congr 1
      rw [map_mul, map_list_prod, List.map_map]
      rfl
    have heval' (xs : List ℂ) : (inverseRootPolynomial xs).eval 0 = 1 := by
      induction xs with
      | nil => simp [inverseRootPolynomial]
      | cons a xs ih =>
        change eval 0 ((1 - C a * X) * inverseRootPolynomial xs) = 1
        simp [ih]
    have heval := heval' (rs.map Inv.inv)
    have hc := congrArg (eval 0) hscaled
    simp only [eval_mul, eval_C, heval, mul_one, ← coeff_zero_eq_eval_zero, h0] at hc
    simpa [← hc] using hscaled

end HayesCharacters

namespace HayesCharacters.MomentBounds

theorem fullBox_nonzero_inverse_roots_with_length {K : Type*} [Field K] [Fintype K]
    {M : Poly K} (hM : M.Monic) {ell : ℕ} (χ : FullBoxChar K M ell) (hχ : χ ≠ 1) :
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell - 1 ∧ (∀ z ∈ roots, z ≠ 0) ∧ ∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics K n, fullBoxValue K χ P := by
  classical
  let a (n : ℕ) := ∑ P ∈ monics K n, fullBoxValue K χ P
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (M.natDegree + ell), monomial i (a i)
  have hp (n : ℕ) : p.coeff n = a n := by
    change (∑ i ∈ Finset.range (M.natDegree + ell), monomial i (a i)).coeff n = a n
    rw [finsetSum_coeff]
    by_cases hn : n < M.natDegree + ell
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        simp [coeff_monomial, hi]
      · exact fun h => (h (Finset.mem_range.mpr hn)).elim
    · rw [show a n = 0 from fullBox_coeff_eq_zero hM (Nat.le_of_not_lt hn) χ hχ]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ n := fun he => hn (he ▸ Finset.mem_range.mp hi)
      simp [coeff_monomial, hne]
  have h0 : p.coeff 0 = 1 := by
    rw [hp]
    change ArithmeticEuler.monicCoeff (fullBoxValue K χ) 0 = 1
    have h := ArithmeticEuler.monicSeries_const (fullBoxValue K χ)
    change ArithmeticEuler.monicCoeff (fullBoxValue K χ) 0 = _ at h
    rw [h, fullBoxValue_one]
  have hdegree : p.natDegree ≤ M.natDegree + ell - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi; omega)
  obtain ⟨roots, hlength, hnonzero, hr⟩ := poly_inverse_roots p h0
  exact ⟨roots, hlength.trans_le hdegree, hnonzero, fun n => hr ▸ hp n⟩

end HayesCharacters.MomentBounds

#print axioms HayesCharacters.MomentBounds.fullBox_nonzero_inverse_roots_with_length
