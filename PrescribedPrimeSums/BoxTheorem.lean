/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.BoxProjection
public import PrescribedPrimeSums.ResidueClassSmallDegrees

@[expose] public section

open Polynomial

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

private theorem convert_budget {q H c holes : ℝ} {j : ℕ} (hq : 0 < q) (hH : 0 < H)
    (h : holes / H ≤ H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2) :
    holes ≤ 4 * H ^ 2 * c ^ 2 / q ^ j := by
  have hs : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq.le]
  apply (div_le_iff₀ hH).mp at h
  have he : H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2 * H =
      4 * H ^ 2 * c ^ 2 / q ^ j := by
    rw [div_pow, mul_pow, hs]
    field_simp
    <;> ring
  exact h.trans_eq he

abbrev BoxUnitCount (M : HayesCharacters.Poly K) [Fintype (FiniteClass K M)] : ℝ :=
  Fintype.card (FiniteClass K M)

/-- The exact admissible split count for the finite residue. -/
def boxAdmissible (M A : HayesCharacters.Poly K) [Fintype (FiniteClass K M)] : Finset (FiniteClass K M) := by
  classical
  exact Finset.univ.filter (fun u => IsUnit (modResidue K M A - u.toMul.val))

theorem polynomial_sum_in_full_box (M A : HayesCharacters.Poly K) {m n ell : ℕ}
    (hM : M.Monic) (hAm : A.Monic) (hAd : A.natDegree = n)
    (hm : 0 < m) (hd : M.natDegree < m) (hmn : m < n) (hell : ell ≤ n)
    [Fintype (FiniteClass K M)] [Fintype (BoxClass K M ell)]
    (ordinary : WeilDirichletFqT K) (full : FullBoxHayesWeil K)
    (budget :
      4 * BoxUnitCount M ^ 2 * ((M.natDegree : ℝ) + 2)^2 / (Fintype.card K : ℝ)^m +
      4 * (BoxUnitCount M * (Fintype.card K : ℝ)^ell) ^ 2 *
        (((M.natDegree + ell : ℕ) : ℝ) + 2)^2 / (Fintype.card K : ℝ)^n <
      (boxAdmissible M A).card) : BoxWitness K m n ell M A := by
  classical
  let q : ℝ := Fintype.card K
  let H : ℝ := BoxUnitCount M
  let H' : ℝ := Fintype.card (BoxClass K M ell)
  have hq : 0 < q := by dsimp [q]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hH' : 0 < H' := by dsimp [H']; positivity
  have hnhd : M.natDegree < n := hd.trans hmn
  have hn : 0 < n := hm.trans hmn
  have hprod : H' = H * q^ell := by
    letI : Finite (FiniteClass K M × Top K ell) :=
      Finite.of_equiv (BoxClass K M ell) (Equiv.refl _)
    letI : Finite (Top K ell) := Finite.of_injective
      (fun x : Top K ell => (0, x) : Top K ell → FiniteClass K M × Top K ell)
      (fun _ _ h => congrArg Prod.snd h)
    letI : Fintype (Top K ell) := Fintype.ofFinite _
    have he : BoxClass K M ell ≃ FiniteClass K M × Top K ell := Equiv.refl _
    dsimp [H', H, q]
    rw [Fintype.card_congr he, Fintype.card_prod, Nat.cast_mul,
      ← Nat.card_eq_fintype_card (α := Top K ell), top_card, Nat.cast_pow]
  have hshort := finite_holes_fraction K M hM m hd
    (L := q^m / 2) (B := ((M.natDegree : ℝ) + 2) * Real.sqrt q ^ m)
    (by positivity) (by positivity)
    (PrescribedPrimeSums.ArithmeticEuler.half_pow_le_degree_mul_primes_card m hm)
    (weighted_dirichletPrime_bound_of_weil ordinary hM hm)
  have hlong := box_holes_fraction K M ell n hM hnhd
    (L := q^n / 2) (B := (((M.natDegree + ell : ℕ) : ℝ) + 2) * Real.sqrt q ^ n)
    (by positivity) (by positivity)
    (PrescribedPrimeSums.ArithmeticEuler.half_pow_le_degree_mul_primes_card n hn)
    (weighted_fullBoxPrime_bound full hM hn)
  have hshort' := convert_budget hq hH hshort
  have hlong' := convert_budget hq hH' hlong
  rw [hprod] at hlong'
  let D := boxAdmissible M A
  let S := Finset.univ.filter (fun u : FiniteClass K M => finitePrimeCount K M m u = 0)
  let T := Finset.univ.filter (fun u : BoxClass K M ell => fullBoxPrimeCount K M ell n u = 0)
  have hbudget : S.card + T.card < D.card := by
    exact_mod_cast (show (S.card : ℝ) + (T.card : ℝ) < (D.card : ℝ) from
      (add_le_add hshort' hlong').trans_lt budget)
  apply box_of_few_holes K m n ell M A hmn hell hAm hAd D S T
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u hu
    have hcnt : finitePrimeCount K M m u ≠ 0 := by
      intro hz
      apply hu
      change (u : FiniteClass K M) ∈ S
      exact (@Finset.mem_filter (FiniteClass K M) (fun v => finitePrimeCount K M m v = 0)
        (fun _ => inferInstance) Finset.univ u).mpr ⟨Finset.mem_univ _, hz⟩
    obtain ⟨P, hP⟩ := Finset.card_ne_zero.mp hcnt
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hP
    obtain ⟨hmP, hdP, hiP⟩ := HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hp
    exact ⟨P, ⟨hmP, hiP, hdP⟩, hr⟩
  · intro u hu
    have hcnt : fullBoxPrimeCount K M ell n u ≠ 0 := by
      intro hz
      apply hu
      change (u : BoxClass K M ell) ∈ T
      exact (@Finset.mem_filter (BoxClass K M ell) (fun v => fullBoxPrimeCount K M ell n v = 0)
        (fun _ => inferInstance) Finset.univ u).mpr ⟨Finset.mem_univ _, hz⟩
    obtain ⟨Q, hQ⟩ := Finset.card_ne_zero.mp hcnt
    obtain ⟨hqP, hr, hQm, ht⟩ := Finset.mem_filter.mp hQ
    obtain ⟨_, hdQ, hiQ⟩ := HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hqP
    exact ⟨Q, hQm, hiQ, hdQ, hr, ht⟩
  · exact hbudget

#print axioms polynomial_sum_in_full_box
end
end PrescribedPrimeSums.ResidueClasses
