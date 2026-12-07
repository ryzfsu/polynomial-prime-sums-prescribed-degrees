/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.ArithmeticEuler
public import PrescribedPrimeSums.CenteredParseval

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev FiniteClass (M : HayesCharacters.Poly K) := Additive (Residue K M)ˣ
abbrev HayesClass (M : HayesCharacters.Poly K) := FiniteClass K M × K

def modResidue (M : HayesCharacters.Poly K) : HayesCharacters.Poly K →+* Residue K M := Ideal.Quotient.mk _

theorem prime_mod_isUnit (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) {P : HayesCharacters.Poly K} (hP : P ∈ primes K j) :
    IsUnit (modResidue K M P) := by
  obtain ⟨_, hdeg, hir⟩ := HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hP
  have hcoprime : IsCoprime P M := by
    rcases hir.isCoprime_or_dvd M with h | ⟨Q, hQ⟩
    · exact h
    · have hQ0 : Q ≠ 0 := by
        intro h
        apply hM.ne_zero
        simp [hQ, h]
      rw [hQ, natDegree_mul hir.ne_zero hQ0, hdeg] at hd
      omega
  obtain ⟨B, C, hBC⟩ := hcoprime
  have hzero : modResidue K M M = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hm := congrArg (modResidue K M) hBC
  simp only [map_add, map_mul, map_one, hzero, mul_zero, add_zero] at hm
  exact isUnit_iff_exists_inv.mpr ⟨modResidue K M B, by simpa only [mul_comm] using hm⟩

def finitePrimeCount (M : HayesCharacters.Poly K) (j : ℕ) (u : FiniteClass K M) : ℕ := by
  classical
  exact ((primes K j).filter (fun P => modResidue K M P = (u.toMul : Residue K M))).card

def hayesPrimeCount (M : HayesCharacters.Poly K) (j : ℕ) (u : HayesClass K M) : ℕ := by
  classical
  exact ((primes K j).filter (fun P =>
    modResidue K M P = (u.1.toMul : Residue K M) ∧ nextCoeff K P = u.2)).card

def finiteHoles (M : HayesCharacters.Poly K) (j : ℕ) [Fintype (FiniteClass K M)] : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : FiniteClass K M => finitePrimeCount K M j u = 0)).card

def hayesHoles (M : HayesCharacters.Poly K) (j : ℕ) [Fintype (FiniteClass K M)] : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : HayesClass K M => hayesPrimeCount K M j u = 0)).card

private theorem sum_on_classes {T G S : Type*} [Fintype G] [Semiring S]
    (s : Finset T) (rel : T → G → Prop) [dec : ∀ x u, Decidable (rel x u)]
    (tag : {x // x ∈ s} → G)
    (htag : ∀ (x : {x // x ∈ s}) u, rel x u ↔ u = tag x) (f : G → S) :
    (∑ u : G, ((s.filter (fun x => rel x u)).card : S) * f u) =
      ∑ x ∈ s.attach, f (tag x) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp_rw [← Finset.sum_attach s]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [htag]

def primeTag (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ) (hd : M.natDegree < j)
    (P : {P // P ∈ primes K j}) : FiniteClass K M :=
  Additive.ofMul (prime_mod_isUnit K M hM j hd P.property).unit

private theorem primeTag_spec (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) (P : {P // P ∈ primes K j}) (u : FiniteClass K M) :
    modResidue K M P = (u.toMul : Residue K M) ↔ u = primeTag K M hM j hd P := by
  have hh : ((primeTag K M hM j hd P).toMul : Residue K M) = modResidue K M P :=
    IsUnit.unit_spec _
  rw [← hh]
  constructor
  · intro he
    exact congrArg Additive.ofMul (Units.ext he.symm)
  · rintro rfl
    rfl

theorem sum_on_finite_classes {S : Type*} [Semiring S]
    (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ) (hd : M.natDegree < j)
    [Fintype (FiniteClass K M)] (f : FiniteClass K M → S) :
    (∑ u, (finitePrimeCount K M j u : S) * f u) =
      ∑ P ∈ (primes K j).attach, f (primeTag K M hM j hd P) := by
  classical
  exact sum_on_classes _ _ _ (primeTag_spec K M hM j hd) f

theorem sum_on_hayes_classes {S : Type*} [Semiring S]
    (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ) (hd : M.natDegree < j)
    [Fintype (FiniteClass K M)] (f : HayesClass K M → S) :
    (∑ u, (hayesPrimeCount K M j u : S) * f u) =
      ∑ P ∈ (primes K j).attach, f (primeTag K M hM j hd P, nextCoeff K P) := by
  classical
  refine sum_on_classes (G := HayesClass K M) _ _ _ ?_ f
  intro P u
  rcases u with ⟨v, c⟩
  rw [primeTag_spec K M hM j hd, Prod.mk.injEq]
  exact and_congr_right fun _ => eq_comm

private theorem hayesValue_eq_tag (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) (P : {P // P ∈ primes K j}) (χ : HayesChar K M) :
    hayesValue K χ P = χ (primeTag K M hM j hd P, nextCoeff K P) := by
  classical
  unfold hayesValue
  dsimp only
  rw [dite_eq_left (show IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P.val) from
    prime_mod_isUnit K M hM j hd P.property)]
  rfl

theorem hayes_prime_transform (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] (χ : HayesChar K M) :
    ResidueClasses.classFourier (fun u => (j : ℝ) * (hayesPrimeCount K M j u : ℝ)) χ =
      (j : ℂ) * ∑ P ∈ primes K j, hayesValue K χ P := by
  classical
  unfold ResidueClasses.classFourier
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [← Finset.mul_sum, sum_on_hayes_classes K M hM j hd, ← Finset.sum_attach (primes K j)]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  exact (hayesValue_eq_tag K M hM j hd P χ).symm

theorem finite_prime_transform (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] (χ : DirichletChar K M) :
    ResidueClasses.classFourier (fun u => (j : ℝ) * (finitePrimeCount K M j u : ℝ)) χ =
      (j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P := by
  classical
  unfold ResidueClasses.classFourier
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [← Finset.mul_sum, sum_on_finite_classes K M hM j hd, ← Finset.sum_attach (primes K j)]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  exact (hayesValue_eq_tag K M hM j hd P (toHayes K χ)).symm

theorem finite_prime_mass (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] :
    (∑ u, (j : ℝ) * (finitePrimeCount K M j u : ℝ)) = (j : ℝ) * (primes K j).card := by
  rw [← Finset.mul_sum]
  have hm := sum_on_finite_classes K M hM j hd (fun _ => (1 : ℝ))
  simp [nsmul_eq_mul] at hm
  rw [hm]

theorem hayes_prime_mass (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] :
    (∑ u, (j : ℝ) * (hayesPrimeCount K M j u : ℝ)) = (j : ℝ) * (primes K j).card := by
  rw [← Finset.mul_sum]
  have hm := sum_on_hayes_classes K M hM j hd (fun _ => (1 : ℝ))
  simp [nsmul_eq_mul] at hm
  rw [hm]

private theorem nat_count_holes_fraction {G : Type*} [AddCommGroup G] [Fintype G]
    (count : G → ℕ) {j : ℕ} (hj : 0 < j) {L B : ℝ} (hL : 0 < L)
    (hB : 0 ≤ B) (hmass : L ≤ ∑ x, (j : ℝ) * (count x : ℝ))
    (hfreq : ∀ χ : AddChar G ℂ, χ ≠ 1 →
      ‖ResidueClasses.classFourier (fun x => (j : ℝ) * (count x : ℝ)) χ‖ ≤ B) :
    ((Finset.univ.filter (fun x : G => count x = 0)).card : ℝ) / Fintype.card G ≤
      (Fintype.card G : ℝ) * (B/L)^2 := by
  classical
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  simpa only [mul_eq_zero, hjR, false_or, Nat.cast_eq_zero] using
    ResidueClasses.zero_fiber_fraction (fun x => (j : ℝ) * (count x : ℝ))
      hL hB hmass le_rfl hfreq

theorem finite_holes_fraction (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] {L B : ℝ} (hL : 0 < L)
    (hB : 0 ≤ B) (hmass : L ≤ (j : ℝ) * (primes K j).card)
    (hfreq : ∀ χ : DirichletChar K M, χ ≠ 1 →
      ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤ B) :
    (finiteHoles K M j : ℝ) / Fintype.card (FiniteClass K M) ≤
      (Fintype.card (FiniteClass K M) : ℝ) * (B/L)^2 := by
  unfold finiteHoles
  refine nat_count_holes_fraction _ (by omega : 0 < j) hL hB ?_ ?_
  · simpa only [finite_prime_mass K M hM j hd] using hmass
  · intro χ hχ
    rw [finite_prime_transform K M hM j hd]
    exact hfreq χ hχ

theorem hayes_holes_fraction (M : HayesCharacters.Poly K) (hM : M.Monic) (j : ℕ)
    (hd : M.natDegree < j) [Fintype (FiniteClass K M)] {L B : ℝ} (hL : 0 < L)
    (hB : 0 ≤ B) (hmass : L ≤ (j : ℝ) * (primes K j).card)
    (hfreq : ∀ χ : HayesChar K M, χ ≠ 1 →
      ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K χ P‖ ≤ B) :
    (hayesHoles K M j : ℝ) / Fintype.card (HayesClass K M) ≤
      (Fintype.card (HayesClass K M) : ℝ) * (B/L)^2 := by
  unfold hayesHoles
  refine nat_count_holes_fraction _ (by omega : 0 < j) hL hB ?_ ?_
  · simpa only [hayes_prime_mass K M hM j hd] using hmass
  · intro χ hχ
    rw [hayes_prime_transform K M hM j hd]
    exact hfreq χ hχ

end
end PrescribedPrimeSums.ResidueClasses

#print axioms PrescribedPrimeSums.ResidueClasses.finite_holes_fraction
#print axioms PrescribedPrimeSums.ResidueClasses.hayes_holes_fraction
