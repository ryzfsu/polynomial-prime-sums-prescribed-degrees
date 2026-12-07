/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.BoxEuler
public import PrescribedPrimeSums.ResidueClassProjection
public import PrescribedPrimeSums.BoxConsumer

@[expose] public section

open Polynomial
open scoped BigOperators

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev BoxClass (M : HayesCharacters.Poly K) (ell : ℕ) := Additive ((Residue K M)ˣ × Top K ell)

def boxTag (M : HayesCharacters.Poly K) (ell j : ℕ) (hM : M.Monic) (hd : M.natDegree < j)
    (P : {P // P ∈ primes K j}) : BoxClass K M ell :=
  Additive.ofMul ((prime_mod_isUnit K M hM j hd P.property).unit,
    topClass K ell P (HayesCharacters.ArithmeticEuler.mem_primes_iff.mp P.property).1)

def fullBoxPrimeCount (M : HayesCharacters.Poly K) (ell j : ℕ) (u : BoxClass K M ell) : ℕ := by
  classical
  exact ((primes K j).filter (fun P => modResidue K M P = u.toMul.1.val ∧
    ∃ hP : P.Monic, topClass K ell P hP = u.toMul.2)).card

def fullBoxHoles (M : HayesCharacters.Poly K) (ell j : ℕ) [Fintype (BoxClass K M ell)] : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : BoxClass K M ell => fullBoxPrimeCount K M ell j u = 0)).card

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


theorem sum_on_box_classes {R : Type*} [Semiring R] (M : HayesCharacters.Poly K) (ell j : ℕ)
    (hM : M.Monic) (hd : M.natDegree < j) [Fintype (BoxClass K M ell)]
    (f : BoxClass K M ell → R) :
    (∑ u, (fullBoxPrimeCount K M ell j u : R) * f u) =
      ∑ P ∈ (primes K j).attach, f (boxTag K M ell j hM hd P) := by
  classical
  unfold fullBoxPrimeCount
  refine sum_on_classes _ _ _ ?_ f
  intro P u
  have hpm := (HayesCharacters.ArithmeticEuler.mem_primes_iff.mp P.property).1
  have hr := IsUnit.unit_spec (prime_mod_isUnit K M hM j hd P.property)
  change modResidue K M P = u.toMul.1.val ∧
    (∃ hP : P.val.Monic, topClass K ell P hP = u.toMul.2) ↔
    u.toMul = ((prime_mod_isUnit K M hM j hd P.property).unit, topClass K ell P hpm)
  constructor
  · rintro ⟨hr', hP, ht⟩
    exact Prod.ext (Units.ext (hr'.symm.trans hr.symm)) ht.symm
  · intro he
    exact ⟨hr.symm.trans (congrArg (fun v : (Residue K M)ˣ × Top K ell => v.1.val) he).symm,
      ⟨hpm, (congrArg Prod.snd he).symm⟩⟩

theorem box_prime_mass (M : HayesCharacters.Poly K) (ell j : ℕ) (hM : M.Monic)
    (hd : M.natDegree < j) [Fintype (BoxClass K M ell)] :
    (∑ u, (j : ℝ) * (fullBoxPrimeCount K M ell j u : ℝ)) = (j : ℝ) * (primes K j).card := by
  rw [← Finset.mul_sum]
  have hm := sum_on_box_classes K M ell j hM hd (fun _ => (1 : ℝ))
  simp [nsmul_eq_mul] at hm
  rw [hm]

theorem box_prime_transform (M : HayesCharacters.Poly K) (ell j : ℕ) (hM : M.Monic)
    (hd : M.natDegree < j) [Fintype (BoxClass K M ell)] (χ : FullBoxChar K M ell) :
    ResidueClasses.classFourier (fun u => (j : ℝ) * (fullBoxPrimeCount K M ell j u : ℝ)) χ =
      (j : ℂ) * ∑ P ∈ primes K j, fullBoxValue K χ P := by
  classical
  unfold ResidueClasses.classFourier
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [← Finset.mul_sum, sum_on_box_classes K M ell j hM hd, ← Finset.sum_attach (primes K j)]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  unfold fullBoxValue
  dsimp only
  rw [dite_eq_left (HayesCharacters.ArithmeticEuler.mem_primes_iff.mp P.property).1,
    dite_eq_left (show IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P.val) from
      prime_mod_isUnit K M hM j hd P.property)]
  rfl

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


theorem box_holes_fraction (M : HayesCharacters.Poly K) (ell j : ℕ) (hM : M.Monic)
    (hd : M.natDegree < j) [Fintype (BoxClass K M ell)] {L B : ℝ} (hL : 0 < L)
    (hB : 0 ≤ B) (hmass : L ≤ (j : ℝ) * (primes K j).card)
    (hfreq : ∀ χ : FullBoxChar K M ell, χ ≠ 1 →
      ‖(j : ℂ) * ∑ P ∈ primes K j, fullBoxValue K χ P‖ ≤ B) :
    (fullBoxHoles K M ell j : ℝ) / Fintype.card (BoxClass K M ell) ≤
      (Fintype.card (BoxClass K M ell) : ℝ) * (B/L)^2 := by
  unfold fullBoxHoles
  refine nat_count_holes_fraction _ (by omega : 0 < j) hL hB ?_ ?_
  · simpa only [box_prime_mass K M ell j hM hd] using hmass
  · intro χ hχ
    rw [box_prime_transform K M ell j hM hd]
    exact hfreq χ hχ

#print axioms box_holes_fraction
end
end PrescribedPrimeSums.ResidueClasses
