/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.ArithmeticEuler

@[expose] public section

open Polynomial

namespace HayesCharacters.ArithmeticEuler
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem monics_card (n : ℕ) : (monics K n).card = Fintype.card K ^ n := by
  classical
  have model_injective : Function.Injective (fun a : Fin n → K =>
      (X ^ n + ∑ i : Fin n, monomial i (a i) : Poly K)) := by
    intro a b hab
    funext i
    have coeff_model (v : Fin n → K) :
        (X ^ n + ∑ j : Fin n, monomial j (v j) : Poly K).coeff i = v i := by
      rw [coeff_add, finsetSum_coeff, coeff_X_pow, ite_eq_right (Nat.ne_of_lt i.isLt), zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [coeff_monomial, Ne.symm hne]
      · simp
    simpa only [coeff_model] using congrArg (fun A : Poly K => A.coeff i) hab
  unfold monics
  rw [Finset.card_image_of_injective _ model_injective]
  simp

/-- The constant weight counts every monic polynomial, so its series is geometric. -/
theorem primePowerCoeff_one (n : ℕ) (hn : 0 < n) :
    primePowerCoeff (K := K) (fun _ => 1) n = (Fintype.card K : ℂ) ^ n := by
  let q : ℂ := Fintype.card K
  have hgeom : monicSeries (K := K) (fun _ => 1) = FormalEuler.geom q := by
    ext j
    simp [q, monicSeries, monicCoeff, FormalEuler.geom, monics_card, Nat.cast_pow]
  have hcoeff := coeff_ld_monicSeries (K := K) (fun _ => (1 : ℂ))
    one_ne_zero (by simp) n
  rw [hgeom, FormalEuler.geom_inv, FormalEuler.ld_inv _ (by simp [FormalEuler.lin]),
    map_neg] at hcoeff
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [FormalEuler.coeff_ld_lin, neg_neg] at hcoeff
  exact hcoeff.symm

/-- A principal weight that equals one on the primes through degree `n` has
the same degree-`n` prime-power coefficient as the constant weight. -/
theorem primePowerCoeff_eq_card_pow (w : Poly K → ℂ) (n : ℕ) (hn : 0 < n)
    (h : ∀ d ≤ n, ∀ P ∈ primes K d, w P = 1) :
    primePowerCoeff w n = (Fintype.card K : ℂ) ^ n := by
  rw [← primePowerCoeff_one (K := K) n hn]
  unfold primePowerCoeff
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro P hP
  rw [h d (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) P hP]

/-- Below the modulus degree every monic prime in the coefficient is a unit
in the residue field, so its principal character value is one. -/
theorem principal_primePowerCoeff {M : Poly K} [Fact (Irreducible M)]
    (n : ℕ) (hn : 0 < n) (hM : n < M.natDegree) :
    primePowerCoeff (hayesValue K (toHayes K (1 : DirichletChar K M))) n =
      (Fintype.card K : ℂ) ^ n := by
  apply primePowerCoeff_eq_card_pow _ _ hn
  intro d hd P hP
  obtain ⟨hm, hpd, _⟩ := mem_primes_iff.mp hP
  have hz : AdjoinRoot.mk M P ≠ 0 := by
    intro h
    have hle := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hm.ne_zero
    omega
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) := IsUnit.mk0 _ hz
  simp [hayesValue, hu, toHayes]

end
end HayesCharacters.ArithmeticEuler

#print axioms HayesCharacters.ArithmeticEuler.primePowerCoeff_eq_card_pow

#print axioms HayesCharacters.ArithmeticEuler.principal_primePowerCoeff
