/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.UniversalMean

@[expose] public section

namespace PrescribedPrimeSums.ArithmeticEuler
open HayesCharacters HayesCharacters.ArithmeticEuler

variable {K : Type*} [Field K] [Fintype K]

local notation "q" => (Fintype.card K : ℝ)

private theorem divisor_count (j : ℕ) (hj : 0 < j) :
    (∑ d ∈ j.divisors, (d : ℝ) * (primes K d).card) = q^j := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simpa [primePowerCoeff, nsmul_eq_mul, mul_comm] using (primePowerCoeff_one (K := K) j hj)

private theorem card_two_le : (2 : ℝ) ≤ q := by
  exact_mod_cast (Fintype.one_lt_card (α := K))

/-- The degree-weighted prime count is at least half the number of monics
in every positive degree over a finite field. -/
theorem half_pow_le_degree_mul_primes_card (j : ℕ) (hj : 0 < j) :
    q^j / 2 ≤ (j : ℝ) * (primes K j).card := by
  classical
  have hq : (2 : ℝ) ≤ q := card_two_le (K := K)
  have hq0 : 0 ≤ q := by positivity
  by_cases hlarge : 4 ≤ j
  · let s := Real.sqrt q
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = q := Real.sq_sqrt hq0
    have hs1 : 1 ≤ s := by
      nlinarith
    have hs4 : 4 ≤ s ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs2]
      nlinarith
    have hs : 4 ≤ s ^ j := hs4.trans (pow_le_pow_right₀ hs1 hlarge)
    have hpow : (s ^ j)^2 = q^j := by rw [← pow_mul, mul_comm j 2, pow_mul, hs2]
    have hmain := degree_mul_primes_card_lower (K := K) j hj
    change q^j - 2 * s^j ≤ _ at hmain
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg hs0 j)]
  · interval_cases j
    · have h := divisor_count (K := K) 1 (by decide)
      norm_num [show (1 : ℕ).divisors = {1} by decide] at h ⊢
      have hr : ((primes K 1).card : ℝ) = q := by exact_mod_cast h
      linarith
    · have h := divisor_count (K := K) 2 (by decide)
      have h1 := weighted_prime_card_le_univ (K := K) 1 (by decide)
      norm_num [show (2 : ℕ).divisors = {1, 2} by decide] at h h1 ⊢
      have h1r : ((primes K 1).card : ℝ) ≤ q := by exact_mod_cast h1
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    · have h := divisor_count (K := K) 3 (by decide)
      have h1 := weighted_prime_card_le_univ (K := K) 1 (by decide)
      norm_num [show (3 : ℕ).divisors = {1, 3} by decide] at h h1 ⊢
      have h1r : ((primes K 1).card : ℝ) ≤ q := by exact_mod_cast h1
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq),
        mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq)]

#print axioms half_pow_le_degree_mul_primes_card
end PrescribedPrimeSums.ArithmeticEuler
