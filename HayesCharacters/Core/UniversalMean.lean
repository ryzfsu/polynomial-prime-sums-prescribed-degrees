/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.PrincipalEuler
public import HayesCharacters.Core.HayesLogDerivative
public import HayesCharacters.Core.UnitNorm

@[expose] public section

namespace HayesCharacters.ArithmeticEuler
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

local notation "q" => (Fintype.card K : ℝ)

private theorem card_ge_two : (2 : ℝ) ≤ q := by
  exact_mod_cast (Fintype.one_lt_card (α := K))

/-- The degree-weighted number of primes is bounded by the full Euler coefficient. -/
theorem weighted_prime_card_le_univ (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (primes K d).card ≤ q^d := by
  classical
  have hc : (∑ e ∈ d.divisors, ((primes K e).card : ℂ) * e) = (Fintype.card K : ℂ)^d := by
    simpa [primePowerCoeff, nsmul_eq_mul] using
      (primePowerCoeff_one (K := K) d hd)
  have h : (∑ e ∈ d.divisors, ((primes K e).card : ℝ) * e) = q^d := by
    apply Complex.ofReal_injective
    push_cast
    exact hc
  rw [← h, mul_comm]
  exact Finset.single_le_sum (f := fun e : ℕ => ((primes K e).card : ℝ) * e)
    (fun e _ => by positivity) (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)

theorem pow_half_le_sqrt_pow_univ (j : ℕ) :
    q^(j / 2) ≤ Real.sqrt q ^ j := by
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ Real.sqrt q := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q from le_trans (by norm_num) (card_ge_two (K := K)))
  nth_rw 1 [← hsq]
  rw [← pow_mul]
  exact pow_le_pow_right₀ hs (show 2 * (j / 2) ≤ j by omega)

private theorem sum_card_pow_le (m : ℕ) :
    (∑ d ∈ Finset.range (m + 1), q^d) ≤ (2 : ℝ) * q^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have hprod := mul_nonneg (sub_nonneg.mpr (card_ge_two (K := K))) (pow_nonneg (show 0 ≤ q by positivity) m)
    nlinarith

/-- Removing the proper prime powers costs at most two times the square-root scale. -/
theorem norm_primePowerCoeff_sub_weighted_primes_le_univ (w : Poly K → ℂ)
    (j : ℕ) (hj : 0 < j) (hw : ∀ d : ℕ, ∀ P ∈ primes K d, ‖w P‖ ≤ 1) :
    ‖primePowerCoeff w j - (j : ℂ) * (∑ P ∈ primes K j, w P)‖ ≤
      (2 : ℝ) * Real.sqrt q ^ j := by
  classical
  let terms (d : ℕ) : ℂ := ∑ P ∈ primes K d, (d : ℂ) * w P ^ (j / d)
  have hjmem : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hj.ne'⟩
  have hterm : terms j = (j : ℂ) * (∑ P ∈ primes K j, w P) := by
    simp [terms, Nat.div_self hj, Finset.mul_sum]
  have hsplit : primePowerCoeff w j - (j : ℂ) * (∑ P ∈ primes K j, w P) =
      ∑ d ∈ j.divisors.erase j, terms d := by
    change (∑ d ∈ j.divisors, terms d) - _ = _
    rw [← hterm]
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_erase_add j.divisors terms hjmem).symm
  rw [hsplit]
  calc
    _ ≤ ∑ d ∈ j.divisors.erase j, ‖terms d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ j.divisors.erase j, q^d := by
      apply Finset.sum_le_sum
      intro d hd
      have hddiv := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddiv hj
      calc
        _ ≤ ∑ P ∈ primes K d, ‖(d : ℂ) * w P ^ (j / d)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ primes K d, (d : ℝ) := by
          apply Finset.sum_le_sum
          intro P hP
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          simpa using mul_le_mul_of_nonneg_left
            (pow_le_one₀ (n := j / d) (norm_nonneg _) (hw d P hP))
            (Nat.cast_nonneg (α := ℝ) d)
        _ = (d : ℝ) * (primes K d).card := by
          simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := weighted_prime_card_le_univ d hdpos
    _ ≤ ∑ d ∈ Finset.range (j / 2 + 1), q^d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro d hd
      have hddiv := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      obtain ⟨e, he⟩ := hddiv
      have hne := Finset.ne_of_mem_erase hd
      have he2 : 2 ≤ e := by
        by_contra! h
        interval_cases e <;> simp_all
      have hle : d * 2 ≤ j := he.symm ▸ Nat.mul_le_mul_left d he2
      exact Finset.mem_range.mpr (by omega)
    _ ≤ (2 : ℝ) * q^(j / 2) := sum_card_pow_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_half_le_sqrt_pow_univ (K := K) j) (by norm_num)


/-- The full Euler coefficient gives a lower bound for the number of monic
irreducibles over the finite field after removing the proper prime powers. -/
theorem degree_mul_primes_card_lower (j : ℕ) (hj : 0 < j) :
    q^j - 2 * (Real.sqrt q)^j ≤
      (j : ℝ) * (primes K j).card := by
  classical
  have h := norm_primePowerCoeff_sub_weighted_primes_le_univ
    (K := K) (fun _ => (1 : ℂ)) j hj (by simp)
  rw [primePowerCoeff_one j hj] at h
  have hr : ((Fintype.card K : ℂ)^j).re = q^j := by
    change ((↑q : ℂ)^j).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [ Finset.sum_const, nsmul_eq_mul, mul_one,
    Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, hr,
    zero_mul, sub_zero] using
    (sub_le_comm.mp ((Complex.re_le_norm _).trans h))


end
end HayesCharacters.ArithmeticEuler

namespace HayesCharacters
open Polynomial ArithmeticEuler

/-- A list of inverse roots contributes at most its length times the Weil scale. -/
theorem inverseRootSum_norm_univ (q : ℝ) (hq : 1 ≤ q) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ = Real.sqrt q ∨ ‖a‖ = 1) :
    ‖(roots.map (fun a => a ^ j)).sum‖ ≤ (k : ℝ) * (Real.sqrt q)^j := by
  have sqrt_ge_one : 1 ≤ Real.sqrt q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have length_bound (rs : List ℂ)
      (hrs : ∀ a ∈ rs, ‖a‖ = Real.sqrt q ∨ ‖a‖ = 1) :
      ‖(rs.map (fun a => a ^ j)).sum‖ ≤ (rs.length : ℝ) * (Real.sqrt q)^j := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have ha : ‖a ^ j‖ ≤ (Real.sqrt q)^j := by
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rcases hrs a (by simp) with h | h
        · exact h.le
        · rw [h]
          exact sqrt_ge_one
      have htail := ih (fun b hb => hrs b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ ‖a^j‖ + ‖(rs.map (fun b => b^j)).sum‖ := norm_add_le _ _
        _ ≤ (Real.sqrt q)^j + (rs.length : ℝ) * (Real.sqrt q)^j :=
          add_le_add ha htail
        _ = ((rs.length : ℝ) + 1) * (Real.sqrt q)^j := by ring
  exact (length_bound roots hroots).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength) (by positivity))

/-- Removing the proper prime powers costs at most twice of the Weil scale. -/
theorem primeSum_norm_of_inverseRoots_univ (q : ℝ) (hq : 1 ≤ q) (primeSum error : ℂ) (roots : List ℂ) (j k : ℕ)
    (hlength : roots.length ≤ k)
    (hroots : ∀ a ∈ roots, ‖a‖ = Real.sqrt q ∨ ‖a‖ = 1)
    (hformula : primeSum + error = -(roots.map (fun a => a^j)).sum)
    (herror : ‖error‖ ≤ (2 : ℝ) * (Real.sqrt q)^j) :
    ‖primeSum‖ ≤ ((k : ℝ) + 2) * (Real.sqrt q)^j := by
  have h := inverseRootSum_norm_univ q hq roots j k hlength hroots
  have hp : primeSum = -(roots.map (fun a => a^j)).sum - error :=
    eq_sub_of_add_eq hformula
  calc
    ‖primeSum‖ ≤ ‖(roots.map (fun a => a^j)).sum‖ + ‖error‖ := by
      rw [hp]
      simpa only [norm_neg] using (norm_sub_le (-(roots.map (fun a => a^j)).sum) error)
    _ ≤ (k : ℝ) * (Real.sqrt q)^j + (2 : ℝ) * (Real.sqrt q)^j := add_le_add h herror
    _ = _ := by ring

variable {K : Type*} [Field K] [Fintype K] {M : Poly K}

/-- The frozen Weil input bounds the prime sum for any nontrivial Hayes character. -/
theorem weighted_hayesPrime_bound_of_weil (weil : WeilDirichletFqT K)
    (hM : M.Monic) {j : ℕ} (hj : 0 < j) (χ : HayesChar K M) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K χ P‖ ≤
      ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j := by
  classical
  obtain ⟨rs, hlen, habs, hcoeff⟩ := weil M hM χ hχ
  let w := hayesValue K χ
  let p := (j : ℂ) * ∑ P ∈ primes K j, w P
  have hq : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := K))
  have he := norm_primePowerCoeff_sub_weighted_primes_le_univ w j hj
    (fun _ P _ => hayesValue_norm_le_one_of_monic hM χ P)
  apply primeSum_norm_of_inverseRoots_univ _ hq p (primePowerCoeff w j - p) rs j _
    hlen habs _ he
  have heq : p + (primePowerCoeff w j - p) = primePowerCoeff w j := by abel
  rw [heq]
  exact hayes_log_derivative _ _ hcoeff j hj

/-- Ordinary characters use the same bound through the embedding into Hayes characters. -/
theorem weighted_dirichletPrime_bound_of_weil (weil : WeilDirichletFqT K)
    (hM : M.Monic) {j : ℕ} (hj : 0 < j) (χ : DirichletChar K M) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
      ((M.natDegree : ℝ) + 2) * (Real.sqrt (Fintype.card K)) ^ j := by
  apply weighted_hayesPrime_bound_of_weil weil hM hj (toHayes K χ)
  intro h
  apply hχ
  ext a
  exact congrArg (fun ψ : HayesChar K M => ψ (a, 0)) h

end HayesCharacters

#print axioms HayesCharacters.ArithmeticEuler.degree_mul_primes_card_lower
#print axioms HayesCharacters.weighted_hayesPrime_bound_of_weil
#print axioms HayesCharacters.weighted_dirichletPrime_bound_of_weil
