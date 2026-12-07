/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.Statements
public import HayesCharacters.Core.FormalEuler

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid

namespace HayesCharacters.ArithmeticEuler
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem mem_monics_iff {A : Poly K} {n : ℕ} :
    A ∈ monics K n ↔ A.Monic ∧ A.natDegree = n := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    have hc : ∀ j ≥ n, (∑ i : Fin n, monomial i (a i) : Poly K).coeff j = 0 := by
      intro j hj
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_monomial]
      exact ite_eq_right (by omega)
    have he : (X ^ n + ∑ i : Fin n, monomial i (a i) : Poly K).natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        simp [coeff_X_pow, hc j (by omega), show j ≠ n by omega]
      · simp [coeff_X_pow, hc n le_rfl]
    exact ⟨by simpa [Monic, leadingCoeff, he, coeff_X_pow, hc n le_rfl], he⟩
  · rintro ⟨hm, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨fun i => A.coeff i, Finset.mem_univ _, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (A.coeff i))]
    simpa only [C_mul_X_pow_eq_monomial] using hm.as_sum.symm

theorem mem_primes_iff {P : Poly K} {n : ℕ} :
    P ∈ primes K n ↔ P.Monic ∧ P.natDegree = n ∧ Irreducible P := by
  classical
  rw [primes, Finset.mem_filter, mem_monics_iff, and_assoc]

omit [Fintype K] in
theorem irreducible_natDegree_pos {P : Poly K} (h : Irreducible P) :
    0 < P.natDegree := by
  by_contra! hz
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  exact h.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
    intro hc
    exact h.ne_zero (by simp [hc]))))

local instance : DecidableEq K := Classical.decEq _

omit [Fintype K] in
private theorem factor_degree_sum (s : Multiset (Poly K))
    (hm : ∀ p ∈ s, p.Monic) : s.prod.natDegree = (s.map natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have ht : ∀ q ∈ s, Monic q := by
      intro q hq
      exact hm q (Multiset.mem_cons_of_mem hq)
    have hs : s.prod.Monic := by
      clear ih hm p
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons q t it =>
        rw [Multiset.prod_cons]
        exact (ht q (by simp)).mul (it (fun r hr => ht r (Multiset.mem_cons_of_mem hr)))
    rw [Multiset.prod_cons, (hm p (by simp)).natDegree_mul hs, ih ht,
      Multiset.map_cons, Multiset.sum_cons]

omit [Fintype K] in
theorem factor_degree_count {A : Poly K} (hA : A.Monic) :
    (∑ P ∈ (normalizedFactors A).toFinset,
      P.natDegree * (normalizedFactors A).count P) = A.natDegree := by
  classical
  have hm : ∀ p ∈ normalizedFactors A, p.Monic :=
    fun p hp => ((Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp hp).2.1
  have he : (normalizedFactors A).prod = A := by
    simpa [hA.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors A
  have hh := factor_degree_sum (normalizedFactors A) hm
  rw [he] at hh
  rw [hh]
  conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq (normalizedFactors A)]
  generalize (normalizedFactors A) = s
  induction s.toFinset using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.map_add, Multiset.sum_add, ← ih]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul, mul_comm]

omit [Fintype K] in
theorem pow_dvd_iff_factor_count {P A : Poly K} (hP : P.Monic)
    (hi : Irreducible P) (hA : A.Monic) (e : ℕ) :
    P ^ e ∣ A ↔ e ≤ (normalizedFactors A).count P := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hi.ne_zero) hA.ne_zero,
    normalizedFactors_pow, normalizedFactors_irreducible hi, hP.normalize_eq_self,
    Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le]

private def divisorMarks (A : Poly K) : Finset ((Poly K) × ℕ) := by
  classical
  exact ((normalizedFactors A).toFinset ×ˢ Finset.Icc 1 A.natDegree).filter
    (fun pe => pe.2 ≤ (normalizedFactors A).count pe.1)

omit [Fintype K] in
private theorem mark_bound {P A : Poly K} (hP : P.Monic)
    (hi : Irreducible P) (hA : A.Monic) (e : ℕ) (he : P ^ e ∣ A) :
    P.natDegree * e ≤ A.natDegree := by
  obtain ⟨B, hB⟩ := he
  have hm : B.Monic := (hP.pow e).of_mul_monic_left (hB ▸ hA)
  rw [hB, (hP.pow e).natDegree_mul hm, natDegree_pow]
  simpa [Nat.mul_comm] using Nat.le_add_right (e * P.natDegree) B.natDegree

private theorem mem_divisorMarks {A : Poly K} (hA : A.Monic) {P : Poly K} {e : ℕ} :
    (P,e) ∈ divisorMarks A ↔ P.Monic ∧ Irreducible P ∧ 0 < e ∧ P^e ∣ A := by
  classical
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hm, he⟩
    rcases Finset.mem_product.mp hm with ⟨hp, hr⟩
    have hf := (Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    exact ⟨hf.2.1, hf.1, (Finset.mem_Icc.mp hr).1,
      (pow_dvd_iff_factor_count hf.2.1 hf.1 hA e).mpr he⟩
  · rintro ⟨hm, hi, he, hd⟩
    have hc := (pow_dvd_iff_factor_count hm hi hA e).mp hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ?_, Finset.mem_Icc.mpr ⟨he, ?_⟩⟩, hc⟩
    · exact Multiset.count_pos.mp (lt_of_lt_of_le he hc)
    · exact le_trans (by have := irreducible_natDegree_pos hi; nlinarith) (mark_bound hm hi hA e hd)

private theorem sum_divisorMarks {A : Poly K} (hA : A.Monic) :
    (∑ pe ∈ divisorMarks A, pe.1.natDegree) = A.natDegree := by
  classical
  rw [divisorMarks, Finset.sum_filter, Finset.sum_product]
  conv_rhs => rw [← factor_degree_count hA]
  apply Finset.sum_congr rfl
  intro P hp
  have hf := (Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp (Multiset.mem_toFinset.mp hp)
  let c := (normalizedFactors A).count P
  have hc := mark_bound hf.2.1 hf.1 hA c ((pow_dvd_iff_factor_count hf.2.1 hf.1 hA c).mpr le_rfl)
  have hcn : c ≤ A.natDegree := le_trans (by have := irreducible_natDegree_pos hf.1; nlinarith) hc
  rw [← Finset.sum_filter]
  have heq : (Finset.Icc 1 A.natDegree).filter (fun e => e ≤ c) = Finset.Icc 1 c := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  change (∑ e ∈ (Finset.Icc 1 A.natDegree).filter (fun e => e ≤ c), P.natDegree) = _
  rw [heq]
  simp [c, mul_comm]

private def degreeMarks (n : ℕ) :
    Finset (Σ _ : ℕ × ℕ, Σ _ : ℕ, (Poly K) × (Poly K)) :=
  (Finset.HasAntidiagonal.antidiagonal n).sigma fun jk =>
    jk.1.divisors.sigma fun d => primes K d ×ˢ monics K jk.2

/-- The formal Euler transform of the coefficients obtained by summing a multiplicative
weight over every monic polynomial of a prescribed degree. -/
def primePowerCoeff (w : Poly K → ℂ) (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, ∑ P ∈ primes K d, (d : ℂ) * w P ^ (j / d)

def monicCoeff (w : Poly K → ℂ) (j : ℕ) : ℂ :=
  ∑ A ∈ monics K j, w A

theorem arithmetic_coeff_recurrence (w : Poly K → ℂ)
    (hw : ∀ A B : Poly K, A.Monic → B.Monic → w (A * B) = w A * w B)
    (n : ℕ) :
    (∑ jk ∈ Finset.HasAntidiagonal.antidiagonal n, primePowerCoeff w jk.1 * monicCoeff w jk.2) =
      (n : ℂ) * monicCoeff w n := by
  classical
  have hsum : (∑ A ∈ monics K n, ∑ pe ∈ divisorMarks A, (pe.1.natDegree : ℂ) * w A) =
      (n : ℂ) * monicCoeff w n := by
    rw [monicCoeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hA
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      sum_divisorMarks (mem_monics_iff.mp hA).1, (mem_monics_iff.mp hA).2]
  have hsigma :
      (∑ x ∈ (monics K n).sigma divisorMarks, (x.2.1.natDegree : ℂ) * w x.1) =
      ∑ A ∈ monics K n, ∑ pe ∈ divisorMarks A, (pe.1.natDegree : ℂ) * w A := by
    simp only [Finset.sum_sigma]
  rw [← hsum, ← hsigma]
  trans (∑ x ∈ degreeMarks (K := K) n, (x.2.1 : ℂ) * w x.2.2.1 ^ (x.1.1 / x.2.1) * w x.2.2.2)
  · simp only [degreeMarks, Finset.sum_sigma, Finset.sum_product, primePowerCoeff,
      monicCoeff]
    apply Finset.sum_congr rfl
    intro jk _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.mul_sum]
  apply Finset.sum_bij (fun x _ =>
    ⟨x.2.2.1 ^ (x.1.1 / x.2.1) * x.2.2.2, (x.2.2.1, x.1.1 / x.2.1)⟩)
  · rintro ⟨⟨j,k⟩,d,P,B⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hjk, hx⟩
    rcases Finset.mem_sigma.mp hx with ⟨hd, hx⟩
    rcases Finset.mem_product.mp hx with ⟨hp, hb⟩
    obtain ⟨hpm, hpd, hpi⟩ := mem_primes_iff.mp hp
    obtain ⟨hbm, hbd⟩ := mem_monics_iff.mp hb
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hj := (Nat.mem_divisors.mp hd).2
    have he : 0 < j / d := by
      have hh := Nat.div_mul_cancel hdiv
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hh
      exact hj hh.symm
    have hm := (hpm.pow (j/d)).mul hbm
    apply Finset.mem_sigma.mpr
    refine ⟨mem_monics_iff.mpr ⟨hm, ?_⟩,
      (mem_divisorMarks hm).mpr ⟨hpm,hpi,he,dvd_mul_right _ _⟩⟩
    rw [(hpm.pow (j/d)).natDegree_mul hbm, natDegree_pow, hpd, hbd, Nat.div_mul_cancel hdiv]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
  · rintro ⟨⟨j,k⟩,d,P,B⟩ hx ⟨⟨j',k'⟩,d',P',B'⟩ hy hxy
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hxy
    obtain ⟨hprod, hP, he⟩ := hxy
    subst P'
    have hB : B = B' := mul_left_cancel₀
      (pow_ne_zero _ (mem_primes_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp hx).2).2).1).2.2.ne_zero) (by simpa only [← he] using hprod)
    subst B'
    obtain ⟨hd, hp, hb⟩ : d ∈ j.divisors ∧ P ∈ primes K d ∧ B ∈ monics K k := by
      obtain ⟨hd, h⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2
      exact ⟨hd, Finset.mem_product.mp h⟩
    obtain ⟨hd', hp', hb'⟩ : d' ∈ j'.divisors ∧ P ∈ primes K d' ∧ B ∈ monics K k' := by
      obtain ⟨hd', h⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp hy).2
      exact ⟨hd', Finset.mem_product.mp h⟩
    have hd_eq : d = d' := (mem_primes_iff.mp hp).2.1.symm.trans (mem_primes_iff.mp hp').2.1
    have hk_eq : k = k' := (mem_monics_iff.mp hb).2.symm.trans (mem_monics_iff.mp hb').2
    subst d'
    subst k'
    have hj_eq : j = j' := by
      rw [← Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1,
        ← Nat.div_mul_cancel (Nat.mem_divisors.mp hd').1, he]
    subst j'
    rfl
  · rintro ⟨A,P,e⟩ hx
    obtain ⟨ha,hm⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ham,had⟩ := mem_monics_iff.mp ha
    obtain ⟨hpm,hpi,he,B,hprod⟩ := (mem_divisorMarks ham).mp hm
    have hbm := (hpm.pow e).of_mul_monic_left (hprod ▸ ham)
    let d := P.natDegree
    have hd : 0 < d := irreducible_natDegree_pos hpi
    let j := e * d
    let k := B.natDegree
    have hjk : j + k = n := by
      rw [hprod, (hpm.pow e).natDegree_mul hbm, natDegree_pow] at had
      exact had
    have hdj : d ∣ j := ⟨e, Nat.mul_comm _ _⟩
    refine ⟨⟨(j,k),d,P,B⟩, Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hjk, ?_⟩, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdj, Nat.mul_ne_zero he.ne' hd.ne'⟩,
        Finset.mem_product.mpr ⟨mem_primes_iff.mpr ⟨hpm,rfl,hpi⟩, mem_monics_iff.mpr ⟨hbm,rfl⟩⟩⟩
    · have hje : j / d = e := Nat.mul_div_cancel e hd
      simp only [hje, ← hprod]
  · rintro ⟨⟨j,k⟩,d,P,B⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hx⟩
    rcases Finset.mem_sigma.mp hx with ⟨hd, hx⟩
    rcases Finset.mem_product.mp hx with ⟨hp, hb⟩
    obtain ⟨hpm,hpd,_⟩ := mem_primes_iff.mp hp
    have hbm := (mem_monics_iff.mp hb).1
    have hpow' (e : ℕ) (he : 0 < e) : w (P^e) = w P ^ e := by
      induction e with
      | zero => omega
      | succ e ih =>
        by_cases hz : e = 0
        · simp [hz]
        · rw [pow_succ, hw _ _ (hpm.pow e) hpm, ih (Nat.pos_of_ne_zero hz), pow_succ]
    have hjd := Nat.mem_divisors.mp hd
    have hje : 0 < j / d := by
      have hh := Nat.div_mul_cancel hjd.1
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hh
      exact hjd.2 hh.symm
    change (d : ℂ) * w P ^ (j/d) * w B = (P.natDegree : ℂ) * w (P^(j/d)*B)
    rw [hw _ _ (hpm.pow _) hbm, hpow' _ hje, hpd, mul_assoc]


def monicSeries (w : Poly K → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (monicCoeff w)

def primePowerSeries (w : Poly K → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (primePowerCoeff w)

theorem monicSeries_const (w : Poly K → ℂ) :
    PowerSeries.constantCoeff (monicSeries w) = w 1 := by
  have hs : monics K 0 = {1} := by
    ext A
    simp only [mem_monics_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd
      simpa using congrArg C (show c = 1 by simpa [Monic] using hm)
    · rintro rfl
      simp
  simp [monicSeries, monicCoeff, hs]

theorem coeff_ld_monicSeries (w : Poly K → ℂ)
    (h1 : w 1 ≠ 0)
    (hw : ∀ A B : Poly K, A.Monic → B.Monic → w (A * B) = w A * w B)
    (n : ℕ) :
    PowerSeries.coeff n (FormalEuler.ld (monicSeries w)) = primePowerCoeff w n := by
  have hmul : primePowerSeries w * monicSeries w =
      PowerSeries.X * PowerSeries.derivative (R := ℂ) (monicSeries w) := by
    ext j
    rw [PowerSeries.coeff_mul]
    simp only [primePowerSeries, monicSeries, PowerSeries.coeff_mk]
    rw [arithmetic_coeff_recurrence w hw]
    cases j with
    | zero => simp
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast
      ring
  have hconst := monicSeries_const w ▸ h1
  have he : FormalEuler.ld (monicSeries w) = primePowerSeries w := by
    rw [FormalEuler.ld, ← hmul, mul_assoc,
      PowerSeries.mul_inv_cancel _ hconst, mul_one]
  simp [he, primePowerSeries]

end
end HayesCharacters.ArithmeticEuler

#print axioms HayesCharacters.ArithmeticEuler.arithmetic_coeff_recurrence
#print axioms HayesCharacters.ArithmeticEuler.coeff_ld_monicSeries
