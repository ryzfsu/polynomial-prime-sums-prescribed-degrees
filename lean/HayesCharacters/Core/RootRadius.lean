/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open scoped BigOperators Classical

namespace HayesCharacters

private theorem radius_of_single {z w : ℂ} (hw : w ≠ 0) {R : ℝ} (hR : 0 < R)
    {C : ℝ} {N : ℕ} (h : ∀ n ≥ N, ‖w * z^n‖ ≤ C * R^n) : ‖z‖ ≤ R := by
  by_contra! hz
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hr : 1 < ‖z‖ / R := (lt_div_iff₀ hR).2 (by simpa using hz)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖w‖) hr
  let m := max N n
  have hnm : (‖z‖ / R)^n ≤ (‖z‖ / R)^m :=
    pow_le_pow_right₀ hr.le (le_max_right _ _)
  have hm := h m (le_max_left _ _)
  rw [norm_mul, norm_pow] at hm
  have hb : (‖z‖ / R)^m ≤ C / ‖w‖ := by
    rw [div_pow, le_div_iff₀ hwpos, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hR _)]
    simpa only [mul_comm] using hm
  exact (not_lt_of_ge hb) (hn.trans_le hnm)

private theorem norm_le_of_insert_power_sum (a : ℂ) (s : Finset ℂ)
    (ha : a ∉ s) (w : ℂ → ℂ) (hwa : w a ≠ 0)
    {R : ℝ} (hR : 0 < R) {C : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ‖∑ z ∈ insert a s, w z * z^n‖ ≤ C * R^n) : ‖a‖ ≤ R := by
  classical
  induction s using Finset.induction_on generalizing w C with
  | empty =>
    apply radius_of_single hwa hR
    simpa using h
  | @insert d s hd ih =>
    have had : a ≠ d := fun e => ha (by simp [e])
    have has : a ∉ s := fun hs => ha (Finset.mem_insert_of_mem hs)
    let v : ℂ → ℂ := fun z => w z * (z - d)
    apply ih has v (mul_ne_zero hwa (sub_ne_zero.mpr had)) (C := C * R + ‖d‖ * C)
    intro n hn
    have he :
        (∑ z ∈ insert a s, v z * z^n) =
          (∑ z ∈ insert a (insert d s), w z * z^(n+1)) -
              d * (∑ z ∈ insert a (insert d s), w z * z^n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.insert_comm a d]
      rw [Finset.sum_insert (show d ∉ insert a s by simp [Ne.symm had, hd])]
      simp only [pow_succ]
      have hz : w d * (d^n * d) - d * (w d * d^n) = 0 := by ring
      rw [hz, zero_add]
      apply Finset.sum_congr rfl
      intro z _
      dsimp [v]
      ring
    rw [he]
    calc
      _ ≤ ‖∑ z ∈ insert a (insert d s), w z * z^(n+1)‖ +
          ‖d‖ * ‖∑ z ∈ insert a (insert d s), w z * z^n‖ := by
            rw [← norm_mul]
            exact norm_sub_le _ _
      _ ≤ C * R^(n+1) + ‖d‖ * (C * R^n) :=
        add_le_add (h _ (by omega)) (mul_le_mul_of_nonneg_left (h _ hn) (norm_nonneg _))
      _ = (C * R + ‖d‖ * C) * R^n := by rw [pow_succ]; ring

/-- An eventual bound on exponential moments bounds every point with nonzero weight. -/
theorem norm_le_of_power_sum_bound (s : Finset ℂ) (w : ℂ → ℂ)
    {R : ℝ} (hR : 0 < R) {C : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ‖∑ z ∈ s, w z * z^n‖ ≤ C * R^n)
    {a : ℂ} (ha : a ∈ s) (hwa : w a ≠ 0) : ‖a‖ ≤ R := by
  classical
  apply norm_le_of_insert_power_sum a (s.erase a) (Finset.notMem_erase _ _) w hwa hR
  simpa only [Finset.insert_erase ha] using h

/-- Positive multiplicities include repeated roots and are grouped by distinct values. -/
theorem norm_le_of_list_power_sum_bound (roots : List ℂ)
    {R : ℝ} (hR : 0 < R) {C : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, ‖∑ z ∈ roots.toFinset, (roots.count z : ℂ) * z^n‖ ≤ C * R^n)
    {a : ℂ} (ha : a ∈ roots) : ‖a‖ ≤ R := by
  classical
  exact norm_le_of_power_sum_bound roots.toFinset (fun z => (roots.count z : ℂ)) hR h
    (List.mem_toFinset.mpr ha) (by exact_mod_cast (Nat.ne_of_gt (List.count_pos_iff.mpr ha)))

end HayesCharacters

#print axioms HayesCharacters.norm_le_of_list_power_sum_bound
