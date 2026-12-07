/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open PowerSeries
namespace HayesCharacters.FormalEuler
noncomputable section
abbrev S := PowerSeries ℂ
def geom (a : ℂ) : S := mk (fun n => a^n)
def lin (a : ℂ) : S := 1-C a*X
def ld (f : S) : S := X * PowerSeries.derivative (R := ℂ) f * f⁻¹

theorem geom_inv (a : ℂ) : geom a = (lin a)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [lin] : constantCoeff (lin a) ≠ 0)).2
  rw [lin, mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [geom, coeff_mk]
  | succ n => simp [geom, coeff_mk, coeff_succ_mul_X, coeff_mul_C, coeff_one, pow_succ]

theorem coeff_ld_lin (a : ℂ) (n : ℕ) : coeff (n+1) (ld (lin a)) = -a^(n+1) := by
  rw [ld, ← geom_inv]
  simp only [lin, map_sub, derivative_one, Derivation.leibniz, derivative_X, derivative_C,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, zero_sub]
  rw [mul_assoc, coeff_succ_X_mul]
  simp [geom, coeff_mk, pow_succ, mul_comm]

theorem ld_mul (f g : S) (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    ld (f*g) = ld f + ld g := by
  simp only [ld, Derivation.leibniz, smul_eq_mul, PowerSeries.mul_inv_rev]
  calc
    _ = (X * PowerSeries.derivative (R := ℂ) f * f⁻¹)*(g*g⁻¹) +
        (X * PowerSeries.derivative (R := ℂ) g * g⁻¹)*(f*f⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel f hf, PowerSeries.mul_inv_cancel g hg]; ring

theorem prod_constant (rs : List ℂ) : constantCoeff (rs.map lin).prod = 1 := by
  induction rs with
  | nil => simp
  | cons a rs ih => simp [lin, ih]

theorem coeff_ld_roots (rs : List ℂ) (n : ℕ) :
    coeff (n+1) (ld (rs.map lin).prod) = -(rs.map (fun a => a^(n+1))).sum := by
  induction rs with
  | nil => simp [ld, derivative_one]
  | cons a rs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ld_mul _ _ (by simp [lin]) (by simp [prod_constant]), map_add, coeff_ld_lin, ih]
    ring
end
end HayesCharacters.FormalEuler
#print axioms HayesCharacters.FormalEuler.coeff_ld_roots

namespace HayesCharacters.FormalEuler
noncomputable section

/-- The Euler operator commutes with degree expansion up to its dilation. -/
theorem dilate_deriv (f : S) (d : ℕ) (hd : d ≠ 0) :
    X * PowerSeries.derivative (R := ℂ) (expand d hd f) = C (d : ℂ) * expand d hd (X * PowerSeries.derivative (R := ℂ) f) := by
  have he (g : S) (j : ℕ) : coeff j (X * PowerSeries.derivative (R := ℂ) g) = coeff j g * j := by
    cases j <;> simp [coeff_succ_X_mul, coeff_derivative]
  ext j
  rw [he, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · rw [he]
    have hh : j/d*d=j := Nat.div_mul_cancel h
    have hh' : ((j/d : ℕ) : ℂ)*(d:ℂ) = (j:ℂ) := by exact_mod_cast hh
    rw [← hh']
    ring
  · ring

theorem expand_inv (f : S) (hf : constantCoeff f ≠ 0) (d : ℕ) (hd : d ≠ 0) :
    expand d hd f⁻¹ = (expand d hd f)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simpa using hf)).2
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

theorem ld_inv (f : S) (hf : constantCoeff f ≠ 0) : ld f⁻¹ = -ld f := by
  have hi : constantCoeff f⁻¹ ≠ 0 := by simp [constantCoeff_inv, hf]
  have h := ld_mul f f⁻¹ hf hi
  rw [PowerSeries.mul_inv_cancel f hf] at h
  have hz : ld 1 = 0 := by simp [ld]
  rw [hz] at h
  linear_combination -h

structure Place where
  degree : ℕ
  nonzero : degree ≠ 0
  value : ℂ

def factor (p : Place) : S := (expand p.degree p.nonzero (lin p.value))⁻¹

theorem factor_const (p : Place) : constantCoeff (factor p) = 1 := by
  simp [factor, constantCoeff_inv, lin, p.nonzero]

theorem ld_factor (p : Place) (j : ℕ) (hj : j ≠ 0) :
    coeff j (ld (factor p)) =
    if p.degree ∣ j then (p.degree:ℂ)*p.value^(j/p.degree) else 0 := by
  rw [factor, ld_inv _ (by simp [lin, p.nonzero]), map_neg]
  unfold ld
  rw [dilate_deriv, ← expand_inv _ (by simp [lin]), mul_assoc, ← map_mul,
    coeff_C_mul, coeff_expand]
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    have hk' : j/p.degree=k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero p.nonzero)]
    have hzero : k ≠ 0 := by intro e; simp [e, hj] at hk
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    rw [hk', hl]
    change -((p.degree:ℂ)*coeff (l+1) (ld (lin p.value))) = _
    rw [coeff_ld_lin, pow_succ]
    ring
  · ring

theorem factor_prod_const (ps : List Place) : constantCoeff (ps.map factor).prod = 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [factor_const,ih]

theorem coeff_ld_euler (ps : List Place) (j : ℕ) (hj : j ≠ 0) :
    coeff j (ld (ps.map factor).prod) = (ps.map (fun p =>
      if p.degree ∣ j then (p.degree:ℂ)*p.value^(j/p.degree) else 0)).sum := by
  induction ps with
  | nil => simp [ld]
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ld_mul _ _ (by simp [factor_const]) (by simp [factor_prod_const]),
      map_add, ld_factor _ _ hj, ih]

end
end HayesCharacters.FormalEuler
#print axioms HayesCharacters.FormalEuler.coeff_ld_euler
