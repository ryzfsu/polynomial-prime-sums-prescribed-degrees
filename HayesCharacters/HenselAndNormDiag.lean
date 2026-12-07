/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # HenselAndNormDiag -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters.PointBound

noncomputable section
open Classical

/-! ### 1. Hensel branch lifting over `PowerSeries k` (`(Br)`) -/

private theorem pow_add_sub_linear {R : Type*} [CommRing R] (y δ : R) :
    ∀ m : ℕ, ∃ r : R, (y + δ) ^ m - y ^ m = (m : R) * y ^ (m - 1) * δ + δ ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | m + 2 => by
      obtain ⟨r, hr⟩ := pow_add_sub_linear y δ (m + 1)
      refine ⟨(m + 1 : R) * y ^ m + (y + δ) * r, ?_⟩
      have h1 : (y + δ) ^ (m + 1) = y ^ (m + 1) + ((m + 1 : ℕ) : R) * y ^ m * δ + δ ^ 2 * r := by
        simp only [Nat.add_sub_cancel] at hr
        linear_combination hr
      calc
        (y + δ) ^ (m + 2) - y ^ (m + 2)
          = (y + δ) * (y + δ) ^ (m + 1) - y ^ (m + 2) := by rw [pow_succ']
        _ = (y + δ) * (y ^ (m + 1) + ((m + 1 : ℕ) : R) * y ^ m * δ + δ ^ 2 * r) - y ^ (m + 2) := by
            rw [h1]
        _ = ((m + 2 : ℕ) : R) * y ^ (m + 1) * δ + δ ^ 2 * ((m + 1 : R) * y ^ m + (y + δ) * r) := by
            push_cast
            rw [pow_succ']
            ring

private theorem coeff_mul_of_vanish_below {k : Type*} [Field k]
    {a δ : PowerSeries k} {n : ℕ} (hδ : ∀ j < n, PowerSeries.coeff j δ = 0) :
    PowerSeries.coeff n (a * δ) = PowerSeries.constantCoeff a * PowerSeries.coeff n δ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  have htail : (∑ i ∈ Finset.range n, PowerSeries.coeff (i + 1) a *
      PowerSeries.coeff (n - (i + 1)) δ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : n - (i + 1) < n := by
      have := Finset.mem_range.mp hi
      omega
    rw [hδ _ hlt, mul_zero]
  rw [htail, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem coeff_sq_mul_eq_zero_of_vanish_below {k : Type*} [Field k]
    {δ r : PowerSeries k} {n : ℕ} (hn : 1 ≤ n)
    (hδ : ∀ j < n, PowerSeries.coeff j δ = 0) :
    PowerSeries.coeff n (δ ^ 2 * r) = 0 := by
  have hsq : ∀ j ≤ n, PowerSeries.coeff j (δ ^ 2) = 0 := by
    intro j hj
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h1 : i < n
    · rw [hδ i h1, zero_mul]
    · have h2 : j - i < n := by omega
      rw [hδ _ h2, mul_zero]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hsq i (by omega), zero_mul]

private theorem coeff_eval_sub_of_vanish_below {k : Type*} [Field k]
    (f : (PowerSeries k)[X]) {y δ : PowerSeries k} {n : ℕ} (hn : 1 ≤ n)
    (hδ : ∀ j < n, PowerSeries.coeff j δ = 0) :
    PowerSeries.coeff n (f.eval (y + δ) - f.eval y) =
      ((f.map PowerSeries.constantCoeff).derivative.eval (PowerSeries.constantCoeff y)) *
        PowerSeries.coeff n δ := by
  have hsplit : f.eval (y + δ) - f.eval y =
      ∑ m ∈ Finset.range (f.natDegree + 1),
        f.coeff m * ((y + δ) ^ m - y ^ m) := by
    rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsplit, map_sum]
  have hterm : ∀ m ∈ Finset.range (f.natDegree + 1),
      PowerSeries.coeff n (f.coeff m * ((y + δ) ^ m - y ^ m)) =
        (PowerSeries.constantCoeff (f.coeff m) * (m : k) *
          (PowerSeries.constantCoeff y) ^ (m - 1)) * PowerSeries.coeff n δ := by
    intro m _
    obtain ⟨r, hr⟩ := pow_add_sub_linear y δ m
    rw [hr, mul_add, map_add]
    have h2 : PowerSeries.coeff n (f.coeff m * (δ ^ 2 * r)) = 0 := by
      have heq : f.coeff m * (δ ^ 2 * r) = δ ^ 2 * (f.coeff m * r) := by ring
      rw [heq]
      exact coeff_sq_mul_eq_zero_of_vanish_below hn hδ
    rw [h2, add_zero]
    have h1 : f.coeff m * ((m : PowerSeries k) * y ^ (m - 1) * δ) =
        (f.coeff m * (m : PowerSeries k) * y ^ (m - 1)) * δ := by ring
    rw [h1, coeff_mul_of_vanish_below hδ]
    simp only [map_mul, map_natCast, map_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  -- Identify the sum with `(f.map constantCoeff).derivative.eval (constantCoeff y)`
  have hf_deriv : (f.map PowerSeries.constantCoeff).derivative =
      ∑ m ∈ Finset.range (f.natDegree + 1),
        C (PowerSeries.constantCoeff (f.coeff m) * (m : k)) * X ^ (m - 1) := by
    have hmap : f.map PowerSeries.constantCoeff =
        ∑ m ∈ Finset.range (f.natDegree + 1),
          C (PowerSeries.constantCoeff (f.coeff m)) * X ^ m := by
      conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
      rw [Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [hmap, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← map_mul]
  rw [hf_deriv, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Uniqueness of a Hensel branch over `PowerSeries k` at any simple root `a : k`
(does not even require `f` to be monic). -/
theorem hensel_branch_unique {k : Type*} [Field k] (f : (PowerSeries k)[X]) (a : k)
    (h1 : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0)
    {y₁ y₂ : PowerSeries k}
    (hc₁ : PowerSeries.constantCoeff y₁ = a) (hf₁ : f.eval y₁ = 0)
    (hc₂ : PowerSeries.constantCoeff y₂ = a) (hf₂ : f.eval y₂ = 0) :
    y₁ = y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc₁.trans hc₂.symm
    | succ m =>
        let δ : PowerSeries k := y₂ - y₁
        have hδ_below : ∀ j < m + 1, PowerSeries.coeff j δ = 0 := by
          intro j hj
          dsimp [δ]
          rw [map_sub, ih j hj, sub_self]
        have hsum_eq : y₁ + δ = y₂ := by dsimp [δ]; abel
        have hsub0 : f.eval (y₁ + δ) - f.eval y₁ = 0 := by rw [hsum_eq, hf₂, hf₁, sub_self]
        have hlin := coeff_eval_sub_of_vanish_below f (y := y₁) (Nat.succ_pos m) hδ_below
        rw [hsub0, map_zero, hc₁] at hlin
        have hδm : PowerSeries.coeff (m + 1) δ = 0 :=
          (mul_eq_zero.mp hlin.symm).resolve_left h1
        dsimp [δ] at hδm
        rw [map_sub, sub_eq_zero] at hδm
        exact hδm.symm

/-- Existence of a Hensel branch over `PowerSeries k` for any monic polynomial `f` with a
simple root `a : k` modulo `PowerSeries.X`. -/
theorem hensel_branch_exists {k : Type*} [Field k] (f : (PowerSeries k)[X]) (hf : f.Monic) (a : k)
    (h0 : (f.map PowerSeries.constantCoeff).eval a = 0)
    (h1 : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0) :
    ∃ y : PowerSeries k, PowerSeries.constantCoeff y = a ∧ f.eval y = 0 := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hmem (u : PowerSeries k) : u ∈ I ↔ PowerSeries.constantCoeff u = 0 := by
    rw [show I = _ from rfl, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hval : f.eval (PowerSeries.C a) ∈ I := by
    apply (hmem _).mpr
    rw [← Polynomial.eval_map_apply, PowerSeries.constantCoeff_C]
    exact h0
  have hder : IsUnit (f.derivative.eval (PowerSeries.C a)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [isUnit_iff_ne_zero, ← Polynomial.eval_map_apply, PowerSeries.constantCoeff_C,
      ← Polynomial.derivative_map]
    exact h1
  obtain ⟨y, hy_root, hy_mod⟩ := HenselianRing.is_henselian f hf (PowerSeries.C a) hval
    (hder.map (Ideal.Quotient.mk I))
  refine ⟨y, ?_, hy_root⟩
  have hsub := (hmem _).mp hy_mod
  rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hsub
  exact hsub

/-- Hensel branch theorem (`(Br)`):
unique formal power-series root lifting a simple root `a : k` of a monic polynomial
`f : (PowerSeries k)[X]`. -/
theorem hensel_branch {k : Type*} [Field k] (f : (PowerSeries k)[X]) (hf : f.Monic) (a : k)
    (h0 : (f.map PowerSeries.constantCoeff).eval a = 0)
    (h1 : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0) :
    ∃! y : PowerSeries k, PowerSeries.constantCoeff y = a ∧ f.eval y = 0 := by
  obtain ⟨y, hc, hroot⟩ := hensel_branch_exists f hf a h0 h1
  refine ⟨y, ⟨hc, hroot⟩, ?_⟩
  rintro y' ⟨hc', hroot'⟩
  exact (hensel_branch_unique f a h1 hc hroot hc' hroot').symm

/-- Artin–Schreier specialization of `hensel_branch` (`Y ^ (p ^ r) - Y - C g`, derivative `-1`). -/
theorem hensel_branch_artinSchreier {k : Type*} [Field k] (p r : ℕ) [CharP k p]
    (hp : 2 ≤ p) (hr : 1 ≤ r) (g : PowerSeries k) (a : k)
    (h0 : a ^ (p ^ r) - a = PowerSeries.constantCoeff g) :
    ∃! y : PowerSeries k, PowerSeries.constantCoeff y = a ∧ y ^ (p ^ r) - y = g := by
  let q := p ^ r
  have hq2 : 2 ≤ q := by
    calc
      2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
  let f : (PowerSeries k)[X] := X ^ q - X - C g
  have hf_monic : f.Monic := by
    dsimp [f]
    have hX : (X : (PowerSeries k)[X]).degree < (X ^ q : (PowerSeries k)[X]).degree := by
      rw [degree_X, degree_X_pow]
      exact_mod_cast (show 1 < q by omega)
    have hmonic := (monic_X_pow q).sub_of_left hX
    apply hmonic.sub_of_left
    rw [degree_sub_eq_left_of_degree_lt hX, degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < q by omega))
  have hf_map : f.map PowerSeries.constantCoeff = X ^ q - X - C (PowerSeries.constantCoeff g) := by
    simp [f]
  have h0' : (f.map PowerSeries.constantCoeff).eval a = 0 := by
    rw [hf_map]
    simpa [eval_sub, eval_pow, eval_X, eval_C] using sub_eq_zero.mpr (show a ^ q - a = _ from h0)
  have hq0 : (q : k) = 0 := by
    dsimp [q]
    push_cast
    rw [CharP.cast_eq_zero k p, zero_pow (by omega)]
  have h1' : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0 := by
    rw [hf_map, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
      hq0, map_zero, zero_mul, zero_sub, sub_zero, eval_neg, eval_one]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨y, ⟨hc, hroot⟩, huniq⟩ := hensel_branch f hf_monic a h0' h1'
  have heval_iff : ∀ z : PowerSeries k, f.eval z = 0 ↔ z ^ q - z = g := by
    intro z
    simp [f, sub_eq_zero]
  refine ⟨y, ⟨hc, (heval_iff y).mp hroot⟩, ?_⟩
  rintro z ⟨hcz, hrz⟩
  exact huniq z ⟨hcz, (heval_iff z).mpr hrz⟩

/-- Kummer specialization of `hensel_branch` (`Y ^ m - C g`, derivative `m * a ^ (m - 1) ≠ 0`). -/
theorem hensel_branch_kummer {k : Type*} [Field k] (m : ℕ) (hm : (m : k) ≠ 0)
    (g : PowerSeries k) (a : k) (ha : a ≠ 0) (h0 : a ^ m = PowerSeries.constantCoeff g) :
    ∃! y : PowerSeries k, PowerSeries.constantCoeff y = a ∧ y ^ m = g := by
  have hm_ne : m ≠ 0 := fun h => by subst h; simp at hm
  let f : (PowerSeries k)[X] := X ^ m - C g
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C g hm_ne
  have hf_map : f.map PowerSeries.constantCoeff = X ^ m - C (PowerSeries.constantCoeff g) := by
    simp [f]
  have h0' : (f.map PowerSeries.constantCoeff).eval a = 0 := by
    rw [hf_map]
    simp [h0]
  have h1' : (f.map PowerSeries.constantCoeff).derivative.eval a ≠ 0 := by
    rw [hf_map, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X]
    exact mul_ne_zero hm (pow_ne_zero (m - 1) ha)
  obtain ⟨y, ⟨hc, hroot⟩, huniq⟩ := hensel_branch f hf_monic a h0' h1'
  have heval_iff : ∀ z : PowerSeries k, f.eval z = 0 ↔ z ^ m = g := by
    intro z
    simp [f, sub_eq_zero]
  refine ⟨y, ⟨hc, (heval_iff y).mp hroot⟩, ?_⟩
  rintro z ⟨hcz, hrz⟩
  exact huniq z ⟨hcz, (heval_iff z).mpr hrz⟩

/-- Unique extension of a branch homomorphism `φ : A →+* PowerSeries k` along a monic
`AdjoinRoot P` layer at any simple root `a : k` of the constant-term reduction. -/
theorem exists_unique_adjoinRoot_branch {A k : Type*} [CommRing A] [Field k]
    (P : A[X]) (hP : P.Monic) (φ : A →+* PowerSeries k) (a : k)
    (h0 : (P.map (PowerSeries.constantCoeff.comp φ)).eval a = 0)
    (h1 : (P.map (PowerSeries.constantCoeff.comp φ)).derivative.eval a ≠ 0) :
    ∃! ψ : AdjoinRoot P →+* PowerSeries k,
      ψ.comp (AdjoinRoot.of P) = φ ∧ PowerSeries.constantCoeff (ψ (AdjoinRoot.root P)) = a := by
  let f : (PowerSeries k)[X] := P.map φ
  have hf_monic : f.Monic := hP.map φ
  have hf_map : f.map PowerSeries.constantCoeff = P.map (PowerSeries.constantCoeff.comp φ) :=
    Polynomial.map_map φ PowerSeries.constantCoeff P
  obtain ⟨y, ⟨hy_c, hy_root⟩, hy_uniq⟩ :=
    hensel_branch f hf_monic a (by rw [hf_map]; exact h0) (by rw [hf_map]; exact h1)
  have hy_eval₂ : Polynomial.eval₂ φ y P = 0 := by
    simpa [f, Polynomial.eval_map] using hy_root
  let ψ : AdjoinRoot P →+* PowerSeries k := AdjoinRoot.lift φ y hy_eval₂
  refine ⟨ψ, ⟨AdjoinRoot.lift_comp_of _, ?_⟩, ?_⟩
  · rw [AdjoinRoot.lift_root]
    exact hy_c
  · rintro ψ' ⟨hcomp, hc'⟩
    have hy'_root : f.eval (ψ' (AdjoinRoot.root P)) = 0 := by
      rw [Polynomial.eval_map, ← hcomp, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    have hy'_eq : ψ' (AdjoinRoot.root P) = y := hy_uniq _ ⟨hc', hy'_root⟩
    have hmk : ψ'.comp (AdjoinRoot.mk P) = ψ.comp (AdjoinRoot.mk P) := by
      apply Polynomial.ringHom_ext
      · intro r
        have hr := DFunLike.congr_fun hcomp r
        change ψ' (AdjoinRoot.mk P (C r)) = ψ (AdjoinRoot.mk P (C r))
        rw [AdjoinRoot.mk_C]
        simpa [ψ, AdjoinRoot.lift_of] using hr
      · change ψ' (AdjoinRoot.mk P X) = ψ (AdjoinRoot.mk P X)
        rw [AdjoinRoot.mk_X, hy'_eq]
        exact (AdjoinRoot.lift_root hy_eval₂).symm
    exact RingHom.ext fun x => by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      exact DFunLike.congr_fun hmk p

/-! ### 2. Branch diagonalisation and norm factorization (`(Dg)`) -/

/-- Branch evaluation matrix `B β I = τ β (b I)` over `PowerSeries k`. -/
def branchMatrix {A R k ι : Type*} [CommRing A] [CommRing R] [Algebra A R] [Field k]
    (b : Module.Basis ι A R) (τ : ι → (R →+* PowerSeries k)) : Matrix ι ι (PowerSeries k) :=
  Matrix.of fun β I => τ β (b I)

/-- Fundamental conjugation identity `B * (leftMulMatrix b g).map φ = diagonal (τ · g) * B`
over `PowerSeries k`. -/
theorem branchMatrix_mul_leftMulMatrix_map {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* PowerSeries k)
    (τ : ι → (R →+* PowerSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (g : R) :
    branchMatrix b τ * (Algebra.leftMulMatrix b g).map φ =
      Matrix.diagonal (fun β => τ β g) * branchMatrix b τ := by
  apply Matrix.ext
  intro β J
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [branchMatrix, Matrix.of_apply, Matrix.map_apply]
  have hsum :
      (∑ I : ι, τ β (b I) * φ (Algebra.leftMulMatrix b g I J)) =
        τ β (∑ I : ι, (Algebra.leftMulMatrix b g I J) • b I) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [Algebra.smul_def, map_mul, hcompat β, mul_comm]
  rw [hsum]
  have hrepr : (∑ I : ι, (Algebra.leftMulMatrix b g I J) • b I) = g * b J := by
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change (∑ i, (b.repr (g * b J)) i • b i) = g * b J
    exact b.sum_repr (g * b J)
  rw [hrepr, map_mul]

/-- If the constant-term specialization of the branch matrix has unit determinant over `k`,
then `B.det` is a unit in `PowerSeries k`. -/
theorem branchMatrix_det_isUnit {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (τ : ι → (R →+* PowerSeries k))
    (hsplit : IsUnit (Matrix.of fun β I => PowerSeries.constantCoeff (τ β (b I))).det) :
    IsUnit (branchMatrix b τ).det := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have hmap : (branchMatrix b τ).map PowerSeries.constantCoeff =
      Matrix.of fun β I => PowerSeries.constantCoeff (τ β (b I)) := by
    apply Matrix.ext
    intro β I
    rfl
  have hd := RingHom.map_det PowerSeries.constantCoeff (branchMatrix b τ)
  change _ = ((branchMatrix b τ).map PowerSeries.constantCoeff).det at hd
  rw [hmap] at hd
  rwa [hd]

/-- branch diagonalisation theorem (`(Dg)`):
over an étale split fibre where the constant-term branch matrix is invertible, the image of
`Algebra.norm A g` under `φ : A →+* PowerSeries k` equals the product `∏ β, τ β g` of all
Hensel branch evaluations. -/
theorem norm_map_eq_prod_branches {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* PowerSeries k)
    (τ : ι → (R →+* PowerSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (hsplit : IsUnit (Matrix.of fun β I => PowerSeries.constantCoeff (τ β (b I))).det)
    (g : R) :
    φ (Algebra.norm A g) = ∏ β : ι, τ β g := by
  letI : Module.Free A R := Module.Free.of_basis b
  letI : Module.Finite A R := Module.Finite.of_basis b
  have hconj := congrArg Matrix.det (branchMatrix_mul_leftMulMatrix_map b φ τ hcompat g)
  have hd := RingHom.map_det φ (Algebra.leftMulMatrix b g)
  change _ = ((Algebra.leftMulMatrix b g).map φ).det at hd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← hd,
    ← Algebra.norm_eq_matrix_det b g] at hconj
  obtain ⟨u, hu⟩ := branchMatrix_det_isUnit b τ hsplit
  have hmul := congrArg (fun x => x * (↑(u⁻¹) : PowerSeries k)) hconj
  rw [← hu] at hmul
  rw [mul_comm (↑u : PowerSeries k) (φ (Algebra.norm A g))] at hmul
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hmul

/-- Variant of `norm_map_eq_prod_branches` indexed by an equivalent fibre index type `ι' ≃ ι`. -/
theorem norm_map_eq_prod_branches_equiv {A R k ι ι' : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (b : Module.Basis ι A R) (φ : A →+* PowerSeries k)
    (τ : ι' → (R →+* PowerSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (hsplit : IsUnit (Matrix.of fun β I => PowerSeries.constantCoeff (τ (e.symm β) (b I))).det)
    (g : R) :
    φ (Algebra.norm A g) = ∏ β : ι', τ β g := by
  rw [norm_map_eq_prod_branches b φ (fun i => τ (e.symm i)) (fun i a => hcompat (e.symm i) a) hsplit g]
  exact Fintype.prod_equiv e.symm (fun i => τ (e.symm i) g) (fun β => τ β g) (fun _ => rfl)

private theorem powerSeries_order_prod {k α : Type*} [Field k]
    (s : Finset α) (f : α → PowerSeries k) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  induction s using Finset.induction_on with
  | empty =>
      simp [PowerSeries.order_one]
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.order_mul, ih]

/-- Order additivity at an étale split fibre:
`(φ (Algebra.norm A g)).order = ∑ β, (τ β g).order`. -/
theorem order_norm_map_eq_sum_branches {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* PowerSeries k)
    (τ : ι → (R →+* PowerSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (hsplit : IsUnit (Matrix.of fun β I => PowerSeries.constantCoeff (τ β (b I))).det)
    (g : R) :
    (φ (Algebra.norm A g)).order = ∑ β : ι, (τ β g).order := by
  rw [norm_map_eq_prod_branches b φ τ hcompat hsplit g]
  exact powerSeries_order_prod Finset.univ (fun β => τ β g)

/-- Divisibility corollary for `zero_count` / E7:
if `PowerSeries.X ^ e β ∣ τ β g` on every branch `β`, then
`PowerSeries.X ^ (∑ β, e β) ∣ φ (Algebra.norm A g)`. -/
theorem X_pow_dvd_norm_map_of_branches {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* PowerSeries k)
    (τ : ι → (R →+* PowerSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (hsplit : IsUnit (Matrix.of fun β I => PowerSeries.constantCoeff (τ β (b I))).det)
    (g : R) (e : ι → ℕ)
    (hdvd : ∀ β : ι, PowerSeries.X ^ e β ∣ τ β g) :
    PowerSeries.X ^ (∑ β : ι, e β) ∣ φ (Algebra.norm A g) := by
  rw [norm_map_eq_prod_branches b φ τ hcompat hsplit g, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun β _ => hdvd β

end
end HayesCharacters.PointBound

#print axioms HayesCharacters.PointBound.hensel_branch
#print axioms HayesCharacters.PointBound.hensel_branch_artinSchreier
#print axioms HayesCharacters.PointBound.hensel_branch_kummer
#print axioms HayesCharacters.PointBound.exists_unique_adjoinRoot_branch
#print axioms HayesCharacters.PointBound.norm_map_eq_prod_branches
#print axioms HayesCharacters.PointBound.order_norm_map_eq_sum_branches
#print axioms HayesCharacters.PointBound.X_pow_dvd_norm_map_of_branches
