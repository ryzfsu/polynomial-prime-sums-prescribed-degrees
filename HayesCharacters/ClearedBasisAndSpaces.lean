/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # ClearedBasisAndSpaces -/

@[expose] public section

open Module Polynomial WithZero
open scoped BigOperators Pointwise

namespace HayesCharacters.PointBound

noncomputable section

/-! ### 1. Monic-equation integrality clearing (`(Int)`) -/

private theorem monic_X_pow_sub_C_mul_X_sub_C {S : Type*} [CommRing S]
    (q : ℕ) (hq : 2 ≤ q) (a b : S) :
    (X ^ q - C a * X - C b : S[X]).Monic := by
  by_cases h01 : (0 : S) = 1
  · haveI : Subsingleton S :=
      ⟨fun x y => by rw [← mul_one x, ← mul_one y, ← h01, mul_zero, mul_zero]⟩
    exact Subsingleton.elim _ _
  · haveI : Nontrivial S := ⟨⟨0, 1, h01⟩⟩
    have heq : (X ^ q - C a * X - C b : S[X]) = X ^ q - (C a * X + C b) := by ring
    rw [heq]
    have hlt : (C a * X + C b : S[X]).natDegree < (X ^ q : S[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (C a * X : S[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le a X).trans (by rw [Polynomial.natDegree_X])
      have h2 : (C b : S[X]).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_C]; omega
      exact ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)).trans_lt (by omega)
    have hdeg : (X ^ q - (C a * X + C b) : S[X]).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (show 1 ≠ q by omega), mul_zero,
      Polynomial.coeff_C, ite_eq_right (show q ≠ 0 by omega), add_zero, sub_zero]

/-- Artin–Schreier monic clearing lemma (`(Int)`):
if `y^q - y = f` (`2 ≤ q`), `w` is integral over `A`, and `w^(h*q) * f` is integral over `A`,
then `z = y * w^h` satisfies `z^q - w^(h*(q-1)) * z = w^(h*q) * f` and is integral over `A`. -/
theorem isIntegral_mul_pow_artinSchreier {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {y w f : R} {q h : ℕ} (hq : 2 ≤ q) (heq : y ^ q - y = f)
    (hw : IsIntegral A w) (hf : IsIntegral A (w ^ (h * q) * f)) :
    IsIntegral A (y * w ^ h) := by
  let S := integralClosure A R
  haveI : Algebra.IsIntegral A S := inferInstanceAs (Algebra.IsIntegral A (integralClosure A R))
  let a : R := w ^ (h * (q - 1))
  let b : R := w ^ (h * q) * f
  have ha : IsIntegral A a := hw.pow (h * (q - 1))
  let aS : S := ⟨a, ha⟩
  let bS : S := ⟨b, hf⟩
  have hhq : h * (q - 1) + h = h * q := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.mul_succ]
  have hz_eq : (y * w ^ h) ^ q - a * (y * w ^ h) - b = 0 := by
    have h1 : (y * w ^ h) ^ q = y ^ q * w ^ (h * q) := by
      rw [mul_pow, ← pow_mul]
    have h2 : a * (y * w ^ h) = y * w ^ (h * q) := by
      dsimp only [a]
      calc
        w ^ (h * (q - 1)) * (y * w ^ h) = y * (w ^ (h * (q - 1)) * w ^ h) := by ring
        _ = y * w ^ (h * (q - 1) + h) := by rw [← pow_add]
        _ = y * w ^ (h * q) := by rw [hhq]
    calc
      (y * w ^ h) ^ q - a * (y * w ^ h) - b
        = (y ^ q - y) * w ^ (h * q) - w ^ (h * q) * f := by rw [h1, h2]; dsimp only [b]; ring
      _ = 0 := by rw [heq]; ring
  have hz_S : IsIntegral S (y * w ^ h) := by
    refine ⟨X ^ q - C aS * X - C bS, monic_X_pow_sub_C_mul_X_sub_C q hq aS bS, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hz_eq
  exact isIntegral_trans (A := S) _ hz_S

/-- Kummer monic clearing lemma (`(Int)`):
if `y^d = f` (`1 ≤ d`) and `w^(h*d) * f` is integral over `A`, then `y * w^h` is integral over `A`. -/
theorem isIntegral_mul_pow_kummer {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {y w f : R} {d h : ℕ} (hd : 1 ≤ d) (heq : y ^ d = f)
    (hf : IsIntegral A (w ^ (h * d) * f)) :
    IsIntegral A (y * w ^ h) := by
  let S := integralClosure A R
  haveI : Algebra.IsIntegral A S := inferInstanceAs (Algebra.IsIntegral A (integralClosure A R))
  let bS : S := ⟨w ^ (h * d) * f, hf⟩
  have hz_S : IsIntegral S (y * w ^ h) := by
    refine ⟨X ^ d - C bS, Polynomial.monic_X_pow_sub_C bS (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change (y * w ^ h) ^ d - w ^ (h * d) * f = 0
    rw [mul_pow, ← pow_mul, heq, mul_comm, sub_self]
  exact isIntegral_trans (A := S) _ hz_S

/-- Moved-infinity clearing identity at a finite place `γ`:
for `xc = (x - c)⁻¹`, `u_γ = (x - γ)⁻¹`, and `w_γ = 1 + (c - γ) * xc`, we have `w_γ * u_γ = xc`. -/
theorem moved_clearing_factor_finite {R : Type*} [CommRing R]
    (x c γ xc uγ : R) (hxc : (x - c) * xc = 1) (huγ : (x - γ) * uγ = 1) :
    (1 + (c - γ) * xc) * uγ = xc := by
  have h1 : (x - γ) * xc = 1 + (c - γ) * xc := by
    calc
      (x - γ) * xc = (x - c) * xc + (c - γ) * xc := by ring
      _ = 1 + (c - γ) * xc := by rw [hxc]
  calc
    (1 + (c - γ) * xc) * uγ = ((x - γ) * xc) * uγ := by rw [h1]
    _ = ((x - γ) * uγ) * xc := by ring
    _ = xc := by rw [huγ, one_mul]

/-- Moved-infinity clearing identity at `∞`:
for `xc = (x - c)⁻¹` and `w_∞ = xc`, we have `w_∞ * x = c * xc + 1`. -/
theorem moved_clearing_factor_infty {R : Type*} [CommRing R]
    (x c xc : R) (hxc : (x - c) * xc = 1) :
    xc * x = c * xc + 1 := by
  linear_combination hxc

/-! ### 2. Pole-order predicate `HasPoleLe` on `LaurentSeries k` -/

/-- A Laurent series `f : LaurentSeries k` has pole order at most `n : ℕ` if all coefficients of
degree `< -n` vanish. -/
def HasPoleLe {k : Type*} [Field k] (n : ℕ) (f : LaurentSeries k) : Prop :=
  ∀ j : ℤ, j < -(n : ℤ) → f.coeff j = 0

/-- A Laurent series `f : LaurentSeries k` vanishes strictly at `0` (`ord ≥ 1`) if all coefficients
of degree `≤ 0` vanish. -/
def IsStrictlyRegular {k : Type*} [Field k] (f : LaurentSeries k) : Prop :=
  ∀ j : ℤ, j ≤ 0 → f.coeff j = 0

theorem hasPoleLe_iff_valuation_le {k : Type*} [Field k] (n : ℕ) (f : LaurentSeries k) :
    HasPoleLe n f ↔ Valued.v f ≤ exp (n : ℤ) := by
  have h : Valued.v f ≤ exp (-(-(n : ℤ))) ↔ ∀ j : ℤ, j < -(n : ℤ) → f.coeff j = 0 :=
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k
  rw [neg_neg] at h
  exact h.symm

theorem isStrictlyRegular_iff_valuation_le {k : Type*} [Field k] (f : LaurentSeries k) :
    IsStrictlyRegular f ↔ Valued.v f ≤ exp (-1 : ℤ) := by
  have h : Valued.v f ≤ exp (-(1 : ℤ)) ↔ ∀ j : ℤ, j < (1 : ℤ) → f.coeff j = 0 :=
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k
  constructor
  · intro hf
    exact h.mpr (fun j hj => hf j (by omega))
  · intro hv j hj
    exact h.mp hv j (by omega)

theorem hasPoleLe_zero_series {k : Type*} [Field k] (n : ℕ) :
    HasPoleLe n (0 : LaurentSeries k) := fun _ _ => HahnSeries.coeff_zero

theorem hasPoleLe_one_series {k : Type*} [Field k] (n : ℕ) :
    HasPoleLe n (1 : LaurentSeries k) := by
  intro j hj
  rw [HahnSeries.coeff_one]
  exact ite_eq_right (by omega)

theorem hasPoleLe_add {k : Type*} [Field k] {n : ℕ} {f g : LaurentSeries k}
    (hf : HasPoleLe n f) (hg : HasPoleLe n g) :
    HasPoleLe n (f + g) := by
  intro j hj
  rw [HahnSeries.coeff_add, hf j hj, hg j hj, add_zero]

theorem hasPoleLe_smul {k : Type*} [Field k] {n : ℕ} (c : k) {f : LaurentSeries k}
    (hf : HasPoleLe n f) :
    HasPoleLe n (c • f) := by
  intro j hj
  rw [HahnSeries.coeff_smul, hf j hj, smul_zero]

theorem hasPoleLe_mono {k : Type*} [Field k] {m n : ℕ} (hmn : m ≤ n) {f : LaurentSeries k}
    (hf : HasPoleLe m f) :
    HasPoleLe n f := fun j hj => hf j (by omega)

theorem hasPoleLe_mul {k : Type*} [Field k] {a b : ℕ} {f g : LaurentSeries k}
    (hf : HasPoleLe a f) (hg : HasPoleLe b g) :
    HasPoleLe (a + b) (f * g) := by
  rw [hasPoleLe_iff_valuation_le] at hf hg ⊢
  rw [map_mul]
  calc
    Valued.v f * Valued.v g ≤ exp (a : ℤ) * exp (b : ℤ) := mul_le_mul' hf hg
    _ = exp ((a : ℤ) + (b : ℤ)) := (WithZero.exp_add (a : ℤ) (b : ℤ)).symm
    _ = exp (((a + b : ℕ) : ℤ)) := by push_cast; rfl

theorem hasPoleLe_pow {k : Type*} [Field k] {a : ℕ} {f : LaurentSeries k}
    (hf : HasPoleLe a f) : ∀ r : ℕ, HasPoleLe (r * a) (f ^ r)
  | 0 => by simpa using hasPoleLe_one_series 0
  | r + 1 => by
      rw [pow_succ, Nat.add_one_mul]
      exact hasPoleLe_mul (hasPoleLe_pow hf r) hf

theorem hasPoleLe_finset_prod {k α : Type*} [Field k] (s : Finset α)
    (f : α → LaurentSeries k) (d : α → ℕ)
    (hf : ∀ i ∈ s, HasPoleLe (d i) (f i)) :
    HasPoleLe (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasPoleLe_one_series 0
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact hasPoleLe_mul (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem hasPoleLe_invX {k : Type*} [Field k] :
    HasPoleLe 1 (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) := by
  intro j hj
  rw [HahnSeries.coeff_single]
  have hne : j ≠ -1 := by omega
  simp [hne, Ne.symm hne]

private theorem laurent_algebraMap_eq_C {k : Type*} [Field k] (a : k) :
    algebraMap k (LaurentSeries k) a = HahnSeries.C a := by
  rw [HahnSeries.algebraMap_apply']
  exact HahnSeries.ofPowerSeries_C _

private theorem laurent_algebraMap_mul_coeff {k : Type*} [Field k] (c : k)
    (f : LaurentSeries k) (j : ℤ) :
    (algebraMap k (LaurentSeries k) c * f).coeff j = c * f.coeff j := by
  rw [laurent_algebraMap_eq_C, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

theorem hasPoleLe_linear_invX {k : Type*} [Field k] (a b : k) :
    HasPoleLe 1 (algebraMap k (LaurentSeries k) a +
      algebraMap k (LaurentSeries k) b * HahnSeries.single (-1 : ℤ) (1 : k)) := by
  have ha : HasPoleLe 1 (algebraMap k (LaurentSeries k) a) := by
    intro j hj
    rw [laurent_algebraMap_eq_C]
    simp [HahnSeries.C_apply, HahnSeries.coeff_single, show j ≠ 0 by omega, show (0 : ℤ) ≠ j by omega]
  have hb : HasPoleLe 1 (algebraMap k (LaurentSeries k) b * HahnSeries.single (-1 : ℤ) (1 : k)) := by
    intro j hj
    rw [laurent_algebraMap_eq_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    simp [HahnSeries.coeff_single, show j ≠ -1 by omega, show (-1 : ℤ) ≠ j by omega]
  exact hasPoleLe_add ha hb

theorem isStrictlyRegular_mul_of_isStrictlyRegular {k : Type*} [Field k]
    {f g : LaurentSeries k} (hf : IsStrictlyRegular f) (hg : IsStrictlyRegular g) :
    IsStrictlyRegular (f * g) := by
  rw [isStrictlyRegular_iff_valuation_le] at hf hg ⊢
  rw [map_mul]
  calc
    Valued.v f * Valued.v g ≤ exp (-1 : ℤ) * exp (-1 : ℤ) := mul_le_mul' hf hg
    _ = exp ((-1 : ℤ) + (-1 : ℤ)) := (WithZero.exp_add (-1 : ℤ) (-1 : ℤ)).symm
    _ ≤ exp (-1 : ℤ) := WithZero.exp_le_exp.mpr (by omega)

theorem isStrictlyRegular_finset_prod {k α : Type*} [Field k] (s : Finset α)
    (hs : s.Nonempty) (f : α → LaurentSeries k)
    (hf : ∀ i ∈ s, IsStrictlyRegular (f i)) :
    IsStrictlyRegular (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp [hf a (Finset.mem_singleton_self a)]
      · exact isStrictlyRegular_mul_of_isStrictlyRegular
          (hf a (Finset.mem_insert_self a t))
          (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem hahn_single_neg_one_pow {k : Type*} [Field k] :
    ∀ r : ℕ, (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) ^ r =
      HahnSeries.single (-(r : ℤ)) (1 : k)
  | 0 => by
      rw [pow_zero]
      ext j
      by_cases h : j = 0
      · subst j; simp
      · simp [HahnSeries.coeff_one, HahnSeries.coeff_single, h, Ne.symm h]
  | r + 1 => by
      rw [pow_succ, hahn_single_neg_one_pow r, HahnSeries.single_mul_single, one_mul]
      congr 1
      push_cast
      ring

private theorem hahn_coeff_finset_sum {k α : Type*} [Field k] (s : Finset α)
    (f : α → LaurentSeries k) (j : ℤ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.coeff_zero]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- Evaluating a polynomial `p : k[X]` at `invX = HahnSeries.single (-1) 1` puts `p.coeff d`
in the `(-d)`-th Laurent coefficient. -/
theorem poly_aeval_invX_coeff_neg {k : Type*} [Field k] (p : k[X]) (d : ℕ) :
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) p).coeff (-(d : ℤ)) =
      p.coeff d := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [map_sum, hahn_coeff_finset_sum]
  have hterm : ∀ r : ℕ,
      (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k)
        (C (p.coeff r) * X ^ r)).coeff (-(d : ℤ)) =
        if r = d then p.coeff r else 0 := by
    intro r
    rw [map_mul, aeval_C, map_pow, aeval_X, hahn_single_neg_one_pow r,
      laurent_algebraMap_eq_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
      mul_one, HahnSeries.coeff_single]
    by_cases hrd : r = d
    · subst hrd; simp
    · have hne : (-(d : ℤ)) ≠ (-(r : ℤ)) := by omega
      simp [hrd, hne, Ne.symm hne]
  have hsum :
      (∑ r ∈ Finset.range (p.natDegree + 1),
        (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k)
          (C (p.coeff r) * X ^ r)).coeff (-(d : ℤ))) =
        ∑ r ∈ Finset.range (p.natDegree + 1), if r = d then p.coeff r else 0 :=
    Finset.sum_congr rfl fun r _ => hterm r
  rw [hsum]
  by_cases hd : d < p.natDegree + 1
  · rw [Finset.sum_eq_single d]
    · simp
    · intro r _ hrd; simp [hrd]
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro r hr
      have hrlt : r < p.natDegree + 1 := Finset.mem_range.mp hr
      simp [show r ≠ d by omega]

/-- A polynomial whose `invX`-evaluation has pole order `≤ N` has `natDegree ≤ N`. -/
theorem natDegree_le_of_hasPoleLe_aeval_invX {k : Type*} [Field k] (p : k[X]) (N : ℕ)
    (hp : HasPoleLe N (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) p)) :
    p.natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  rw [← poly_aeval_invX_coeff_neg p d]
  exact hp (-(d : ℤ)) (by omega)

/-- A polynomial whose `invX`-evaluation is strictly regular (`ord ≥ 1`) must be `0`. -/
theorem poly_eq_zero_of_isStrictlyRegular_aeval_invX {k : Type*} [Field k] (p : k[X])
    (hp : IsStrictlyRegular
      (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) p)) :
    p = 0 := by
  ext d
  rw [Polynomial.coeff_zero, ← poly_aeval_invX_coeff_neg p d]
  exact hp (-(d : ℤ)) (by omega)

/-! ### 3. PowerSeries zero-order = `rootMultiplicity` & sum bound -/

private theorem constantCoeff_aeval_C_add_X {k : Type*} [Field k] (q : k[X]) (a : k) :
    PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) q) =
      q.eval a := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        map_mul, map_pow, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rfl

/-- For any nonzero polynomial `p : k[X]` and `a : k`, the `PowerSeries` order of `p(a + X)`
equals `p.rootMultiplicity a`. -/
theorem order_aeval_C_add_X_eq_rootMultiplicity {k : Type*} [Field k]
    (p : k[X]) (hp : p ≠ 0) (a : k) :
    (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p).order =
      (p.rootMultiplicity a : ℕ∞) := by
  set r := p.rootMultiplicity a
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p a
  have hq_eval : q.eval a ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (X - C a) ^ (r + 1) ∣ p := by
      refine ⟨s, ?_⟩
      rw [hq, hs, pow_succ]
      ring
    have hle : r + 1 ≤ r := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd
    omega
  let φ : k[X] →ₐ[k] PowerSeries k := Polynomial.aeval (PowerSeries.C a + PowerSeries.X : PowerSeries k)
  have hlin : φ (X - C a) = PowerSeries.X := by
    dsimp only [φ]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact add_sub_cancel_left (PowerSeries.C a) PowerSeries.X
  have hφp : φ p = PowerSeries.X ^ r * φ q := by
    rw [hq, map_mul, map_pow, hlin]
  have hord_X : (PowerSeries.X : PowerSeries k).order = (1 : ℕ∞) := by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨by simp [PowerSeries.coeff_X], fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp [PowerSeries.coeff_X]
  have hord_q : (φ q).order = (0 : ℕ∞) := by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_aeval_C_add_X]
    exact hq_eval
  change (φ p).order = (r : ℕ∞)
  rw [hφp, PowerSeries.order_mul, PowerSeries.order_pow, hord_X, hord_q, add_zero,
    nsmul_eq_mul, mul_one]

private theorem natDegree_finset_prod_monic {k α : Type*} [Field k] (s : Finset α)
    (f : α → k[X]) (hmon : ∀ a ∈ s, (f a).Monic) :
    (∏ a ∈ s, f a).natDegree = ∑ a ∈ s, (f a).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hma := hmon a (Finset.mem_insert_self a t)
      have hmt : (∏ b ∈ t, f b).Monic :=
        Polynomial.monic_prod_of_monic t f (fun b hb => hmon b (Finset.mem_insert_of_mem hb))
      rw [Polynomial.natDegree_mul hma.ne_zero hmt.ne_zero,
        ih (fun b hb => hmon b (Finset.mem_insert_of_mem hb))]

/-- Sum of root multiplicities over any finite set `S : Finset k` is at most `p.natDegree`. -/
theorem sum_rootMultiplicity_le_natDegree {k : Type*} [Field k]
    (p : k[X]) (hp : p ≠ 0) (S : Finset k) :
    ∑ a ∈ S, p.rootMultiplicity a ≤ p.natDegree := by
  have hcop : Set.Pairwise (S : Set k)
      (Function.onFun IsCoprime (fun a => (X - C a) ^ p.rootMultiplicity a)) := by
    intro a _ b _ hab
    apply IsCoprime.pow
    refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc
      C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
        = C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  have hdvd : (∏ a ∈ S, (X - C a) ^ p.rootMultiplicity a) ∣ p :=
    Finset.prod_dvd_of_coprime hcop (fun a _ => Polynomial.pow_rootMultiplicity_dvd p a)
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hp
  have hmon : ∀ a ∈ S, ((X - C a : k[X]) ^ p.rootMultiplicity a).Monic :=
    fun a _ => (Polynomial.monic_X_sub_C a).pow _
  rw [natDegree_finset_prod_monic S _ hmon] at hdeg
  have hterm : ∀ a ∈ S, ((X - C a : k[X]) ^ p.rootMultiplicity a).natDegree =
      p.rootMultiplicity a := fun a _ => by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rwa [Finset.sum_congr rfl hterm] at hdeg

/-! ### 4. Intrinsic budget spaces `V n` (`(V)`) and `PointBoundData` obligations -/

/-- Intrinsic pole-budget space `V n` at moved infinity: elements of `R` integral over `k[X]`
whose `κ`-indexed Laurent branches at `x' = ∞` all have pole order at most `n`. -/
def intrinsicSpace {k R κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R]
    (brInf : κ → (R →ₐ[k] LaurentSeries k)) (n : ℕ) : Submodule k R where
  carrier := {g : R | IsIntegral (k[X]) g ∧ ∀ β : κ, HasPoleLe n (brInf β g)}
  zero_mem' := ⟨isIntegral_zero, fun β => by rw [map_zero]; exact hasPoleLe_zero_series n⟩
  add_mem' := fun {x y} hx hy =>
    ⟨hx.1.add hy.1, fun β => by rw [map_add]; exact hasPoleLe_add (hx.2 β) (hy.2 β)⟩
  smul_mem' := fun c {x} hx =>
    ⟨by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k (k[X]) R c]
      exact isIntegral_algebraMap.mul hx.1,
     fun β j hj => by
       rw [Algebra.smul_def, map_mul, (brInf β).commutes c, laurent_algebraMap_mul_coeff,
         hx.2 β j hj, mul_zero]⟩

theorem intrinsicSpace_mono {k R κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R]
    (brInf : κ → (R →ₐ[k] LaurentSeries k)) :
    Monotone (intrinsicSpace (k := k) (R := R) brInf) := by
  intro m n hmn g hg
  exact ⟨hg.1, fun β => hasPoleLe_mono hmn (hg.2 β)⟩

theorem intrinsicSpace_mul {k R κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R]
    (brInf : κ → (R →ₐ[k] LaurentSeries k)) (a b : ℕ) :
    intrinsicSpace (k := k) (R := R) brInf a * intrinsicSpace (k := k) (R := R) brInf b ≤
      intrinsicSpace (k := k) (R := R) brInf (a + b) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  exact ⟨hx.1.mul hy.1, fun β => by rw [map_mul]; exact hasPoleLe_mul (hx.2 β) (hy.2 β)⟩

/-- `V_fin`: `intrinsicSpace brInf n` is finite-dimensional over `k` via injectivity of the
principal-part + constant-term coefficient map `V n → (κ → Fin (n + 1) → k)`. -/
theorem intrinsicSpace_finiteDimensional {k R κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R] [Fintype κ] (hκ : Nonempty κ)
    (brInf : κ → (R →ₐ[k] LaurentSeries k))
    (normPoly : R → k[X])
    (hnorm_ne : ∀ g, IsIntegral (k[X]) g → g ≠ 0 → normPoly g ≠ 0)
    (hnorm_inf : ∀ g, IsIntegral (k[X]) g →
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) (normPoly g) =
        ∏ β : κ, brInf β g)
    (n : ℕ) :
    FiniteDimensional k (intrinsicSpace (k := k) (R := R) brInf n) := by
  let Φ : intrinsicSpace (k := k) (R := R) brInf n →ₗ[k] (κ → Fin (n + 1) → k) :=
    { toFun := fun g β j => (brInf β g.1).coeff (-(j.val : ℤ))
      map_add' := fun x y => by
        funext β j
        change (brInf β (x.1 + y.1)).coeff (-(j.val : ℤ)) =
          (brInf β x.1).coeff (-(j.val : ℤ)) + (brInf β y.1).coeff (-(j.val : ℤ))
        rw [map_add, HahnSeries.coeff_add]
      map_smul' := fun c x => by
        funext β j
        change (brInf β (c • x.1)).coeff (-(j.val : ℤ)) =
          c • (brInf β x.1).coeff (-(j.val : ℤ))
        rw [Algebra.smul_def, map_mul, (brInf β).commutes c, laurent_algebraMap_mul_coeff,
          smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ h12
    have hsub : g₁ - g₂ = 0 := by
      have hg : Φ (g₁ - g₂) = 0 := by rw [map_sub, h12, sub_self]
      set g := g₁ - g₂
      apply Subtype.ext
      change g.1 = 0
      by_contra hne
      have hreg : ∀ β : κ, IsStrictlyRegular (brInf β g.1) := by
        intro β r hr
        by_cases hlt : r < -(n : ℤ)
        · exact g.2.2 β r hlt
        · have hge : -(n : ℤ) ≤ r := le_of_not_gt hlt
          have hneg : (0 : ℤ) ≤ -r := by omega
          have hj_coe : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg hneg
          let j : ℕ := (-r).toNat
          have hj_lt : j < n + 1 := by dsimp only [j]; omega
          have hj_eq : -(j : ℤ) = r := by dsimp only [j]; omega
          have h0 := congrFun (congrFun hg β) ⟨j, hj_lt⟩
          change (brInf β g.1).coeff (-(j : ℤ)) = 0 at h0
          rwa [hj_eq] at h0
      obtain ⟨β₀⟩ := hκ
      have hprod_reg : IsStrictlyRegular (∏ β : κ, brInf β g.1) :=
        isStrictlyRegular_finset_prod Finset.univ ⟨β₀, Finset.mem_univ β₀⟩ (fun β => brInf β g.1)
          (fun β _ => hreg β)
      rw [← hnorm_inf g.1 g.2.1] at hprod_reg
      exact hnorm_ne g.1 g.2.1 hne
        (poly_eq_zero_of_isStrictlyRegular_aeval_invX (normPoly g.1) hprod_reg)
    exact sub_eq_zero.mp hsub
  exact FiniteDimensional.of_injective Φ hΦ_inj

set_option maxHeartbeats 1000000 in
/-- `V_dim`: from a cleared `k[X]`-linearly independent family `b' : ι → R` (`|ι| = m`) with
`b' i ∈ V (c i)` and `D ≥ max(max c_i, 1 + ∑ c_i - m)`, proves
`m * n + 1 ≤ Module.finrank k (V n) + D` for every `n ≥ D`. -/
theorem intrinsicSpace_finrank_ge {k R κ ι : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R] [Fintype ι]
    (brInf : κ → (R →ₐ[k] LaurentSeries k))
    (hbrInf_X : ∀ β : κ, brInf β (algebraMap (k[X]) R X) = HahnSeries.single (-1 : ℤ) (1 : k))
    (m D : ℕ) (hcard_ι : Fintype.card ι = m)
    (b' : ι → R) (hb'_ind : LinearIndependent (k[X]) b')
    (c : ι → ℕ) (hb'_mem : ∀ i : ι, b' i ∈ intrinsicSpace (k := k) (R := R) brInf (c i))
    (hc_le_D : ∀ i : ι, c i ≤ D)
    (hD_sum : ∑ i : ι, c i + 1 ≤ m + D)
    (n : ℕ) (hn : D ≤ n)
    [FiniteDimensional k (intrinsicSpace (k := k) (R := R) brInf n)] :
    m * n + 1 ≤ Module.finrank k (intrinsicSpace (k := k) (R := R) brInf n) + D := by
  let J := Σ i : ι, Fin (n - c i + 1)
  have hmem_term : ∀ (i : ι) (j : Fin (n - c i + 1)),
      algebraMap (k[X]) R (X ^ j.val) * b' i ∈ intrinsicSpace (k := k) (R := R) brInf n := by
    intro i j
    have hci_le : c i ≤ n := (hc_le_D i).trans hn
    have hj_lt : j.val < n - c i + 1 := j.isLt
    refine ⟨isIntegral_algebraMap.mul (hb'_mem i).1, fun β => ?_⟩
    rw [map_mul, map_pow, map_pow, hbrInf_X β]
    have hpow : HasPoleLe j.val ((HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) ^ j.val) := by
      simpa only [mul_one] using hasPoleLe_pow hasPoleLe_invX j.val
    exact hasPoleLe_mono (by omega) (hasPoleLe_mul hpow ((hb'_mem i).2 β))
  let ψ : (J → k) →ₗ[k] intrinsicSpace (k := k) (R := R) brInf n :=
    { toFun := fun a =>
        ⟨∑ p : J, a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1), by
          classical
          have hmem : ∀ s : Finset J,
              (∑ p ∈ s, a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1)) ∈
                intrinsicSpace (k := k) (R := R) brInf n := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact (intrinsicSpace (k := k) (R := R) brInf n).zero_mem
            | insert p s hp ih =>
              rw [Finset.sum_insert hp]
              exact (intrinsicSpace (k := k) (R := R) brInf n).add_mem
                ((intrinsicSpace (k := k) (R := R) brInf n).smul_mem (a p) (hmem_term p.1 p.2)) ih
          exact hmem Finset.univ⟩
      map_add' := fun a₁ a₂ => by
        apply Subtype.ext
        change (∑ p : J, (a₁ p + a₂ p) • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1)) =
          (∑ p : J, a₁ p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1)) +
            (∑ p : J, a₂ p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => add_smul (a₁ p) (a₂ p) _
      map_smul' := fun r a => by
        apply Subtype.ext
        change (∑ p : J, (r * a p) • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1)) =
          r • (∑ p : J, a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1))
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => mul_smul r (a p) _ }
  have hψ_inj : Function.Injective ψ := by
    intro a₁ a₂ h12
    have hsub : a₁ - a₂ = 0 := by
      have ha : ψ (a₁ - a₂) = 0 := by rw [map_sub, h12, sub_self]
      set a := a₁ - a₂
      have hsum0 : (∑ p : J, a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1)) = 0 :=
        congrArg Subtype.val ha
      let P : ι → k[X] := fun i => ∑ j : Fin (n - c i + 1), C (a ⟨i, j⟩) * X ^ j.val
      have hlin0 : (∑ i : ι, P i • b' i) = 0 := by
        calc
          (∑ i : ι, P i • b' i)
            = ∑ i : ι, ∑ j : Fin (n - c i + 1),
                a ⟨i, j⟩ • (algebraMap (k[X]) R (X ^ j.val) * b' i) := by
              apply Finset.sum_congr rfl
              intro i _
              dsimp only [P]
              rw [Finset.sum_smul]
              apply Finset.sum_congr rfl
              intro j _
              rw [Algebra.smul_def, map_mul, ← Polynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply k (k[X]) R, mul_assoc, ← Algebra.smul_def]
          _ = ∑ p : J, a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1) :=
              (Fintype.sum_sigma (fun p : J =>
                a p • (algebraMap (k[X]) R (X ^ p.2.val) * b' p.1))).symm
          _ = 0 := hsum0
      have hP0 : ∀ i : ι, P i = 0 := Fintype.linearIndependent_iff.mp hb'_ind P hlin0
      funext ⟨i, j⟩
      have hcoeff := congrArg (fun q : k[X] => q.coeff j.val) (hP0 i)
      rw [Polynomial.coeff_zero] at hcoeff
      dsimp only [P] at hcoeff
      rw [Polynomial.finsetSum_coeff] at hcoeff
      have hsingle : (∑ r : Fin (n - c i + 1), (C (a ⟨i, r⟩) * X ^ r.val).coeff j.val) = a ⟨i, j⟩ := by
        rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro r _ hrj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h => hrj (Fin.ext h.symm)), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rwa [hsingle] at hcoeff
    exact sub_eq_zero.mp hsub
  have hle_rank : Fintype.card J ≤ Module.finrank k (intrinsicSpace (k := k) (R := R) brInf n) := by
    have h := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rwa [Module.finrank_fintype_fun_eq_card k] at h
  have hcard_J_add : Fintype.card J + ∑ i : ι, c i = m * n + m := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : ι, n - c i + 1 + c i = n + 1 := fun i => by
      have hci : c i ≤ n := (hc_le_D i).trans hn
      omega
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      hcard_ι, smul_eq_mul, mul_add, mul_one]
  omega

open Classical in
/-- `zero_count`: for any nonzero `g ∈ V L`, the sum of branch orders over all points `φ ∈ Pts`
is at most `(m * L : ℕ∞)`. -/
theorem intrinsicSpace_zero_count {k R κ : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra (k[X]) R] [IsScalarTower k (k[X]) R] [Fintype κ]
    (m : ℕ) (hcard_κ : Fintype.card κ = m)
    (brInf : κ → (R →ₐ[k] LaurentSeries k))
    (Pts : Finset (R →ₐ[k] k))
    (br : (R →ₐ[k] k) → (R →ₐ[k] PowerSeries k))
    (normPoly : R → k[X])
    (hnorm_ne : ∀ g, IsIntegral (k[X]) g → g ≠ 0 → normPoly g ≠ 0)
    (hnorm_inf : ∀ g, IsIntegral (k[X]) g →
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) (normPoly g) =
        ∏ β : κ, brInf β g)
    (hnorm_good : ∀ g, IsIntegral (k[X]) g →
      ∀ a ∈ Pts.image (fun φ => φ (algebraMap (k[X]) R X)),
        (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) (normPoly g)).order =
          ∑ φ ∈ Pts.filter (fun φ => φ (algebraMap (k[X]) R X) = a), (br φ g).order)
    (L : ℕ) (g : R) (hg : g ∈ intrinsicSpace (k := k) (R := R) brInf L) (hne : g ≠ 0) :
    (∑ φ ∈ Pts, (br φ g).order) ≤ ((m * L : ℕ) : ℕ∞) := by
  have hNp_ne : normPoly g ≠ 0 := hnorm_ne g hg.1 hne
  have hNp_pole : HasPoleLe (m * L)
      (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k) (normPoly g)) := by
    rw [hnorm_inf g hg.1]
    have hprod := hasPoleLe_finset_prod Finset.univ (fun β : κ => brInf β g) (fun _ => L)
      (fun β _ => hg.2 β)
    simpa only [Finset.sum_const, Finset.card_univ, hcard_κ, smul_eq_mul] using hprod
  have hNp_deg : (normPoly g).natDegree ≤ m * L :=
    natDegree_le_of_hasPoleLe_aeval_invX (normPoly g) (m * L) hNp_pole
  let img := Pts.image (fun φ => φ (algebraMap (k[X]) R X))
  have hfib :
      (∑ φ ∈ Pts, (br φ g).order) =
        ∑ a ∈ img, ∑ φ ∈ Pts.filter (fun φ => φ (algebraMap (k[X]) R X) = a), (br φ g).order := by
    exact (Finset.sum_fiberwise_of_maps_to (g := fun φ => φ (algebraMap (k[X]) R X))
      (fun φ hφ => Finset.mem_image_of_mem _ hφ) (fun φ => (br φ g).order)).symm
  rw [hfib]
  have hcongr :
      (∑ a ∈ img, ∑ φ ∈ Pts.filter (fun φ => φ (algebraMap (k[X]) R X) = a), (br φ g).order) =
        ∑ a ∈ img, ((normPoly g).rootMultiplicity a : ℕ∞) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← hnorm_good g hg.1 a ha, order_aeval_C_add_X_eq_rootMultiplicity (normPoly g) hNp_ne a]
  rw [hcongr]
  have hcast :
      (∑ a ∈ img, ((normPoly g).rootMultiplicity a : ℕ∞)) =
        ((∑ a ∈ img, (normPoly g).rootMultiplicity a : ℕ) : ℕ∞) := by
    induction img using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
  rw [hcast]
  exact_mod_cast (sum_rootMultiplicity_le_natDegree (normPoly g) hNp_ne img).trans hNp_deg

/-! ### 5. Laurent branch diagonalisation at moved infinity (with column scaling) -/

/-- Matrix conjugation over `LaurentSeries k` (works identically for scaled/cleared bases at `∞`). -/
theorem laurent_branchMatrix_mul_leftMulMatrix_map {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* LaurentSeries k)
    (τ : ι → (R →+* LaurentSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (g : R) :
    Matrix.of (fun β I => τ β (b I)) * (Algebra.leftMulMatrix b g).map φ =
      Matrix.diagonal (fun β => τ β g) * Matrix.of (fun β I => τ β (b I)) := by
  apply Matrix.ext
  intro β J
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.of_apply, Matrix.map_apply]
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

/-- Branch diagonalisation over `LaurentSeries k`: if the Laurent branch matrix has nonzero
determinant (for example, after scaling columns of a split `PowerSeries` basis by powers of
`HahnSeries.single (-1) 1`), then `φ (Algebra.norm A g) = ∏ β, τ β g`. -/
theorem norm_map_eq_prod_branches_laurent {A R k ι : Type*}
    [CommRing A] [CommRing R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (φ : A →+* LaurentSeries k)
    (τ : ι → (R →+* LaurentSeries k))
    (hcompat : ∀ β a, τ β (algebraMap A R a) = φ a)
    (hdet : (Matrix.of fun β I => τ β (b I)).det ≠ 0)
    (g : R) :
    φ (Algebra.norm A g) = ∏ β : ι, τ β g := by
  letI : Module.Free A R := Module.Free.of_basis b
  letI : Module.Finite A R := Module.Finite.of_basis b
  have hconj := congrArg Matrix.det (laurent_branchMatrix_mul_leftMulMatrix_map b φ τ hcompat g)
  have hd := RingHom.map_det φ (Algebra.leftMulMatrix b g)
  change _ = ((Algebra.leftMulMatrix b g).map φ).det at hd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← hd,
    ← Algebra.norm_eq_matrix_det b g] at hconj
  rw [mul_comm (∏ β : ι, τ β g)] at hconj
  exact mul_left_cancel₀ hdet hconj

/-- Scaling each column `I` of a matrix over `LaurentSeries k` by a nonzero scalar `s I`
preserves non-vanishing of the determinant (handles cleared-basis scaling at moved `∞`). -/
theorem det_col_scaled_ne_zero {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (LaurentSeries k)) (s : ι → LaurentSeries k)
    (hM : M.det ≠ 0) (hs : ∀ I, s I ≠ 0) :
    (Matrix.of fun β I => M β I * s I).det ≠ 0 := by
  have hmul : Matrix.of (fun β I => M β I * s I) = M * Matrix.diagonal s := by
    apply Matrix.ext
    intro β I
    simp [Matrix.mul_diagonal]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun I _ => hs I)

end
end HayesCharacters.PointBound

#print axioms HayesCharacters.PointBound.isIntegral_mul_pow_artinSchreier
#print axioms HayesCharacters.PointBound.isIntegral_mul_pow_kummer
#print axioms HayesCharacters.PointBound.moved_clearing_factor_finite
#print axioms HayesCharacters.PointBound.moved_clearing_factor_infty
#print axioms HayesCharacters.PointBound.natDegree_le_of_hasPoleLe_aeval_invX
#print axioms HayesCharacters.PointBound.order_aeval_C_add_X_eq_rootMultiplicity
#print axioms HayesCharacters.PointBound.sum_rootMultiplicity_le_natDegree
#print axioms HayesCharacters.PointBound.intrinsicSpace_finiteDimensional
#print axioms HayesCharacters.PointBound.intrinsicSpace_finrank_ge
#print axioms HayesCharacters.PointBound.intrinsicSpace_zero_count

#print axioms HayesCharacters.PointBound.norm_map_eq_prod_branches_laurent
#print axioms HayesCharacters.PointBound.det_col_scaled_ne_zero
