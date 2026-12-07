/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-! # WildNormSurjAndDict -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters.LangFiberCorrespondence

noncomputable section
open Classical

/-! ### 1. Characteristic-`p` Frobenius endomorphisms and finite-field trace surjectivity -/

/-- `q`-power Frobenius endomorphism `x ↦ x ^ q` on a field of characteristic `p` with `q = p ^ f`. -/
def frobPowHom (E : Type*) [Field E] (p f : ℕ) [CharP E p] [Fact p.Prime] (i : ℕ) : E →+* E :=
  iterateFrobenius E p (f * i)

theorem frobPowHom_apply (E : Type*) [Field E] (p f : ℕ) [CharP E p] [Fact p.Prime] (i : ℕ) (x : E) :
    frobPowHom E p f i x = x ^ ((p ^ f) ^ i) := by
  change x ^ (p ^ (f * i)) = x ^ ((p ^ f) ^ i)
  rw [pow_mul]

/-- Subfield characterization: `Set.range ι = {y : E | y ^ Fintype.card F = y}`. -/
theorem range_ringHom_eq_fixed {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι : F →+* E) :
    Set.range ι = {y : E | y ^ Fintype.card F = y} := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card (α := F)
  let P : E[X] := X ^ q - X
  have hPne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : E[X] => p.coeff q) h0
    dsimp only [P] at h1
    rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ q by omega), sub_zero, coeff_zero] at h1
    exact one_ne_zero h1
  have hPdeg : P.natDegree = q := by
    dsimp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_X, natDegree_X_pow]; omega
  let R : Finset E := P.roots.toFinset
  have hRcard : R.card ≤ q :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg.le)
  let img : Finset E := Finset.univ.image ι
  have himg_card : img.card = q := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
  have hsub : img ⊆ R := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hPne, Polynomial.IsRoot.def]
    dsimp only [P, q]
    rw [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card a, sub_self]
  have heq : img = R := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    change (ι a) ^ Fintype.card F = ι a
    rw [← map_pow, FiniteField.pow_card a]
  · intro hy
    have hyR : y ∈ R := by
      rw [Multiset.mem_toFinset, mem_roots hPne, Polynomial.IsRoot.def]
      dsimp only [P, q]
      rw [eval_sub, eval_pow, eval_X]
      exact sub_eq_zero.mpr hy
    rw [← heq] at hyR
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hyR
    exact ⟨a, ha⟩

/-- Explicit Frobenius trace `Tr_{E/F}(x) = ∑_{i < r} x ^ (q ^ i)`. -/
def frobTrace {E : Type*} [Field E] (q r : ℕ) (x : E) : E :=
  ∑ i ∈ Finset.range r, x ^ (q ^ i)

theorem frobTrace_mem_range {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (x : E) :
    frobTrace (p ^ f) r x ∈ Set.range ι := by
  rw [range_ringHom_eq_fixed ι, Set.mem_ofPred_eq, hq]
  let φ : E →+* E := frobPowHom E p f 1
  have hφ : ∀ z : E, φ z = z ^ (p ^ f) := fun z => by
    simpa only [pow_one] using frobPowHom_apply E p f 1 z
  rw [← hφ]
  unfold frobTrace
  rw [map_sum]
  have hterm : ∀ i : ℕ, φ (x ^ ((p ^ f) ^ i)) = x ^ ((p ^ f) ^ (i + 1)) := by
    intro i
    rw [hφ, ← pow_mul, pow_succ]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hshift :
      (∑ i ∈ Finset.range r, x ^ ((p ^ f) ^ (i + 1))) + x ^ ((p ^ f) ^ 0) =
        (∑ i ∈ Finset.range r, x ^ ((p ^ f) ^ i)) + x ^ ((p ^ f) ^ r) := by
    have h1 := Finset.sum_range_succ' (fun i => x ^ ((p ^ f) ^ i)) r
    have h2 := Finset.sum_range_succ (fun i => x ^ ((p ^ f) ^ i)) r
    rw [← h1, h2]
  have hfix : x ^ ((p ^ f) ^ r) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  rw [pow_zero, pow_one, hfix] at hshift
  exact add_right_cancel hshift

theorem exists_frobTrace_ne_zero {E : Type*} [Field E] [Fintype E]
    (q r : ℕ) (hq : 2 ≤ q) (hr : 0 < r) (hcard : Fintype.card E = q ^ r) :
    ∃ x : E, frobTrace q r x ≠ 0 := by
  let P : E[X] := ∑ i ∈ Finset.range r, X ^ (q ^ i)
  have hqpow_lt : ∀ i < r - 1, q ^ i < q ^ (r - 1) :=
    fun i hi => Nat.pow_lt_pow_right (by omega) hi
  have hP_eval : ∀ x : E, P.eval x = frobTrace q r x := by
    intro x
    dsimp only [P, frobTrace]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_pow, eval_X]
  have hP_coeff : P.coeff (q ^ (r - 1)) = 1 := by
    dsimp only [P]
    rw [finsetSum_coeff, Finset.sum_eq_single (r - 1)]
    · rw [coeff_X_pow_self]
    · intro i hi hne
      have hilt : i < r := Finset.mem_range.mp hi
      have hlt : i < r - 1 := by omega
      have hqne : q ^ i ≠ q ^ (r - 1) := (hqpow_lt i hlt).ne
      rw [coeff_X_pow, ite_eq_right hqne.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hP_ne : P ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hP_coeff
    exact zero_ne_one hP_coeff
  have hP_deg : P.natDegree ≤ q ^ (r - 1) := by
    dsimp only [P]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change (Finset.range r).sup (fun i => (X ^ q ^ i : E[X]).natDegree) ≤ q ^ (r - 1)
    rw [Finset.sup_le_iff]
    intro i hi
    have hilt : i < r := Finset.mem_range.mp hi
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdeg_lt_card : P.natDegree < Fintype.card E := by
    have hlt : q ^ (r - 1) < q ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  by_contra hall
  have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval x]
    by_contra hne
    exact hall ⟨x, hne⟩
  have hle : Fintype.card E ≤ P.natDegree := by
    calc
      Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  omega

/-- **Unconditional finite-field trace surjectivity** (including when `char F ∣ r`):
for every `a : F`, there exists `x : E` with `frobTrace (p ^ f) r x = ι a`. -/
theorem frobTrace_surjective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (a : F) :
    ∃ x : E, frobTrace (p ^ f) r x = ι a := by
  have hq2 : 2 ≤ p ^ f := by rw [← hq]; exact Fintype.one_lt_card (α := F)
  obtain ⟨x₀, hx₀⟩ := exists_frobTrace_ne_zero (p ^ f) r hq2 hr hcard
  obtain ⟨b, hb⟩ := frobTrace_mem_range p f r ι hq hcard hr x₀
  have hb_ne : b ≠ 0 := fun h0 => hx₀ (by rw [← hb, h0, map_zero])
  refine ⟨ι (a * b⁻¹) * x₀, ?_⟩
  have hfix : ∀ (c : F) (i : ℕ), (ι c) ^ ((p ^ f) ^ i) = ι c := by
    intro c i
    induction i with
    | zero => simp
    | succ i ih =>
        rw [pow_succ, pow_mul, ih, ← hq, ← map_pow, FiniteField.pow_card c]
  unfold frobTrace
  have hterm : ∀ i : ℕ, (ι (a * b⁻¹) * x₀) ^ ((p ^ f) ^ i) =
      ι (a * b⁻¹) * x₀ ^ ((p ^ f) ^ i) := by
    intro i
    rw [mul_pow, hfix (a * b⁻¹) i]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  change ι (a * b⁻¹) * frobTrace (p ^ f) r x₀ = ι a
  rw [← hb, ← map_mul, mul_assoc, inv_mul_cancel₀ hb_ne, mul_one]

/-! ### 2. Polynomial Frobenius norm & `1 + U^j` trace-filtration surjectivity -/

/-- Polynomial Frobenius norm `∏_{i < r} P^{(q^i)}` on `E[X]`. -/
def polyFrobNorm {E : Type*} [Field E] (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (P : E[X]) : E[X] :=
  ∏ i ∈ Finset.range r, P.map (frobPowHom E p f i)

theorem polyFrobNorm_one {E : Type*} [Field E] (p f r : ℕ) [Fact p.Prime] [CharP E p] :
    polyFrobNorm p f r (1 : E[X]) = 1 := by
  unfold polyFrobNorm
  simp

theorem polyFrobNorm_mul {E : Type*} [Field E] (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (P Q : E[X]) :
    polyFrobNorm p f r (P * Q) = polyFrobNorm p f r P * polyFrobNorm p f r Q := by
  unfold polyFrobNorm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Polynomial.map_mul _

theorem polyFrobNorm_coeff_zero {E : Type*} [Field E] (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (P : E[X]) :
    (polyFrobNorm p f r P).coeff 0 = ∏ i ∈ Finset.range r, (P.coeff 0) ^ ((p ^ f) ^ i) := by
  unfold polyFrobNorm
  have hprod : ∀ (s : Finset ℕ) (g : ℕ → E[X]),
      (∏ i ∈ s, g i).coeff 0 = ∏ i ∈ s, (g i).coeff 0 := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, frobPowHom_apply]

theorem polyFrobNorm_mem_range_map {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (P : E[X]) :
    ∃ R : F[X], R.map ι = polyFrobNorm p f r P := by
  let φ : E →+* E := frobPowHom E p f 1
  have hφ : ∀ z : E, φ z = z ^ (p ^ f) := fun z => by
    simpa only [pow_one] using frobPowHom_apply E p f 1 z
  have hmap_fix : (polyFrobNorm p f r P).map φ = polyFrobNorm p f r P := by
    unfold polyFrobNorm
    rw [Polynomial.map_prod]
    have hcomp : ∀ i : ℕ, (P.map (frobPowHom E p f i)).map φ =
        P.map (frobPowHom E p f (i + 1)) := by
      intro i
      rw [Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro z
      simp only [RingHom.comp_apply, hφ, frobPowHom_apply, ← pow_mul, pow_succ]
    rw [Finset.prod_congr rfl fun i _ => hcomp i]
    have hr_id : P.map (frobPowHom E p f r) = P.map (frobPowHom E p f 0) := by
      congr 1
      apply RingHom.ext
      intro z
      rw [frobPowHom_apply, frobPowHom_apply, pow_zero, pow_one, ← hcard, FiniteField.pow_card z]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have h1 := Finset.prod_range_succ' (fun i => P.map (frobPowHom E p f i)) r
      have h2 := Finset.prod_range_succ (fun i => P.map (frobPowHom E p f i)) r
      have h3 : (∏ i ∈ Finset.range r, P.map (frobPowHom E p f (i + 1))) *
            P.map (frobPowHom E p f 0) =
          (∏ i ∈ Finset.range r, P.map (frobPowHom E p f i)) *
            P.map (frobPowHom E p f r) := by
        rw [← h1, h2]
      rw [hr_id] at h3
      by_cases hP0 : P = 0
      · subst hP0
        have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp),
          Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp)]
      · have hP0_ne : P.map (frobPowHom E p f 0) ≠ 0 := by
          intro h0
          apply hP0
          ext n
          have hn := congrArg (fun q : E[X] => q.coeff n) h0
          rw [Polynomial.coeff_map, frobPowHom_apply, pow_zero, pow_one, coeff_zero] at hn
          exact hn
        exact mul_right_cancel₀ hP0_ne h3
  have hcoeff_mem : ∀ n : ℕ, (polyFrobNorm p f r P).coeff n ∈ Set.range ι := by
    intro n
    rw [range_ringHom_eq_fixed ι, Set.mem_ofPred_eq, hq, ← hφ]
    have hn := congrArg (fun q : E[X] => q.coeff n) hmap_fix
    rwa [Polynomial.coeff_map] at hn
  let Q := polyFrobNorm p f r P
  let R : F[X] := ∑ n ∈ Finset.range (Q.natDegree + 1),
    C (Classical.choose (hcoeff_mem n)) * X ^ n
  refine ⟨R, ?_⟩
  ext n
  dsimp only [R]
  rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      ((C (Classical.choose (hcoeff_mem k)) * X ^ k).map ι).coeff n =
        if k = n then Q.coeff k else 0 := by
    intro k
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      simp [Classical.choose_spec (hcoeff_mem k), Q]
    · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  change (∑ k ∈ Finset.range (Q.natDegree + 1), (if k = n then Q.coeff k else 0)) = Q.coeff n
  by_cases hn : n < Q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro k hk
      have hklt : k < Q.natDegree + 1 := Finset.mem_range.mp hk
      simp [show k ≠ n by omega]

/-- Trace-filtration congruence (`r393/wild-engine/REPORT.md` §2):
for `1 ≤ j` and any `c : E`,
`polyFrobNorm (1 + C c * X ^ j) ≡ 1 + C (frobTrace (p ^ f) r c) * X ^ j (mod X ^ (j + 1))`. -/
theorem polyFrobNorm_one_add_C_mul_X_pow_mod {E : Type*} [Field E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p] {j : ℕ} (hj : 1 ≤ j) (c : E) :
    (X : E[X]) ^ (j + 1) ∣
      polyFrobNorm p f r (1 + C c * X ^ j) -
        (1 + C (frobTrace (p ^ f) r c) * X ^ j) := by
  have hstep : ∀ k : ℕ,
      (X : E[X]) ^ (j + 1) ∣
        (∏ i ∈ Finset.range k, (1 + C (c ^ ((p ^ f) ^ i)) * X ^ j)) -
          (1 + C (∑ i ∈ Finset.range k, c ^ ((p ^ f) ^ i)) * X ^ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        set P_k : E[X] := ∏ i ∈ Finset.range k, (1 + C (c ^ ((p ^ f) ^ i)) * X ^ j)
        set s_k : E := ∑ i ∈ Finset.range k, c ^ ((p ^ f) ^ i)
        set a_k : E := c ^ ((p ^ f) ^ k)
        have h1 : (X : E[X]) ^ (j + 1) ∣
            (P_k - (1 + C s_k * X ^ j)) * (1 + C a_k * X ^ j) :=
          dvd_mul_of_dvd_left ih _
        have h2 : (X : E[X]) ^ (j + 1) ∣ C (s_k * a_k) * X ^ (2 * j) :=
          dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
        have halg :
            P_k * (1 + C a_k * X ^ j) - (1 + C (s_k + a_k) * X ^ j) =
              (P_k - (1 + C s_k * X ^ j)) * (1 + C a_k * X ^ j) +
                C (s_k * a_k) * X ^ (2 * j) := by
          rw [map_add, map_mul, show (2 * j : ℕ) = j + j by omega, pow_add]
          ring
        rw [halg]
        exact dvd_add h1 h2
  have hprod_eq : polyFrobNorm p f r (1 + C c * X ^ j) =
      ∏ i ∈ Finset.range r, (1 + C (c ^ ((p ^ f) ^ i)) * X ^ j) := by
    unfold polyFrobNorm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, frobPowHom_apply]
  rw [hprod_eq]
  exact hstep r

/-- **Principal-unit norm surjectivity via the `1 + U^j` trace filtration**
(works unconditionally even when `char F ∣ r`):
every `Q : F[X]` with `Q.coeff 0 = 1` is congruent mod `X^(m + 1)` to `polyFrobNorm P` for some
`P : E[X]` with `P.coeff 0 = 1`. -/
theorem principalUnit_norm_surjective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (Q : F[X]) (hQ0 : Q.coeff 0 = 1) :
    ∀ m : ℕ, ∃ P : E[X], P.coeff 0 = 1 ∧
      (X : E[X]) ^ (m + 1) ∣ polyFrobNorm p f r P - Q.map ι
  | 0 => by
      refine ⟨1, by simp, ?_⟩
      rw [polyFrobNorm_one, pow_one, X_dvd_iff, coeff_sub, coeff_one_zero, coeff_map, hQ0,
        map_one, sub_self]
  | m + 1 => by
      obtain ⟨P₀, hP₀_0, hdiv⟩ := principalUnit_norm_surjective p f r ι hq hcard hr Q hQ0 m
      obtain ⟨R₀, hR₀⟩ := polyFrobNorm_mem_range_map p f r ι hq hcard P₀
      have hR₀_0 : R₀.coeff 0 = 1 := by
        apply ι.injective
        rw [← Polynomial.coeff_map, hR₀, polyFrobNorm_coeff_zero, hP₀_0]
        simp
      let d : F := (Q - R₀).coeff (m + 1)
      obtain ⟨c, hc⟩ := frobTrace_surjective p f r ι hq hcard hr d
      let P : E[X] := P₀ * (1 + C c * X ^ (m + 1))
      have hP0 : P.coeff 0 = 1 := by
        dsimp only [P]
        rw [Polynomial.mul_coeff_zero, hP₀_0, one_mul, coeff_add, coeff_one_zero, coeff_C_mul,
          coeff_X_pow, ite_eq_right (by omega), mul_zero, add_zero]
      refine ⟨P, hP0, ?_⟩
      have hmod1 := polyFrobNorm_one_add_C_mul_X_pow_mod p f r (j := m + 1) (by omega) c
      rw [hc] at hmod1
      have hmul_mod : (X : E[X]) ^ (m + 2) ∣
          polyFrobNorm p f r P -
            (polyFrobNorm p f r P₀ + polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1))) := by
        have heq :
            polyFrobNorm p f r P -
              (polyFrobNorm p f r P₀ + polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1))) =
              polyFrobNorm p f r P₀ *
                (polyFrobNorm p f r (1 + C c * X ^ (m + 1)) - (1 + C (ι d) * X ^ (m + 1))) := by
          dsimp only [P]
          rw [polyFrobNorm_mul]
          ring
        rw [heq]
        exact dvd_mul_of_dvd_right hmod1 _
      have hP₀_sub1 : (X : E[X]) ∣ polyFrobNorm p f r P₀ - 1 := by
        rw [X_dvd_iff, coeff_sub, ← hR₀, coeff_map, hR₀_0, map_one, coeff_one_zero, sub_self]
      have hlead_mod : (X : E[X]) ^ (m + 2) ∣
          polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1)) - C (ι d) * X ^ (m + 1) := by
        have heq :
            polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1)) - C (ι d) * X ^ (m + 1) =
              C (ι d) * ((polyFrobNorm p f r P₀ - 1) * X ^ (m + 1)) := by ring
        rw [heq]
        have hpow : (X : E[X]) ^ (m + 2) = X * X ^ (m + 1) := by rw [pow_succ']
        rw [hpow]
        exact dvd_mul_of_dvd_right (mul_dvd_mul_right hP₀_sub1 _) _
      have hdiff_mod : (X : E[X]) ^ (m + 2) ∣
          (polyFrobNorm p f r P₀ + C (ι d) * X ^ (m + 1)) - Q.map ι := by
        rw [X_pow_dvd_iff]
        intro k hk
        rw [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]
        by_cases hlt : k < m + 1
        · rw [ite_eq_right (by omega), mul_zero, add_zero]
          have h0 := X_pow_dvd_iff.mp hdiv k hlt
          rwa [coeff_sub] at h0
        · have hk_eq : k = m + 1 := by omega
          subst hk_eq
          rw [ite_eq_left rfl, mul_one, ← hR₀]
          dsimp only [d]
          rw [coeff_sub, map_sub, coeff_map, coeff_map]
          ring
      have htotal :
          polyFrobNorm p f r P - Q.map ι =
            (polyFrobNorm p f r P -
              (polyFrobNorm p f r P₀ + polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1)))) +
            (polyFrobNorm p f r P₀ * (C (ι d) * X ^ (m + 1)) - C (ι d) * X ^ (m + 1)) +
            ((polyFrobNorm p f r P₀ + C (ι d) * X ^ (m + 1)) - Q.map ι) := by ring
      rw [htotal]
      exact dvd_add (dvd_add hmul_mod hlead_mod) hdiff_mod

/-- Multiplicative norm surjectivity on finite-field units `Eˣ → Fˣ`. -/
theorem finiteField_unit_norm_surjective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (b : F) (hb : b ≠ 0) :
    ∃ a : E, a ≠ 0 ∧ (∏ i ∈ Finset.range r, a ^ ((p ^ f) ^ i)) = ι b := by
  let q := p ^ f
  have hq2 : 2 ≤ q := by dsimp only [q]; rw [← hq]; exact Fintype.one_lt_card (α := F)
  let Nexp : ℕ := ∑ i ∈ Finset.range r, q ^ i
  have hgeom : Nexp * (q - 1) = q ^ r - 1 := by
    have hrec : ∀ k : ℕ, (∑ i ∈ Finset.range k, q ^ i) * (q - 1) = q ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
          have h2 : q ^ k ≤ q ^ k * q := Nat.le_mul_of_pos_right _ (by omega)
          zify [show 1 ≤ q by omega, h1, h2, Nat.one_le_pow (k + 1) q (by omega)]
          rw [pow_succ]; ring
    exact hrec r
  have hNpos : 0 < Nexp := by
    dsimp only [Nexp]
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
    have hle : q ^ 0 ≤ ∑ i ∈ Finset.range r, q ^ i :=
      Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _) h0
    exact Nat.succ_le_iff.mp (by simpa using hle)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = q ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hgN_ord : orderOf (g ^ Nexp) = q - 1 := by
    rw [orderOf_pow, hord]
    have hdiv : Nexp ∣ q ^ r - 1 := ⟨q - 1, hgeom.symm⟩
    rw [Nat.gcd_eq_right hdiv]
    exact Nat.div_eq_of_eq_mul_left hNpos (by simpa [Nat.mul_comm] using hgeom.symm)
  let H : Finset E := Finset.univ.image (fun j : Fin (q - 1) => ((g ^ Nexp) ^ j.val : Eˣ).val)
  have hinj : Function.Injective (fun j : Fin (q - 1) => ((g ^ Nexp) ^ j.val : Eˣ).val) := by
    intro j₁ j₂ hEq
    have hEqU : (g ^ Nexp) ^ j₁.val = (g ^ Nexp) ^ j₂.val := Units.ext hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 : (g ^ Nexp) ^ (j₂.val - j₁.val) = 1 := by
        apply mul_left_cancel (a := (g ^ Nexp) ^ j₁.val)
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hEqU]
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hgN_ord] at hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      omega
    · have h1 : (g ^ Nexp) ^ (j₁.val - j₂.val) = 1 := by
        apply mul_left_cancel (a := (g ^ Nexp) ^ j₂.val)
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hEqU.symm]
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hgN_ord] at hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
      omega
  have hH_card : H.card = q - 1 := by
    dsimp only [H]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let imgUnits : Finset E := Finset.univ.image (fun u : Fˣ => ι u.val)
  have himg_card : imgUnits.card = q - 1 := by
    dsimp only [imgUnits]
    have hinj' : Function.Injective (fun u : Fˣ => ι u.val) :=
      fun u₁ u₂ h => Units.ext (ι.injective h)
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_units, hq]
  have hsub : H ⊆ imgUnits := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hy_fix : (((g ^ Nexp) ^ j.val : Eˣ).val) ^ q = ((g ^ Nexp) ^ j.val : Eˣ).val := by
      have hpow1 : (((g ^ Nexp) ^ j.val : Eˣ).val) ^ (q - 1) = 1 := by
        have hgN_pow : (g ^ Nexp) ^ (q - 1) = 1 := by
          rw [← hgN_ord, pow_orderOf_eq_one]
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm j.val (q - 1), pow_mul,
          hgN_pow, one_pow, Units.val_one]
      calc
        (((g ^ Nexp) ^ j.val : Eˣ).val) ^ q
          = (((g ^ Nexp) ^ j.val : Eˣ).val) ^ ((q - 1) + 1) := by congr 1; omega
        _ = (((g ^ Nexp) ^ j.val : Eˣ).val) ^ (q - 1) * ((g ^ Nexp) ^ j.val : Eˣ).val := pow_succ _ _
        _ = ((g ^ Nexp) ^ j.val : Eˣ).val := by rw [hpow1, one_mul]
    have hmem : ((g ^ Nexp) ^ j.val : Eˣ).val ∈ Set.range ι := by
      rw [range_ringHom_eq_fixed ι, Set.mem_ofPred_eq, hq]
      exact hy_fix
    obtain ⟨c, hc⟩ := hmem
    have hc_ne : c ≠ 0 := fun h0 => ((g ^ Nexp) ^ j.val).ne_zero (by rw [← hc, h0, map_zero])
    exact Finset.mem_image.mpr ⟨Units.mk0 c hc_ne, Finset.mem_univ _, hc⟩
  have hH_eq : H = imgUnits := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hb_mem : ι b ∈ H := by
    rw [hH_eq]
    exact Finset.mem_image.mpr ⟨Units.mk0 b hb, Finset.mem_univ _, rfl⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb_mem
  let a : E := (g ^ j.val : Eˣ).val
  refine ⟨a, (g ^ j.val).ne_zero, ?_⟩
  rw [Finset.prod_pow_eq_pow_sum]
  change a ^ Nexp = ι b
  dsimp only [a]
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm j.val Nexp, pow_mul]
  exact hj

/-- **Full unit-group norm surjectivity on `(F[X] / (X^(m + 1)))ˣ`**:
every `Q : F[X]` with `Q.coeff 0 ≠ 0` is congruent mod `X^(m + 1)` to `polyFrobNorm P` for some
`P : E[X]` with `P.coeff 0 ≠ 0`. -/
theorem unit_polyFrobNorm_surjective {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (Q : F[X]) (hQ0 : Q.coeff 0 ≠ 0) (m : ℕ) :
    ∃ P : E[X], P.coeff 0 ≠ 0 ∧
      (X : E[X]) ^ (m + 1) ∣ polyFrobNorm p f r P - Q.map ι := by
  let b := Q.coeff 0
  obtain ⟨a, ha_ne, ha_norm⟩ :=
    finiteField_unit_norm_surjective p f r ι hq hcard hr b hQ0
  let Q₁ : F[X] := C b⁻¹ * Q
  have hQ₁_0 : Q₁.coeff 0 = 1 := by
    dsimp only [Q₁]
    rw [coeff_C_mul, inv_mul_cancel₀ hQ0]
  obtain ⟨P₁, hP₁_0, hdiv₁⟩ := principalUnit_norm_surjective p f r ι hq hcard hr Q₁ hQ₁_0 m
  let P : E[X] := C a * P₁
  have hP0 : P.coeff 0 ≠ 0 := by
    dsimp only [P]
    rw [coeff_C_mul, hP₁_0, mul_one]
    exact ha_ne
  refine ⟨P, hP0, ?_⟩
  have hCa_norm : polyFrobNorm p f r (C a) = C (ι b) := by
    unfold polyFrobNorm
    have hterm : ∀ i : ℕ, (C a).map (frobPowHom E p f i) = C (a ^ ((p ^ f) ^ i)) := fun i => by
      rw [Polynomial.map_C, frobPowHom_apply]
    rw [Finset.prod_congr rfl fun i _ => hterm i, ← map_prod C, ha_norm]
  have hQ_eq : Q.map ι = C (ι b) * Q₁.map ι := by
    dsimp only [Q₁]
    rw [Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel₀ hQ0, map_one, map_one, one_mul]
  have hsub : polyFrobNorm p f r P - Q.map ι = C (ι b) * (polyFrobNorm p f r P₁ - Q₁.map ι) := by
    dsimp only [P]
    rw [polyFrobNorm_mul, hCa_norm, hQ_eq, mul_sub]
  rw [hsub]
  exact dvd_mul_of_dvd_right hdiv₁ _

/-! ### 3. Exact finite-place reciprocal jet & infinity reflection identities -/

/-- Exact finite-place reciprocal jet factorization (`r393/wild-engine/REPORT.md` §1):
for `γ ∈ E` fixed by `z ↦ z^q` (`γ^q = γ`) and `y = x - γ ≠ 0`,
`∏_{i<r} (X - C(x^{q^i})) = C(∏_{i<r} (-y^{q^i})) * ∏_{i<r} (1 - C(y^{-q^i}) * (X - C γ))`. -/
theorem finite_place_reciprocal_jet_identity {E : Type*} [Field E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (x γ : E) (hγ : γ ^ (p ^ f) = γ) (hy : x - γ ≠ 0) :
    (∏ i ∈ Finset.range r, (X - C (x ^ ((p ^ f) ^ i)) : E[X])) =
      C (∏ i ∈ Finset.range r, -((x - γ) ^ ((p ^ f) ^ i))) *
        ∏ i ∈ Finset.range r, (1 - C (((x - γ) ^ ((p ^ f) ^ i))⁻¹) * (X - C γ)) := by
  have hγ_pow : ∀ i : ℕ, γ ^ ((p ^ f) ^ i) = γ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hγ]
  have hsub_pow : ∀ i : ℕ, (x - γ) ^ ((p ^ f) ^ i) = x ^ ((p ^ f) ^ i) - γ := by
    intro i
    rw [← frobPowHom_apply E p f i, map_sub, frobPowHom_apply, frobPowHom_apply, hγ_pow i]
  rw [map_prod C, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hyi_ne : (x - γ) ^ ((p ^ f) ^ i) ≠ 0 := pow_ne_zero _ hy
  rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hyi_ne, map_neg,
    hsub_pow i, map_neg, map_one, map_sub]
  ring

/-- Degree-2 principal-unit jet identity:
`∏_{i<r} (1 - C(a^{q^i}) * U) ≡ 1 - C(frobTrace (p ^ f) r a) * U (mod U²)`. -/
theorem principal_unit_deg2_jet_mod {E : Type*} [Field E]
    (q r : ℕ) (a : E) (U : E[X]) :
    U ^ 2 ∣
      (∏ i ∈ Finset.range r, (1 - C (a ^ (q ^ i)) * U)) -
        (1 - C (frobTrace q r a) * U) := by
  unfold frobTrace
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      set P_r := ∏ i ∈ Finset.range r, (1 - C (a ^ (q ^ i)) * U)
      set s_r := ∑ i ∈ Finset.range r, a ^ (q ^ i)
      set b_r := a ^ (q ^ r)
      have h1 : U ^ 2 ∣ (P_r - (1 - C s_r * U)) * (1 - C b_r * U) :=
        dvd_mul_of_dvd_left ih _
      have h2 : U ^ 2 ∣ C (s_r * b_r) * U ^ 2 := dvd_mul_left _ _
      have halg :
          P_r * (1 - C b_r * U) - (1 - C (s_r + b_r) * U) =
            (P_r - (1 - C s_r * U)) * (1 - C b_r * U) + C (s_r * b_r) * U ^ 2 := by
        rw [map_add, map_mul, pow_two]
        ring
      rw [halg]
      exact dvd_add h1 h2

private theorem reflect_mul_X_sub_C {E : Type*} [Field E] (P : E[X]) (r : ℕ)
    (hP : P.natDegree ≤ r) (c : E) :
    (P * (X - C c)).reflect (r + 1) = P.reflect r * (1 - C c * X) := by
  have hdegL : (P * (X - C c)).natDegree ≤ r + 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
  have hdegP_ref : (P.reflect r).natDegree ≤ r :=
    natDegree_reflect_le.trans (max_le le_rfl hP)
  have hdegR : (P.reflect r * (1 - C c * X)).natDegree ≤ r + 1 := by
    refine (natDegree_mul_le).trans ?_
    have hlin : (1 - C c * X : E[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    omega
  ext k
  by_cases hk : k ≤ r + 1
  · rw [coeff_reflect, revAt_le hk]
    have hL : (P * (X - C c)).coeff (r + 1 - k) =
        (if r + 1 - k = 0 then 0 else P.coeff (r + 1 - k - 1)) - c * P.coeff (r + 1 - k) := by
      rw [mul_sub, coeff_sub, coeff_mul_C, mul_comm (P.coeff _) c]
      congr 1
      cases hm : r + 1 - k with
      | zero => simp [coeff_mul_X]
      | succ m => simp [coeff_mul_X]
    have hR : (P.reflect r * (1 - C c * X)).coeff k =
        (P.reflect r).coeff k - c * (if k = 0 then 0 else (P.reflect r).coeff (k - 1)) := by
      have hrewrite : P.reflect r * (1 - C c * X) = P.reflect r - C c * (P.reflect r * X) := by ring
      rw [hrewrite, coeff_sub, coeff_C_mul]
      congr 1
      cases k with
      | zero => simp
      | succ m => simp [coeff_mul_X]
    rw [hL, hR]
    by_cases hk0 : k = 0
    · subst hk0
      have hzero : P.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Nat.sub_zero, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, hzero, mul_zero,
        sub_zero, ite_eq_left rfl, mul_zero, sub_zero, coeff_reflect, revAt_le (Nat.zero_le r),
        Nat.sub_zero]
    · by_cases hkr : k ≤ r
      · have hne1 : r + 1 - k ≠ 0 := by omega
        have hsub1 : r + 1 - k - 1 = r - k := by omega
        have hsub2 : r - (k - 1) = r + 1 - k := by omega
        rw [ite_eq_right hne1, ite_eq_right hk0, hsub1, coeff_reflect, revAt_le hkr,
          coeff_reflect, revAt_le (show k - 1 ≤ r by omega), hsub2]
      · have hkeq : k = r + 1 := by omega
        subst hkeq
        have hzero : (P.reflect r).coeff (r + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [Nat.sub_self, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
          hzero, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  · have hdegL' : ((P * (X - C c)).reflect (r + 1)).natDegree ≤ r + 1 :=
      natDegree_reflect_le.trans (max_le le_rfl hdegL)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegL' (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegR (by omega))]

/-- Exact infinity reflection identity:
`(∏_{i<r} (X - C(x^{q^i}))).reflect r = ∏_{i<r} (1 - C(x^{q^i}) * X)`. -/
theorem infinity_principal_jet_identity {E : Type*} [Field E] (q r : ℕ) (x : E) :
    (∏ i ∈ Finset.range r, (X - C (x ^ (q ^ i)) : E[X])).reflect r =
      ∏ i ∈ Finset.range r, (1 - C (x ^ (q ^ i)) * X) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hdegP : (∏ i ∈ Finset.range r, (X - C (x ^ (q ^ i)) : E[X])).natDegree ≤ r := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have h1 : ∀ i ∈ Finset.range r, (X - C (x ^ (q ^ i)) : E[X]).natDegree = 1 :=
          fun _ _ => natDegree_X_sub_C _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [reflect_mul_X_sub_C _ r hdegP, ih]

end
end HayesCharacters.LangFiberCorrespondence

#print axioms HayesCharacters.LangFiberCorrespondence.frobTrace_surjective
#print axioms HayesCharacters.LangFiberCorrespondence.polyFrobNorm_one_add_C_mul_X_pow_mod
#print axioms HayesCharacters.LangFiberCorrespondence.principalUnit_norm_surjective
#print axioms HayesCharacters.LangFiberCorrespondence.unit_polyFrobNorm_surjective
#print axioms HayesCharacters.LangFiberCorrespondence.finite_place_reciprocal_jet_identity
#print axioms HayesCharacters.LangFiberCorrespondence.principal_unit_deg2_jet_mod
#print axioms HayesCharacters.LangFiberCorrespondence.infinity_principal_jet_identity
