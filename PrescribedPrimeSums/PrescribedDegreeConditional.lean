/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.PrescribedDegreeStatements
public import HayesCharacters.WeilHayesF3Le

@[expose] public section

open Polynomial
open scoped BigOperators
namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

private theorem full_of_weil (hW : WeilHayesF3Le) : FullBoxHayesWeilLe FieldThree := by
  intro M hM ell χ hχ
  obtain ⟨r, hl, hr, hc⟩ := hW M hM ell χ hχ
  refine ⟨r, hl.trans (Nat.sub_le _ _), ?_, hc⟩
  simpa using hr

private theorem ordinary_prime_bound (hW : WeilHayesF3Le)
    {M : HayesCharacters.Poly FieldThree} (hM : M.Monic) {j : ℕ} (hj : 0 < j)
    (χ : DirichletChar FieldThree M) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes FieldThree j, hayesValue FieldThree (toHayes FieldThree χ) P‖ ≤
      ((M.natDegree : ℝ) + 2) * Real.sqrt (Fintype.card FieldThree) ^ j := by
  classical
  let proj : BoxClass FieldThree M 0 →+ FiniteClass FieldThree M :=
    { toFun := fun x => Additive.ofMul x.toMul.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : FullBoxChar FieldThree M 0 := χ.compAddMonoidHom proj
  have hψ : ψ ≠ 1 := by
    intro h
    apply hχ
    ext a
    exact congrArg (fun f : FullBoxChar FieldThree M 0 =>
      f (Additive.ofMul (a.toMul, 1))) h
  have hv (P : HayesCharacters.Poly FieldThree) (hP : P ∈ primes FieldThree j) :
      fullBoxValue FieldThree ψ P = hayesValue FieldThree (toHayes FieldThree χ) P := by
    unfold fullBoxValue hayesValue
    dsimp only
    rw [dite_eq_left (HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hP).1]
    split <;> rfl
  have hsum := Finset.sum_congr rfl (fun P hP => hv P hP)
  have hb := weighted_fullBoxPrime_bound_le (full_of_weil hW) hM hj ψ hψ
  rw [hsum] at hb
  simpa using hb

private theorem convert_budget {q H c holes : ℝ} {j : ℕ} (hq : 0 < q) (hH : 0 < H)
    (h : holes / H ≤ H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2) :
    holes ≤ 4 * H ^ 2 * c ^ 2 / q ^ j := by
  have hs : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq.le]
  apply (div_le_iff₀ hH).mp at h
  have he : H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2 * H =
      4 * H ^ 2 * c ^ 2 / q ^ j := by
    rw [div_pow, mul_pow, hs]
    field_simp
    <;> ring
  exact h.trans_eq he

private theorem local_budget (M A : HayesCharacters.Poly FieldThree) (hM : M.Monic)
    [Fintype (FiniteClass FieldThree M)] :
    Fintype.card (FiniteClass FieldThree M) ≤ 2 ^ modulusFactorCount M * (boxAdmissible M A).card := by
  classical
  have eqCard (B : HayesCharacters.Poly FieldThree) :
      (boxAdmissible M B).card =
        Nat.card {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M B - u.val)} := by
    let e : {u : FiniteClass FieldThree M // u ∈ boxAdmissible M B} ≃
        {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M B - u.val)} :=
      { toFun := fun u => ⟨u.val.toMul, (Finset.mem_filter.mp u.property).2⟩
        invFun := fun u => ⟨Additive.ofMul u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hz : (boxAdmissible M 0).card = Fintype.card (FiniteClass FieldThree M) := by
    unfold boxAdmissible
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_univ
    · intro u _
      rw [map_zero, zero_sub]
      exact u.toMul.isUnit.neg
  rw [← hz, eqCard, eqCard, polynomial_crt_unit_split_count_explicit M 0 hM.ne_zero,
    polynomial_crt_unit_split_count_explicit M A hM.ne_zero]
  unfold modulusFactorCount
  simp only [map_zero, ite_true, ZMod.card]
  have htwo : 2 ^ Fintype.card (factorIndices M) = ∏ _i : factorIndices M, (2 : ℕ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [htwo, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  have hi : factorPoly M i ∈ UniqueFactorizationMonoid.normalizedFactors M := by
    exact Multiset.mem_toFinset.mp i.property
  have hir : Irreducible (factorPoly M i) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hi
  have hdeg : 0 < (factorPoly M i).natDegree := hir.natDegree_pos
  have hp : 3 ≤ 3 ^ (factorPoly M i).natDegree :=
    calc
      3 = 3 ^ (1 : ℕ) := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hdeg
  rw [mul_left_comm 2]
  apply Nat.mul_le_mul_left
  split <;> omega

private theorem width_data {w m d : ℕ} (hm : 1 ≤ m)
    (hw : 16 * 2 ^ w * m ^ 2 ≤ 3 ^ (m - d)) : d + 2 < m := by
  by_contra! h
  have hp : 3 ^ (m - d) ≤ 3 ^ 2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ 2 ^ w := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hm2 : 1 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm _
  have hlo : 16 * 1 * 1 ^ 2 ≤ 16 * 2 ^ w * m ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) hm2
  norm_num at hlo hp
  omega

private theorem real_budget {m n d w : ℕ} {H D : ℝ}
    (hgap : d + 2 < m) (hmn : m < n)
    (hH : 0 < H) (hupper : H ≤ 3 ^ d) (hlocal : H ≤ 2 ^ w * D)
    (hw : (16 : ℝ) * 2 ^ w * (m : ℝ) ^ 2 ≤ 3 ^ (m - d)) :
    4 * H ^ 2 * ((d : ℝ) + 2) ^ 2 / 3 ^ m +
      4 * H ^ 2 * ((d : ℝ) + 2) ^ 2 / 3 ^ n < D := by
  let G : ℝ := 3 ^ (m - d)
  have hG : 0 < G := by dsimp [G]; positivity
  have hpow : (3 : ℝ) ^ m = 3 ^ d * G := by
    dsimp [G]
    rw [← pow_add, show d + (m - d) = m by omega]
  have hscale : H * G ≤ 3 ^ m := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hupper hG.le
  have hprev : (3 : ℝ) ^ m * 3 ≤ 3 ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs (k : ℕ) (a : ℝ) (ha : 0 < a) (hs : H * G * a ≤ 3 ^ k) :
      4 * H ^ 2 * ((d : ℝ) + 2) ^ 2 / 3 ^ k ≤
        4 * H * ((d : ℝ) + 2) ^ 2 / (G * a) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hG ha)).mpr
    have h := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 4 * H * ((d : ℝ) + 2) ^ 2 by positivity)
    convert h using 1 <;> ring
  have hshort := hs m 1 (by norm_num) (by simpa using hscale)
  have hlong := hs n 3 (by norm_num)
    ((mul_le_mul_of_nonneg_right hscale (by norm_num)).trans hprev)
  rw [mul_one] at hshort
  have hd : (d : ℝ) + 2 < m := by exact_mod_cast hgap
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hsq := sq_lt_sq' (by linarith : -(m : ℝ) < (d : ℝ) + 2) hd
  have hsmall : (4 + 4 / 3 : ℝ) * ((d : ℝ) + 2) ^ 2 < 16 * (m : ℝ) ^ 2 := by
    nlinarith
  have hw' : 16 * (m : ℝ) ^ 2 ≤ G / 2 ^ w := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [G, mul_comm, mul_left_comm, mul_assoc] using hw
  calc
    _ ≤ 4 * H * ((d : ℝ) + 2) ^ 2 / G +
        4 * H * ((d : ℝ) + 2) ^ 2 / (G * 3) := add_le_add hshort hlong
    _ = ((4 + 4 / 3) * ((d : ℝ) + 2) ^ 2) * H / G := by
      field_simp [hG.ne']
      <;> ring
    _ < 16 * (m : ℝ) ^ 2 * H / G := by gcongr
    _ ≤ D := (div_le_iff₀ hG).mpr (by
      have h := mul_le_mul hw' hlocal hH.le (by positivity)
      have hz : (G / 2 ^ w * (2 ^ w * D) : ℝ) = D * G := by
        field_simp
        <;> ring
      exact h.trans_eq hz)

set_option backward.isDefEq.respectTransparency false in
/-- Two ordinary prime estimates suffice to represent every class of the stated width. -/
theorem prime_sums_of_ordinary_prime_bound (M A : HayesCharacters.Poly FieldThree) {m n : ℕ}
    (hM : M.Monic) (hm : 1 ≤ m) (hmn : m < n)
    (hw : 16 * 2 ^ modulusFactorCount M * m ^ 2 ≤ 3 ^ (m - M.natDegree))
    (hprime : ∀ j : ℕ, 0 < j → ∀ χ : DirichletChar FieldThree M, χ ≠ 1 →
      ‖(j : ℂ) * ∑ P ∈ primes FieldThree j, hayesValue FieldThree (toHayes FieldThree χ) P‖ ≤
        ((M.natDegree : ℝ) + 2) * Real.sqrt (Fintype.card FieldThree) ^ j) :
    ∃ P ∈ primes FieldThree m, ∃ Q ∈ primes FieldThree n, M ∣ (P + Q - A) := by
  classical
  have hgap := width_data hm hw
  letI : Finite (Residue FieldThree M) := Finite.of_injective
    (AdjoinRoot.powerBasisAux' hM).equivFun (AdjoinRoot.powerBasisAux' hM).equivFun.injective
  letI : Fintype (FiniteClass FieldThree M) := Fintype.ofFinite _
  let q : ℝ := Fintype.card FieldThree
  let H : ℝ := BoxUnitCount M
  let D := boxAdmissible M A
  let holes (j : ℕ) := Finset.univ.filter (fun u : FiniteClass FieldThree M =>
    finitePrimeCount FieldThree M j u = 0)
  have hq : 0 < q := by dsimp [q]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have holeBound (j : ℕ) (hd : M.natDegree < j) :
      ((holes j).card : ℝ) ≤ 4 * H ^ 2 * ((M.natDegree : ℝ) + 2) ^ 2 / q ^ j := by
    have hj : 0 < j := by omega
    have h := finite_holes_fraction FieldThree M hM j hd
      (L := q ^ j / 2) (B := ((M.natDegree : ℝ) + 2) * Real.sqrt q ^ j)
      (by positivity) (by positivity)
      (PrescribedPrimeSums.ArithmeticEuler.half_pow_le_degree_mul_primes_card j hj) (hprime j hj)
    exact convert_budget hq hH h
  have hcard := Nat.card_le_card_of_injective
    (fun u : FiniteClass FieldThree M => u.toMul.val)
    (fun _ _ h => show Additive.toMul _ = Additive.toMul _ from Units.ext h)
  rw [show Nat.card (Residue FieldThree M) = _ from residue_card M hM.ne_zero,
    Nat.card_eq_fintype_card] at hcard
  have hupper : H ≤ q ^ M.natDegree := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
    simpa only [Nat.cast_pow] using hcast
  have hlocal : H ≤ (2 : ℝ) ^ modulusFactorCount M * (D.card : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr (local_budget M A hM)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have budget : (holes m).card + (holes n).card < D.card := by
    have hs := holeBound m (by omega)
    have ht := holeBound n (by omega)
    have hb : 4 * H ^ 2 * ((M.natDegree : ℝ) + 2) ^ 2 / q ^ m +
        4 * H ^ 2 * ((M.natDegree : ℝ) + 2) ^ 2 / q ^ n < D.card := by
      have hq3 : q = 3 := by simp [q, ZMod.card]
      rw [hq3] at hupper ⊢
      apply real_budget hgap hmn hH hupper hlocal
      exact_mod_cast hw
    exact_mod_cast (add_le_add hs ht).trans_lt hb
  have hd (u : FiniteClass FieldThree M) (hu : u ∈ D) :
      IsUnit (modResidue FieldThree M A - u.toMul.val) := (Finset.mem_filter.mp hu).2
  let req (u : FiniteClass FieldThree M) : FiniteClass FieldThree M :=
    if hu : u ∈ D then Additive.ofMul (hd u hu).unit else 0
  have req_val (u : FiniteClass FieldThree M) (hu : u ∈ D) :
      (req u).toMul.val = modResidue FieldThree M A - u.toMul.val := by
    simp [req, hu, IsUnit.unit_spec]
  have hreq : Set.InjOn req D := by
    intro u hu v hv huv
    change Additive.toMul u = Additive.toMul v
    apply Units.ext
    exact sub_right_inj.mp ((req_val u hu).symm.trans
      ((congrArg (fun w : FiniteClass FieldThree M => w.toMul.val) huv).trans (req_val v hv)))
  have witness (j : ℕ) (u : FiniteClass FieldThree M) (hu : u ∉ holes j) :
      ∃ P ∈ primes FieldThree j, modResidue FieldThree M P = u.toMul.val := by
    have hcnt : finitePrimeCount FieldThree M j u ≠ 0 := by
      intro hz
      apply hu
      change u ∈ holes j
      exact (@Finset.mem_filter (FiniteClass FieldThree M)
        (fun v => finitePrimeCount FieldThree M j v = 0)
        (fun _ => inferInstance) Finset.univ u).mpr ⟨Finset.mem_univ _, hz⟩
    obtain ⟨P, hP⟩ := Finset.card_ne_zero.mp hcnt
    exact ⟨P, (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩
  obtain ⟨u, hu, hm', hn'⟩ := pair_of_few_holes D (holes m) (holes n) req hreq budget
  obtain ⟨P, hP, hPr⟩ := witness m u hm'
  obtain ⟨Q, hQ, hQr⟩ := witness n (req u) hn'
  refine ⟨P, hP, Q, hQ, ?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change modResidue FieldThree M (P + Q - A) = 0
  rw [map_sub, map_add, hPr, hQr, req_val u hu]
  abel

/-- The fixed-degree ternary residue-class theorem under the matching Hayes bounds. -/
theorem prime_sums_of_weilHayes_moment_bound (hW : WeilHayesF3Le) : PrescribedDegreePrimeSum := by
  intro M A m n hM hm hmn hw
  exact prime_sums_of_ordinary_prime_bound M A hM hm hmn hw
    (fun _ hj χ hχ => ordinary_prime_bound hW hM hj χ hχ)

#print axioms prime_sums_of_ordinary_prime_bound
#print axioms prime_sums_of_weilHayes_moment_bound
theorem prime_sums_of_weilHayes_exact (h : WeilHayesF3) : PrescribedDegreePrimeSum :=
  prime_sums_of_weilHayes_moment_bound h.toLe

end
end PrescribedPrimeSums.ResidueClasses
