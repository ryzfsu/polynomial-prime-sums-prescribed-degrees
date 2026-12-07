/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel
public import HayesCharacters.Core.ArithmeticEuler

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters.MomentBounds
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

abbrev MonicsOf (K : Type*) [Field K] (n : ℕ) :=
  {p : Poly K // p.Monic ∧ p.natDegree = n}

abbrev remRep {B : Poly K} (hB : B.Monic) (r : Residue K B) : Poly K :=
  AdjoinRoot.modByMonicHom hB r

omit [Fintype K] in
theorem remRep_degree {B : Poly K} (hB : B.Monic) (r : Residue K B) :
    (remRep hB r).degree < B.degree := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [show remRep hB ((Ideal.Quotient.mk _) p) = p %ₘ B from
    AdjoinRoot.modByMonicHom_mk hB p]
  exact degree_modByMonic_lt p hB

omit [Fintype K] in
theorem remRep_mk {B : Poly K} (hB : B.Monic) (r : Residue K B) :
    Ideal.Quotient.mk _ (remRep hB r) = r :=
  AdjoinRoot.mk_leftInverse hB r

omit [Fintype K] in
theorem monic_add_small {P R : Poly K} (hP : P.Monic)
    (hR : R.degree < P.degree) :
    (P + R).Monic ∧ (P + R).natDegree = P.natDegree := by
  constructor
  · unfold Monic
    rw [add_comm, leadingCoeff_add_of_degree_lt hR, hP.leadingCoeff]
  · exact natDegree_add_eq_left_of_degree_lt hR

def monicDivision {B : Poly K} (hB : B.Monic) (k : ℕ) :
    Residue K B × MonicsOf K k ≃ MonicsOf K (B.natDegree + k) where
  toFun a := by
    have hP := hB.mul a.2.2.1
    have hD : (B * a.2.val).natDegree = B.natDegree + k := by
      rw [natDegree_mul hB.ne_zero a.2.2.1.ne_zero, a.2.2.2]
    have hR : (remRep hB a.1).degree < (B * a.2.val).degree := by
      apply (remRep_degree hB a.1).trans_le
      rw [degree_eq_natDegree hB.ne_zero, degree_eq_natDegree hP.ne_zero, hD]
      exact_mod_cast Nat.le_add_right B.natDegree k
    exact ⟨B * a.2.val + remRep hB a.1, (monic_add_small hP hR).1,
      (monic_add_small hP hR).2.trans hD⟩
  invFun p := by
    have h : B.degree ≤ p.val.degree := by
      rw [degree_eq_natDegree hB.ne_zero, degree_eq_natDegree p.2.1.ne_zero, p.2.2]
      exact_mod_cast Nat.le_add_right B.natDegree k
    refine ⟨Ideal.Quotient.mk _ p.val, p.val /ₘ B, ?_, ?_⟩
    · exact (leadingCoeff_divByMonic_of_monic hB h).trans p.2.1.leadingCoeff
    · rw [natDegree_divByMonic _ hB, p.2.2, Nat.add_sub_cancel_left]
  left_inv a := by
    have hdiv := (div_modByMonic_unique a.2.val (remRep hB a.1) hB
      ⟨add_comm _ _, remRep_degree hB a.1⟩).1
    apply Prod.ext
    · change Ideal.Quotient.mk _ (B * a.2.val + remRep hB a.1) = a.1
      rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),
        zero_mul, zero_add, remRep_mk]
    · exact Subtype.ext hdiv
  right_inv p := by
    apply Subtype.ext
    change B * (p.val /ₘ B) + remRep hB (Ideal.Quotient.mk _ p.val) = p.val
    rw [show remRep hB (Ideal.Quotient.mk _ p.val) = p.val %ₘ B from
      AdjoinRoot.modByMonicHom_mk hB p.val, add_comm, modByMonic_add_div]

private theorem top_add_small {ell : ℕ} {P R : Poly K} (hP : P.Monic)
    (hR : R.degree < ((P.natDegree - ell : ℕ) : WithBot ℕ))
    (he : ell ≤ P.natDegree) (hQ : (P + R).Monic)
    (hD : (P + R).natDegree = P.natDegree) :
    topClass K ell (P + R) hQ = topClass K ell P hP := by
  apply (topClass_eq_iff K ell _ _ _ _).mpr
  intro i hi
  rw [coeff_reverse, coeff_reverse, hD, revAt_le (hi.trans he), coeff_add]
  rw [coeff_eq_zero_of_degree_lt (hR.trans_le (by exact_mod_cast (show
    P.natDegree - ell ≤ P.natDegree - i by omega))), add_zero]

private def topRepresentative (ell : ℕ) (t : Top K ell) : MonicsOf K ell := by
  let f := remRep (monic_X_pow (ell + 1)) t.val.val
  have hd : f.natDegree ≤ ell := by
    have h := remRep_degree (K := K) (monic_X_pow (ell + 1)) t.val.val
    rw [degree_X_pow] at h
    by_cases hf : f = 0
    · simp [hf]
    · rw [show (remRep (monic_X_pow (ell + 1)) t.val.val).degree =
        (f.natDegree : WithBot ℕ) from degree_eq_natDegree hf] at h
      exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have h0 : f.coeff 0 = 1 := by
    exact (constant_mk K ell f).symm.trans
      ((congrArg (constant K ell) (remRep_mk (monic_X_pow (ell + 1)) t.val.val)).trans
        (congrArg Units.val t.property))
  have hc : (f.reflect ell).coeff ell = 1 := by simp [coeff_reflect, h0]
  have hn := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_reflect_le (p := f) (N := ell)).trans (max_le le_rfl hd))
    (by rw [hc]; exact one_ne_zero)
  exact ⟨f.reflect ell, by simpa [Monic, leadingCoeff, hn] using hc, hn⟩

private theorem topClass_value (ell : ℕ) (P : Poly K) (hP : P.Monic) :
    (topClass K ell P hP).val.val = truncMk K ell P.reverse :=
  IsUnit.unit_spec _

private theorem topRepresentative_spec (ell : ℕ) (t : Top K ell) :
    topClass K ell (topRepresentative ell t).val (topRepresentative ell t).2.1 = t := by
  apply Subtype.ext
  apply Units.ext
  simp only [topClass_value]
  unfold reverse
  rw [(topRepresentative ell t).2.2]
  change truncMk K ell ((remRep (monic_X_pow (ell + 1)) t.val.val).reflect ell |>.reflect ell) = t.val.val
  rw [reflect_reflect]
  exact remRep_mk (monic_X_pow (ell + 1)) _

private def monicsTop (ell : ℕ) : MonicsOf K ell ≃ Top K ell :=
  Equiv.ofBijective (fun p => topClass K ell p.val p.2.1) (by
    constructor
    · intro p q he
      apply Subtype.ext
      ext i
      by_cases hi : i ≤ ell
      · have hc := (topClass_eq_iff K ell _ _ _ _).mp he (ell - i) (by omega)
        rwa [coeff_reverse, coeff_reverse, p.2.2, q.2.2, revAt_le (by omega),
          Nat.sub_sub_self hi] at hc
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [p.2.2]; omega),
          coeff_eq_zero_of_natDegree_lt (by rw [q.2.2]; omega)]
    · intro t
      exact ⟨topRepresentative ell t, topRepresentative_spec ell t⟩)

private abbrev monicFintype (n : ℕ) : Fintype (MonicsOf K n) :=
  Fintype.ofEquiv {p // p ∈ monics K n}
    (Equiv.subtypeEquivRight (fun _ => ArithmeticEuler.mem_monics_iff))

/-- All nontrivial complete box characters cancel in degrees at least the box width. -/
theorem fullBox_coeff_eq_zero {M : Poly K} (hM : M.Monic) {ell n : ℕ}
    (hn : M.natDegree + ell ≤ n) (χ : FullBoxChar K M ell) (hχ : χ ≠ 1) :
    ∑ P ∈ monics K n, fullBoxValue K χ P = 0 := by
  classical
  let k := n - (M.natDegree + ell)
  have hnk : M.natDegree + (k + ell) = n := by omega
  let eX := monicDivision (monic_X_pow (R := K) k) ell
  have hk : ((X : Poly K) ^ k).natDegree = k := natDegree_X_pow _
  let eQ : Residue K ((X : Poly K) ^ k) × MonicsOf K ell ≃ MonicsOf K (k + ell) :=
    eX.trans (Equiv.subtypeEquivRight (fun p => by rw [hk]))
  let eM : Residue K M × MonicsOf K (k + ell) ≃ MonicsOf K n :=
    (monicDivision hM (k + ell)).trans (Equiv.subtypeEquivRight (fun p => by rw [hnk]))
  let e := (Equiv.prodCongr (Equiv.refl (Residue K M)) eQ).trans eM
  let : Fintype (MonicsOf K n) := monicFintype n
  let : Fintype (MonicsOf K ell) := monicFintype ell
  let : Fintype (Residue K M) := Fintype.ofEquiv _
    (AdjoinRoot.powerBasisAux' hM).equivFun.toEquiv.symm
  let : Fintype (Residue K ((X : Poly K) ^ k)) := Fintype.ofEquiv _
    (AdjoinRoot.powerBasisAux' (monic_X_pow (R := K) k)).equivFun.toEquiv.symm
  let : Fintype (Top K ell) := Fintype.ofEquiv _ (monicsTop ell)
  let : Fintype (Residue K M)ˣ := Fintype.ofFinite _
  let U := (Residue K M)ˣ × Top K ell
  let : Fintype (Additive U) := Fintype.ofEquiv U (Additive.ofMul : U ≃ Additive U)
  let c : Top K ell := topClass K ell M hM * topClass K ell (X ^ k) (monic_X_pow k)
  let v (r : Residue K M) (t : Top K ell) : ℂ :=
    if h : IsUnit r then χ (Additive.ofMul (h.unit, c * t)) else 0
  have hv (a : Residue K M × (Residue K ((X : Poly K) ^ k) × MonicsOf K ell)) :
      fullBoxValue K χ (e a).val = v a.1 (monicsTop ell a.2.2) := by
    let Q := eQ a.2
    have hPQ : (e a).val = M * Q.val + remRep hM a.1 := rfl
    have hQ : Q.val = X ^ k * a.2.2.val + remRep (monic_X_pow k) a.2.1 := rfl
    have hres : Ideal.Quotient.mk (Ideal.span {M}) (e a).val = a.1 := by
      rw [hPQ, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),
        zero_mul, zero_add, remRep_mk]
    have htM : topClass K ell (e a).val (e a).2.1 =
        topClass K ell M hM * topClass K ell Q.val Q.2.1 := by
      rw [← topClass_mul K ell M Q.val hM Q.2.1]
      have hd : (M * Q.val).natDegree = n := by
        rw [natDegree_mul hM.ne_zero Q.2.1.ne_zero, Q.2.2, hnk]
      have hh := top_add_small (ell := ell) (hM.mul Q.2.1)
        (R := remRep hM a.1) (by
          rw [hd]
          exact (remRep_degree hM a.1).trans_le (by
            rw [degree_eq_natDegree hM.ne_zero]
            exact_mod_cast (show M.natDegree ≤ n - ell by omega)))
        (by omega) (hQ := hPQ ▸ (e a).2.1) (by rw [hd, ← hPQ]; exact (e a).2.2)
      simpa only [hPQ] using hh
    have htQ : topClass K ell Q.val Q.2.1 =
        topClass K ell (X ^ k) (monic_X_pow k) * topClass K ell a.2.2.val a.2.2.2.1 := by
      rw [← topClass_mul K ell _ _ (monic_X_pow k) a.2.2.2.1]
      have hd : ((X : Poly K) ^ k * a.2.2.val).natDegree = k + ell := by
        rw [natDegree_mul (monic_X_pow k).ne_zero a.2.2.2.1.ne_zero, hk, a.2.2.2.2]
      have hh := top_add_small (ell := ell) ((monic_X_pow k).mul a.2.2.2.1)
        (R := remRep (monic_X_pow k) a.2.1) (by
          rw [hd, Nat.add_sub_cancel]
          simpa only [degree_X_pow] using remRep_degree (monic_X_pow k) a.2.1)
        (by omega) (hQ := hQ ▸ Q.2.1) (by rw [hd, ← hQ]; exact Q.2.2)
      simpa only [hQ] using hh
    unfold fullBoxValue
    dsimp only
    rw [dite_eq_left (e a).2.1]
    simp only [hres, htM, htQ, mul_assoc, v, c]
    rfl
  have hsum : ∑ p : MonicsOf K n, fullBoxValue K χ p.val =
      ∑ p ∈ monics K n, fullBoxValue K χ p := by
    let d : {p // p ∈ monics K n} ≃ MonicsOf K n :=
      Equiv.subtypeEquivRight (fun _ => ArithmeticEuler.mem_monics_iff)
    rw [← Finset.sum_attach (monics K n)]
    exact (Fintype.sum_equiv d (fun p => fullBoxValue K χ p.val) (fun p => fullBoxValue K χ p.val) (fun _ => rfl)).symm
  rw [← hsum, ← Fintype.sum_equiv e (fun a => v a.1 (monicsTop ell a.2.2)) (fun p => fullBoxValue K χ p.val) (fun a => (hv a).symm), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  change (∑ a : Residue K M, ∑ p : MonicsOf K ell, v a (monicsTop ell p)) = 0
  have htop (a : Residue K M) := Fintype.sum_equiv (monicsTop (K := K) ell) (fun p => v a (monicsTop ell p)) (fun t => v a t) (fun _ => rfl)
  simp_rw [htop]
  let w (a : Residue K M × Top K ell) := v a.1 a.2
  change (∑ a : Residue K M, ∑ t : Top K ell, w (a, t)) = 0
  rw [← Fintype.sum_prod_type]
  let s := (Finset.univ : Finset (Residue K M × Top K ell)).filter (fun a => IsUnit a.1)
  have hs : ∑ a, w a = ∑ a ∈ s, w a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : IsUnit a.1 <;> simp [w, v, ha]
  rw [hs, ← Finset.sum_attach]
  let j : Additive U ≃ {a // a ∈ s} :=
    { toFun := fun a => ⟨(a.toMul.1.val, c⁻¹ * a.toMul.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, a.toMul.1.isUnit⟩⟩
      invFun := fun a => Additive.ofMul ((Finset.mem_filter.mp a.2).2.unit, c * a.val.2)
      left_inv := by
        intro a
        apply Additive.toMul.injective
        apply Prod.ext
        · exact Units.ext (IsUnit.unit_spec _)
        · simp
      right_inv := by
        intro a
        apply Subtype.ext
        change (((Finset.mem_filter.mp a.2).2.unit : (Residue K M)ˣ).val,
          c⁻¹ * (c * a.val.2)) = a.val
        exact Prod.ext (IsUnit.unit_spec (Finset.mem_filter.mp a.2).2) (by simp) }
  exact (Fintype.sum_equiv j (fun a => χ a) (fun a => w a.val) (by
    intro a
    change χ a =
      (if h : IsUnit a.toMul.1.val then χ (Additive.ofMul (h.unit, c * (c⁻¹ * a.toMul.2))) else 0)
    rw [dite_eq_left a.toMul.1.isUnit]
    simp)).symm.trans (AddChar.sum_eq_zero_of_ne_one hχ)

/-- At the degree immediately below the box width the remainder changes only
the last of the prescribed reverse coefficients. -/
theorem boundary_division_reverse_coeff {M : Poly K} (hM : M.Monic)
    (hd : 0 < M.natDegree) (k : ℕ) (r : Residue K M)
    (q : {p : Poly K // p.Monic ∧ p.natDegree = k})
    (i : ℕ) (hi : i ≤ k + 1) :
    ((monicDivision hM k (r, q)).val.reverse).coeff i =
      ((M * q.val).reverse).coeff i +
        if i = k + 1 then (AdjoinRoot.modByMonicHom hM r).coeff (M.natDegree - 1)
        else 0 := by
  let p := monicDivision hM k (r, q)
  change p.val.reverse.coeff i = _
  have hp : p.val = M * q.val + remRep hM r := rfl
  have hprod : (M * q.val).natDegree = M.natDegree + k := by
    rw [natDegree_mul hM.ne_zero q.2.1.ne_zero, q.2.2]
  have hidx : i ≤ M.natDegree + k := by omega
  rw [coeff_reverse, coeff_reverse, p.2.2, hprod, revAt_le hidx, hp, coeff_add]
  congr 1
  split
  next he =>
    rw [show M.natDegree + k - i = M.natDegree - 1 by omega]
  next he =>
    apply coeff_eq_zero_of_degree_lt
    apply (remRep_degree hM r).trans_le
    rw [degree_eq_natDegree hM.ne_zero]
    exact_mod_cast (show M.natDegree ≤ M.natDegree + k - i by omega)

/-- Removing the modulus top class leaves the reverse of the quotient with
the last coefficient supplied by the finite residue. -/
theorem boundary_normalized_top {M : Poly K} (hM : M.Monic)
    (hd : 0 < M.natDegree) (k : ℕ) (r : Residue K M)
    (q : {p : Poly K // p.Monic ∧ p.natDegree = k}) :
    ((topClass K (k + 1) M hM)⁻¹ *
      topClass K (k + 1) (monicDivision hM k (r, q)).val
        (monicDivision hM k (r, q)).2.1).val.val =
      truncMk K (k + 1) (q.val.reverse +
        C ((AdjoinRoot.modByMonicHom hM r).coeff (M.natDegree - 1)) * X ^ (k + 1)) := by
  let ell := k + 1
  let a := (remRep hM r).coeff (M.natDegree - 1)
  let p := monicDivision hM k (r, q)
  let u := (topClass K ell M hM).val
  change ↑(u⁻¹ * (topClass K ell p.val p.2.1).val) =
    truncMk K ell (q.val.reverse + C a * X ^ ell)
  rw [Units.val_mul, topClass_value]
  have hsum : truncMk K ell p.val.reverse =
      truncMk K ell ((M * q.val).reverse + C a * X ^ ell) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, sub_eq_zero, coeff_add, coeff_C_mul_X_pow]
    rw [boundary_division_reverse_coeff hM hd k r q i (by dsimp [ell] at hi; omega)]
  have hkill : truncMk K ell (M.reverse * (C a * X ^ ell)) =
      truncMk K ell (C a * X ^ ell) := by
    have hx : (X : Poly K) ∣ M.reverse - 1 := by
      apply X_dvd_iff.mpr
      simp [hM.leadingCoeff]
    obtain ⟨z, hz⟩ := hx
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨z * C a, ?_⟩
    calc
      _ = (M.reverse - 1) * (C a * X ^ ell) := by ring
      _ = _ := by rw [hz, pow_succ]; ring
  have hu : (u : Truncated K ell) = truncMk K ell M.reverse :=
    topClass_value _ _ _
  have hprod : truncMk K ell ((M * q.val).reverse + C a * X ^ ell) =
      (u : Truncated K ell) * truncMk K ell (q.val.reverse + C a * X ^ ell) := by
    rw [hu, ← map_mul, mul_add, reverse_mul_of_domain]
    simp only [map_add, hkill]
  rw [hsum, hprod, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- For fixed last coefficient, every normalized reciprocal polynomial is
obtained from exactly one monic quotient of degree k. -/
theorem boundary_reciprocal_fiber (k : ℕ) (a : K) (w : Poly K)
    (hw : w.natDegree ≤ k + 1) (hw0 : w.coeff 0 = 1) (hwtop : w.coeff (k + 1) = a) :
    ∃! q : {p : Poly K // p.Monic ∧ p.natDegree = k},
      q.val.reverse + C a * X ^ (k + 1) = w := by
  let v := w - C a * X ^ (k + 1)
  have hv0 : v.coeff 0 = 1 := by
    simp [v, coeff_C_mul_X_pow, hw0]
  have hv : v.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases he : i = k + 1
    · subst i
      simp [v, coeff_C_mul_X_pow, hwtop]
    · have h : k + 1 < i := by omega
      simp [v, coeff_C_mul_X_pow, he, Ne.symm he,
        coeff_eq_zero_of_natDegree_lt (hw.trans_lt h)]
  have hc : (v.reflect k).coeff k = 1 := by simp [coeff_reflect, hv0]
  have hn := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_reflect_le (p := v) (N := k)).trans (max_le le_rfl hv))
    (by rw [hc]; exact one_ne_zero)
  let q : MonicsOf K k := ⟨v.reflect k, by simpa [Monic, leadingCoeff, hn] using hc, hn⟩
  refine ⟨q, ?_, ?_⟩
  · change (v.reflect k).reverse + C a * X ^ (k + 1) = w
    unfold reverse
    rw [hn, reflect_reflect]
    exact sub_add_cancel _ _
  · intro y hy
    apply Subtype.ext
    change y.val = v.reflect k
    have he : y.val.reverse = v := eq_sub_of_add_eq hy
    rw [← he]
    unfold reverse
    rw [y.2.2, reflect_reflect]

/-- For a fixed finite residue, the normalized top classes are exactly
the fiber with last coefficient prescribed by that residue. -/
theorem boundary_top_fiber {M : Poly K} (hM : M.Monic)
    (hd : 0 < M.natDegree) (k : ℕ) (r : Residue K M) (t : Top K (k + 1))
    (ht : (AdjoinRoot.modByMonicHom (monic_X_pow (k + 2)) t.val.val).coeff (k + 1) =
      (AdjoinRoot.modByMonicHom hM r).coeff (M.natDegree - 1)) :
    ∃! q : {p : Poly K // p.Monic ∧ p.natDegree = k},
      (topClass K (k + 1) M hM)⁻¹ *
        topClass K (k + 1) (monicDivision hM k (r, q)).val
          (monicDivision hM k (r, q)).2.1 = t := by
  let ell := k + 1
  let a := (remRep hM r).coeff (M.natDegree - 1)
  let w := remRep (monic_X_pow (ell + 1)) t.val.val
  have hw0 : w.coeff 0 = 1 := by
    exact (constant_mk K ell w).symm.trans
      ((congrArg (constant K ell) (remRep_mk (monic_X_pow (ell + 1)) t.val.val)).trans
        (congrArg Units.val t.property))
  have hw : w.natDegree ≤ ell := by
    have hh := remRep_degree (K := K) (monic_X_pow (ell + 1)) t.val.val
    rw [degree_X_pow] at hh
    by_cases hz : w = 0
    · simp [hz]
    · rw [show (remRep (monic_X_pow (ell + 1)) t.val.val).degree =
        (w.natDegree : WithBot ℕ) from degree_eq_natDegree hz] at hh
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have hchar (q : MonicsOf K k) :
      ((topClass K ell M hM)⁻¹ *
        topClass K ell (monicDivision hM k (r, q)).val
          (monicDivision hM k (r, q)).2.1 = t) ↔
      q.val.reverse + C a * X ^ ell = w := by
    have hval :
        ((topClass K ell M hM)⁻¹ *
          topClass K ell (monicDivision hM k (r, q)).val
            (monicDivision hM k (r, q)).2.1 = t) ↔
        truncMk K ell (q.val.reverse + C a * X ^ ell) = truncMk K ell w := by
      rw [show truncMk K ell w = t.val.val from remRep_mk (monic_X_pow (ell + 1)) t.val.val,
        ← boundary_normalized_top hM hd k r q]
      exact ⟨congrArg (fun z : Top K ell => z.val.val),
        fun h => Subtype.ext (Units.ext h)⟩
    rw [hval]
    constructor
    · intro he
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, X_pow_dvd_iff] at he
      have hq : q.val.reverse.natDegree ≤ k := by
        unfold reverse
        rw [q.2.2]
        exact natDegree_reflect_le.trans (by simp [q.2.2])
      have hdeg : (q.val.reverse + C a * X ^ ell).natDegree ≤ ell :=
        (natDegree_add_le _ _).trans (max_le (hq.trans (Nat.le_succ _))
          (natDegree_mul_le.trans (by simp)))
      ext i
      by_cases hi : i < ell + 1
      · exact sub_eq_zero.mp (by simpa only [coeff_sub] using he i hi)
      · have hh : ell < i := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),
          coeff_eq_zero_of_natDegree_lt (hw.trans_lt hh)]
    · exact congrArg (truncMk K ell)
  obtain ⟨q, hq, hu⟩ := boundary_reciprocal_fiber k a w hw hw0 ht
  exact ⟨q, (hchar q).mpr hq, fun y hy => hu y ((hchar y).mp hy)⟩

#print axioms boundary_top_fiber
#print axioms boundary_reciprocal_fiber
#print axioms boundary_normalized_top
#print axioms boundary_division_reverse_coeff
#print axioms fullBox_coeff_eq_zero
end
end HayesCharacters.MomentBounds
