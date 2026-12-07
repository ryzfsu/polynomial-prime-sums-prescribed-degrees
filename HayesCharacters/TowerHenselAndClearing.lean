/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.HenselAndNormDiag

/-! # TowerHenselAndClearing -/

@[expose] public section

open Module Polynomial HayesCharacters.LaurentTower HayesCharacters.PointBound
open scoped BigOperators

namespace HayesCharacters.TowerPointBound

noncomputable section
open Classical

/-! ### 1. Elementary Vandermonde and block-Kronecker `IsUnit det` over a field -/

private theorem adjoinRoot_ringHom_ext' {R S : Type*} [CommRing R] [CommRing S] {P : R[X]}
    {f g : AdjoinRoot P →+* S}
    (hof : ∀ r : R, f (AdjoinRoot.of P r) = g (AdjoinRoot.of P r))
    (hroot : f (AdjoinRoot.root P) = g (AdjoinRoot.root P)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
  have hcomp : f.comp (AdjoinRoot.mk P) = g.comp (AdjoinRoot.mk P) := by
    apply Polynomial.ringHom_ext
    · intro r; exact hof r
    · exact hroot
  exact DFunLike.congr_fun hcomp Q

/-- Over a field `k`, injectivity of `M.mulVec` implies `IsUnit M.det`. -/
theorem isUnit_det_of_mulVec_injective {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k) (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  have hsurj : Function.Surjective (Matrix.mulVecLin M) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hcol : ∀ j : ι, ∃ v : ι → k, M.mulVec v = Pi.single j 1 := fun j => hsurj (Pi.single j 1)
  let N : Matrix ι ι k := Matrix.of fun i j => Classical.choose (hcol j) i
  have hMN : M * N = 1 := by
    apply Matrix.ext
    intro i j
    have hmul : (M * N) i j = M.mulVec (Classical.choose (hcol j)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => rfl
    rw [hmul, Classical.choose_spec (hcol j), Pi.single_apply, Matrix.one_apply]
  have hdet : M.det * N.det = 1 := by
    rw [← Matrix.det_mul, hMN, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩

/-- Vandermonde injectivity: if `r : Fin d → k` is injective and `∑ j, r a ^ j * w j = 0`
for all `a : Fin d`, then `w = 0`. -/
theorem vandermonde_mulVec_eq_zero {k : Type*} [Field k] (d : ℕ)
    (r : Fin d → k) (hr : Function.Injective r) (w : Fin d → k)
    (hw : ∀ a : Fin d, ∑ j : Fin d, r a ^ j.val * w j = 0) : w = 0 := by
  let P : k[X] := ∑ j : Fin d, C (w j) * X ^ j.val
  have hP_eval : ∀ a : Fin d, P.eval (r a) = 0 := fun a => by
    dsimp only [P]
    rw [eval_finsetSum]
    have hterm : ∀ j : Fin d, (C (w j) * X ^ j.val).eval (r a) = r a ^ j.val * w j := fun j => by
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    exact hw a
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_le : ∀ (S : Finset (Fin d)), (∑ j ∈ S, C (w j) * X ^ j.val).natDegree < d ∨ S = ∅ := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact Or.inr rfl
      | insert a t ha ih =>
          left
          rw [Finset.sum_insert ha]
          have ha_deg : (C (w a) * X ^ a.val).natDegree < d := by
            refine ((Polynomial.natDegree_C_mul_le (w a) (X ^ a.val)).trans ?_).trans_lt a.isLt
            rw [Polynomial.natDegree_X_pow]
          rcases ih with ht_lt | rfl
          · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha_deg ht_lt)
          · simpa using ha_deg
    have hP_deg : P.natDegree < d := by
      rcases hdeg_le Finset.univ with hlt | hemp
      · exact hlt
      · exfalso
        apply hne
        dsimp only [P]
        rw [hemp, Finset.sum_empty]
    let img : Finset k := Finset.univ.image r
    have himg_card : img.card = d := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
    have hsub : img ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hP_eval a
    have hle : d ≤ P.natDegree := calc
      d = img.card := himg_card.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    omega
  funext j
  have hcoeff := congrArg (fun q : k[X] => q.coeff j.val) hP_zero
  rw [Polynomial.coeff_zero] at hcoeff
  dsimp only [P] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hsingle : (∑ i : Fin d, (C (w i) * X ^ i.val).coeff j.val) = w j := by
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hij
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h => hij (Fin.ext h.symm)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rwa [hsingle] at hcoeff

/-- Inductive block-Kronecker-Vandermonde determinant invertibility over a field `k`:
if `IsUnit B_prev.det` and each row `β : ι₁` has `d` distinct roots `r β : Fin d → k`,
then the product matrix `(B_prev p.1 q.1 * (r p.1 p.2) ^ q.2.val)` has `IsUnit det`. -/
theorem step_branchMatrix_det_isUnit {k ι₁ : Type*} [Field k] [Fintype ι₁] [DecidableEq ι₁]
    (B_prev : Matrix ι₁ ι₁ k) (hB : IsUnit B_prev.det)
    (d : ℕ) (r : ι₁ → Fin d → k) (hr : ∀ β : ι₁, Function.Injective (r β)) :
    IsUnit (Matrix.of fun (p q : ι₁ × Fin d) => B_prev p.1 q.1 * (r p.1 p.2) ^ q.2.val).det := by
  let M : Matrix (ι₁ × Fin d) (ι₁ × Fin d) k :=
    Matrix.of fun p q => B_prev p.1 q.1 * (r p.1 p.2) ^ q.2.val
  have hB_inj : Function.Injective B_prev.mulVec := by
    intro v₁ v₂ hEq
    have hsub : B_prev.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have hzero : v₁ - v₂ = 0 := by
      have hadj := congrArg (fun w => B_prev.adjugate.mulVec w) hsub
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hadj
      exact (smul_eq_zero.mp hadj).resolve_left hB.ne_zero
    exact sub_eq_zero.mp hzero
  apply isUnit_det_of_mulVec_injective M
  intro v₁ v₂ hEq
  have hsub : M.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
  let v := v₁ - v₂
  have hv_zero : ∀ p : ι₁ × Fin d, v p = 0 := by
    have hw_zero : ∀ (β : ι₁) (j : Fin d), ∑ I : ι₁, B_prev β I * v (I, j) = 0 := by
      intro β
      have hw : ∀ a : Fin d, ∑ j : Fin d, (r β a) ^ j.val * (∑ I : ι₁, B_prev β I * v (I, j)) = 0 := by
        intro a
        have hrow := congrFun hsub (β, a)
        change ∑ q : ι₁ × Fin d, (B_prev β q.1 * (r β a) ^ q.2.val) * v q = 0 at hrow
        rw [Fintype.sum_prod_type_right] at hrow
        rw [← hrow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by ring
      exact congrFun (vandermonde_mulVec_eq_zero d (r β) (hr β)
        (fun j => ∑ I : ι₁, B_prev β I * v (I, j)) hw)
    intro ⟨I, j⟩
    have hvj : B_prev.mulVec (fun I' => v (I', j)) = 0 := by
      funext β
      exact hw_zero β j
    have h0 := hB_inj (hvj.trans (Matrix.mulVec_zero B_prev).symm)
    exact congrFun h0 I
  exact sub_eq_zero.mp (funext hv_zero)

/-- Reindexing rows and columns of a matrix by equivalences preserves `IsUnit det`. -/
theorem reindex_det_isUnit {k ι₁ ι₂ : Type*} [Field k] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (eR eC : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ k) (hM : IsUnit M.det) :
    IsUnit (Matrix.of fun (i j : ι₂) => M (eR.symm i) (eC.symm j)).det := by
  let M' : Matrix ι₂ ι₂ k := Matrix.of fun i j => M (eR.symm i) (eC.symm j)
  apply isUnit_det_of_mulVec_injective M'
  intro v₁ v₂ hEq
  have hM_inj : Function.Injective M.mulVec := by
    intro w₁ w₂ hW
    have hsub : M.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hW, sub_self]
    have hadj := congrArg (fun w => M.adjugate.mulVec w) hsub
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    exact sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hM.ne_zero)
  have hW : M.mulVec (fun j => v₁ (eC j)) = M.mulVec (fun j => v₂ (eC j)) := by
    funext i
    have hi := congrFun hEq (eR i)
    change (∑ j : ι₂, M (eR.symm (eR i)) (eC.symm j) * v₁ j) =
      ∑ j : ι₂, M (eR.symm (eR i)) (eC.symm j) * v₂ j at hi
    rw [eR.symm_apply_apply] at hi
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    rw [← Fintype.sum_equiv eC (fun j => M i j * v₁ (eC j))
        (fun j' => M i (eC.symm j') * v₁ j') (fun j => by rw [eC.symm_apply_apply]),
      ← Fintype.sum_equiv eC (fun j => M i j * v₂ (eC j))
        (fun j' => M i (eC.symm j') * v₂ j') (fun j => by rw [eC.symm_apply_apply])] at hi
    exact hi
  have h1 := hM_inj hW
  funext j
  have hj := congrFun h1 (eC.symm j)
  simpa only [eC.apply_symm_apply] using hj

/-! ### 2. Artin–Schreier & Kummer split-fibre exhaustion and Hensel branch induction -/

private theorem range_subfield_eq_fixed {F k : Type*} [Field F] [Fintype F] [Field k]
    (ι_F : F →+* k) (q : ℕ) (hq : Fintype.card F = q) :
    ∀ x : k, x ^ q = x ↔ x ∈ Set.range ι_F := by
  have hq2 : 2 ≤ q := by rw [← hq]; exact Fintype.one_lt_card (α := F)
  let P : k[X] := X ^ q - X
  have hPne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : k[X] => p.coeff q) h0
    dsimp only [P] at h1
    rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ q by omega), sub_zero, coeff_zero] at h1
    exact one_ne_zero h1
  have hPdeg : P.natDegree = q := by
    dsimp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_X, natDegree_X_pow]; omega
  let R : Finset k := P.roots.toFinset
  have hRcard : R.card ≤ q :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg.le)
  let img : Finset k := Finset.univ.image ι_F
  have himg_card : img.card = q := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ ι_F.injective, Finset.card_univ, hq]
  have hsub : img ⊆ R := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hPne, Polynomial.IsRoot.def]
    dsimp only [P]
    rw [eval_sub, eval_pow, eval_X, ← hq, ← map_pow, FiniteField.pow_card a, sub_self]
  have heq : img = R := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x
  constructor
  · intro hx
    have hxR : x ∈ R := by
      rw [Multiset.mem_toFinset, mem_roots hPne, Polynomial.IsRoot.def]
      dsimp only [P]; rw [eval_sub, eval_pow, eval_X]; exact sub_eq_zero.mpr hx
    rw [← heq] at hxR
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxR
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← hq, ← map_pow, FiniteField.pow_card a]

private theorem sub_pow_prime_pow {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (f : ℕ) (a b : k), (a - b) ^ (p ^ f) = a ^ (p ^ f) - b ^ (p ^ f)
  | 0, _, _ => by simp
  | f + 1, a, b => by
      rw [pow_succ, pow_mul, pow_mul, pow_mul, sub_pow_prime_pow p f a b]
      have h := map_sub (frobenius k p) (a ^ (p ^ f)) (b ^ (p ^ f))
      simpa only [frobenius_def] using h

private theorem add_pow_prime_pow {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (f : ℕ) (a b : k), (a + b) ^ (p ^ f) = a ^ (p ^ f) + b ^ (p ^ f)
  | 0, _, _ => by simp
  | f + 1, a, b => by
      rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow p f a b]
      have h := map_add (frobenius k p) (a ^ (p ^ f)) (b ^ (p ^ f))
      simpa only [frobenius_def] using h

/-- Artin–Schreier root exhaustion: over a field `k` containing a subfield `F` of size `q = p ^ f`,
if `y₀ ^ q - y₀ = a`, then `c ↦ y₀ + ι_F c` bijects `F` onto `{y : k | y ^ q - y = a}`. -/
theorem artinSchreier_split_roots {F k : Type*} [Field F] [Fintype F] [Field k]
    (p f : ℕ) [Fact p.Prime] [CharP k p]
    (ι_F : F →+* k) (hq : Fintype.card F = p ^ f) (a y₀ : k) (hy₀ : y₀ ^ (p ^ f) - y₀ = a) :
    Function.Injective (fun c : F => y₀ + ι_F c) ∧
    (∀ c : F, (y₀ + ι_F c) ^ (p ^ f) - (y₀ + ι_F c) = a) ∧
    (∀ y : k, y ^ (p ^ f) - y = a → ∃ c : F, y = y₀ + ι_F c) := by
  refine ⟨fun c₁ c₂ h => ι_F.injective (add_left_cancel h), ?_, ?_⟩
  · intro c
    rw [add_pow_prime_pow p f y₀ (ι_F c), (range_subfield_eq_fixed ι_F (p ^ f) hq (ι_F c)).mpr ⟨c, rfl⟩]
    linear_combination hy₀
  · intro y hy
    have hdiff : (y - y₀) ^ (p ^ f) = y - y₀ := by
      rw [sub_pow_prime_pow p f y y₀]
      linear_combination hy - hy₀
    obtain ⟨c, hc⟩ := (range_subfield_eq_fixed ι_F (p ^ f) hq (y - y₀)).mp hdiff
    exact ⟨c, by linear_combination -hc⟩

/-- Kummer root exhaustion: over a field `k` containing a subfield `F` of size `q = p ^ f`,
if `ζ₀ ^ (q - 1) = b ≠ 0`, then `u ↦ ζ₀ * ι_F u.val` bijects `Fˣ` onto `{ζ : k | ζ ^ (q - 1) = b}`. -/
theorem kummer_split_roots {F k : Type*} [Field F] [Fintype F] [Field k]
    (q : ℕ) (hq2 : 2 ≤ q) (ι_F : F →+* k) (hq : Fintype.card F = q)
    {b : k} (hb : b ≠ 0) (ζ₀ : k) (hζ₀ : ζ₀ ^ (q - 1) = b) :
    ζ₀ ≠ 0 ∧
    Function.Injective (fun u : Fˣ => ζ₀ * ι_F u.val) ∧
    (∀ u : Fˣ, (ζ₀ * ι_F u.val) ^ (q - 1) = b) ∧
    (∀ ζ : k, ζ ^ (q - 1) = b → ∃ u : Fˣ, ζ = ζ₀ * ι_F u.val) := by
  have hζ₀_ne : ζ₀ ≠ 0 := fun h0 => hb (by rw [← hζ₀, h0, zero_pow (by omega)])
  refine ⟨hζ₀_ne, fun u₁ u₂ h => Units.ext (ι_F.injective (mul_left_cancel₀ hζ₀_ne h)), ?_, ?_⟩
  · intro u
    rw [mul_pow, hζ₀, ← map_pow, ← hq, FiniteField.pow_card_sub_one_eq_one u.val u.ne_zero,
      map_one, mul_one]
  · intro ζ hζ
    have hrat_pow : (ζ * ζ₀⁻¹) ^ (q - 1) = 1 := by
      rw [mul_pow, inv_pow, hζ, hζ₀, mul_inv_cancel₀ hb]
    have hrat_fix : (ζ * ζ₀⁻¹) ^ q = ζ * ζ₀⁻¹ := by
      have h1 : q = (q - 1) + 1 := by omega
      rw [h1, pow_succ, hrat_pow, one_mul]
    obtain ⟨c, hc⟩ := (range_subfield_eq_fixed ι_F q hq (ζ * ζ₀⁻¹)).mp hrat_fix
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hc
      have hζ0 : ζ = 0 := by
        have hmul := congrArg (· * ζ₀) hc.symm
        rw [mul_assoc, inv_mul_cancel₀ hζ₀_ne, mul_one, zero_mul] at hmul
        exact hmul
      exact hb (by rw [← hζ, hζ0, zero_pow (by omega)])
    refine ⟨Units.mk0 c hc_ne, ?_⟩
    calc
      ζ = (ζ * ζ₀⁻¹) * ζ₀ := by rw [mul_assoc, inv_mul_cancel₀ hζ₀_ne, mul_one]
      _ = ι_F c * ζ₀ := by rw [← hc]
      _ = ζ₀ * ι_F (Units.mk0 c hc_ne).val := mul_comm _ _

/-- **Opaque single-step split-branch lifting theorem (`adjoinRoot_step_split_branches`)**:
lifts a split family of `PowerSeries k`-branches with invertible constant-term branch matrix
across one `AdjoinRoot (stepPoly d c a)` layer, preserving uniqueness, fibre exhaustion, and `IsUnit det`. -/
theorem adjoinRoot_step_split_branches {A R k ι : Type*}
    [CommRing A] [CommRing R] [Nontrivial R] [Algebra A R] [Field k] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (Φ : A →+* PowerSeries k)
    (σ : ι → (R →+* k)) (τ : ι → (R →+* PowerSeries k))
    (hτ_base : ∀ β a, τ β (algebraMap A R a) = Φ a)
    (hτ_const : ∀ β x, PowerSeries.constantCoeff (τ β x) = σ β x)
    (hdet : IsUnit (Matrix.of fun β I => σ β (b I)).det)
    (d : ℕ) (hd : 1 ≤ d) (c a : R) (hc : c = 0 ∨ 2 ≤ d)
    (r : ι → Fin d → k)
    (hr_inj : ∀ β, Function.Injective (r β))
    (hr_root : ∀ β j, ((stepPoly d c a).map (σ β)).eval (r β j) = 0)
    (hr_simp : ∀ β j, ((stepPoly d c a).map (σ β)).derivative.eval (r β j) ≠ 0)
    (hr_all : ∀ β (y : k), ((stepPoly d c a).map (σ β)).eval y = 0 → ∃ j : Fin d, r β j = y) :
    let P := stepPoly d c a
    ∃ (σNext : ι × Fin d → (AdjoinRoot P →+* k))
      (τNext : ι × Fin d → (AdjoinRoot P →+* PowerSeries k)),
      (∀ p x, τNext p (AdjoinRoot.of P (algebraMap A R x)) = Φ x) ∧
      (∀ p z, PowerSeries.constantCoeff (τNext p z) = σNext p z) ∧
      (∀ p x, σNext p (AdjoinRoot.of P x) = σ p.1 x) ∧
      (∀ p, σNext p (AdjoinRoot.root P) = r p.1 p.2) ∧
      (∀ p (τ' : AdjoinRoot P →+* PowerSeries k),
        τ'.comp (AdjoinRoot.of P) = τ p.1 →
        PowerSeries.constantCoeff (τ' (AdjoinRoot.root P)) = r p.1 p.2 →
        τ' = τNext p) ∧
      (∀ β (ψ : AdjoinRoot P →+* k), ψ.comp (AdjoinRoot.of P) = σ β →
        ∃! j : Fin d, σNext (β, j) = ψ) ∧
      IsUnit (Matrix.of fun (p q : ι × Fin d) =>
        σNext p (AdjoinRoot.of P (b q.1) * (AdjoinRoot.root P) ^ q.2.val)).det := by
  intro P
  have hP_mon : P.Monic := stepPoly_monic hd hc
  have hcomp_const : ∀ β : ι, PowerSeries.constantCoeff.comp (τ β) = σ β := fun β =>
    RingHom.ext fun x => hτ_const β x
  have hEx : ∀ p : ι × Fin d,
      ∃! ψ : AdjoinRoot P →+* PowerSeries k,
        ψ.comp (AdjoinRoot.of P) = τ p.1 ∧
        PowerSeries.constantCoeff (ψ (AdjoinRoot.root P)) = r p.1 p.2 := fun p =>
    exists_unique_adjoinRoot_branch P hP_mon (τ p.1) (r p.1 p.2)
      (by rw [hcomp_const p.1]; exact hr_root p.1 p.2)
      (by rw [hcomp_const p.1]; exact hr_simp p.1 p.2)
  let τNext : ι × Fin d → (AdjoinRoot P →+* PowerSeries k) := fun p => Classical.choose (hEx p)
  have hτNext_spec : ∀ p : ι × Fin d,
      (τNext p).comp (AdjoinRoot.of P) = τ p.1 ∧
      PowerSeries.constantCoeff (τNext p (AdjoinRoot.root P)) = r p.1 p.2 :=
    fun p => (Classical.choose_spec (hEx p)).1
  have hτNext_uniq : ∀ p (τ' : AdjoinRoot P →+* PowerSeries k),
      τ'.comp (AdjoinRoot.of P) = τ p.1 →
      PowerSeries.constantCoeff (τ' (AdjoinRoot.root P)) = r p.1 p.2 →
      τ' = τNext p :=
    fun p τ' hc1 hc2 => (Classical.choose_spec (hEx p)).2 τ' ⟨hc1, hc2⟩
  let σNext : ι × Fin d → (AdjoinRoot P →+* k) := fun p => PowerSeries.constantCoeff.comp (τNext p)
  refine ⟨σNext, τNext, ?_, ?_, ?_, ?_, hτNext_uniq, ?_, ?_⟩
  · intro p x
    change τNext p (AdjoinRoot.of P (algebraMap A R x)) = Φ x
    have h1 := DFunLike.congr_fun (hτNext_spec p).1 (algebraMap A R x)
    exact h1.trans (hτ_base p.1 x)
  · intro p z; rfl
  · intro p x
    change PowerSeries.constantCoeff (τNext p (AdjoinRoot.of P x)) = σ p.1 x
    have h1 := DFunLike.congr_fun (hτNext_spec p).1 x
    change PowerSeries.constantCoeff ((τNext p).comp (AdjoinRoot.of P) x) = σ p.1 x
    rw [h1, hτ_const p.1 x]
  · intro p
    exact (hτNext_spec p).2
  · intro β ψ hψ_comp
    have hroot0 : (P.map (σ β)).eval (ψ (AdjoinRoot.root P)) = 0 := by
      rw [Polynomial.eval_map, ← hψ_comp, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    obtain ⟨j, hj⟩ := hr_all β (ψ (AdjoinRoot.root P)) hroot0
    refine ⟨j, ?_, ?_⟩
    · apply adjoinRoot_ringHom_ext'
      · intro x
        change PowerSeries.constantCoeff ((τNext (β, j)).comp (AdjoinRoot.of P) x) =
          ψ (AdjoinRoot.of P x)
        rw [(hτNext_spec (β, j)).1, hτ_const β x]
        exact (DFunLike.congr_fun hψ_comp x).symm
      · change PowerSeries.constantCoeff (τNext (β, j) (AdjoinRoot.root P)) = ψ (AdjoinRoot.root P)
        rw [(hτNext_spec (β, j)).2, hj]
    · intro j' hj'
      apply hr_inj β
      have h1 : σNext (β, j') (AdjoinRoot.root P) = ψ (AdjoinRoot.root P) :=
        congrArg (fun f : AdjoinRoot P →+* k => f (AdjoinRoot.root P)) hj'
      have h2 : σNext (β, j') (AdjoinRoot.root P) = r β j' := (hτNext_spec (β, j')).2
      rw [← h2, h1, hj]
  · have hmat :
        (Matrix.of fun (p q : ι × Fin d) =>
          σNext p (AdjoinRoot.of P (b q.1) * (AdjoinRoot.root P) ^ q.2.val)) =
          Matrix.of fun (p q : ι × Fin d) => σ p.1 (b q.1) * (r p.1 p.2) ^ q.2.val := by
      apply Matrix.ext
      intro p q
      simp only [Matrix.of_apply, map_mul, map_pow]
      have h1 : σNext p (AdjoinRoot.of P (b q.1)) = σ p.1 (b q.1) := by
        change PowerSeries.constantCoeff ((τNext p).comp (AdjoinRoot.of P) (b q.1)) = σ p.1 (b q.1)
        rw [(hτNext_spec p).1, hτ_const p.1 (b q.1)]
      have h2 : σNext p (AdjoinRoot.root P) = r p.1 p.2 := (hτNext_spec p).2
      rw [h1, h2]
    rw [hmat]
    exact step_branchMatrix_det_isUnit (Matrix.of fun β I => σ β (b I)) hdet d r hr_inj

/-! ### 3. Linear-exponent integrality clearing (`h_t = t` for wild, `h_0 = 1` for Kummer) -/

private theorem monic_as_poly {S : Type*} [CommRing S] (q : ℕ) (hq : 2 ≤ q) (a b : S) :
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
      have h2 : (C b : S[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
      exact ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)).trans_lt (by omega)
    have hdeg : (X ^ q - (C a * X + C b) : S[X]).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      ite_eq_right (show 1 ≠ q by omega), mul_zero, Polynomial.coeff_C, ite_eq_right (show q ≠ 0 by omega),
      add_zero, sub_zero]

private theorem isIntegral_mul_pow_as {A₀ R : Type*} [CommRing A₀] [CommRing R] [Algebra A₀ R]
    {y w f : R} {q h : ℕ} (hq : 2 ≤ q) (heq : y ^ q - y = f)
    (hw : IsIntegral A₀ w) (hf : IsIntegral A₀ (w ^ (h * q) * f)) :
    IsIntegral A₀ (y * w ^ h) := by
  let S := integralClosure A₀ R
  haveI : Algebra.IsIntegral A₀ S := inferInstanceAs (Algebra.IsIntegral A₀ (integralClosure A₀ R))
  let aS : S := ⟨w ^ (h * (q - 1)), hw.pow (h * (q - 1))⟩
  let bS : S := ⟨w ^ (h * q) * f, hf⟩
  have hhq : h * (q - 1) + h = h * q := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.mul_succ]
  have hz_eq : (y * w ^ h) ^ q - w ^ (h * (q - 1)) * (y * w ^ h) - w ^ (h * q) * f = 0 := by
    have h1 : (y * w ^ h) ^ q = y ^ q * w ^ (h * q) := by rw [mul_pow, ← pow_mul]
    have h2 : w ^ (h * (q - 1)) * (y * w ^ h) = y * w ^ (h * q) := by
      calc
        w ^ (h * (q - 1)) * (y * w ^ h) = y * (w ^ (h * (q - 1)) * w ^ h) := by ring
        _ = y * w ^ (h * (q - 1) + h) := by rw [← pow_add]
        _ = y * w ^ (h * q) := by rw [hhq]
    calc
      (y * w ^ h) ^ q - w ^ (h * (q - 1)) * (y * w ^ h) - w ^ (h * q) * f
        = (y ^ q - y) * w ^ (h * q) - w ^ (h * q) * f := by rw [h1, h2]; ring
      _ = 0 := by rw [heq]; ring
  have hz_S : IsIntegral S (y * w ^ h) := by
    refine ⟨X ^ q - C aS * X - C bS, monic_as_poly q hq aS bS, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hz_eq
  exact isIntegral_trans (A := S) _ hz_S

private theorem isIntegral_mul_pow_kum {A₀ R : Type*} [CommRing A₀] [CommRing R] [Algebra A₀ R]
    {y w f : R} {d h : ℕ} (hd : 1 ≤ d) (heq : y ^ d = f)
    (hf : IsIntegral A₀ (w ^ (h * d) * f)) :
    IsIntegral A₀ (y * w ^ h) := by
  let S := integralClosure A₀ R
  haveI : Algebra.IsIntegral A₀ S := inferInstanceAs (Algebra.IsIntegral A₀ (integralClosure A₀ R))
  let bS : S := ⟨w ^ (h * d) * f, hf⟩
  have hz_S : IsIntegral S (y * w ^ h) := by
    refine ⟨X ^ d - C bS, Polynomial.monic_X_pow_sub_C bS (by omega), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change (y * w ^ h) ^ d - w ^ (h * d) * f = 0
    rw [mul_pow, ← pow_mul, heq, mul_comm, sub_self]
  exact isIntegral_trans (A := S) _ hz_S

/-- Explicit linear clearing exponent for `iterWildBasis` digits:
`wildClearExp q s b = ∑ k : Fin s, (b k).val * (s - k.val)`. -/
def wildClearExp (q s : ℕ) (b : Fin s → Fin q) : ℕ :=
  ∑ k : Fin s, (b k).val * (s - k.val)

theorem wildClearExp_le (q s : ℕ) (b : Fin s → Fin q) :
    wildClearExp q s b ≤ q * s * s := by
  unfold wildClearExp
  calc
    (∑ k : Fin s, (b k).val * (s - k.val))
      ≤ ∑ _k : Fin s, q * s :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul (le_of_lt (b k).isLt) (Nat.sub_le s k.val)
    _ = s * (q * s) := by simp
    _ = q * s * s := by ring

/-- Explicit linear clearing exponent for `twistedLangBasis` digits:
`twistedClearExp q m d = d.1.val + wildClearExp q m d.2`. -/
def twistedClearExp (q m : ℕ) (d : TowerDigit q m) : ℕ :=
  d.1.val + wildClearExp q m d.2

theorem twistedClearExp_le (q m : ℕ) (d : TowerDigit q m) :
    twistedClearExp q m d ≤ q + q * m * m := by
  unfold twistedClearExp
  have h1 : d.1.val ≤ q := le_trans (le_of_lt d.1.isLt) (Nat.sub_le q 1)
  have h2 := wildClearExp_le q m d.2
  omega

/-- Canonical `A₀`-algebra structure on `(iterWildStage q hq u α β st0 s).Ring` induced by `baseMap`. -/
def iterWildBaseAlgebra {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B)
    (st0 : WildChainStage B) (s : ℕ) :
    Algebra A₀ (iterWildStage q hq u α β st0 s).Ring :=
  RingHom.toAlgebra ((iterWildStage q hq u α β st0 s).baseMap.comp (algebraMap A₀ B))

/-- **Linear-exponent clearing theorem for `iterWildStage`**:
if `w : B` is integral over `A₀`, `w * u` is integral over `A₀`, and all `α k, β k` are integral
over `A₀`, then for EVERY stage `s` and EVERY `t ≤ s`, `baseMap (w ^ t) * w_t` is integral over `A₀`! -/
theorem iterWildStage_w_cleared_integral {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u w : B) (α β : ℕ → B)
    (hw : IsIntegral A₀ w) (hwu : IsIntegral A₀ (w * u))
    (hα : ∀ k, IsIntegral A₀ (α k)) (hβ : ∀ k, IsIntegral A₀ (β k))
    (st0 : WildChainStage B) (h0 : st0.w 0 = 1) :
    ∀ (s : ℕ) (t : ℕ), t ≤ s →
      @IsIntegral A₀ (iterWildStage q hq u α β st0 s).Ring _ _
        (iterWildBaseAlgebra q hq u α β st0 s)
        ((iterWildStage q hq u α β st0 s).baseMap (w ^ t) *
          (iterWildStage q hq u α β st0 s).w t) := by
  intro s
  induction s with
  | zero =>
      intro t ht
      letI : Algebra A₀ st0.Ring := iterWildBaseAlgebra q hq u α β st0 0
      have ht0 : t = 0 := by omega
      subst ht0
      change IsIntegral A₀ (st0.baseMap (w ^ 0) * st0.w 0)
      rw [pow_zero, map_one, one_mul, h0]
      exact isIntegral_one
  | succ s ih =>
      intro t ht
      let prev := iterWildStage q hq u α β st0 s
      let rhs : prev.Ring := -prev.baseMap u * prev.w s + wildPerturb u α β s prev
      let P : prev.Ring[X] := stepPoly q 1 rhs
      let curr := nextWildStage q hq u α β s prev
      letI : Algebra A₀ prev.Ring := iterWildBaseAlgebra q hq u α β st0 s
      letI : Algebra A₀ curr.Ring := iterWildBaseAlgebra q hq u α β st0 (s + 1)
      let ofP : prev.Ring →+* curr.Ring := AdjoinRoot.of P
      let rtP : curr.Ring := AdjoinRoot.root P
      have hmap_int : ∀ x : B, IsIntegral A₀ x → IsIntegral A₀ (curr.baseMap x) := fun x hx =>
        hx.map ({ curr.baseMap with commutes' := fun _ => rfl } : B →ₐ[A₀] curr.Ring)
      have hlift_int : ∀ z : prev.Ring, IsIntegral A₀ z → IsIntegral A₀ (ofP z) :=
        fun z hz => hz.map ({ ofP with commutes' := fun _ => rfl } : prev.Ring →ₐ[A₀] curr.Ring)
      by_cases ht0 : t = 0
      · subst ht0
        change IsIntegral A₀ (curr.baseMap (w ^ 0) *
          (if (0 : ℕ) = 0 then (1 : curr.Ring) else if (0 : ℕ) = s + 1 then rtP else ofP (prev.w 0)))
        rw [pow_zero, map_one, ite_eq_left rfl, mul_one]
        exact isIntegral_one
      · by_cases htop : t = s + 1
        · subst htop
          change IsIntegral A₀ (curr.baseMap (w ^ (s + 1)) *
            (if s + 1 = 0 then (1 : curr.Ring) else if s + 1 = s + 1 then rtP else ofP (prev.w (s + 1))))
          rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_left rfl, mul_comm, map_pow]
          have hroot_eq : rtP ^ q - rtP = ofP rhs := by
            have h0' : eval₂ ofP rtP (X ^ q - C 1 * X - C rhs) = 0 := AdjoinRoot.eval₂_root P
            simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul] at h0'
            exact sub_eq_zero.mp h0'
          apply isIntegral_mul_pow_as hq hroot_eq (hmap_int w hw)
          have hq_ge : s + 1 ≤ (s + 1) * q := by nlinarith
          have hterm_int : ∀ j ≤ s,
              IsIntegral A₀ (curr.baseMap (w ^ j) * ofP (prev.w j)) := fun j hj => by
            have h1 : IsIntegral A₀ (ofP (prev.baseMap (w ^ j) * prev.w j)) := hlift_int _ (ih j hj)
            have hmul : ofP (prev.baseMap (w ^ j) * prev.w j) =
                curr.baseMap (w ^ j) * ofP (prev.w j) := by
              rw [map_mul ofP]
              rfl
            rwa [hmul] at h1
          have hlead :
              curr.baseMap w ^ ((s + 1) * q) * ofP (-prev.baseMap u * prev.w s) =
                -(curr.baseMap w ^ ((s + 1) * q - (s + 1)) * curr.baseMap (w * u) *
                  (curr.baseMap (w ^ s) * ofP (prev.w s))) := by
            have hpow : curr.baseMap w ^ ((s + 1) * q) =
                curr.baseMap w ^ ((s + 1) * q - (s + 1)) * curr.baseMap w * curr.baseMap (w ^ s) := by
              simp only [← map_pow, ← map_mul, ← pow_succ, ← pow_add]
              congr 2; omega
            rw [hpow, map_mul, map_neg, map_mul]
            change _ * (-curr.baseMap u * ofP (prev.w s)) = _
            ring
          have hlead_int :
              IsIntegral A₀ (curr.baseMap w ^ ((s + 1) * q) * ofP (-prev.baseMap u * prev.w s)) := by
            rw [hlead]
            exact (((hmap_int w hw).pow _).mul (hmap_int (w * u) hwu) |>.mul (hterm_int s le_rfl)).neg
          have hpert_int' :
              IsIntegral A₀ (curr.baseMap w ^ ((s + 1) * q) * ofP (wildPerturb u α β s prev)) := by
            dsimp only [wildPerturb]
            rw [map_add, mul_add]
            refine IsIntegral.add ?_ (((hmap_int w hw).pow _).mul (hmap_int (β s) (hβ s)))
            rw [map_sum, Finset.mul_sum]
            have hsum_int : ∀ (S : Finset ℕ), (∀ k ∈ S, 1 ≤ k ∧ k ≤ s) →
                IsIntegral A₀ (∑ k ∈ S,
                  curr.baseMap w ^ ((s + 1) * q) *
                    ofP (prev.baseMap (α k) * (prev.w (s + 1 - k) - prev.baseMap u * prev.w (s - k)))) := by
              intro S hS
              induction S using Finset.induction_on with
              | empty => rw [Finset.sum_empty]; exact isIntegral_zero
              | insert k t hkt iht =>
                  rw [Finset.sum_insert hkt]
                  refine IsIntegral.add ?_ (iht fun j hj => hS j (Finset.mem_insert_of_mem hj))
                  have ⟨hk1, hks⟩ := hS k (Finset.mem_insert_self k t)
                  have hbm : ∀ x : B, ofP (prev.baseMap x) = curr.baseMap x := fun _ => rfl
                  have hpart1 :
                      curr.baseMap w ^ ((s + 1) * q) * (curr.baseMap (α k) * ofP (prev.w (s + 1 - k))) =
                        curr.baseMap (α k) * curr.baseMap w ^ ((s + 1) * q - (s + 1 - k)) *
                          (curr.baseMap (w ^ (s + 1 - k)) * ofP (prev.w (s + 1 - k))) := by
                    have hpow1 : curr.baseMap w ^ ((s + 1) * q) =
                        curr.baseMap w ^ ((s + 1) * q - (s + 1 - k)) * curr.baseMap (w ^ (s + 1 - k)) := by
                      simp only [← map_pow, ← map_mul, ← pow_add]
                      congr 2; omega
                    rw [hpow1]; ring
                  have hpart2 :
                      curr.baseMap w ^ ((s + 1) * q) *
                          (curr.baseMap (α k) * (curr.baseMap u * ofP (prev.w (s - k)))) =
                        curr.baseMap (α k) * curr.baseMap w ^ ((s + 1) * q - (s + 1 - k)) *
                          curr.baseMap (w * u) *
                          (curr.baseMap (w ^ (s - k)) * ofP (prev.w (s - k))) := by
                    have hpow2 : curr.baseMap w ^ ((s + 1) * q) =
                        curr.baseMap w ^ ((s + 1) * q - (s + 1 - k)) * curr.baseMap w *
                          curr.baseMap (w ^ (s - k)) := by
                      simp only [← map_pow, ← map_mul, ← pow_succ, ← pow_add]
                      congr 2; omega
                    rw [hpow2, map_mul]; ring
                  rw [map_mul ofP, map_sub ofP, map_mul ofP, mul_sub, mul_sub, hbm (α k), hbm u,
                    hpart1, hpart2]
                  refine IsIntegral.sub ?_ ?_
                  · exact ((hmap_int (α k) (hα k)).mul ((hmap_int w hw).pow _)).mul
                      (hterm_int (s + 1 - k) (by omega))
                  · exact (((hmap_int (α k) (hα k)).mul ((hmap_int w hw).pow _)).mul
                      (hmap_int (w * u) hwu)).mul (hterm_int (s - k) (by omega))
            exact hsum_int (Finset.Icc 1 s) fun k hk => Finset.mem_Icc.mp hk
          dsimp only [rhs]
          rw [map_add, mul_add]
          exact hlead_int.add hpert_int'
        · have htle : t ≤ s := by omega
          change IsIntegral A₀ (curr.baseMap (w ^ t) *
            (if t = 0 then (1 : curr.Ring) else if t = s + 1 then rtP else ofP (prev.w t)))
          rw [ite_eq_right ht0, ite_eq_right htop]
          have h1 : IsIntegral A₀ (ofP (prev.baseMap (w ^ t) * prev.w t)) := hlift_int _ (ih t htle)
          have hmul : ofP (prev.baseMap (w ^ t) * prev.w t) =
              curr.baseMap (w ^ t) * ofP (prev.w t) := by
            rw [map_mul ofP]
            rfl
          rwa [hmul] at h1

/-- Linear clearing (`h_0 = 1`) for the Kummer generator `AdjoinRoot.root P0` of `initKummerStage`. -/
theorem initKummerStage_root_cleared_integral {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u c₀ w : B)
    (hw : IsIntegral A₀ w) (hwu : IsIntegral A₀ (w * u)) (hc₀ : IsIntegral A₀ c₀) :
    @IsIntegral A₀ (initKummerStage B q hq u c₀).Ring _ _
      (RingHom.toAlgebra ((initKummerStage B q hq u c₀).baseMap.comp (algebraMap A₀ B)))
      ((initKummerStage B q hq u c₀).baseMap w *
        @id (initKummerStage B q hq u c₀).Ring (AdjoinRoot.root (stepPoly (q - 1) 0 (-c₀ * u)))) := by
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra A₀ st0.Ring := RingHom.toAlgebra (st0.baseMap.comp (algebraMap A₀ B))
  let rtP0 : st0.Ring := AdjoinRoot.root P0
  have hmap_int : ∀ x : B, IsIntegral A₀ x → IsIntegral A₀ (st0.baseMap x) := fun x hx =>
    hx.map ({ st0.baseMap with commutes' := fun _ => rfl } : B →ₐ[A₀] st0.Ring)
  have hroot_eq : rtP0 ^ (q - 1) = st0.baseMap (-c₀ * u) := by
    have h0' : eval₂ st0.baseMap rtP0 (X ^ (q - 1) - C 0 * X - C (-c₀ * u)) = 0 :=
      AdjoinRoot.eval₂_root P0
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_zero, zero_mul, sub_zero] at h0'
    exact sub_eq_zero.mp h0'
  change IsIntegral A₀ (st0.baseMap w * rtP0)
  rw [mul_comm, ← pow_one (st0.baseMap w)]
  apply isIntegral_mul_pow_kum (by omega) hroot_eq
  rw [one_mul]
  have hpow : st0.baseMap w ^ (q - 1) * st0.baseMap (-c₀ * u) =
      -(st0.baseMap w ^ (q - 2) * st0.baseMap c₀ * st0.baseMap (w * u)) := by
    have h1 : q - 1 = (q - 2) + 1 := by omega
    rw [h1, pow_succ, map_mul, map_neg, map_mul]
    ring
  rw [hpow]
  exact (((hmap_int w hw).pow _).mul (hmap_int c₀ hc₀) |>.mul (hmap_int (w * u) hwu)).neg

private theorem iterWildBasis_zero_apply {B : Type u} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) (b : Fin 0 → Fin q) :
    iterWildBasis q hq u α β st0 0 b = 1 := by
  let e : Unit ≃ (Fin 0 → Fin q) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => Fin.elim0 j }
  have h : ((Basis.singleton Unit st0.Ring).reindex e) b = 1 :=
    (Basis.reindex_apply (Basis.singleton Unit st0.Ring) e b).trans (Basis.singleton_apply Unit st0.Ring ())
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem iterWildBasis_succ_apply {B : Type u} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B)
    (s : ℕ) (b : Fin (s + 1) → Fin q) :
    iterWildBasis q hq u α β st0 (s + 1) b =
      (AdjoinRoot.of (stepPoly q 1
        (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
          wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
          (iterWildStage q hq u α β st0 s).Ring →+* (iterWildStage q hq u α β st0 (s + 1)).Ring)
        (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        ((AdjoinRoot.root (stepPoly q 1
          (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
            wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
            (iterWildStage q hq u α β st0 (s + 1)).Ring)) ^ (b 0).val := by
  let prev := iterWildStage q hq u α β st0 s
  let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
  letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
  letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
  letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
    IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P) (fun _ => rfl)
  let bStep : Basis (Fin q) prev.Ring (AdjoinRoot P) :=
    stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev) (Or.inr hq)
  have h1 : (((iterWildBasis q hq u α β st0 s).smulTower bStep).reindex (wildDigitSucc q s)) b =
      ((iterWildBasis q hq u α β st0 s).smulTower bStep) ((wildDigitSucc q s).symm b) :=
    Basis.reindex_apply _ _ b
  have h2 : ((iterWildBasis q hq u α β st0 s).smulTower bStep) (fun j => b j.succ, b 0) =
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) :=
    Basis.smulTower_apply (iterWildBasis q hq u α β st0 s) bStep (fun j => b j.succ, b 0)
  have h3 : (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) =
      AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        AdjoinRoot.root P ^ (b 0).val := by
    dsimp only [bStep]
    rw [Algebra.smul_def, stepBasis_apply]
    rfl
  exact (h1.trans h2).trans h3

/-- **Uniform cleared-basis integrality for `iterWildBasis`** (and hence `pureWildBasis`):
for EVERY basis index `b : Fin s → Fin q`, `baseMap (w ^ wildClearExp q s b) * iterWildBasis ... b`
is integral over `A₀`! -/
theorem iterWildBasis_cleared_integral {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u w : B) (α β : ℕ → B)
    (hw : IsIntegral A₀ w) (hwu : IsIntegral A₀ (w * u))
    (hα : ∀ k, IsIntegral A₀ (α k)) (hβ : ∀ k, IsIntegral A₀ (β k))
    (st0 : WildChainStage B) (h0 : st0.w 0 = 1) :
    ∀ (s : ℕ) (b : Fin s → Fin q),
      @IsIntegral A₀ (iterWildStage q hq u α β st0 s).Ring _ _
        (iterWildBaseAlgebra q hq u α β st0 s)
        ((iterWildStage q hq u α β st0 s).baseMap (w ^ wildClearExp q s b) *
          iterWildBasis q hq u α β st0 s b) := by
  intro s
  induction s with
  | zero =>
      intro b
      letI : Algebra A₀ (iterWildStage q hq u α β st0 0).Ring := iterWildBaseAlgebra q hq u α β st0 0
      have hb1 : iterWildBasis q hq u α β st0 0 b = 1 :=
        iterWildBasis_zero_apply q hq u α β st0 b
      have hexp0 : wildClearExp q 0 b = 0 := by simp [wildClearExp]
      change IsIntegral A₀ ((iterWildStage q hq u α β st0 0).baseMap (w ^ wildClearExp q 0 b) *
        iterWildBasis q hq u α β st0 0 b)
      rw [hb1, hexp0, pow_zero, map_one, mul_one]
      exact isIntegral_one
  | succ s ih =>
      intro b
      let prev := iterWildStage q hq u α β st0 s
      let rhs : prev.Ring := -prev.baseMap u * prev.w s + wildPerturb u α β s prev
      let P : prev.Ring[X] := stepPoly q 1 rhs
      let curr := nextWildStage q hq u α β s prev
      letI : Algebra A₀ prev.Ring := iterWildBaseAlgebra q hq u α β st0 s
      letI : Algebra A₀ curr.Ring := iterWildBaseAlgebra q hq u α β st0 (s + 1)
      let ofP : prev.Ring →+* curr.Ring := AdjoinRoot.of P
      let rtP : curr.Ring := AdjoinRoot.root P
      have hlift_int : ∀ z : prev.Ring, IsIntegral A₀ z → IsIntegral A₀ (ofP z) :=
        fun z hz => hz.map ({ ofP with commutes' := fun _ => rfl } : prev.Ring →ₐ[A₀] curr.Ring)
      let bTail : Fin s → Fin q := fun j => b j.succ
      have hexp : wildClearExp q (s + 1) b = (b 0).val * (s + 1) + wildClearExp q s bTail := by
        unfold wildClearExp
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, bTail]
      have hbasis_eq :
          iterWildBasis q hq u α β st0 (s + 1) b =
            ofP (iterWildBasis q hq u α β st0 s bTail) *
              rtP ^ (b 0).val :=
        iterWildBasis_succ_apply q hq u α β st0 s b
      have htail_int :
          IsIntegral A₀ (curr.baseMap (w ^ wildClearExp q s bTail) *
            ofP (iterWildBasis q hq u α β st0 s bTail)) := by
        have h1 : IsIntegral A₀ (ofP (prev.baseMap (w ^ wildClearExp q s bTail) *
            iterWildBasis q hq u α β st0 s bTail)) := hlift_int _ (ih bTail)
        have hmul : ofP (prev.baseMap (w ^ wildClearExp q s bTail) *
            iterWildBasis q hq u α β st0 s bTail) =
            curr.baseMap (w ^ wildClearExp q s bTail) *
              ofP (iterWildBasis q hq u α β st0 s bTail) := by
          rw [map_mul ofP]
          rfl
        rwa [hmul] at h1
      have htop_int : IsIntegral A₀ (curr.baseMap (w ^ (s + 1)) * rtP) := by
        have h1 := iterWildStage_w_cleared_integral q hq u w α β hw hwu hα hβ st0 h0 (s + 1) (s + 1) le_rfl
        have hw_eq : (iterWildStage q hq u α β st0 (s + 1)).w (s + 1) = rtP := by
          change (if s + 1 = 0 then (1 : curr.Ring) else if s + 1 = s + 1 then rtP else ofP (prev.w (s + 1))) = rtP
          rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_left rfl]
        rwa [hw_eq] at h1
      have hfac :
          (iterWildStage q hq u α β st0 (s + 1)).baseMap (w ^ wildClearExp q (s + 1) b) *
              iterWildBasis q hq u α β st0 (s + 1) b =
            (curr.baseMap (w ^ wildClearExp q s bTail) *
              ofP (iterWildBasis q hq u α β st0 s bTail)) *
            (curr.baseMap (w ^ (s + 1)) * rtP) ^ (b 0).val := by
        rw [hbasis_eq, hexp, pow_add, mul_comm (b 0).val (s + 1), pow_mul, map_mul, map_pow, mul_pow]
        change (curr.baseMap (w ^ (s + 1)) ^ (b 0).val * curr.baseMap (w ^ wildClearExp q s bTail)) *
            (ofP (iterWildBasis q hq u α β st0 s bTail) * rtP ^ (b 0).val) =
          (curr.baseMap (w ^ wildClearExp q s bTail) * ofP (iterWildBasis q hq u α β st0 s bTail)) *
            (curr.baseMap (w ^ (s + 1)) ^ (b 0).val * rtP ^ (b 0).val)
        ring
      rw [hfac]
      exact htail_int.mul (htop_int.pow (b 0).val)

/-- **Uniform cleared-basis integrality for `pureWildBasis`**. -/
theorem pureWildBasis_cleared_integral {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u w : B) (α β : ℕ → B) (ell : ℕ)
    (hw : IsIntegral A₀ w) (hwu : IsIntegral A₀ (w * u))
    (hα : ∀ k, IsIntegral A₀ (α k)) (hβ : ∀ k, IsIntegral A₀ (β k))
    (b : Fin ell → Fin q) :
    @IsIntegral A₀ (PureWildTower B q hq u α β ell) _ _
      (iterWildBaseAlgebra q hq u α β (initPureWildStage B) ell)
      ((iterWildStage q hq u α β (initPureWildStage B) ell).baseMap
        (w ^ wildClearExp q ell b) * pureWildBasis B q hq u α β ell b) :=
  iterWildBasis_cleared_integral q hq u w α β hw hwu hα hβ (initPureWildStage B) rfl ell b

private theorem iterWildAlgebra_map_baseMap' {B : Type u} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B) :
    ∀ (s : ℕ) (c : B),
      (iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c) =
        (iterWildStage q hq u α β st0 s).baseMap c
  | 0, _ => rfl
  | s + 1, c => by
      let prev := iterWildStage q hq u α β st0 s
      let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      change AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c)) =
        AdjoinRoot.of P (prev.baseMap c)
      congr 1
      exact iterWildAlgebra_map_baseMap' q hq u α β st0 s c

set_option backward.isDefEq.respectTransparency false in
private theorem twistedLangBasis_apply {B : Type u} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) (d : TowerDigit q m) :
    twistedLangBasis B q hq u c₀ α β m d =
      ((iterWildAlgebra q hq u α β (initKummerStage B q hq u c₀) m).algebraMap
        (AdjoinRoot.root (stepPoly (q - 1) 0 (-c₀ * u)) : (initKummerStage B q hq u c₀).Ring)) ^ d.1.val *
        iterWildBasis q hq u α β (initKummerStage B q hq u c₀) m d.2 := by
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra B st0.Ring := show Algebra B (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  let b0 : Basis (Fin (q - 1)) B st0.Ring :=
    stepBasis (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  letI : IsScalarTower B st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := st0.Ring) (A := TwistedLangTower B q hq u c₀ α β m) (fun _ => rfl)
  have hsm : (b0.smulTower (iterWildBasis q hq u α β st0 m)) d =
      b0 d.1 • iterWildBasis q hq u α β st0 m d.2 :=
    Basis.smulTower_apply b0 (iterWildBasis q hq u α β st0 m) d
  have hstep : b0 d.1 = @id st0.Ring (AdjoinRoot.root P0) ^ d.1.val :=
    stepBasis_apply (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl) d.1
  rw [Algebra.smul_def, hstep, map_pow] at hsm
  exact hsm

/-- **Uniform cleared-basis integrality for `twistedLangBasis`**. -/
theorem twistedLangBasis_cleared_integral {A₀ B : Type u} [CommRing A₀] [CommRing B] [Nontrivial B]
    [Algebra A₀ B] (q : ℕ) (hq : 2 ≤ q) (u c₀ w : B) (α β : ℕ → B) (m : ℕ)
    (hw : IsIntegral A₀ w) (hwu : IsIntegral A₀ (w * u)) (hc₀ : IsIntegral A₀ c₀)
    (hα : ∀ k, IsIntegral A₀ (α k)) (hβ : ∀ k, IsIntegral A₀ (β k))
    (d : TowerDigit q m) :
    @IsIntegral A₀ (TwistedLangTower B q hq u c₀ α β m) _ _
      (iterWildBaseAlgebra q hq u α β (initKummerStage B q hq u c₀) m)
      ((iterWildStage q hq u α β (initKummerStage B q hq u c₀) m).baseMap (w ^ twistedClearExp q m d) *
        twistedLangBasis B q hq u c₀ α β m d) := by
  let st0 := initKummerStage B q hq u c₀
  letI : Algebra A₀ (TwistedLangTower B q hq u c₀ α β m) := iterWildBaseAlgebra q hq u α β st0 m
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra A₀ st0.Ring := RingHom.toAlgebra (st0.baseMap.comp (algebraMap A₀ B))
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) := iterWildAlgebra q hq u α β st0 m
  have hmap_base : ∀ c : B,
      algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) (st0.baseMap c) =
        (iterWildStage q hq u α β st0 m).baseMap c :=
    iterWildAlgebra_map_baseMap' q hq u α β st0 m
  let lift0 : st0.Ring →ₐ[A₀] TwistedLangTower B q hq u c₀ α β m :=
    { algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) with
      commutes' := fun a => hmap_base (algebraMap A₀ B a) }
  let rtP0 : st0.Ring := AdjoinRoot.root P0
  have hkum_int : IsIntegral A₀
      ((iterWildStage q hq u α β st0 m).baseMap w *
        algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) rtP0) := by
    have h1 := (initKummerStage_root_cleared_integral q hq u c₀ w hw hwu hc₀).map lift0
    change IsIntegral A₀ (lift0 (st0.baseMap w * rtP0)) at h1
    rw [map_mul lift0] at h1
    change IsIntegral A₀ (algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) (st0.baseMap w) *
      algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) rtP0) at h1
    rwa [hmap_base w] at h1
  have hwild_int : IsIntegral A₀
      ((iterWildStage q hq u α β st0 m).baseMap (w ^ wildClearExp q m d.2) *
        iterWildBasis q hq u α β st0 m d.2) :=
    iterWildBasis_cleared_integral q hq u w α β hw hwu hα hβ st0 rfl m d.2
  have hbasis_eq :
      twistedLangBasis B q hq u c₀ α β m d =
        (algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) rtP0) ^ d.1.val *
          iterWildBasis q hq u α β st0 m d.2 :=
    twistedLangBasis_apply q hq u c₀ α β m d
  have hfac :
      (iterWildStage q hq u α β st0 m).baseMap (w ^ twistedClearExp q m d) *
          twistedLangBasis B q hq u c₀ α β m d =
        ((iterWildStage q hq u α β st0 m).baseMap w *
          algebraMap st0.Ring (TwistedLangTower B q hq u c₀ α β m) rtP0) ^ d.1.val *
        ((iterWildStage q hq u α β st0 m).baseMap (w ^ wildClearExp q m d.2) *
          iterWildBasis q hq u α β st0 m d.2) := by
    unfold twistedClearExp
    rw [pow_add, map_mul, map_pow, hbasis_eq, mul_pow]
    ring
  rw [hfac]
  exact (hkum_int.pow d.1.val).mul hwild_int

end
end HayesCharacters.TowerPointBound

#print axioms HayesCharacters.TowerPointBound.step_branchMatrix_det_isUnit
#print axioms HayesCharacters.TowerPointBound.artinSchreier_split_roots
#print axioms HayesCharacters.TowerPointBound.kummer_split_roots
#print axioms HayesCharacters.TowerPointBound.adjoinRoot_step_split_branches
#print axioms HayesCharacters.TowerPointBound.iterWildStage_w_cleared_integral
#print axioms HayesCharacters.TowerPointBound.pureWildBasis_cleared_integral
#print axioms HayesCharacters.TowerPointBound.twistedLangBasis_cleared_integral
