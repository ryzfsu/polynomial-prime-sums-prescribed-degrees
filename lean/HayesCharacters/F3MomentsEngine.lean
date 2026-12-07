/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.KummerFrobeniusSeparation
public import HayesCharacters.KummerTaylorBasis

/-! # F3MomentsEngine -/

@[expose] public section

noncomputable section
open Module
open scoped BigOperators Pointwise
open scoped Classical

namespace HayesCharacters

/-- Abstract good-point Bombieri input package over a finite field `k` (`OPUS-F3T-SOLUTIONS.md` §2.3). -/
structure PointBoundData (k R : Type*) [Field k] [Fintype k] [CommRing R] [Algebra k R] where
  m : ℕ
  D : ℕ
  xc : R
  V : ℕ → Submodule k R
  V_fin : ∀ n, FiniteDimensional k (V n)
  V_mono : Monotone V
  V_mul : ∀ a b, V a * V b ≤ V (a + b)
  V_dim : ∀ n, D ≤ n → m * n + 1 ≤ Module.finrank k (V n) + D
  Pts : Finset (R →ₐ[k] k)
  br : (R →ₐ[k] k) → (R →ₐ[k] PowerSeries k)
  br_const : ∀ φ ∈ Pts, ∀ g, PowerSeries.constantCoeff (br φ g) = φ g
  br_x : ∀ φ ∈ Pts, br φ xc = PowerSeries.C (φ xc) + PowerSeries.X
  fibre : ∀ φ ∈ Pts, (Pts.filter (fun ψ => ψ xc = φ xc)).card = m
  zero_count : ∀ L (g : R), g ∈ V L → g ≠ 0 → (∑ φ ∈ Pts, (br φ g).order) ≤ ((m * L : ℕ) : ℕ∞)

section Helpers

private theorem powerSeries_X_order {k : Type*} [Field k] :
    (PowerSeries.X : PowerSeries k).order = ((1 : ℕ) : ℕ∞) := by
  apply PowerSeries.order_eq_nat.mpr
  refine ⟨by simp, fun i hi => ?_⟩
  rcases Nat.lt_one_iff.mp hi with rfl
  simp

private theorem order_ge_of_X_pow_dvd {k : Type*} [Field k] {n : ℕ} {f : PowerSeries k}
    (h : PowerSeries.X ^ n ∣ f) : ((n : ℕ) : ℕ∞) ≤ f.order := by
  obtain ⟨q, rfl⟩ := h
  rw [PowerSeries.order_mul, PowerSeries.order_pow, powerSeries_X_order, nsmul_eq_mul,
    Nat.cast_one, mul_one]
  exact le_self_add

private theorem order_ge_one_of_const_eq_zero {k : Type*} [Field k] {f : PowerSeries k}
    (h0 : PowerSeries.constantCoeff f = 0) : ((1 : ℕ) : ℕ∞) ≤ f.order := by
  have hdvd1 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ f := by
    rw [pow_one]
    exact PowerSeries.X_dvd_iff.mpr h0
  exact order_ge_of_X_pow_dvd hdvd1

private theorem powerSeries_smul_eq_C_mul {k : Type*} [Field k] (c : k) (s : PowerSeries k) :
    c • s = PowerSeries.C c * s := by
  ext n
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_C_mul]

private theorem enat_sum_le_of_subset {α : Type*}
    {s t : Finset α} (hsub : s ⊆ t) (f : α → ℕ∞) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ t, f x :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le

private theorem ringChar_prime_of_finiteField (k : Type*) [Field k] [Fintype k] :
    (ringChar k).Prime := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · exact hp
  · have : CharP k 0 := h0 ▸ (inferInstance : CharP k (ringChar k))
    have : CharZero k := CharP.charP_to_charZero k
    have : Infinite k := CharZero.infinite k
    exact (not_finite k).elim

private theorem add_pow_prime_pow_field {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (e : ℕ) (x y : k), (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e)
  | 0, _, _ => by simp
  | e + 1, x, y => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow_field p e x y, add_pow_char]

private theorem finset_sum_pow_S {k ι : Type*} [Field k] [Fintype k]
    {S : ℕ} (hS : ∃ e, S = ringChar k ^ e) (s : Finset ι) (g : ι → k) :
    (∑ i ∈ s, g i) ^ S = ∑ i ∈ s, (g i) ^ S := by
  have hp : (ringChar k).Prime := ringChar_prime_of_finiteField k
  have : Fact (ringChar k).Prime := ⟨hp⟩
  obtain ⟨e, rfl⟩ := hS
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_pos hp.pos e).ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_prime_pow_field (ringChar k) e, ih]

private theorem pointBound_param_ineq (D S : ℕ) (hSD : D ^ 2 + 6 * D + 5 ≤ S) :
    5 ≤ S ∧ D ≤ S - 1 ∧ D ≤ S + 2 * D + 3 ∧
      S * (S - 1) + (S + 2 * D + 3) + 1 < (S - D) * ((S + 2 * D + 3) + 1 - D) := by
  have h5 : 5 ≤ S := by omega
  have hDS : D ≤ S := by omega
  have hD_A : D ≤ S - 1 := by omega
  have hD_B : D ≤ S + 2 * D + 3 := by omega
  have hD_B1 : D ≤ (S + 2 * D + 3) + 1 := by omega
  have hS1 : 1 ≤ S := by omega
  refine ⟨h5, hD_A, hD_B, ?_⟩
  zify [hS1, hDS, hD_B1]
  nlinarith [show ((D : ℤ) ^ 2 + 6 * (D : ℤ) + 5) ≤ (S : ℤ) by exact_mod_cast hSD]

end Helpers

/-- **Good-Point Bombieri Engine (`OPUS-F3T-SOLUTIONS.md` §2.3, E1–E7)**:
Over a finite field `k` of cardinality `S ^ 2` where `S = ringChar k ^ e` and
`d.D ^ 2 + 6 * d.D + 5 ≤ S`, bounds `d.Pts.card ≤ S ^ 2 + (2 * d.D + 4) * S + d.m`. -/
theorem rationalPointCount_le {k R : Type*} [Field k] [Fintype k] [CommRing R] [Algebra k R]
    (d : PointBoundData k R) (S : ℕ) (hQ : Fintype.card k = S ^ 2)
    (hS : ∃ e, S = ringChar k ^ e) (hSD : d.D ^ 2 + 6 * d.D + 5 ≤ S) :
    d.Pts.card ≤ S ^ 2 + (2 * d.D + 4) * S + d.m := by
  classical
  -- E1. Empty Pts is trivial; otherwise pick P ∈ Pts and isolate its split fibre over P(xc).
  by_cases hPts : d.Pts.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPts, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨P, hP⟩ := hPts
  let fibP : Finset (R →ₐ[k] k) := d.Pts.filter (fun ψ => ψ d.xc = P d.xc)
  let awayP : Finset (R →ₐ[k] k) := d.Pts.filter (fun ψ => ψ d.xc ≠ P d.xc)
  let otherP : Finset (R →ₐ[k] k) := fibP.erase P
  have hP_fib : P ∈ fibP := Finset.mem_filter.mpr ⟨hP, rfl⟩
  have hfib_card : fibP.card = d.m := d.fibre P hP
  have hm_pos : 1 ≤ d.m := by
    rw [← hfib_card]
    exact Finset.card_pos.mpr ⟨P, hP_fib⟩
  have hother_card : otherP.card = d.m - 1 := by
    rw [Finset.card_erase_of_mem hP_fib, hfib_card]
  have hpts_union : fibP ∪ awayP = d.Pts := by
    ext ψ
    simp only [fibP, awayP, Finset.mem_union, Finset.mem_filter]
    tauto
  have hpts_disj : Disjoint fibP awayP := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hpts_card : d.Pts.card = d.m + awayP.card := by
    rw [← hpts_union, Finset.card_union_of_disjoint hpts_disj, hfib_card]
  -- Define jet-filtered subspaces W n ≤ d.V n with off-branch divisibility X^n ∣ br β g
  let W : ℕ → Submodule k R := fun n =>
    { carrier := {g : R | g ∈ d.V n ∧ ∀ β ∈ otherP, (PowerSeries.X : PowerSeries k) ^ n ∣ d.br β g}
      zero_mem' := ⟨(d.V n).zero_mem, fun β _ => by simp⟩
      add_mem' := fun hf hg => ⟨(d.V n).add_mem hf.1 hg.1,
        fun β hβ => by rw [map_add]; exact dvd_add (hf.2 β hβ) (hg.2 β hβ)⟩
      smul_mem' := fun c f hf => ⟨(d.V n).smul_mem c hf.1, fun β hβ => by
        rw [map_smul, powerSeries_smul_eq_C_mul]
        exact dvd_mul_of_dvd_right (hf.2 β hβ) _⟩ }
  have hW_fin : ∀ n, FiniteDimensional k (W n) := fun n => by
    have : FiniteDimensional k (d.V n) := d.V_fin n
    let inc : W n →ₗ[k] d.V n :=
      { toFun := fun x => ⟨x.1, x.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective inc (fun _ _ h => Subtype.ext (congrArg (fun y : d.V n => (y : R)) h))
  have hW_mul : ∀ {a b : ℕ} {x y : R}, x ∈ W a → y ∈ W b → x * y ∈ W (a + b) := by
    intro a b x y hx hy
    refine ⟨d.V_mul a b (Submodule.mul_mem_mul hx.1 hy.1), fun β hβ => ?_⟩
    rw [pow_add, map_mul]
    exact mul_dvd_mul (hx.2 β hβ) (hy.2 β hβ)
  have hW_pow_pos : ∀ {a : ℕ} {x : R}, x ∈ W a → ∀ r : ℕ, 1 ≤ r → x ^ r ∈ W (r * a) := by
    intro a x hx r hr
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    clear hr
    induction t with
    | zero => rw [zero_add, pow_one, one_mul]; exact hx
    | succ t ih =>
      rw [pow_succ, show (t + 1 + 1) * a = (t + 1) * a + a by ring]
      exact hW_mul ih hx
  -- Lower bound dim(W n) ≥ n + 1 - D for D ≤ n (E1)
  have hW_dim_ge : ∀ n, d.D ≤ n → n + 1 ≤ Module.finrank k (W n) + d.D := by
    intro n hDn
    have : FiniteDimensional k (d.V n) := d.V_fin n
    have : FiniteDimensional k (W n) := hW_fin n
    let offJet : d.V n →ₗ[k] (↥otherP × Fin n → k) :=
      { toFun := fun g bj => PowerSeries.coeff bj.2.val (d.br bj.1.1 g.1)
        map_add' := fun _ _ => funext fun _ => by simp
        map_smul' := fun _ _ => funext fun _ => by simp }
    let toW : LinearMap.ker offJet →ₗ[k] W n :=
      { toFun := fun g => ⟨g.1.1, g.1.2, fun β hβ => PowerSeries.X_pow_dvd_iff.mpr fun j hj =>
          congrFun (LinearMap.mem_ker.mp g.2) (⟨β, hβ⟩, ⟨j, hj⟩)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htoW_inj : Function.Injective toW := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun y : W n => (y : R)) h))
    have hker_le_W : Module.finrank k (LinearMap.ker offJet) ≤ Module.finrank k (W n) := by
      exact LinearMap.finrank_le_finrank_of_injective htoW_inj
    have hoff_rr := LinearMap.finrank_range_add_finrank_ker offJet
    have hrange_le : Module.finrank k (LinearMap.range offJet) ≤ (d.m - 1) * n := by
      have hle := Submodule.finrank_le (LinearMap.range offJet)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, hother_card] at hle
      exact hle
    have hV_ge := d.V_dim n hDn
    have hm_split : d.m * n = (d.m - 1) * n + n := by
      calc
        d.m * n = ((d.m - 1) + 1) * n := by rw [Nat.sub_add_cancel hm_pos]
        _ = (d.m - 1) * n + n := by ring
    rw [hm_split] at hV_ge
    omega
  -- E2. Distinguished jet detection at P: for g ∈ W n with g ≠ 0, ord(br P g) ≤ n.
  let T_P : ∀ n, W n →ₗ[k] PowerSeries k := fun n =>
    { toFun := fun g => d.br P g.1
      map_add' := fun g₁ g₂ => map_add (d.br P) g₁.1 g₂.1
      map_smul' := fun c g => map_smul (d.br P) c g.1 }
  have hjet_P : ∀ n (g : W n), g ≠ 0 → ∃ j < n + 1, PowerSeries.coeff j (T_P n g) ≠ 0 := by
    intro n g hg_ne
    by_contra hall
    push Not at hall
    have hgR_ne : g.1 ≠ 0 := fun h0 => hg_ne (Subtype.ext h0)
    have hP_ord : ((n + 1 : ℕ) : ℕ∞) ≤ (d.br P g.1).order :=
      order_ge_of_X_pow_dvd (PowerSeries.X_pow_dvd_iff.mpr hall)
    have hother_ord : ∀ β ∈ otherP, ((n : ℕ) : ℕ∞) ≤ (d.br β g.1).order :=
      fun β hβ => order_ge_of_X_pow_dvd (g.2.2 β hβ)
    have hfib_eq : insert P otherP = fibP := Finset.insert_erase hP_fib
    have hfib_sum : (((n + 1) + otherP.card * n : ℕ) : ℕ∞) ≤ ∑ φ ∈ fibP, (d.br φ g.1).order := by
      rw [← hfib_eq, Finset.sum_insert (Finset.notMem_erase P fibP), Nat.cast_add]
      refine add_le_add hP_ord ?_
      calc
        ((otherP.card * n : ℕ) : ℕ∞) = ∑ _β ∈ otherP, ((n : ℕ) : ℕ∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ∑ β ∈ otherP, (d.br β g.1).order := Finset.sum_le_sum hother_ord
    have htot := (hfib_sum.trans (enat_sum_le_of_subset (Finset.filter_subset _ _) _)).trans
      (d.zero_count n g.1 g.2.1 hgR_ne)
    have hnat_le : (n + 1) + otherP.card * n ≤ d.m * n := by exact_mod_cast htot
    rw [hother_card] at hnat_le
    have hm_split : d.m * n = (d.m - 1) * n + n := by
      calc
        d.m * n = ((d.m - 1) + 1) * n := by rw [Nat.sub_add_cancel hm_pos]
        _ = (d.m - 1) * n + n := by ring
    rw [hm_split] at hnat_le
    omega
  -- Upper bound dim(W n) ≤ n + 1 from E2 + E3 (`exists_kummer_taylor_basis`)
  have hW_dim_le : ∀ n, Module.finrank k (W n) ≤ n + 1 := by
    intro n
    have : FiniteDimensional k (W n) := hW_fin n
    obtain ⟨I_n, b_n, _⟩ := exists_kummer_taylor_basis (T_P n) (n + 1) (hjet_P n)
    rw [Module.finrank_eq_card_basis b_n, Fintype.card_coe]
    exact (Finset.card_le_univ I_n).trans_eq (Fintype.card_fin (n + 1))
  -- E3 & E4. Choose A = S - 1, B = S + 2D + 3; build distinct-order bases and solve relation.
  obtain ⟨h5S, hDA, hDB, hparam_lt⟩ := pointBound_param_ineq d.D S hSD
  let A := S - 1
  let B := S + 2 * d.D + 3
  have hA1 : A + 1 = S := by dsimp [A]; omega
  have hS_pos : 1 ≤ S := by omega
  obtain ⟨I_A, I_B, bA, bB, hFrob_ne_zero⟩ :=
    exists_kummer_frobenius_bases (T_P A) (T_P B) S (B + 1)
      (by rw [← hA1]; exact hjet_P A) (hjet_P B)
  have hcard_IA : S - d.D ≤ I_A.card := by
    have : FiniteDimensional k (W A) := hW_fin A
    have hge := hW_dim_ge A hDA
    rw [hA1, Module.finrank_eq_card_basis bA, Fintype.card_coe] at hge
    omega
  have hcard_IB : B + 1 - d.D ≤ I_B.card := by
    have : FiniteDimensional k (W B) := hW_fin B
    have hge := hW_dim_ge B hDB
    rw [Module.finrank_eq_card_basis bB, Fintype.card_coe] at hge
    omega
  have hdim_SAB_lt : Module.finrank k (W (S * A + B)) < Fintype.card (I_A × I_B) := by
    have h1 : Module.finrank k (W (S * A + B)) ≤ S * A + B + 1 := hW_dim_le (S * A + B)
    have h2 : S * A + B + 1 < (S - d.D) * (B + 1 - d.D) := hparam_lt
    have h3 : (S - d.D) * (B + 1 - d.D) ≤ I_A.card * I_B.card :=
      Nat.mul_le_mul hcard_IA hcard_IB
    have h4 : Fintype.card (I_A × I_B) = I_A.card * I_B.card := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact (h1.trans_lt (h2.trans_le h3)).trans_eq h4.symm
  have : FiniteDimensional k (W (S * A + B)) := hW_fin (S * A + B)
  let relMap : (I_A × I_B → k) →ₗ[k] W (S * A + B) :=
    { toFun := fun d_vec =>
        ⟨∑ p : I_A × I_B, d_vec p • ((bA p.1).1 ^ S * (bB p.2).1), by
          have hmem : ∀ s : Finset (I_A × I_B),
              (∑ p ∈ s, d_vec p • ((bA p.1).1 ^ S * (bB p.2).1)) ∈ W (S * A + B) := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact (W (S * A + B)).zero_mem
            | insert p s hp ih =>
              rw [Finset.sum_insert hp]
              exact (W (S * A + B)).add_mem ((W (S * A + B)).smul_mem _
                (hW_mul (hW_pow_pos (bA p.1).2 S hS_pos) (bB p.2).2)) ih
          exact hmem Finset.univ⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hrel_ker_ne : LinearMap.ker relMap ≠ ⊥ := by
    have hrr := LinearMap.finrank_range_add_finrank_ker relMap
    have hdom : Module.finrank k (I_A × I_B → k) = Fintype.card (I_A × I_B) :=
      Module.finrank_fintype_fun_eq_card k
    have hle := Submodule.finrank_le (LinearMap.range relMap)
    have hpos : 0 < Module.finrank k (LinearMap.ker relMap) := by omega
    intro hbot; rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨d_vec, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrel_ker_ne
  have hd_rel : (∑ p : I_A × I_B, d_vec p • ((bA p.1).1 ^ S * (bB p.2).1)) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hd_ker)
  -- E5 & E6. Set c_ij := d_ij^S and N_H := ∑ c_ij • (g_i * h_j^S) ∈ W_{A + S*B}.
  let c_vec : I_A × I_B → k := fun p => (d_vec p) ^ S
  let N_H : R := ∑ p : I_A × I_B, c_vec p • ((bA p.1).1 * (bB p.2).1 ^ S)
  have hNH_W : N_H ∈ W (A + S * B) := by
    dsimp [N_H]
    have hmem : ∀ s : Finset (I_A × I_B),
        (∑ p ∈ s, c_vec p • ((bA p.1).1 * (bB p.2).1 ^ S)) ∈ W (A + S * B) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact (W (A + S * B)).zero_mem
      | insert p s hp ih =>
        rw [Finset.sum_insert hp]
        exact (W (A + S * B)).add_mem ((W (A + S * B)).smul_mem _
          (hW_mul (bA p.1).2 (hW_pow_pos (bB p.2).2 S hS_pos))) ih
    exact hmem Finset.univ
  have hc_exists_ne : ∃ p : I_A × I_B, c_vec p ≠ 0 := by
    have hex_d : ∃ p : I_A × I_B, d_vec p ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex_d
    exact ⟨p₀, pow_ne_zero S hp₀⟩
  have hNH_ne : N_H ≠ 0 := by
    intro h0
    have hbr0 : d.br P N_H = 0 := by rw [h0, map_zero]
    have hbr_eq : d.br P N_H =
        ∑ p : I_A × I_B, PowerSeries.C (c_vec p) * T_P A (bA p.1) * (T_P B (bB p.2)) ^ S := by
      dsimp [N_H, T_P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_smul, powerSeries_smul_eq_C_mul, map_mul, map_pow, mul_assoc]
    exact hFrob_ne_zero c_vec hc_exists_ne (hbr_eq ▸ hbr0)
  -- S-power vanishing φ(N_H) = 0 for all φ ∈ awayP (using Fintype.card k = S^2 and S = p^e)
  have hpow_S2 : ∀ x : k, (x ^ S) ^ S = x := fun x => by
    rw [← pow_mul, ← sq, ← hQ]
    exact FiniteField.pow_card x
  have haway_ord : ∀ φ ∈ awayP, ((1 : ℕ) : ℕ∞) ≤ (d.br φ N_H).order := by
    intro φ hφ
    have hφ_pts : φ ∈ d.Pts := (Finset.mem_filter.mp hφ).1
    have hφ_pow0 : (φ N_H) ^ S = 0 := by
      dsimp [N_H, c_vec]
      rw [map_sum, finset_sum_pow_S hS]
      have hterm : ∀ p : I_A × I_B,
          (φ (d_vec p ^ S • ((bA p.1).1 * (bB p.2).1 ^ S))) ^ S =
            φ (d_vec p • ((bA p.1).1 ^ S * (bB p.2).1)) := fun p => by
        calc
          (φ (d_vec p ^ S • ((bA p.1).1 * (bB p.2).1 ^ S))) ^ S
            = ((d_vec p ^ S) * (φ (bA p.1).1 * (φ (bB p.2).1) ^ S)) ^ S := by
              rw [map_smul, smul_eq_mul, map_mul, map_pow]
          _ = (d_vec p ^ S) ^ S * ((φ (bA p.1).1) ^ S * ((φ (bB p.2).1) ^ S) ^ S) := by
              rw [mul_pow, mul_pow]
          _ = d_vec p * ((φ (bA p.1).1) ^ S * φ (bB p.2).1) := by
              rw [hpow_S2 (d_vec p), hpow_S2 (φ (bB p.2).1)]
          _ = φ (d_vec p • ((bA p.1).1 ^ S * (bB p.2).1)) := by
              rw [map_smul, smul_eq_mul, map_mul, map_pow]
      simp_rw [hterm]
      rw [← map_sum, hd_rel, map_zero]
    have hφ0 : φ N_H = 0 := by
      by_contra hne
      exact (pow_ne_zero S hne) hφ_pow0
    exact order_ge_one_of_const_eq_zero ((d.br_const φ hφ_pts N_H).trans hφ0)
  -- E7. Apply `zero_count` to N_H ∈ W_{A + S*B} ≤ V_{A + S*B} to bound awayP.card.
  let L_tot := A + S * B
  have hother_NH_ord : ∀ β ∈ otherP, ((L_tot : ℕ) : ℕ∞) ≤ (d.br β N_H).order :=
    fun β hβ => order_ge_of_X_pow_dvd (hNH_W.2 β hβ)
  have hfib_NH_ge : ((otherP.card * L_tot : ℕ) : ℕ∞) ≤ ∑ φ ∈ fibP, (d.br φ N_H).order := by
    calc
      ((otherP.card * L_tot : ℕ) : ℕ∞) = ∑ _β ∈ otherP, ((L_tot : ℕ) : ℕ∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ∑ β ∈ otherP, (d.br β N_H).order := Finset.sum_le_sum hother_NH_ord
      _ ≤ ∑ φ ∈ fibP, (d.br φ N_H).order := enat_sum_le_of_subset (Finset.erase_subset P fibP) _
  have haway_NH_ge : ((awayP.card : ℕ) : ℕ∞) ≤ ∑ φ ∈ awayP, (d.br φ N_H).order := by
    calc
      ((awayP.card : ℕ) : ℕ∞) = ∑ _φ ∈ awayP, ((1 : ℕ) : ℕ∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
      _ ≤ ∑ φ ∈ awayP, (d.br φ N_H).order := Finset.sum_le_sum haway_ord
  have hsum_pts : ((otherP.card * L_tot + awayP.card : ℕ) : ℕ∞) ≤
      ∑ φ ∈ d.Pts, (d.br φ N_H).order := by
    rw [← hpts_union, Finset.sum_union hpts_disj, Nat.cast_add]
    exact add_le_add hfib_NH_ge haway_NH_ge
  have htot_NH := hsum_pts.trans (d.zero_count L_tot N_H hNH_W.1 hNH_ne)
  have hnat_NH : otherP.card * L_tot + awayP.card ≤ d.m * L_tot := by exact_mod_cast htot_NH
  rw [hother_card] at hnat_NH
  have hm_L_split : d.m * L_tot = (d.m - 1) * L_tot + L_tot := by
    calc
      d.m * L_tot = ((d.m - 1) + 1) * L_tot := by rw [Nat.sub_add_cancel hm_pos]
      _ = (d.m - 1) * L_tot + L_tot := by ring
  rw [hm_L_split] at hnat_NH
  have haway_le_L : awayP.card ≤ L_tot := by omega
  have hL_le : L_tot ≤ S ^ 2 + (2 * d.D + 4) * S := by
    dsimp [L_tot, A, B]
    calc
      (S - 1) + S * (S + 2 * d.D + 3) ≤ S + S * (S + 2 * d.D + 3) :=
        Nat.add_le_add_right (Nat.sub_le S 1) _
      _ = S ^ 2 + (2 * d.D + 4) * S := by ring
  have haway_bound : awayP.card ≤ S ^ 2 + (2 * d.D + 4) * S := haway_le_L.trans hL_le
  rw [hpts_card, add_comm]
  exact Nat.add_le_add_right haway_bound d.m

#print axioms rationalPointCount_le

end HayesCharacters
end
