/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.KummerFrobeniusSeparation

@[expose] public section

open Module
open scoped BigOperators

namespace HayesCharacters

/-- Choose one vector for each realized Taylor order. Cancellation of its
leading coefficient reduces the remaining length of the jet. -/
theorem exists_kummer_taylor_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (T : V →ₗ[K] PowerSeries K) (B : ℕ)
    (hjet : ∀ x : V, x ≠ 0 → ∃ n < B, PowerSeries.coeff n (T x) ≠ 0) :
    ∃ (S : Finset (Fin B)) (b : Basis S K V),
      ∀ i : S, (T (b i)).order = (i.val.val : ℕ) := by
  classical
  let S := Finset.univ.filter (fun i : Fin B => ∃ x : V, (T x).order = (i.val : ℕ))
  have hex (i : S) : ∃ x : V, (T x).order = (i.val.val : ℕ) :=
    (Finset.mem_filter.mp i.property).2
  choose v hv using hex
  have hlower (i : S) (n : ℕ) (hn : n < i.val.val) :
      PowerSeries.coeff n (T (v i)) = 0 :=
    (PowerSeries.order_eq_nat.mp (hv i)).2 n hn
  have hlead (i : S) : PowerSeries.coeff i.val.val (T (v i)) ≠ 0 :=
    (PowerSeries.order_eq_nat.mp (hv i)).1
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hi
    let supp := Finset.univ.filter (fun j : S => a j ≠ 0)
    have hs : supp.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image supp
      (fun j : S => j.val.val) hs
    have h := congrArg (fun x => PowerSeries.coeff j.val.val (T x)) ha
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single j] at h
    · exact mul_ne_zero (Finset.mem_filter.mp hj).2 (hlead j) h
    · intro k _ hkj
      by_cases hk : a k = 0
      · simp [hk]
      · have hlt : j.val.val < k.val.val := lt_of_le_of_ne
          (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
          (fun h => hkj (Subtype.ext (Fin.ext h.symm)))
        rw [hlower k _ hlt, mul_zero]
    · simp
  let W := Submodule.span K (Set.range v)
  have hspan : ∀ n : ℕ, ∀ x : V,
      (∀ k < B - n, PowerSeries.coeff k (T x) = 0) → x ∈ W := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases h : x = 0
      · simpa [h] using W.zero_mem
      · obtain ⟨k, hk, hkne⟩ := hjet x h
        exact (hkne (hx k (by simpa using hk))).elim
    | succ n ih =>
      intro x hx
      by_cases hn : n < B
      · let k := B - (n + 1)
        have hk : k < B := by dsimp [k]; omega
        have hstep : B - n = k + 1 := by dsimp [k]; omega
        by_cases hzero : PowerSeries.coeff k (T x) = 0
        · apply ih
          intro l hl
          by_cases heq : l = k
          · simpa [heq] using hzero
          · exact hx l (by omega)
        · have hord : (T x).order = k :=
            PowerSeries.order_eq_nat.mpr ⟨hzero, hx⟩
          let j : S := ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hord⟩⟩
          let a := PowerSeries.coeff k (T x) / PowerSeries.coeff k (T (v j))
          have hcancel : x - a • v j ∈ W := by
            apply ih
            intro l hl
            simp only [map_sub, map_smul, smul_eq_mul]
            by_cases heq : l = k
            · subst l
              have hj : PowerSeries.coeff k (T (v j)) ≠ 0 := hlead j
              rw [show a * PowerSeries.coeff k (T (v j)) =
                PowerSeries.coeff k (T x) from div_mul_cancel₀ _ hj, sub_self]
            · have hlt : l < k := by omega
              rw [hx l hlt, hlower j l hlt, mul_zero, sub_zero]
          have hvW : v j ∈ W := Submodule.subset_span (Set.mem_range_self j)
          have hadd := W.add_mem hcancel (W.smul_mem a hvW)
          rwa [sub_add_cancel] at hadd
      · apply ih
        intro l hl
        omega
  have htop : ⊤ ≤ W := fun x _ => hspan B x (by simp)
  refine ⟨S, Basis.mk hli htop, ?_⟩
  intro i
  simpa only [Basis.mk_apply] using hv i

/-- Apply Taylor elimination independently to the two numerator spaces and
deliver the nonvanishing required by the auxiliary numerator construction. -/
theorem exists_kummer_frobenius_bases {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] PowerSeries K) (U : W →ₗ[K] PowerSeries K) (Q B : ℕ)
    (hT : ∀ x : V, x ≠ 0 → ∃ n < Q, PowerSeries.coeff n (T x) ≠ 0)
    (hU : ∀ y : W, y ≠ 0 → ∃ n < B, PowerSeries.coeff n (U y) ≠ 0) :
    ∃ (S : Finset (Fin Q)) (R : Finset (Fin B)) (b : Basis S K V) (c : Basis R K W),
      ∀ a : S × R → K, (∃ p, a p ≠ 0) →
        (∑ p : S × R, PowerSeries.C (a p) * T (b p.1) * U (c p.2) ^ Q) ≠ 0 := by
  obtain ⟨S, b, hb⟩ := exists_kummer_taylor_basis T Q hT
  obtain ⟨R, c, hc⟩ := exists_kummer_taylor_basis U B hU
  refine ⟨S, R, b, c, fun a ha => ?_⟩
  exact kummer_frobenius_sum_ne_zero Q (fun i => T (b i)) (fun j => U (c j))
    (fun i => i.val.val) (fun j => j.val.val) hb hc
    (fun _ _ h => Subtype.ext (Fin.ext h))
    (fun _ _ h => Subtype.ext (Fin.ext h))
    (fun i => i.val.isLt) a ha

#print axioms exists_kummer_taylor_basis
#print axioms exists_kummer_frobenius_bases

end HayesCharacters
