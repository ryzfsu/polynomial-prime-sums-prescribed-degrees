/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib

@[expose] public section

open scoped BigOperators

namespace HayesCharacters

/-- Different pairs of orders give different orders after taking the second
factor to the (Q)-th power, provided the first orders are below (Q). -/
theorem kummer_frobenius_orders_injective {ι κ : Type*}
    (Q : ℕ) (e : ι → ℕ) (f : κ → ℕ)
    (he : Function.Injective e) (hf : Function.Injective f)
    (hsmall : ∀ i, e i < Q) :
    Function.Injective (fun p : ι × κ => e p.1 + Q * f p.2) := by
  intro p r h
  change e p.1 + Q * f p.2 = e r.1 + Q * f r.2 at h
  have hlow := congrArg (fun n : ℕ => n % Q) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hsmall _)] at hlow
  have hhigh : Q * f p.2 = Q * f r.2 := by omega
  have hQ : 0 < Q := Nat.zero_le (e p.1) |>.trans_lt (hsmall p.1)
  exact Prod.ext (he hlow) (hf (Nat.eq_of_mul_eq_mul_left hQ hhigh))

/-- The least order among the nonzero summands occurs once. Its Taylor
coefficient proves that the auxiliary expression is nonzero. -/
theorem kummer_frobenius_sum_ne_zero {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] (Q : ℕ)
    (u : ι → PowerSeries K) (v : κ → PowerSeries K)
    (e : ι → ℕ) (f : κ → ℕ)
    (hu : ∀ i, (u i).order = e i) (hv : ∀ j, (v j).order = f j)
    (he : Function.Injective e) (hf : Function.Injective f)
    (hsmall : ∀ i, e i < Q)
    (a : ι × κ → K) (ha : ∃ p, a p ≠ 0) :
    (∑ p : ι × κ, PowerSeries.C (a p) * u p.1 * v p.2 ^ Q) ≠ 0 := by
  classical
  let grade (p : ι × κ) := e p.1 + Q * f p.2
  let term (p : ι × κ) := PowerSeries.C (a p) * u p.1 * v p.2 ^ Q
  let support := Finset.univ.filter (fun p => a p ≠ 0)
  have hsupport : support.Nonempty := by
    obtain ⟨p, hp⟩ := ha
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image support grade hsupport
  have hgrade : Function.Injective grade :=
    kummer_frobenius_orders_injective Q e f he hf hsmall
  have horder (r : ι × κ) (hr : a r ≠ 0) :
      (term r).order = (grade r : ℕ) := by
    have hconst : (PowerSeries.C (a r)).order = ((0 : ℕ) : ℕ∞) := by
      apply PowerSeries.order_eq_nat.mpr
      exact ⟨by simpa using hr, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    simp only [term, grade, PowerSeries.order_mul, PowerSeries.order_pow, hu, hv, hconst,
      Nat.cast_zero, zero_add, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  have hcoeff : PowerSeries.coeff (grade p) (term p) ≠ 0 :=
    (PowerSeries.order_eq_nat.mp (horder p (Finset.mem_filter.mp hp).2)).1
  change (∑ r, term r) ≠ 0
  intro hzero
  have hsum := congrArg (PowerSeries.coeff (R := K) (grade p)) hzero
  rw [map_sum, map_zero, Finset.sum_eq_single p] at hsum
  · exact hcoeff hsum
  · intro r _ hrp
    by_cases hra : a r = 0
    · simp [term, hra]
    · apply PowerSeries.coeff_of_lt_order
      rw [horder r hra]
      exact_mod_cast lt_of_le_of_ne
        (hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra⟩))
        (fun h => hrp (hgrade h).symm)
  · intro h
    exact (h (Finset.mem_univ _)).elim

#print axioms kummer_frobenius_orders_injective
#print axioms kummer_frobenius_sum_ne_zero

end HayesCharacters
