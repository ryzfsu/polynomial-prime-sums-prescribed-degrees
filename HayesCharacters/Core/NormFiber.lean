/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.Core.ArithmeticEuler
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open scoped BigOperators
open Polynomial

namespace HayesCharacters.ArithmeticEuler

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- The descended norm polynomial of the linear polynomial with root `x`. -/
noncomputable def normLinear (x : L) : Poly K :=
  minpoly K x ^ (Module.finrank K L / (minpoly K x).natDegree)

omit [Fintype K] in
private theorem degree_minpoly_dvd (x : L) :
    (minpoly K x).natDegree ∣ Module.finrank K L := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  exact ⟨_, (Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) L).symm⟩

theorem sum_normLinear (w : Poly K → ℂ)
    (hw : ∀ A B : Poly K, A.Monic → B.Monic → w (A * B) = w A * w B)
    (h1 : w 1 = 1) :
    (∑ x : L, w (normLinear (K := K) x)) =
      primePowerCoeff w (Module.finrank K L) := by
  classical
  let n := Module.finrank K L
  let s := n.divisors.sigma (primes K)
  let idx (x : L) : Σ _ : ℕ, Poly K := ⟨(minpoly K x).natDegree, minpoly K x⟩
  have hi (x : L) : idx x ∈ s := by
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨degree_minpoly_dvd x, Module.finrank_pos.ne'⟩,
      mem_primes_iff.mpr ⟨minpoly.monic hx, rfl, minpoly.irreducible hx⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := s) (s := Finset.univ)
    (fun x _ => hi x) (fun x => w (normLinear (K := K) x))]
  rw [primePowerCoeff]
  rw [Finset.sum_sigma' (f := fun (d : ℕ) P => (d : ℂ) * w P ^ (n / d))]
  apply Finset.sum_congr rfl
  intro ⟨d, P⟩ hp
  obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hm, hdeg, hir⟩ := mem_primes_iff.mp hp
  change d ∈ n.divisors at hd
  change P.Monic at hm
  change P.natDegree = d at hdeg
  change Irreducible P at hir
  have hf : (Finset.univ.filter (fun x : L => idx x = ⟨d, P⟩)) =
      (P.rootSet L).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    rw [mem_rootSet_of_ne hir.ne_zero]
    constructor
    · intro h
      have heq : minpoly K x = P := congrArg Sigma.snd h
      rw [← heq]
      exact minpoly.aeval K x
    · intro h
      have heq := Eq.symm <| minpoly.eq_of_irreducible_of_monic hir h hm
      simp [idx, heq, hdeg]
  have hsplit : (P.map (algebraMap K L)).Splits := by
    let : Fact (Irreducible P) := ⟨hir⟩
    have he : Module.finrank K (AdjoinRoot P) ∣ Module.finrank K L := by
      rw [(AdjoinRoot.powerBasis hir.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
      exact (Nat.mem_divisors.mp hd).1
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd he
    have hh : aeval (f (AdjoinRoot.root P)) P = 0 := by
      calc
        _ = f (aeval (AdjoinRoot.root P) P) := by
          simp only [aeval_algHom_apply]
        _ = _ := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    have heq := Eq.symm <| minpoly.eq_of_irreducible_of_monic hir hh hm
    rw [← heq]
    exact (Normal.splits (inferInstance : Normal K L) (f (AdjoinRoot.root P)))
  have hcard : ((P.rootSet L).toFinset).card = d := by
    simpa [hdeg] using (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hir) hsplit)
  have hwPow (e : ℕ) : w (P ^ e) = w P ^ e := by
    induction e with
    | zero => simpa using h1
    | succ e ih => rw [pow_succ, hw _ _ (hm.pow e) hm, ih, pow_succ]
  rw [hf]
  calc
    _ = ∑ _ ∈ (P.rootSet L).toFinset, w P ^ (n / d) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hh : aeval x P = 0 := (mem_rootSet_of_ne hir.ne_zero).mp (Set.mem_toFinset.mp hx)
      have heq := Eq.symm <| minpoly.eq_of_irreducible_of_monic hir hh hm
      simpa only [normLinear, heq, hdeg] using hwPow (n / d)
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

end HayesCharacters.ArithmeticEuler

#print axioms HayesCharacters.ArithmeticEuler.sum_normLinear
