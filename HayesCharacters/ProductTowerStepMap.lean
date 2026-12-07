/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain
public import HayesCharacters.HenselAndNormDiag

/-! # ProductTowerStepMap -/

@[expose] public section

open Module Polynomial HayesCharacters.LaurentTower HayesCharacters.PointBound
open scoped BigOperators

namespace HayesCharacters.ProductTower

noncomputable section
open Classical

/-! ### 1. Domain transfer, free-basis scalar injectivity, and finite-dimensional fields -/

theorem isDomain_of_injective_ringHom {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) : IsDomain R := by
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (by
    have := congrArg f h
    simpa only [map_zero, map_one] using this)⟩⟩
  haveI : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      have h0 : f a * f b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact Or.inl (hf (ha.trans (map_zero f).symm))
      · exact Or.inr (hf (hb.trans (map_zero f).symm))⟩
  exact NoZeroDivisors.to_isDomain R

private def adjoinRootEquivOfEq {R : Type*} [CommRing R] {P Q : R[X]} (h : P = Q) :
    AdjoinRoot P ≃+* AdjoinRoot Q := by
  subst h
  exact RingEquiv.refl _

private theorem adjoinRootEquivOfEq_of {R : Type*} [CommRing R] {P Q : R[X]} (h : P = Q) (x : R) :
    adjoinRootEquivOfEq h (AdjoinRoot.of P x) = AdjoinRoot.of Q x := by
  subst h
  rfl

private theorem adjoinRootEquivOfEq_root {R : Type*} [CommRing R] {P Q : R[X]} (h : P = Q) :
    adjoinRootEquivOfEq h (AdjoinRoot.root P) = AdjoinRoot.root Q := by
  subst h
  rfl

/-- Free-basis scalar injectivity: if `φ : K →+* L` is injective and `Φ : A →+* B` commutes with
`φ` on scalars and sends a finite `K`-basis `bA` of `A` to an `L`-basis `bB` of `B`, then `Φ` is
injective. -/
theorem free_extension_map_injective {K L A B ι : Type*}
    [CommRing K] [CommRing L] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] [Fintype ι]
    (φ : K →+* L) (hφ : Function.Injective φ)
    (bA : Basis ι K A) (bB : Basis ι L B)
    (Φ : A →+* B)
    (hcompat : ∀ c : K, Φ (algebraMap K A c) = algebraMap L B (φ c))
    (hbasis : ∀ i : ι, Φ (bA i) = bB i) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hrepr : Φ x = ∑ i : ι, φ (bA.repr x i) • bB i := by
    conv_lhs => rw [← bA.sum_repr x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, map_mul, hcompat, hbasis, ← Algebra.smul_def]
  rw [hrepr] at hx
  have hzero_coeff : ∀ i : ι, bA.repr x i = 0 := by
    intro i
    have hi := congrArg (fun z => bB.repr z i) hx
    rw [map_zero, map_sum] at hi
    simp only [map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul] at hi
    have hsingle : (∑ j : ι, φ (bA.repr x j) * if j = i then (1 : L) else 0) = φ (bA.repr x i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsingle] at hi
    exact hφ (hi.trans (map_zero φ).symm)
  rw [← bA.sum_repr x]
  apply Finset.sum_eq_zero
  intro i _
  rw [hzero_coeff i, zero_smul]

/-- Every finite-dimensional integral domain over a field `K` is a field. -/
theorem isField_of_isDomain_finiteDimensional {K L : Type*} [Field K] [CommRing L]
    [Algebra K L] [IsDomain L] [FiniteDimensional K L] : IsField L := by
  refine ⟨exists_pair_ne L, mul_comm, fun {x} hx => ?_⟩
  let mulX : L →ₗ[K] L := LinearMap.mulLeft K x
  have hinj : Function.Injective mulX := by
    intro a b hab
    have hsub : x * (a - b) = 0 := by
      change x * a = x * b at hab
      linear_combination hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hx)
  have hsurj : Function.Surjective mulX := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj 1
  exact ⟨y, by simpa [mulX, mul_comm] using hy⟩

/-- Functorial ring hom on `AdjoinRoot (stepPoly d c a)` induced by a ring hom `φ : K →+* L`. -/
def stepPolyMap {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c a : K) :
    AdjoinRoot (stepPoly d c a) →+* AdjoinRoot (stepPoly d (φ c) (φ a)) :=
  AdjoinRoot.lift ((AdjoinRoot.of (stepPoly d (φ c) (φ a))).comp φ)
    (AdjoinRoot.root (stepPoly d (φ c) (φ a))) (by
      rw [← Polynomial.eval₂_map]
      rw [show (stepPoly d c a).map φ = stepPoly d (φ c) (φ a) by simp [stepPoly]]
      exact AdjoinRoot.eval₂_root _)

theorem stepPolyMap_of {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c a : K) (x : K) :
    stepPolyMap φ d c a (AdjoinRoot.of (stepPoly d c a) x) =
      AdjoinRoot.of (stepPoly d (φ c) (φ a)) (φ x) :=
  AdjoinRoot.lift_of _

theorem stepPolyMap_root {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (d : ℕ) (c a : K) :
    stepPolyMap φ d c a (AdjoinRoot.root (stepPoly d c a)) =
      AdjoinRoot.root (stepPoly d (φ c) (φ a)) :=
  AdjoinRoot.lift_root _

theorem stepPolyMap_injective {K L : Type*} [CommRing K] [Nontrivial K]
    [CommRing L] [Nontrivial L] (φ : K →+* L) (hφ : Function.Injective φ)
    {d : ℕ} (hd : 1 ≤ d) {c a : K} (hc : c = 0 ∨ 2 ≤ d) :
    Function.Injective (stepPolyMap φ d c a) := by
  have hc' : φ c = 0 ∨ 2 ≤ d := hc.imp (fun h => by rw [h, map_zero]) id
  let bA := stepBasis (R := K) hd c a hc
  let bB := stepBasis (R := L) hd (φ c) (φ a) hc'
  refine free_extension_map_injective φ hφ bA bB (stepPolyMap φ d c a) ?_ ?_
  · intro x
    exact stepPolyMap_of φ d c a x
  · intro i
    dsimp only [bA, bB]
    rw [stepBasis_apply, stepBasis_apply, map_pow, stepPolyMap_root]


end
end HayesCharacters.ProductTower

#print axioms HayesCharacters.ProductTower.stepPolyMap_injective
