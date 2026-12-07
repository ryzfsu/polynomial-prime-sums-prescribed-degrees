/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.LocalSplit

@[expose] public section

namespace PrescribedPrimeSums.ResidueClasses

open scoped BigOperators

/-- In a finite product of finite fields each coordinate imposes its own two exclusions. -/
theorem field_product_split_count {ι : Type*} [Fintype ι] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (a : ∀ i, K i) :
    Nat.card {x : (∀ i, K i) // ∀ i, x i ≠ 0 ∧ a i - x i ≠ 0} =
      ∏ i, (Fintype.card (K i) - (if a i = 0 then 1 else 2)) := by
  let e : {x : (∀ i, K i) // ∀ i, x i ≠ 0 ∧ a i - x i ≠ 0} ≃
      (∀ i, {z : K i // z ≠ 0 ∧ a i - z ≠ 0}) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i⟩
      invFun := fun z => ⟨fun i => (z i).1, fun i => (z i).2⟩
      left_inv := by intro x; rfl
      right_inv := by intro z; rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact field_split_count (a i)


/-- A unit-valued first summand and a ring-valued unit first summand have the same count. -/
noncomputable def unitSplitEquiv {R : Type*} [Ring R] (a : R) :
    {u : Rˣ // IsUnit (a - (u : R))} ≃ {x : R // IsUnit x ∧ IsUnit (a - x)} where
  toFun u := ⟨u.1, u.1.isUnit, u.2⟩
  invFun x := ⟨x.2.1.unit, by simpa using x.2.2⟩
  left_inv u := Subtype.ext (Units.ext (by simp))
  right_inv x := Subtype.ext (by simp)

private theorem isUnit_of_image {S K : Type*} [CommRing S] [Field K]
    (f : S →+* K) (hs : Function.Surjective f)
    (hn : ∀ x, f x = 0 → IsNilpotent x) (x : S) :
    IsUnit x ↔ f x ≠ 0 := by
  constructor
  · intro hx
    exact (hx.map f).ne_zero
  · intro hx
    obtain ⟨y, hy⟩ := hs (f x)⁻¹
    have hz : f (1 - x * y) = 0 := by simp [hy, hx]
    have hu := (hn _ hz).isUnit_one_sub
    have hp : IsUnit (x * y) := by simpa using hu
    exact isUnit_of_mul_isUnit_left hp

/-- Each permitted field residue has exactly as many lifts as the zero residue. -/
theorem field_lift_split_count {S K : Type*} [CommRing S] [Field K] [Fintype K]
    [DecidableEq K] (f : S →+* K) (hs : Function.Surjective f)
    (hn : ∀ x, f x = 0 → IsNilpotent x) (a : S) :
    Nat.card {x : S // IsUnit x ∧ IsUnit (a - x)} =
      Nat.card {x : S // f x = 0} * (Fintype.card K - (if f a = 0 then 1 else 2)) := by
  have hs_copy := hs
  choose s hs' using hs
  have hu (x : S) : IsUnit x ∧ IsUnit (a - x) ↔ f x ≠ 0 ∧ f a - f x ≠ 0 := by
    simp only [isUnit_of_image f hs_copy hn, map_sub]
  let e : {x : S // IsUnit x ∧ IsUnit (a - x)} ≃
      {x : S // f x = 0} × {z : K // z ≠ 0 ∧ f a - z ≠ 0} :=
    { toFun := fun x => (⟨x.1 - s (f x.1), by simp [hs']⟩, ⟨f x.1, (hu x.1).mp x.2⟩)
      invFun := fun p => ⟨p.1.1 + s p.2.1, (hu _).mpr (by simpa [p.1.2, hs'] using p.2.2)⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by
        intro p
        have he : f (p.1.1 + s p.2.1) = p.2.1 := by simp [p.1.2, hs']
        apply Prod.ext
        · apply Subtype.ext
          change p.1.1 + s p.2.1 - s (f (p.1.1 + s p.2.1)) = p.1.1
          rw [he]
          simp
        · exact Subtype.ext he }
  rw [Nat.card_congr e, Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, field_split_count]

private theorem isUnit_pi_iff' {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    (x : ∀ i, S i) : IsUnit x ↔ ∀ i, IsUnit (x i) := by
  constructor
  · intro h i
    exact h.map (Pi.evalRingHom S i)
  · intro h
    exact ⟨⟨x, fun i => ↑((h i).unit⁻¹), funext (fun i => by simp),
      funext (fun i => by simp)⟩, rfl⟩

/-- CRT count for a product of rings that reduce onto fields with nilpotent kernels. -/
theorem crt_unit_split_count {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    {S K : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (e : R ≃+* ∀ i, S i) (f : ∀ i, S i →+* K i)
    (hs : ∀ i, Function.Surjective (f i))
    (hn : ∀ i x, f i x = 0 → IsNilpotent x) (a : R) :
    Nat.card {u : Rˣ // IsUnit (a - (u : R))} =
      ∏ i, (Nat.card {x : S i // f i x = 0} *
        (Fintype.card (K i) - (if f i (e a i) = 0 then 1 else 2))) := by
  have hu (x : R) : IsUnit x ∧ IsUnit (a - x) ↔
      ∀ i, IsUnit (e x i) ∧ IsUnit (e a i - e x i) := by
    have he (y : R) : IsUnit y ↔ IsUnit (e y) :=
      ⟨fun h => h.map e.toRingHom, fun h => by simpa using h.map e.symm.toRingHom⟩
    simp only [he x, he (a - x), isUnit_pi_iff', map_sub, Pi.sub_apply, forall_and]
  let g : {x : R // IsUnit x ∧ IsUnit (a - x)} ≃
      (∀ i, {z : S i // IsUnit z ∧ IsUnit (e a i - z)}) :=
    { toFun := fun x i => ⟨e x.1 i, (hu x.1).mp x.2 i⟩
      invFun := fun z => ⟨e.symm (fun i => (z i).1),
        (hu _).mpr (by simpa using fun i => (z i).2)⟩
      left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply x.1
      right_inv := by intro z; funext i; apply Subtype.ext;
                      exact congrFun (e.apply_symm_apply (fun j => (z j).1)) i }
  rw [Nat.card_congr (unitSplitEquiv a), Nat.card_congr g, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact field_lift_split_count (f i) (hs i) (hn i) (e a i)

#print axioms crt_unit_split_count


set_option maxHeartbeats 1500000 in
/-- Count unit pairs modulo an intersection of powers of pairwise comaximal maximal ideals. -/
theorem ideal_power_crt_unit_split_count {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    (I : ι → Ideal R) [∀ i, (I i).IsMaximal]
    [∀ i, Fintype (R ⧸ I i)] [∀ i, DecidableEq (R ⧸ I i)]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (hI : Pairwise (Function.onFun IsCoprime I)) (a : R) :
    Nat.card {u : (R ⧸ ⨅ i, I i ^ n i)ˣ //
      IsUnit (Ideal.Quotient.mk (⨅ i, I i ^ n i) a - (u : R ⧸ ⨅ i, I i ^ n i))} =
    ∏ i, (Nat.card {x : R ⧸ I i ^ n i //
        Ideal.Quotient.factor (Ideal.pow_le_self (I := I i) (hn i)) x = 0} *
      (Fintype.card (R ⧸ I i) - (if Ideal.Quotient.mk (I i) a = 0 then 1 else 2))) := by
  letI : ∀ i, Field (R ⧸ I i) := fun i => Ideal.Quotient.field (I i)
  let J : ι → Ideal R := fun i => I i ^ n i
  have hJ : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    have hc : IsCoprime (I i) (I j) := hI hij
    exact hc.pow_left.pow_right
  let e := Ideal.quotientInfRingEquivPiQuotient J hJ
  let f : ∀ i, (R ⧸ J i) →+* (R ⧸ I i) := fun i =>
    Ideal.Quotient.factor (Ideal.pow_le_self (I := I i) (hn i))
  have hsurj (i : ι) : Function.Surjective (f i) := Ideal.Quotient.factor_surjective _
  have hnil (i : ι) (x : R ⧸ J i) (hx : f i x = 0) : IsNilpotent x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ I i := Ideal.Quotient.eq_zero_iff_mem.mp hx
    refine ⟨n i, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hy (n i))
  exact crt_unit_split_count (R := R ⧸ ⨅ i, J i) (S := fun i => R ⧸ J i)
    (K := fun i => R ⧸ I i) e f hsurj hnil (Ideal.Quotient.mk _ a)

#print axioms ideal_power_crt_unit_split_count


open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- A polynomial quotient has one field-valued coordinate for every distinct prime factor. -/
noncomputable def factorIndices {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Type _ := by
  classical
  exact ↥((normalizedFactors M).toFinset)

noncomputable instance {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Fintype (factorIndices M) := by
  classical
  unfold factorIndices
  infer_instance

noncomputable def factorPoly {K : Type*} [Field K] [DecidableEq K] (M : K[X]) (i : factorIndices M) : K[X] := by
  classical
  exact i.val

noncomputable def factorExp {K : Type*} [Field K] [DecidableEq K] (M : K[X]) (i : factorIndices M) : ℕ := by
  classical
  exact (normalizedFactors M).count (factorPoly M i)

private theorem factor_mem {K : Type*} [Field K] [DecidableEq K] (M : K[X]) (i : factorIndices M) :
    factorPoly M i ∈ normalizedFactors M := by
  classical
  exact Multiset.mem_toFinset.mp i.property

theorem factorExp_ne_zero {K : Type*} [Field K] [DecidableEq K] (M : K[X]) (i : factorIndices M) :
    factorExp M i ≠ 0 := by
  classical
  exact (Multiset.count_pos.mpr (factor_mem M i)).ne'

private theorem factor_prod {K : Type*} [Field K] [DecidableEq K] (M : K[X]) :
    ∏ i : factorIndices M, factorPoly M i ^ factorExp M i = (normalizedFactors M).prod := by
  classical
  let s := (normalizedFactors M).toFinset
  let g : K[X] → K[X] := fun x => x ^ (normalizedFactors M).count x
  calc
    (∏ i : factorIndices M, factorPoly M i ^ factorExp M i) =
        ∏ i ∈ s.attach, g i.val := by rfl
    _ = ∏ i ∈ s, g i := Finset.prod_attach s g
    _ = _ := (Finset.prod_multiset_count (normalizedFactors M)).symm

noncomputable def factorIdeal {K : Type*} [Field K] [DecidableEq K] (M : K[X])
    (i : factorIndices M) : Ideal K[X] := Ideal.span {factorPoly M i}

private theorem factor_irred {K : Type*} [Field K] [DecidableEq K]
    (M : K[X]) (i : factorIndices M) : Irreducible (factorPoly M i) :=
  irreducible_of_normalized_factor _ (factor_mem M i)

private theorem factor_ideal_maximal {K : Type*} [Field K] [DecidableEq K]
    (M : K[X]) (i : factorIndices M) : (factorIdeal M i).IsMaximal := by
  letI : Fact (Irreducible (factorPoly M i)) := ⟨factor_irred M i⟩
  exact Ideal.Quotient.maximal_of_isField _ (Field.toIsField (AdjoinRoot (factorPoly M i)))

private theorem factor_ideal_inj {K : Type*} [Field K] [DecidableEq K]
    (M : K[X]) : Function.Injective (factorIdeal M) := by
  intro i j h
  apply Subtype.ext
  exact normalizedFactors_eq_of_dvd M _ (factor_mem M i) _ (factor_mem M j)
    (Ideal.span_singleton_eq_span_singleton.mp h).dvd

private theorem factor_ideal_coprime {K : Type*} [Field K] [DecidableEq K] (M : K[X]) :
    Pairwise (Function.onFun IsCoprime (factorIdeal M)) := by
  intro i j hij
  letI := factor_ideal_maximal M i
  letI := factor_ideal_maximal M j
  exact Ideal.isCoprime_of_isMaximal (fun h => hij (factor_ideal_inj M h))

private theorem factor_ideal_inf {K : Type*} [Field K] [DecidableEq K]
    (M : K[X]) (hM : M ≠ 0) :
    (⨅ i, factorIdeal M i ^ factorExp M i) = Ideal.span {M} := by
  classical
  have hp : ∏ i : factorIndices M, factorIdeal M i ^ factorExp M i =
      ⨅ i : factorIndices M, factorIdeal M i ^ factorExp M i := by
    simpa only [Finset.mem_univ, iInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime
        (s := (Finset.univ : Finset (factorIndices M)))
        (J := fun i => factorIdeal M i ^ factorExp M i)
        (fun i _ j _ hij => (factor_ideal_coprime M hij).pow_left.pow_right))
  rw [← hp]
  calc
    (∏ i, factorIdeal M i ^ factorExp M i) =
        ∏ i, Ideal.span ({factorPoly M i ^ factorExp M i} : Set K[X]) := by
      apply Finset.prod_congr rfl
      intro i _
      exact Ideal.span_singleton_pow (factorPoly M i) (factorExp M i)
    _ = Ideal.span ({∏ i : factorIndices M, factorPoly M i ^ factorExp M i} : Set K[X]) :=
      Ideal.prod_span_singleton _ _
    _ = Ideal.span {M} := by
      rw [factor_prod]
      exact Ideal.span_singleton_eq_span_singleton.mpr (prod_normalizedFactors hM)

/-- A nonzero polynomial has a finite quotient ring over a finite field. -/
noncomputable def residueFintype {K : Type*} [Field K] [Fintype K] (M : K[X])
    (hM : M ≠ 0) : Fintype (AdjoinRoot M) :=
  Fintype.ofEquiv (Fin M.natDegree → K) (AdjoinRoot.powerBasisAux hM).equivFun.toEquiv.symm

theorem residue_card {K : Type*} [Field K] [Fintype K] (M : K[X]) (hM : M ≠ 0) :
    Nat.card (AdjoinRoot M) = Fintype.card K ^ M.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux hM).equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- Count admissible unit pairs modulo every nonzero polynomial over a finite field. -/
theorem polynomial_crt_unit_split_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (M A : K[X]) (hM : M ≠ 0) :
    Nat.card {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M A - (u : AdjoinRoot M))} =
      ∏ i : factorIndices M, (Nat.card {x : K[X] ⧸ factorIdeal M i ^ factorExp M i //
        Ideal.Quotient.factor (Ideal.pow_le_self (I := factorIdeal M i) (factorExp_ne_zero M i)) x = 0} *
        (Fintype.card K ^ (factorPoly M i).natDegree -
          (if AdjoinRoot.mk (factorPoly M i) A = 0 then 1 else 2))) := by
  classical
  let I := factorIdeal M
  let n := factorExp M
  letI : ∀ i, (I i).IsMaximal := factor_ideal_maximal M
  letI : ∀ i, Fintype (K[X] ⧸ I i) := fun i =>
    residueFintype (factorPoly M i) (factor_irred M i).ne_zero
  have h := ideal_power_crt_unit_split_count I n (factorExp_ne_zero M) (factor_ideal_coprime M) A
  have hcard (i : factorIndices M) : Fintype.card (K[X] ⧸ I i) = Fintype.card K ^ (factorPoly M i).natDegree :=
    (Nat.card_eq_fintype_card.symm).trans (residue_card _ (factor_irred M i).ne_zero)
  simp only [hcard] at h
  have htransport := congrArg
    (fun J : Ideal K[X] =>
      Nat.card {u : (K[X] ⧸ J)ˣ // IsUnit (Ideal.Quotient.mk J A - (u : K[X] ⧸ J))})
    (factor_ideal_inf M hM)
  exact htransport.symm.trans h

#print axioms polynomial_crt_unit_split_count


/-- A surjective ring homomorphism has equally sized additive fibers. -/
private theorem card_eq_kernel_mul {S K : Type*} [Ring S] [Ring K]
    (f : S →+* K) (hs : Function.Surjective f) :
    Nat.card S = Nat.card {x : S // f x = 0} * Nat.card K := by
  choose s hs' using hs
  let e : S ≃ {x : S // f x = 0} × K :=
    { toFun := fun x => (⟨x - s (f x), by simp [hs']⟩, f x)
      invFun := fun p => p.1.1 + s p.2
      left_inv := by intro x; simp
      right_inv := by
        intro p
        have he : f (p.1.1 + s p.2) = p.2 := by simp [p.1.2, hs']
        apply Prod.ext
        · apply Subtype.ext
          change p.1.1 + s p.2 - s (f (p.1.1 + s p.2)) = p.1.1
          rw [he]
          simp
        · exact he }
  rw [Nat.card_congr e, Nat.card_prod]

theorem polynomial_power_kernel_card {K : Type*} [Field K] [Fintype K]
    (P : K[X]) (hP : P ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    Nat.card {x : K[X] ⧸ (Ideal.span {P}) ^ n //
        Ideal.Quotient.factor (Ideal.pow_le_self (I := Ideal.span {P}) hn) x = 0} =
      Fintype.card K ^ (P.natDegree * (n - 1)) := by
  let I : Ideal K[X] := Ideal.span {P}
  let f : (K[X] ⧸ I ^ n) →+* (K[X] ⧸ I) :=
    Ideal.Quotient.factor (Ideal.pow_le_self hn)
  have hc := card_eq_kernel_mul f (Ideal.Quotient.factor_surjective _)
  have hq : Nat.card (K[X] ⧸ I ^ n) = Fintype.card K ^ (P.natDegree * n) := by
    have hi : I ^ n = Ideal.span {P ^ n} := Ideal.span_singleton_pow P n
    calc
      _ = Nat.card (AdjoinRoot (P ^ n)) :=
        congrArg (fun J : Ideal K[X] => Nat.card (K[X] ⧸ J)) hi
      _ = _ := by rw [residue_card _ (pow_ne_zero _ hP), Polynomial.natDegree_pow, Nat.mul_comm n P.natDegree]
  have hp : Nat.card (K[X] ⧸ I) = Fintype.card K ^ P.natDegree :=
    residue_card P hP
  rw [hq, hp] at hc
  have he : P.natDegree * n = P.natDegree * (n - 1) + P.natDegree := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  rw [he, pow_add] at hc
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) hc.symm

/-- The CRT product with each prime-power lifting multiplicity written explicitly. -/
theorem polynomial_crt_unit_split_count_explicit {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (M A : K[X]) (hM : M ≠ 0) :
    Nat.card {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M A - (u : AdjoinRoot M))} =
      ∏ i : factorIndices M, (Fintype.card K ^
        ((factorPoly M i).natDegree * (factorExp M i - 1)) *
        (Fintype.card K ^ (factorPoly M i).natDegree -
          (if AdjoinRoot.mk (factorPoly M i) A = 0 then 1 else 2))) := by
  rw [polynomial_crt_unit_split_count M A hM]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  exact polynomial_power_kernel_card (factorPoly M i) (factor_irred M i).ne_zero
    (factorExp M i) (factorExp_ne_zero M i)

#print axioms polynomial_crt_unit_split_count_explicit

end PrescribedPrimeSums.ResidueClasses
