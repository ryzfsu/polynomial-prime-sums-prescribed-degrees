/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel
public import PrescribedPrimeSums.PairSupport

@[expose] public section

open Polynomial

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def PrimeOfDegree (j : ℕ) (P : HayesCharacters.Poly K) : Prop :=
  P.Monic ∧ Irreducible P ∧ P.natDegree = j

def BoxWitness (m n ell : ℕ) (M A : HayesCharacters.Poly K) : Prop :=
  ∃ P Q : HayesCharacters.Poly K, PrimeOfDegree K m P ∧ PrimeOfDegree K n Q ∧
    Ideal.Quotient.mk (Ideal.span {M}) (P + Q) = Ideal.Quotient.mk (Ideal.span {M}) A ∧
    ∀ i ≤ ell, (P + Q).coeff (n - i) = A.coeff (n - i)

theorem box_of_few_holes (m n ell : ℕ) (M A : HayesCharacters.Poly K)
    (hmn : m < n) (hell : ell ≤ n) (hAm : A.Monic) (hAd : A.natDegree = n)
    [DecidableEq (Residue K M)ˣ] [DecidableEq ((Residue K M)ˣ × Top K ell)]
    (D S : Finset (Residue K M)ˣ) (T : Finset ((Residue K M)ˣ × Top K ell))
    (hD : ∀ u ∈ D, IsUnit (Ideal.Quotient.mk (Ideal.span {M}) A - u.val))
    (hS : ∀ u ∉ S, ∃ P, PrimeOfDegree K m P ∧
      Ideal.Quotient.mk (Ideal.span {M}) P = u.val)
    (hT : ∀ v ∉ T, ∃ Q, ∃ hQ : Q.Monic, Irreducible Q ∧ Q.natDegree = n ∧
      Ideal.Quotient.mk (Ideal.span {M}) Q = v.1.val ∧ topClass K ell Q hQ = v.2)
    (hbudget : S.card + T.card < D.card) : BoxWitness K m n ell M A := by
  classical
  let r := Ideal.Quotient.mk (Ideal.span {M})
  let pick (u : (Residue K M)ˣ) (hs : u ∉ S) := (hS u hs).choose
  have pick_spec (u : (Residue K M)ˣ) (hs : u ∉ S) :
      PrimeOfDegree K m (pick u hs) ∧ r (pick u hs) = u.val := (hS u hs).choose_spec
  have short_lt (u : (Residue K M)ˣ) (hs : u ∉ S) : (pick u hs).natDegree < A.natDegree := by
    rw [(pick_spec u hs).1.2.2, hAd]
    exact hmn
  have diff_monic (u : (Residue K M)ˣ) (hs : u ∉ S) : (A - pick u hs).Monic :=
    (leadingCoeff_sub_of_degree_lt (degree_lt_degree (short_lt u hs))).trans hAm
  let req (u : (Residue K M)ˣ) : (Residue K M)ˣ × Top K ell :=
    if hd : u ∈ D then
      ((hD u hd).unit, if hs : u ∉ S then topClass K ell (A - pick u hs) (diff_monic u hs)
        else 1)
    else (1, 1)
  have req_fst (u : (Residue K M)ˣ) (hu : u ∈ D) : (req u).1.val = r A - u.val := by
    simp [req, hu, r, IsUnit.unit_spec]
  have hreq : Set.InjOn req D := by
    intro u hu v hv huv
    apply Units.ext
    exact sub_right_inj.mp ((req_fst u hu).symm.trans
      ((congrArg (fun w : (Residue K M)ˣ × Top K ell => w.1.val) huv).trans (req_fst v hv)))
  obtain ⟨u, hu, hs, ht⟩ := pair_of_few_holes D S T req hreq hbudget
  obtain ⟨Q, hQm, hQi, hQd, hQr, hQt⟩ := hT (req u) ht
  have ht' : topClass K ell Q hQm = topClass K ell (A - pick u hs) (diff_monic u hs) := by
    simpa [req, hu, hs] using hQt
  have hpc := (topClass_eq_iff K ell _ _ hQm (diff_monic u hs)).mp ht'
  have hd : (A - pick u hs).natDegree = n :=
    (natDegree_sub_eq_left_of_natDegree_lt (short_lt u hs)).trans hAd
  refine ⟨pick u hs, Q, (pick_spec u hs).1, ⟨hQm, hQi, hQd⟩, ?_, ?_⟩
  · change r (pick u hs + Q) = r A
    rw [map_add, (pick_spec u hs).2, show r Q = (req u).1.val from hQr, req_fst u hu]
    abel
  · intro i hi
    have h := hpc i hi
    rw [coeff_reverse, coeff_reverse, hQd, hd, revAt_le (hi.trans hell), coeff_sub] at h
    rw [coeff_add, h]
    abel

#print axioms box_of_few_holes
end
end PrescribedPrimeSums.ResidueClasses
