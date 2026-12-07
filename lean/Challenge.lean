/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Main theorem

Let M and A be arbitrary polynomials over the field with three elements, and
let m and n be natural numbers. Suppose M is monic, 1 ≤ m < n, and 16 ·
2^{ω(M)} · m² ≤ 3^{max(m − deg M, 0)}, where ω(M) is the number of distinct
monic irreducible factors of M. Then there exist monic irreducible polynomials
P and Q over the same field, of degrees m and n respectively, such that M
divides P + Q − A. This includes M = 1, with ω(1) = 0.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

namespace HayesCharacters

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K
abbrev Residue (M : Poly K) := Poly K ⧸ Ideal.span {M}
abbrev DirichletChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ) ℂ
abbrev HayesChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ × K) ℂ

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

end

end HayesCharacters

namespace PrescribedPrimeSums

namespace ResidueClasses

noncomputable section

noncomputable def factorIndices {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Type _ := by
  classical
  exact ↥((normalizedFactors M).toFinset)

noncomputable instance {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Fintype (factorIndices M) := by
  classical
  unfold factorIndices
  infer_instance

abbrev FieldThree := ZMod 3

def modulusFactorCount (M : HayesCharacters.Poly FieldThree) : ℕ :=
  Fintype.card (factorIndices M)

/-- Every sufficiently wide ternary residue class contains a sum at the two prescribed degrees. -/
def PrescribedDegreePrimeSum : Prop :=
  ∀ (M A : HayesCharacters.Poly FieldThree) (m n : ℕ), M.Monic → 1 ≤ m → m < n →
    16 * 2 ^ modulusFactorCount M * m ^ 2 ≤ 3 ^ (m - M.natDegree) →
    ∃ P ∈ HayesCharacters.primes FieldThree m, ∃ Q ∈ HayesCharacters.primes FieldThree n, M ∣ (P + Q - A)

end
end ResidueClasses

open ResidueClasses

/-- Theorem 1.1 of the paper. -/
theorem prime_sums_in_residue_class : PrescribedDegreePrimeSum := by
  sorry
end PrescribedPrimeSums
