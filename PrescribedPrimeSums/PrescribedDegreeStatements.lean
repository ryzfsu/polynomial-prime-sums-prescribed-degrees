/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.ResidueAndBoxStatements

@[expose] public section

open Polynomial

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

/-- Every sufficiently wide ternary residue class contains a sum at the two prescribed degrees. -/
def PrescribedDegreePrimeSum : Prop :=
  ∀ (M A : HayesCharacters.Poly FieldThree) (m n : ℕ), M.Monic → 1 ≤ m → m < n →
    16 * 2 ^ modulusFactorCount M * m ^ 2 ≤ 3 ^ (m - M.natDegree) →
    ∃ P ∈ primes FieldThree m, ∃ Q ∈ primes FieldThree n, M ∣ (P + Q - A)

/-- The ternary power-of-X specialization, including the trivial modulus. -/
def PrescribedDegreePrimeSumModPower : Prop :=
  ∀ (A : HayesCharacters.Poly FieldThree) (k m n : ℕ), 1 ≤ m → m < n →
    32 * m ^ 2 ≤ 3 ^ (m - k) →
    ∃ P ∈ primes FieldThree m, ∃ Q ∈ primes FieldThree n,
      (X : HayesCharacters.Poly FieldThree) ^ k ∣ (P + Q - A)

end
end PrescribedPrimeSums.ResidueClasses
