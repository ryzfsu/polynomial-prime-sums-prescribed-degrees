/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.BoxTheorem
public import PrescribedPrimeSums.CrtSplit
public import HayesCharacters.WeilHayesF3

@[expose] public section

open Polynomial

namespace PrescribedPrimeSums.ResidueClasses
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

abbrev FieldThree := ZMod 3

def modulusFactorCount (M : HayesCharacters.Poly FieldThree) : ℕ :=
  Fintype.card (factorIndices M)

/-- Every residue class modulo a monic polynomial of the stated width has an adjacent-degree sum. -/
def AdjacentDegreeResidueSum : Prop :=
  ∀ (M A : HayesCharacters.Poly FieldThree) (n : ℕ), M.Monic → 7 ≤ n →
    16 * 2 ^ modulusFactorCount M * n ^ 2 ≤ 3 ^ (n - M.natDegree) →
    ∃ P ∈ primes FieldThree (n - 1), ∃ Q ∈ primes FieldThree n, M ∣ (P + Q - A)

/-- A nonempty residue and top-coefficient box of the stated width has an adjacent-degree sum. -/
def AdjacentDegreeBoxSum : Prop :=
  ∀ (M A : HayesCharacters.Poly FieldThree) (n ell : ℕ), M.Monic → A.Monic → A.natDegree = n → 7 ≤ n →
    16 * 2 ^ modulusFactorCount M * n ^ 2 ≤ 3 ^ (n - M.natDegree - 2 * ell) →
    BoxWitness FieldThree (n - 1) n ell M A

end
end PrescribedPrimeSums.ResidueClasses
