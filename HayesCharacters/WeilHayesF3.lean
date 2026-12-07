/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.FullBoxModel

@[expose] public section

namespace HayesCharacters.MomentBounds
noncomputable section

def WeilHayesF3 : Prop :=
  ∀ (M : Poly (ZMod 3)), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar (ZMod 3) M ell), χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree + ell - 1 ∧
      (∀ α ∈ roots, ‖α‖ = Real.sqrt 3 ∨ ‖α‖ = 1) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n =
        ∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P

end
end HayesCharacters.MomentBounds
