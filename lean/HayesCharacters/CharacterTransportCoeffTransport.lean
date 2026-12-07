/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportRotate

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesCharacters.MomentBounds
noncomputable section

theorem weilHayesLinearAt_of_coeff_transport (a b : ZMod 3) (e ell : ℕ)
    (transport :
      ∀ χ : FullBoxChar (ZMod 3) ((X - C a)^e) ell, χ ≠ 1 →
      ∃ χ' : FullBoxChar (ZMod 3) ((X - C b)^e) ell, χ' ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ n,
        (∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ P) =
          (∑ P ∈ monics (ZMod 3) n, fullBoxValue (ZMod 3) χ' P) * z^n) :
    WeilHayesLinearAt b e ell → WeilHayesLinearAt a e ell := by
  intro h
  unfold WeilHayesLinearAt at h ⊢
  dsimp only at h ⊢
  intro χ hχ
  obtain ⟨χ', hχ', z, hz, hcoeff⟩ := transport χ hχ
  obtain ⟨roots, hlen, hnorm, hrootcoeff⟩ := h χ' hχ'
  refine ⟨roots.map (fun α => α * z), by simpa using hlen, ?_, ?_⟩
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
    simpa [norm_mul, hz] using hnorm β hβ
  · intro n
    rw [inverseRootPolynomial_rotate_coeff, hrootcoeff, hcoeff]

#print axioms weilHayesLinearAt_of_coeff_transport
end
end HayesCharacters.MomentBounds
