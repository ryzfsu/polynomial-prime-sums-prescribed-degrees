/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportTranslate
public import HayesCharacters.Core.ArithmeticEuler

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesCharacters.CharacterTransportTranslate
noncomputable section

variable {K R : Type*} [Field K] [Fintype K] [AddCommMonoid R]

theorem sum_monics_translate (a : K) (n : ℕ) (f : K[X] → R) :
    (∑ P ∈ monics K n, f (translate a P)) = ∑ Q ∈ monics K n, f Q := by
  classical
  refine Finset.sum_bij (fun P _ => translate a P) ?_ ?_ ?_ ?_
  · intro P hP
    rw [ArithmeticEuler.mem_monics_iff] at hP ⊢
    exact (translate_monic_degree_iff a P n).2 hP
  · intro P _ Q _ h
    simpa using congrArg (translate (-a)) h
  · intro Q hQ
    refine ⟨translate (-a) Q, ?_, translate_neg_translate' a Q⟩
    rw [ArithmeticEuler.mem_monics_iff] at hQ ⊢
    exact (translate_monic_degree_iff (-a) Q n).2 hQ
  · intros
    rfl

#print axioms sum_monics_translate
end
end HayesCharacters.CharacterTransportTranslate
