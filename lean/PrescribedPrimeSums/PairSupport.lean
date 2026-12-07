/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace PrescribedPrimeSums.ResidueClasses

/-- Distinct short witnesses give distinct requested long classes. -/
theorem pair_of_few_holes {I J : Type*} [DecidableEq I] [DecidableEq J]
    (D S : Finset I) (T : Finset J) (f : I → J) (hf : Set.InjOn f D)
    (budget : S.card + T.card < D.card) :
    ∃ x ∈ D, x ∉ S ∧ f x ∉ T := by
  classical
  by_contra! fail
  have hsub : (D \ S).image f ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact fail x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  have hsize : ((D \ S).image f).card = (D \ S).card :=
    Finset.card_image_of_injOn (fun _ hx _ hy h => hf (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp hy).1 h)
  have hle := Finset.card_le_card hsub
  rw [hsize] at hle
  have hd : D ⊆ (D \ S) ∪ S := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_right _ hs
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hs⟩)
  have h := (Finset.card_le_card hd).trans (Finset.card_union_le _ _)
  omega

#print axioms pair_of_few_holes
end PrescribedPrimeSums.ResidueClasses
