/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace PrescribedPrimeSums.ResidueClasses

/-- Distinct nonzero choices at one residue field factor. -/
theorem field_split_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a : K) :
    (Finset.univ.filter (fun x : K => x ≠ 0 ∧ a - x ≠ 0)).card =
      Fintype.card K - (if a = 0 then 1 else 2) := by
  classical
  have he : Finset.univ.filter (fun x : K => x ≠ 0 ∧ a - x ≠ 0) =
      ((Finset.univ : Finset K).erase 0).erase a := by
    ext x
    simp [sub_ne_zero, ne_comm, and_comm]
  rw [he]
  by_cases ha : a = 0
  · subst a
    simp
  · have hmem : a ∈ (Finset.univ : Finset K).erase 0 := by simp [ha]
    rw [Finset.card_erase_of_mem hmem]
    simp [ha]
    omega

#print axioms field_split_count
end PrescribedPrimeSums.ResidueClasses
