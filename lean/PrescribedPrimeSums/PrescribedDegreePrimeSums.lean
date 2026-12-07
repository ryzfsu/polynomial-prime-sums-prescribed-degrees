/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import PrescribedPrimeSums.PrescribedDegreeConditional
public import HayesCharacters.MomentClosure

@[expose] public section

open PrescribedPrimeSums.ResidueClasses

namespace PrescribedPrimeSums

theorem prime_sums_in_residue_class : PrescribedDegreePrimeSum :=
  prime_sums_of_weilHayes_moment_bound HayesCharacters.weilHayes_moment_bound

#check prime_sums_in_residue_class
#print axioms prime_sums_in_residue_class

end PrescribedPrimeSums
