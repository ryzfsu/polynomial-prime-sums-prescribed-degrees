/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

import Lake

open Lake DSL

package PrescribedPrimeSums where
  moreLeanArgs := if (get_config? strict).isSome then #["-DwarningAsError=true"] else #[]
  leanOptions := #[
    ⟨`linter.style.haveILetI, false⟩,
    ⟨`linter.unusedSectionVars, false⟩,
    ⟨`linter.unnecessarySeqFocus, false⟩,
    ⟨`linter.unnecessarySimpa, false⟩,
    ⟨`linter.unusedSimpArgs, false⟩,
    ⟨`linter.unusedVariables, false⟩,
    ⟨`linter.unusedTactic, false⟩,
    ⟨`linter.unreachableTactic, false⟩,
    ⟨`warn.classDefReducibility, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib HayesCharacters where
  globs := #[.submodules `HayesCharacters]

lean_lib PrescribedPrimeSums where
  globs := #[.submodules `PrescribedPrimeSums]

@[default_target]
lean_lib Solution

lean_lib Challenge
lean_lib SolutionAxioms
