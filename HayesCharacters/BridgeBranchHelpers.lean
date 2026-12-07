/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.LaurentTowerDomain

/-! # BridgeBranchHelpers -/

@[expose] public section

open Module Polynomial HayesCharacters.LaurentTower

namespace HayesCharacters.BridgeHelpers

noncomputable section

private theorem branchMatrix_det_isUnit_of_unique_elem {ι A R E : Type*}
    [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing R] [Algebra A R] [Field E]
    (u0 : ι) (hu0 : ∀ i : ι, i = u0)
    (φ : R →+* E) (b0 : Module.Basis ι A R) (hb0 : b0 u0 = 1) :
    IsUnit (Matrix.of fun (i j : ι) => (fun _ : ι => φ) i (b0 j)).det := by
  have hmat :
      (Matrix.of fun (i j : ι) => (fun _ : ι => φ) i (b0 j)) = (1 : Matrix ι ι E) := by
    apply Matrix.ext
    intro i j
    have hi : i = u0 := hu0 i
    have hj : j = u0 := hu0 j
    calc
      (Matrix.of fun (i' j' : ι) => (fun _ : ι => φ) i' (b0 j')) i j
        = φ (b0 j) := by simp only [Matrix.of_apply]
      _ = φ (b0 u0) := congrArg (fun k : ι => φ (b0 k)) hj
      _ = φ 1 := congrArg (fun x : R => φ x) hb0
      _ = 1 := map_one φ
      _ = (1 : Matrix ι ι E) u0 u0 := by simp only [Matrix.one_apply_eq]
      _ = (1 : Matrix ι ι E) i u0 := congrArg (fun k : ι => (1 : Matrix ι ι E) k u0) hi.symm
      _ = (1 : Matrix ι ι E) i j := congrArg (fun k : ι => (1 : Matrix ι ι E) i k) hj.symm
  have hdet :
      (Matrix.of fun (i j : ι) => (fun _ : ι => φ) i (b0 j)).det = (1 : E) :=
    calc
      (Matrix.of fun (i j : ι) => (fun _ : ι => φ) i (b0 j)).det
        = (1 : Matrix ι ι E).det := congrArg Matrix.det hmat
      _ = 1 := Matrix.det_one
  exact Eq.mp (congrArg IsUnit hdet.symm) (isUnit_one : IsUnit (1 : E))

/-- For any singleton index type `ι` (`[Unique ι]`) with caller-supplied `[Fintype ι]` and
`[DecidableEq ι]`, if `b0 default = 1`, the `ι × ι` constant-branch evaluation matrix
`(i, j) ↦ φ (b0 j)` equals `1` and has unit determinant in `E`. -/
theorem unitSingleton_branchMatrix_det_isUnit {ι A R E : Type*}
    [Unique ι] [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing R] [Algebra A R] [Field E]
    (φ : R →+* E) (b0 : Module.Basis ι A R) (hb0 : b0 default = 1) :
    IsUnit (Matrix.of fun (i j : ι) => (fun _ : ι => φ) i (b0 j)).det :=
  branchMatrix_det_isUnit_of_unique_elem (default : ι)
    (fun i => Subsingleton.elim i default) φ b0 hb0

set_option backward.isDefEq.respectTransparency false in
private theorem iterWildBasis_succ_apply_helper {B : Type*} [CommRing B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B)
    (s : ℕ) (b : Fin (s + 1) → Fin q) :
    @id (AdjoinRoot (stepPoly q 1
      (-(iterWildStage q hq u α β st0 s).baseMap u *
        (iterWildStage q hq u α β st0 s).w s +
        wildPerturb u α β s (iterWildStage q hq u α β st0 s))))
      (iterWildBasis q hq u α β st0 (s + 1) b) =
    AdjoinRoot.of (stepPoly q 1
      (-(iterWildStage q hq u α β st0 s).baseMap u *
        (iterWildStage q hq u α β st0 s).w s +
        wildPerturb u α β s (iterWildStage q hq u α β st0 s)))
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
      (AdjoinRoot.root (stepPoly q 1
        (-(iterWildStage q hq u α β st0 s).baseMap u *
          (iterWildStage q hq u α β st0 s).w s +
          wildPerturb u α β s (iterWildStage q hq u α β st0 s)))) ^ (b 0).val := by
  let prev := iterWildStage q hq u α β st0 s
  let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
  letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
  letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
  letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
    IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P)
      (fun _ => rfl)
  let bStep : Basis (Fin q) prev.Ring (AdjoinRoot P) :=
    stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      (Or.inr hq)
  have h0 :
      @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (s + 1) b) =
        (((iterWildBasis q hq u α β st0 s).smulTower bStep).reindex (wildDigitSucc q s)) b :=
    rfl
  have h1 :
      (((iterWildBasis q hq u α β st0 s).smulTower bStep).reindex (wildDigitSucc q s)) b =
        ((iterWildBasis q hq u α β st0 s).smulTower bStep) ((wildDigitSucc q s).symm b) :=
    Basis.reindex_apply ((iterWildBasis q hq u α β st0 s).smulTower bStep) (wildDigitSucc q s) b
  have h2 :
      ((iterWildBasis q hq u α β st0 s).smulTower bStep) (fun j => b j.succ, b 0) =
        (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) :=
    Basis.smulTower_apply (iterWildBasis q hq u α β st0 s) bStep (fun j => b j.succ, b 0)
  have h3 :
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) =
        AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
          (AdjoinRoot.root P) ^ (b 0).val :=
    calc
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0)
        = AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) * bStep (b 0) :=
          Algebra.smul_def (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) (bStep (b 0))
      _ = AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
            (AdjoinRoot.root P) ^ (b 0).val :=
          congrArg
            (fun x : AdjoinRoot P =>
              AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) * x)
            (stepBasis_apply (d := q) (by omega) 1
              (-prev.baseMap u * prev.w s + wildPerturb u α β s prev) (Or.inr hq) (b 0))
  exact h0.trans ((h1.trans h2).trans h3)

set_option backward.isDefEq.respectTransparency false in
/-- Opaque successor-stage decomposition of `(iterWildAlgebra ... (t + 1)).algebraMap z *
iterWildBasis ... (t + 1) (Fin.cons head tail)` over an abstract `WildChainStage B`, avoiding
`whnf` unfolding when `st0` is instantiated to a concrete `AdjoinRoot` stage. -/
theorem iterWild_smulTower_step_eq {B : Type*} [CommRing B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B)
    (t : ℕ) (z : st0.Ring) (tail : Fin t → Fin q) (head : Fin q) :
    let prev := iterWildStage q hq u α β st0 t
    let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w t + wildPerturb u α β t prev)
    (iterWildAlgebra q hq u α β st0 (t + 1)).algebraMap z *
      iterWildBasis q hq u α β st0 (t + 1) (Fin.cons head tail : Fin (t + 1) → Fin q) =
    AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 t).algebraMap z *
      iterWildBasis q hq u α β st0 t tail) *
      (AdjoinRoot.root P) ^ head.val := by
  intro prev P
  let v : Fin (t + 1) → Fin q := Fin.cons head tail
  let a : prev.Ring := (iterWildAlgebra q hq u α β st0 t).algebraMap z
  let b : prev.Ring := iterWildBasis q hq u α β st0 t tail
  have htail : (fun j : Fin t => v j.succ) = tail :=
    funext fun j => by dsimp only [v]; simp only [Fin.cons_succ]
  have hhead : v 0 = head := by
    dsimp only [v]; simp only [Fin.cons_zero]
  have hbasis :
      @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (t + 1) v) =
        AdjoinRoot.of P b * (AdjoinRoot.root P) ^ head.val :=
    calc
      @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (t + 1) v)
        = AdjoinRoot.of P (iterWildBasis q hq u α β st0 t (fun j => v j.succ)) *
            (AdjoinRoot.root P) ^ (v 0).val :=
          iterWildBasis_succ_apply_helper q hq u α β st0 t v
      _ = AdjoinRoot.of P b * (AdjoinRoot.root P) ^ (v 0).val :=
          congrArg
            (fun f : Fin t → Fin q =>
              AdjoinRoot.of P (iterWildBasis q hq u α β st0 t f) *
                (AdjoinRoot.root P) ^ (v 0).val)
            htail
      _ = AdjoinRoot.of P b * (AdjoinRoot.root P) ^ head.val :=
          congrArg
            (fun d : Fin q => AdjoinRoot.of P b * (AdjoinRoot.root P) ^ d.val)
            hhead
  have hcalc :
      @id (AdjoinRoot P) ((iterWildAlgebra q hq u α β st0 (t + 1)).algebraMap z) *
        @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (t + 1) v) =
      AdjoinRoot.of P (a * b) * (AdjoinRoot.root P) ^ head.val :=
    calc
      @id (AdjoinRoot P) ((iterWildAlgebra q hq u α β st0 (t + 1)).algebraMap z) *
          @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (t + 1) v)
        = AdjoinRoot.of P a *
            @id (AdjoinRoot P) (iterWildBasis q hq u α β st0 (t + 1) v) := rfl
      _ = AdjoinRoot.of P a *
            (AdjoinRoot.of P b * (AdjoinRoot.root P) ^ head.val) :=
            congrArg (fun x : AdjoinRoot P => AdjoinRoot.of P a * x) hbasis
      _ = (AdjoinRoot.of P a * AdjoinRoot.of P b) *
            (AdjoinRoot.root P) ^ head.val :=
            (mul_assoc (AdjoinRoot.of P a) (AdjoinRoot.of P b)
              ((AdjoinRoot.root P) ^ head.val)).symm
      _ = AdjoinRoot.of P (a * b) * (AdjoinRoot.root P) ^ head.val :=
            congrArg (fun x : AdjoinRoot P => x * (AdjoinRoot.root P) ^ head.val)
              (map_mul (AdjoinRoot.of P) a b).symm
  exact hcalc

end
end HayesCharacters.BridgeHelpers

#print axioms HayesCharacters.BridgeHelpers.unitSingleton_branchMatrix_det_isUnit
#print axioms HayesCharacters.BridgeHelpers.iterWild_smulTower_step_eq
