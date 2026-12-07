/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Polynomial

namespace HayesCharacters
noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K
abbrev Residue (M : Poly K) := Poly K ⧸ Ideal.span {M}
abbrev DirichletChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ) ℂ
abbrev HayesChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ × K) ℂ

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

def reprCount (n : ℕ) (F : Poly K) : ℕ := by
  classical
  exact ((primes K (n - 1)).filter (fun P => Irreducible (F - P))).card

def FactorAtMost (k : ℕ) (Q : Poly K) : Prop :=
  ∃ fs : List (Poly K), fs.length ≤ k ∧
    (∀ P ∈ fs, P.Monic ∧ Irreducible P) ∧ fs.prod = Q

def ChenConclusion (n₀ : ℕ) : Prop :=
  ∀ F : Poly K, F.Monic → n₀ ≤ F.natDegree →
    ∃ P : Poly K, P.Monic ∧ Irreducible P ∧ P.natDegree + 1 = F.natDegree ∧
      FactorAtMost K 2 (F - P)

def nextCoeff (P : Poly K) : K :=
  if P.natDegree = 0 then 0 else P.coeff (P.natDegree - 1)

def hayesValue {M : Poly K} (χ : HayesChar K M) (A : Poly K) : ℂ := by
  classical
  let a := Ideal.Quotient.mk (Ideal.span {M}) A
  exact if h : IsUnit a then χ (Additive.ofMul h.unit, nextCoeff K A) else 0

def dirichletLCoeff {M : Poly K} (χ : HayesChar K M) (n : ℕ) : ℂ :=
  ∑ A ∈ monics K n, hayesValue K χ A

def inverseRootPolynomial (roots : List ℂ) : Polynomial ℂ :=
  (roots.map (fun α => (1 : Polynomial ℂ) - C α * X)).prod

/-- Weil for the characters with at most one leading-coefficient twist.
Inverse roots of absolute value one include missing Euler factors. -/
def WeilDirichletFqT : Prop :=
  ∀ (M : Poly K), M.Monic → ∀ χ : HayesChar K M, χ ≠ 1 →
    ∃ roots : List ℂ, roots.length ≤ M.natDegree ∧
      (∀ α ∈ roots, ‖α‖ = Real.sqrt (Fintype.card K) ∨ ‖α‖ = 1) ∧
      ∀ n, (inverseRootPolynomial roots).coeff n = dirichletLCoeff K χ n

def TheoremA : Prop :=
  3 ≤ Fintype.card K → WeilDirichletFqT K →
    ChenConclusion K ((Fintype.card K)^3000000000)

def InClass (k : ℕ) (A F : Poly K) : Prop := X ^ k ∣ (F - A)

def DeepDensity (bound : ℕ) : Prop := by
  classical
  exact
  ∀ n k : ℕ, 7 ≤ n → k ≤ n → bound * n^2 ≤ (Fintype.card K)^(n-k) →
  ∀ A : Poly K,
    let good := ((monics K n).filter (fun F => InClass K k A F ∧
      (3 / 32 : ℝ) * (Fintype.card K : ℝ)^(n-1) / ((n-1 : ℕ) * (n : ℝ))
        ≤ (reprCount K n F : ℝ))).card
    let H := (8 : ℝ) * (2 : ℝ)^((3 / 2 : ℝ)) * Real.exp (9 / 2)
    (3 / 8192 : ℝ)^3 / H^2 * (Fintype.card K : ℝ)^(n-k) ≤ (good : ℝ)

def WE : Prop :=
  ∀ n k : ℕ, 7 ≤ n → k ≤ n → 27 * n^2 ≤ 3^(n-k) →
    ∀ A : Poly K, ∃ F ∈ monics K n, InClass K k A F ∧ 0 < reprCount K n F

def TheoremB : Prop :=
  3 ≤ Fintype.card K → WeilDirichletFqT K →
    DeepDensity K ((Fintype.card K)^16) ∧
      (Fintype.card K = 3 → WE K ∧ DeepDensity K 27)

def atResidue {M : Poly K} (χ : DirichletChar K M) (a : Residue K M) : ℂ := by
  classical
  exact if h : IsUnit a then χ (Additive.ofMul h.unit) else 0

def toHayes {M : Poly K} (χ : DirichletChar K M) : HayesChar K M where
  toFun a := χ a.1
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' a b := χ.map_add_eq_mul a.1 b.1

def jacobi {M : Poly K} [Fintype (Residue K M)] (χ ψ : DirichletChar K M) : ℂ :=
  ∑ a : Residue K M, atResidue K χ a * atResidue K ψ (1 - a)

def RootsKnown {M : Poly K} (roots : DirichletChar K M → List ℂ) : Prop :=
  ∀ χ : DirichletChar K M, χ ≠ 1 → ∀ j,
    (inverseRootPolynomial (roots χ)).coeff j = dirichletLCoeff K (toHayes K χ) j

def powerSum {M : Poly K} (roots : DirichletChar K M → List ℂ)
    (χ : DirichletChar K M) (j : ℕ) : ℂ := by
  classical
  exact if χ = 1 then (Fintype.card K : ℂ)^j else -∑ α ∈ (roots χ).toFinset,
    ((roots χ).count α : ℂ) * α^j

def spectralPrime {M : Poly K} (roots : DirichletChar K M → List ℂ)
    (χ : DirichletChar K M) (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℂ) *
    star (powerSum K roots (χ^d) (j/d))

def spectralTerm {M : Poly K} [Fintype (Residue K M)]
    (roots : DirichletChar K M → List ℂ) (n : ℕ) (F : Poly K)
    (χ ψ : DirichletChar K M) : ℂ :=
  spectralPrime K roots χ (n-1) * spectralPrime K roots ψ n *
    atResidue K (χ * ψ) (Ideal.Quotient.mk (Ideal.span {M}) F) * jacobi K χ ψ

def spectralMain {M : Poly K} [Fintype (Residue K M)]
    (roots : DirichletChar K M → List ℂ) (n : ℕ) (F : Poly K) : ℝ :=
  (spectralTerm K roots n F 1 1).re

def spectralLoss {M : Poly K} [Fintype (Residue K M)] [Fintype (DirichletChar K M)]
    (roots : DirichletChar K M → List ℂ) (n : ℕ) (F : Poly K) : ℝ := by
  classical
  exact -(∑ χ : DirichletChar K M, ∑ ψ : DirichletChar K M,
    if χ = 1 ∧ ψ = 1 then 0 else spectralTerm K roots n F χ ψ).re

def TheoremC : Prop :=
  ∀ (M : Poly K) [Fintype (Residue K M)] [Fintype (DirichletChar K M)]
    (roots : DirichletChar K M → List ℂ), RootsKnown K roots →
    ∀ n : ℕ, 2 ≤ n → M.Monic → Irreducible M → M.natDegree = n+1 →
    ∀ F : Poly K, F.Monic → F.natDegree = n →
      let H := (Fintype.card K : ℝ)^(n+1) - 1
      ((n : ℝ) * ((n-1 : ℕ) : ℝ) * H^2 * (reprCount K n F : ℝ) =
        spectralMain K roots n F - spectralLoss K roots n F) ∧
      (0 < reprCount K n F ↔ spectralLoss K roots n F < spectralMain K roots n F)

def BarrierConclusion : Prop :=
  ∃ w : Poly K → ℕ,
    (∀ P, P.Monic ∧ Irreducible P → w P ∈ ({0, 1, 2} : Finset ℕ)) ∧
    (∀ P, ¬ (P.Monic ∧ Irreducible P) → w P = 0) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ (M : Poly K), M.Monic → ∀ χ : HayesChar K M,
      ‖∑ P ∈ primes K j, ((j : ℂ) * ((w P : ℂ) - 1)) * hayesValue K χ P‖ ≤
        8 * (1 + M.natDegree : ℝ) * Real.sqrt (Real.log (2 * Fintype.card K)) *
          (Real.sqrt (Fintype.card K))^j) ∧
    (∀ j : ℕ, 1 ≤ j →
      let n := 2 * 32^j
      ∃ F ∈ monics K n,
      ∀ P ∈ primes K (n-1), Irreducible (F-P) → w P * w (F-P) = 0)

def TheoremD : Prop := 3 ≤ Fintype.card K → BarrierConclusion K

/-- Extract the sign criterion from the exact real identity. -/
theorem sign_criterion {r : ℕ} {factor main loss : ℝ} (hf : 0 < factor)
    (h : factor * (r : ℝ) = main - loss) :
    0 < r ↔ loss < main := by
  have he : loss < main ↔ 0 < main - loss := sub_pos.symm
  rw [he, ← h, mul_pos_iff_of_pos_left hf]
  exact_mod_cast Iff.rfl

/-- Reflection modifies both endpoints and erases their product. -/
theorem erased_pair (keep : Bool) :
    (if keep then 2 else 0) * (if keep then 0 else 2) = (0 : ℕ) := by
  cases keep <;> decide

/-- The exact Jacobi scaling step, with multiplicativity isolated at zero. -/
theorem jacobi_scaling {E : Type*} [Field E] [Fintype E]
    (χ ψ : E → ℂ) (hχ : ∀ x y, χ (x*y) = χ x * χ y)
    (hψ : ∀ x y, ψ (x*y) = ψ x * ψ y) (f : E) (hf : f ≠ 0) :
    (∑ x : E, χ x * ψ (f-x)) =
      (χ f * ψ f) * ∑ u : E, χ u * ψ (1-u) := by
  classical
  let e : E ≃ E :=
    { toFun := fun x => f * x
      invFun := fun x => f⁻¹ * x
      left_inv := by intro x; simp [hf]
      right_inv := by intro x; simp [hf] }
  calc
    _ = ∑ u : E, χ (f*u) * ψ (f - f*u) := by
      symm
      exact Equiv.sum_comp e (fun x => χ x * ψ (f-x))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [show f - f*u = f*(1-u) by ring, hχ, hψ]
      ring

/-- The sign choice preserves the unweighted number of endpoints. -/
theorem edge_mass (keep : Bool) :
    (if keep then 2 else 0) + (if keep then 0 else 2) = (2 : ℕ) := by
  cases keep <;> decide

/-- The numerator of the exact character expansion after finite Fourier inversion. -/
theorem fourier_convolution {E I : Type*} [Field E] [Fintype E] [Fintype I]
    (χ : I → E → ℂ) (hχ : ∀ i x y, χ i (x*y) = χ i x * χ i y)
    (a b : I → ℂ) (A B : E → ℂ) (H : ℂ)
    (hA : ∀ x, H * A x = ∑ i : I, a i * χ i x)
    (hB : ∀ x, H * B x = ∑ i : I, b i * χ i x) (f : E) (hf : f ≠ 0) :
    H^2 * (∑ x : E, A x * B (f-x)) =
      ∑ i : I, ∑ j : I, (a i * b j * (χ i f * χ j f)) *
        ∑ u : E, χ i u * χ j (1-u) := by
  classical
  calc
    _ = ∑ x : E, (H * A x) * (H * B (f-x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : E, ∑ i : I, ∑ j : I,
        (a i * b j) * (χ i x * χ j (f-x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hA, hB, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, jacobi_scaling (χ i) (χ j) (hχ i) (hχ j) f hf]
      ring

/-- Fourier inversion follows from character orthogonality on the full dual. -/
theorem inversion_of_orthogonality {E I : Type*} [Fintype E] [Fintype I]
    (χ : I → E → ℂ) (H : ℂ)
    [DecidableEq E] (h : ∀ x y, (∑ i : I, star (χ i y) * χ i x) = if x = y then H else 0)
    (A : E → ℂ) (x : E) :
    H * A x = ∑ i : I, (∑ y : E, A y * star (χ i y)) * χ i x := by
  classical
  symm
  calc
    _ = ∑ i : I, ∑ y : E, A y * (star (χ i y) * χ i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y : E, A y * ∑ i : I, star (χ i y) * χ i x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = _ := by
      simp only [h, mul_ite, mul_zero]
      simp [Finset.sum_ite_eq, mul_comm]

/-- Exact orthogonality for the full dual over a finite abelian group. -/
theorem dual_orthogonality {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ χ : AddChar G ℂ, χ (x-y)) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  simp [AddChar.sum_apply_eq_ite, sub_eq_zero]

/-- Möbius cancellation for a family with multiplicatively indexed twists. -/
theorem twisted_moebius {R : Type*} [NonAssocRing R] (B T : ℕ → ℕ → R)
    (hT : ∀ j > 0, ∀ t : ℕ, T j t = ∑ d ∈ j.divisors, B d (t * (j / d)))
    (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius a.1 : R) * T a.2 a.1) =
      B n 1 := by
  let f := fun d => B d (n / d)
  let g := fun d => T d (n / d)
  have hdiv : ∀ d j : ℕ, d ∣ j → j ∣ n → (n / j) * (j / d) = n / d := by
    intro d j hd hj
    have eq₁ : j / d * d = j := Nat.div_mul_cancel hd
    have eq₂ : n / j * j = n := Nat.div_mul_cancel hj
    have hdₙ : d ∣ n := hd.trans hj
    have eq₃ : n / d * d = n := Nat.div_mul_cancel hdₙ
    have dp : 0 < d := by
      rcases hdₙ with ⟨k, hk⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hk
      omega
    exact Nat.eq_of_mul_eq_mul_right dp (by rw [Nat.mul_assoc, eq₁, eq₂, eq₃])
  have hsum : ∀ j > 0, j ∈ ({d : ℕ | d ∣ n} : Set ℕ) →
      (∑ d ∈ j.divisors, f d) = g j := by
    intro j hj h
    rw [show g j = T j (n/j) by rfl, hT j hj]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hdiv d j (Nat.mem_divisors.mp hd).1 h]
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    ({d : ℕ | d ∣ n} : Set ℕ) (fun _ _ hh hj => hh.trans hj)).mp hsum n hn (dvd_refl n)
  rw [show f n = B n 1 by simp [f, Nat.div_self hn]] at hi
  rw [← hi]
  apply Finset.sum_congr rfl
  intro a ha
  have he := (Nat.mem_divisorsAntidiagonal.mp ha).1
  have hpos : 0 < a.2 := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at he
    omega
  rw [show g a.2 = T a.2 (n / a.2) by rfl, ← he, Nat.mul_div_cancel _ hpos]

end
end HayesCharacters

#print axioms HayesCharacters.sign_criterion
#print axioms HayesCharacters.erased_pair
#print axioms HayesCharacters.jacobi_scaling
#print axioms HayesCharacters.edge_mass
#print axioms HayesCharacters.fourier_convolution
#print axioms HayesCharacters.inversion_of_orthogonality
#print axioms HayesCharacters.dual_orthogonality
#print axioms HayesCharacters.twisted_moebius
