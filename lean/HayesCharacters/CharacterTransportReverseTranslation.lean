/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesCharacters.CharacterTransportTranslate

@[expose] public section

open Polynomial
namespace HayesCharacters.CharacterTransportTranslate
noncomputable section

variable {K S : Type*} [Field K] [CommRing S]

/-- Homogeneous evaluation allows the denominator to be a unit in a truncated ring. -/
theorem eval_reflect_translate (a : K) (i : K →+* S) (u y s : S)
    (hys : y * s = u) (hs : s = 1 + i a * u)
    (n : ℕ) (P : K[X]) (hP : P.natDegree ≤ n) :
    eval₂ i u ((translate a P).reflect n) =
      s ^ n * eval₂ i y (P.reflect n) := by
  refine Polynomial.induction_with_natDegree_le
    (fun P => eval₂ i u ((translate a P).reflect n) =
      s ^ n * eval₂ i y (P.reflect n)) n ?_ ?_ ?_ P hP
  · simp [reflect_zero]
  · intro m c _ hm
    have htranslate : translate a (C c * X ^ m) = C c * (X + C a) ^ m := by
      simp [translate]
    have hdegree : ((X + C a : K[X]) ^ m).natDegree ≤ m := by
      simp [natDegree_pow]
    have hdegree' : (C c * (X + C a : K[X]) ^ m).natDegree ≤ m :=
      natDegree_mul_le.trans (by simpa using hdegree)
    have hlin : (X + C a : K[X]).reflect 1 = 1 + C a * X := by
      rw [reflect_add, reflect_one_X, reflect_C, pow_one]
    have hpowers (j : ℕ) :
        ((X + C a : K[X]) ^ j).reflect j = (1 + C a * X) ^ j := by
      induction j with
      | zero => simp [reflect_one]
      | succ j ih =>
        rw [pow_succ, reflect_mul _ _ (by simp [natDegree_pow]) (by simp), ih, hlin, pow_succ]
    have hreflect :
        (C c * (X + C a : K[X]) ^ m).reflect n =
          X ^ (n - m) * (C c * (1 + C a * X) ^ m) := by
      calc
        _ = (reflect (n - m + m) (1 * (C c * (X + C a : K[X]) ^ m))) := by
          rw [Nat.sub_add_cancel hm, one_mul]
        _ = _ := by
          rw [reflect_mul _ _ (by simp) hdegree', reflect_one, reflect_C_mul, hpowers]
    rw [htranslate, hreflect, reflect_C_mul_X_pow, revAt_le hm]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one]
    rw [← hs, ← hys, mul_pow]
    have hsn : s ^ n = s ^ (n - m) * s ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hsn]
    ring
  · intro Q R _ _ hQ hR
    rw [translate_add, reflect_add, reflect_add, eval₂_add, eval₂_add, hQ, hR, mul_add]

theorem eval_reverse_translate (a : K) (i : K →+* S) (u y s : S)
    (hys : y * s = u) (hs : s = 1 + i a * u) (P : K[X]) :
    eval₂ i u (translate a P).reverse =
      s ^ P.natDegree * eval₂ i y P.reverse := by
  simpa only [reverse, translate_natDegree] using
    eval_reflect_translate a i u y s hys hs P.natDegree P le_rfl

#print axioms eval_reverse_translate
end
end HayesCharacters.CharacterTransportTranslate
