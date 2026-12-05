module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengkun Zhu, Chuanzhong Li, Yang Chen,
   "Painlev\'e V for a Jacobi unitary ensemble with random singularities", arXiv:2103.07816
   (v1), https://arxiv.org/abs/2103.07816. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07816.LadderOperators

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sound Compatibility Identities and Parameter Derivatives (`arXiv:2103.07816v1`)

This module proves all mathematically sound identities in Section 3 of `arXiv:2103.07816v1` on
the regular domain `1 < |k|, 0 < α`, inside `namespace Papers.«arxiv-2103.07816»`:

## Main declarations

* `s1_b_add`, `s1_r_add`: the two `(S_1)` residue identities (`main.tex:210-211`).
* `s2_b_sub`, `s2_r_sub`, `s2_compat`, `s2_compat_aux`: Eqs. `\eqref{s2-1}`--`\eqref{s2-3}` and
  `main.tex:231`.
* `zhu_2_23`: the telescoped identity `\eqref{zhu2.23}` (`main.tex:256`).
* `s2prime_b_sq`, `s2prime_r_sq`, `s2prime_k_pole_three`: the sound `(S_2')` identities
  `\eqref{s3-1}`/`\eqref{s3'-1}`, `\eqref{s3-2}`/`\eqref{s3'-2}`, and the true `(z^2 - k^2)^{-3}`
  residue relation replacing the paper's corrupted `\eqref{s3-7}`/`\eqref{s3'-7}`.
* `hasDerivAt_normSq_singularJacobi`, `hasDerivAt_log_normSq_singularJacobi`,
  `hasDerivAt_monicRecBeta_singularJacobi`, `tderiv_monicRecBeta_eq`: logarithmic and differential
  equations for `h_n(t)` and `β_n(t)` (`main.tex:303, 308, 313`, Eq. `\eqref{3.2}`).
* `hasDerivAt_subCoeffTwo`, `recurrence_div_normSq_eq`, `tderiv_subCoeffTwo_eq`: Eqs.
  `\eqref{3.3}`, `\eqref{3.4}`, and `\eqref{3.5}` (`main.tex:319, 325, 331`).

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* `(S_1)` equations (`main.tex:210-211`).
* `(S_2)` equations `\eqref{s2-1}`--`\eqref{s2-3}` (`main.tex:217-219, 231`) and `\eqref{zhu2.23}`
  (`main.tex:256`).
* `(S_2')` sound equations `\eqref{s3-1}`/`\eqref{s3'-1}` and `\eqref{s3-2}`/`\eqref{s3'-2}`
  (`main.tex:263-264, 273-274`).
* Parameter derivatives wrt `t`: `\eqref{3.2}`--`\eqref{3.5}` (`main.tex:303-331`).
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial Topology

namespace Papers.arxiv_2103_07816

private lemma poly_eq_zero_of_large_eval_sq (k : ℝ) (Q : ℝ[X])
    (hQ : ∀ z : ℝ, max 1 |k| < z → Q.eval (z ^ 2) = 0) : Q = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
  have hinf : (Set.Ioi (max 1 |k| ^ 2 + 1)).Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hmem : max M (max 1 |k| ^ 2 + 1) + 1 ∈ Set.Ioi (max 1 |k| ^ 2 + 1) := by
      simp only [Set.mem_Ioi]
      linarith [le_max_right M (max 1 |k| ^ 2 + 1)]
    linarith [hM hmem, le_max_left M (max 1 |k| ^ 2 + 1)]
  refine hinf.mono fun u hu ↦ ?_
  have hu_pos : 0 < u := lt_trans (by positivity) hu
  set z : ℝ := Real.sqrt u
  have hz_sq : z ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hmax : max 1 |k| < z := by
    have h1 : (max 1 |k|) ^ 2 < z ^ 2 := by
      have hm_nn : 0 ≤ max 1 |k| := le_trans zero_le_one (le_max_left 1 |k|)
      nlinarith [Set.mem_Ioi.mp hu]
    nlinarith [Real.sqrt_nonneg u, le_trans zero_le_one (le_max_left (1 : ℝ) |k|)]
  simpa [Polynomial.IsRoot, hz_sq] using hQ z hmax

private lemma mem_diff_of_max_lt {k z : ℝ} (hz : max 1 |k| < z) :
    z ≠ 0 ∧ 1 - z ^ 2 ≠ 0 ∧ z ^ 2 - k ^ 2 ≠ 0 ∧ z ∈ Set.univ \ {-1, 1, -k, k} := by
  have hz1 : 1 < z := lt_of_le_of_lt (le_max_left 1 |k|) hz
  have hzk : |k| < z := lt_of_le_of_lt (le_max_right 1 |k|) hz
  have hz0 : z ≠ 0 := by linarith
  have h1z : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hzk2 : z ^ 2 - k ^ 2 ≠ 0 := by
    have habs : |k| ^ 2 < z ^ 2 := by nlinarith [abs_nonneg k]
    rw [sq_abs] at habs
    linarith
  refine ⟨hz0, h1z, hzk2, Set.mem_univ z, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro h0
    have h1 : |z| = |-k| := congrArg abs h0
    rw [abs_neg, abs_of_pos (by linarith)] at h1
    linarith
  · intro h0
    have h1 : |z| = |k| := congrArg abs h0
    rw [abs_of_pos (by linarith)] at h1
    linarith

/-! ### `(S_1)` and `(S_2)` consequences (`main.tex:210-256`) -/

private lemma s1_poly_zero {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.C (auxB k α t P h (n + 1) + auxB k α t P h n - (auxA k α t P h n - 2 * α)) *
        (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 +
      Polynomial.C (auxB k α t P h (n + 1) + auxB k α t P h n - (auxA k α t P h n - 2 * α)) *
        ((1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2))) +
      Polynomial.C (auxLittleR k α t P h (n + 1) + auxLittleR k α t P h n -
        (k ^ 2 * auxR k α t P h n + 2 * t)) * (1 - Polynomial.X) = 0 := by
  set b1 := auxB k α t P h (n + 1)
  set b0 := auxB k α t P h n
  set a0 := auxA k α t P h n
  set r1 := auxLittleR k α t P h (n + 1)
  set r0 := auxLittleR k α t P h n
  set R0 := auxR k α t P h n
  refine poly_eq_zero_of_large_eval_sq k _ fun z hz ↦ ?_
  obtain ⟨hz0, hz1, hzk, hz_mem⟩ := mem_diff_of_max_lt hz
  have hO_oo :
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t) P h :=
    (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hs1 := (hasLadderIBP_singularJacobi hk hα t).compatibility_s1 hO_oo n hz_mem
  rw [monicRecAlpha_Ioo_eq_zero hO n, sub_zero,
    chenIsmailB_eq hk hα t hO (n + 1) hz_mem,
    chenIsmailB_eq hk hα t hO n hz_mem,
    chenIsmailA_eq hk hα t hO n hz_mem,
    singularJacobiPotDeriv_apply] at hs1
  have hs1' :
      ((1 - z ^ 2) * (z ^ 2 - k ^ 2) ^ 2) *
        ((z * b1 / (1 - z ^ 2) + z * (b1 - ((n + 1 : ℕ) : ℝ)) / (z ^ 2 - k ^ 2) +
          z * r1 / (z ^ 2 - k ^ 2) ^ 2) +
         (z * b0 / (1 - z ^ 2) + z * (b0 - (n : ℝ)) / (z ^ 2 - k ^ 2) +
          z * r0 / (z ^ 2 - k ^ 2) ^ 2) -
         (z * (a0 / (1 - z ^ 2) + (a0 - 2 * (n : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
          k ^ 2 * R0 / (z ^ 2 - k ^ 2) ^ 2) -
          (2 * α * z / (1 - z ^ 2) - 2 * t * z / (z ^ 2 - k ^ 2) ^ 2))) = 0 := by
    have h0 :
        (z * b1 / (1 - z ^ 2) + z * (b1 - ((n + 1 : ℕ) : ℝ)) / (z ^ 2 - k ^ 2) +
          z * r1 / (z ^ 2 - k ^ 2) ^ 2) +
         (z * b0 / (1 - z ^ 2) + z * (b0 - (n : ℝ)) / (z ^ 2 - k ^ 2) +
          z * r0 / (z ^ 2 - k ^ 2) ^ 2) -
         (z * (a0 / (1 - z ^ 2) + (a0 - 2 * (n : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
          k ^ 2 * R0 / (z ^ 2 - k ^ 2) ^ 2) -
          (2 * α * z / (1 - z ^ 2) - 2 * t * z / (z ^ 2 - k ^ 2) ^ 2)) = 0 :=
      sub_eq_zero.mpr hs1
    rw [h0, mul_zero]
  have hpoly :
      z * (Polynomial.C (b1 + b0 - (a0 - 2 * α)) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 +
          Polynomial.C (b1 + b0 - (a0 - 2 * α)) *
            ((1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2))) +
          Polynomial.C (r1 + r0 - (k ^ 2 * R0 + 2 * t)) * (1 - Polynomial.X)).eval (z ^ 2) = 0 := by
    rw [← hs1']
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    field_simp [hz1, hzk]
    ring
  exact (mul_eq_zero.mp hpoly).resolve_left hz0

/-- First `(S_1)` identity (`main.tex:210`): `b_{n+1} + b_n = a_n - 2α`. -/
theorem s1_b_add {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxB k α t P h (n + 1) + auxB k α t P h n = auxA k α t P h n - 2 * α := by
  have hQ := congrArg (Polynomial.eval 1) (s1_poly_zero hk hα t hO n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    sub_self, zero_mul, mul_zero, add_zero] at hQ
  have hk1 : (1 - k ^ 2) ^ 2 ≠ 0 := by
    have hk_gt : (1 : ℝ) < k ^ 2 := by
      have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
      simpa [sq_abs] using habs
    exact pow_ne_zero 2 (by linarith)
  have hfac := (mul_eq_zero.mp hQ).resolve_right hk1
  linarith

/-- Second `(S_1)` identity (`main.tex:211`): `r_{n+1} + r_n = k^2 R_n + 2t`. -/
theorem s1_r_add {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxLittleR k α t P h (n + 1) + auxLittleR k α t P h n = k ^ 2 * auxR k α t P h n + 2 * t := by
  have hQ := congrArg (Polynomial.eval (k ^ 2)) (s1_poly_zero hk hα t hO n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at hQ
  have hk1 : 1 - k ^ 2 ≠ 0 := by
    have hk_gt : (1 : ℝ) < k ^ 2 := by
      have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
      simpa [sq_abs] using habs
    linarith
  have hfac := (mul_eq_zero.mp hQ).resolve_right hk1
  linarith

private lemma s2_poly_zero {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 +
      Polynomial.X * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 *
        Polynomial.C (auxB k α t P h (n + 1) - auxB k α t P h n) +
      Polynomial.X * (1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2)) *
        Polynomial.C (auxB k α t P h (n + 1) - auxB k α t P h n - 1) +
      Polynomial.X * (1 - Polynomial.X) *
        Polynomial.C (auxLittleR k α t P h (n + 1) - auxLittleR k α t P h n) -
      (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 *
        Polynomial.C (Polynomial.monicRecBeta h (n + 1) * auxA k α t P h (n + 1) -
          Polynomial.monicRecBeta h n * auxA k α t P h (n - 1)) -
      (1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2)) *
        Polynomial.C (Polynomial.monicRecBeta h (n + 1) *
            (auxA k α t P h (n + 1) - 2 * (n : ℝ) - 2 * α - 3) -
          Polynomial.monicRecBeta h n *
            (auxA k α t P h (n - 1) - 2 * ((n - 1 : ℕ) : ℝ) - 2 * α - 1)) -
      (1 - Polynomial.X) *
        Polynomial.C (k ^ 2 * (Polynomial.monicRecBeta h (n + 1) * auxR k α t P h (n + 1) -
          Polynomial.monicRecBeta h n * auxR k α t P h (n - 1))) = 0 := by
  refine poly_eq_zero_of_large_eval_sq k _ fun z hz ↦ ?_
  obtain ⟨_, hz1, hzk, hz_mem⟩ := mem_diff_of_max_lt hz
  have hO_oo :
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t) P h :=
    (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hs2 := (hasLadderIBP_singularJacobi hk hα t).compatibility_s2 hO_oo n hz_mem
  rw [monicRecAlpha_Ioo_eq_zero hO n, sub_zero,
    chenIsmailB_eq hk hα t hO (n + 1) hz_mem,
    chenIsmailB_eq hk hα t hO n hz_mem,
    chenIsmailA_eq hk hα t hO (n + 1) hz_mem,
    chenIsmailA_eq hk hα t hO (n - 1) hz_mem] at hs2
  have hs2' : ((1 - z ^ 2) * (z ^ 2 - k ^ 2) ^ 2) *
      (1 + z * ((z * auxB k α t P h (n + 1) / (1 - z ^ 2) +
          z * (auxB k α t P h (n + 1) - ((n + 1 : ℕ) : ℝ)) / (z ^ 2 - k ^ 2) +
          z * auxLittleR k α t P h (n + 1) / (z ^ 2 - k ^ 2) ^ 2) -
        (z * auxB k α t P h n / (1 - z ^ 2) +
          z * (auxB k α t P h n - (n : ℝ)) / (z ^ 2 - k ^ 2) +
          z * auxLittleR k α t P h n / (z ^ 2 - k ^ 2) ^ 2)) -
        (Polynomial.monicRecBeta h (n + 1) *
            (auxA k α t P h (n + 1) / (1 - z ^ 2) +
              (auxA k α t P h (n + 1) - 2 * ((n + 1 : ℕ) : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
              k ^ 2 * auxR k α t P h (n + 1) / (z ^ 2 - k ^ 2) ^ 2) -
          Polynomial.monicRecBeta h n *
            (auxA k α t P h (n - 1) / (1 - z ^ 2) +
              (auxA k α t P h (n - 1) - 2 * ((n - 1 : ℕ) : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
              k ^ 2 * auxR k α t P h (n - 1) / (z ^ 2 - k ^ 2) ^ 2))) = 0 := by
    rw [sub_eq_zero.mpr hs2, mul_zero]
  rw [← hs2']
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  field_simp [hz1, hzk]
  ring

/-- First `(S_2)` identity (`main.tex:217`, Eq. `\eqref{s2-1}`):
`b_{n+1} - b_n = β_{n+1} a_{n+1} - β_n a_{n-1}`. -/
theorem s2_b_sub {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxB k α t P h (n + 1) - auxB k α t P h n =
      Polynomial.monicRecBeta h (n + 1) * auxA k α t P h (n + 1) -
        Polynomial.monicRecBeta h n * auxA k α t P h (n - 1) := by
  have hQ := congrArg (Polynomial.eval 1) (s2_poly_zero hk hα t hO n)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    sub_self, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero] at hQ
  have hk1 : (1 - k ^ 2) ^ 2 ≠ 0 := by
    have hk_gt : (1 : ℝ) < k ^ 2 := by
      have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
      simpa [sq_abs] using habs
    exact pow_ne_zero 2 (by linarith)
  have hfac :
      auxB k α t P h (n + 1) - auxB k α t P h n -
          (Polynomial.monicRecBeta h (n + 1) * auxA k α t P h (n + 1) -
            Polynomial.monicRecBeta h n * auxA k α t P h (n - 1)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hk1
    linarith
  linarith

/-- Second `(S_2)` identity (`main.tex:218`, Eq. `\eqref{s2-2}`):
`r_{n+1} - r_n = β_{n+1} R_{n+1} - β_n R_{n-1}`. -/
theorem s2_r_sub {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxLittleR k α t P h (n + 1) - auxLittleR k α t P h n =
      Polynomial.monicRecBeta h (n + 1) * auxR k α t P h (n + 1) -
        Polynomial.monicRecBeta h n * auxR k α t P h (n - 1) := by
  have hQ := congrArg (Polynomial.eval (k ^ 2)) (s2_poly_zero hk hα t hO n)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add,
    sub_zero] at hQ
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hne : k ^ 2 * (1 - k ^ 2) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hfac :
      auxLittleR k α t P h (n + 1) - auxLittleR k α t P h n -
          (Polynomial.monicRecBeta h (n + 1) * auxR k α t P h (n + 1) -
            Polynomial.monicRecBeta h n * auxR k α t P h (n - 1)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hne
    linarith
  linarith

/-- Third `(S_2)` identity (`main.tex:219`, Eq. `\eqref{s2-3}`):
`r_{n+1} - r_n + (k^2 - 1)(b_{n+1} - b_n) - k^2 = β_n(2n + 2α - 1) - β_{n+1}(2n + 2α + 3)`. -/
theorem s2_compat {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxLittleR k α t P h (n + 1) - auxLittleR k α t P h n +
        (k ^ 2 - 1) * (auxB k α t P h (n + 1) - auxB k α t P h n) - k ^ 2 =
      Polynomial.monicRecBeta h n * (2 * (n : ℝ) + 2 * α - 1) -
        Polynomial.monicRecBeta h (n + 1) * (2 * (n : ℝ) + 2 * α + 3) := by
  have hQ := congrArg (Polynomial.eval 0) (s2_poly_zero hk hα t hO n)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    zero_sub, sub_zero, one_mul, zero_mul] at hQ
  have hb := s2_b_sub hk hα t hO n
  have hr := s2_r_sub hk hα t hO n
  have hbeta_c :
      Polynomial.monicRecBeta h n * (2 * ((n - 1 : ℕ) : ℝ) + 2 * α + 1) =
        Polynomial.monicRecBeta h n * (2 * (n : ℝ) + 2 * α - 1) := by
    cases n with
    | zero => simp
    | succ m => push_cast; ring
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hk2 : k ^ 2 ≠ 0 := by linarith
  have hcomb :
      k ^ 2 * ((auxLittleR k α t P h (n + 1) - auxLittleR k α t P h n +
          (k ^ 2 - 1) * (auxB k α t P h (n + 1) - auxB k α t P h n) - k ^ 2) -
        (Polynomial.monicRecBeta h n * (2 * (n : ℝ) + 2 * α - 1) -
          Polynomial.monicRecBeta h (n + 1) * (2 * (n : ℝ) + 2 * α + 3))) = 0 := by
    linear_combination -hQ + (k ^ 4 - k ^ 2) * hb + k ^ 2 * hr + k ^ 2 * hbeta_c
  linarith [(mul_eq_zero.mp hcomb).resolve_left hk2]

/-- Sound intermediate form of Eq. `\eqref{s2-3}` (`main.tex:231`):
`(k^2 - 1)(b_{n+1} - b_n) = β_n(R_{n-1} + 2n + 2α - 1) - β_{n+1}(R_{n+1} + 2n + 2α + 3) + k^2`. -/
theorem s2_compat_aux {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (k ^ 2 - 1) * (auxB k α t P h (n + 1) - auxB k α t P h n) =
      Polynomial.monicRecBeta h n * (auxR k α t P h (n - 1) + 2 * (n : ℝ) + 2 * α - 1) -
        Polynomial.monicRecBeta h (n + 1) * (auxR k α t P h (n + 1) + 2 * (n : ℝ) + 2 * α + 3) +
        k ^ 2 := by
  have hr := s2_r_sub hk hα t hO n
  have hc := s2_compat hk hα t hO n
  linarith

/-- Telescoped identity `\eqref{zhu2.23}` (`main.tex:256`):
`r_n + (k^2 - 1) b_n - n k^2 = -β_n(2n + 2α + 1) + 2 p(n, t)`. -/
theorem zhu_2_23 {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxLittleR k α t P h n + (k ^ 2 - 1) * auxB k α t P h n - (n : ℝ) * k ^ 2 =
      -Polynomial.monicRecBeta h n * (2 * (n : ℝ) + 2 * α + 1) + 2 * subCoeffTwo P n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hc := s2_compat hk hα t hO m
    have hbeta := monicRecBeta_eq_subCoeffTwo_sub hO m
    push_cast
    linarith

/-! ### Sound `(S_2')` compatibility identities and true pole-3 relation -/

private noncomputable def s2pPolyB (k : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (α t : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (auxB k α t P h n) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 +
    Polynomial.C (auxB k α t P h n - (n : ℝ)) * (1 - Polynomial.X) *
      (Polynomial.X - Polynomial.C (k ^ 2)) +
    Polynomial.C (auxLittleR k α t P h n) * (1 - Polynomial.X)

private noncomputable def s2pPolyV (k α t : ℝ) : ℝ[X] :=
  Polynomial.C (2 * α) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 -
    Polynomial.C (2 * t) * (1 - Polynomial.X)

private noncomputable def s2pPolyA (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.C (auxA k α t P h j) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 +
    Polynomial.C (auxA k α t P h j - 2 * (j : ℝ) - 2 * α - 1) * (1 - Polynomial.X) *
      (Polynomial.X - Polynomial.C (k ^ 2)) +
    Polynomial.C (k ^ 2 * auxR k α t P h j) * (1 - Polynomial.X)

private noncomputable def s2pPoly (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.X * (s2pPolyB k P h α t n) ^ 2 +
    Polynomial.X * s2pPolyV k α t * s2pPolyB k P h α t n +
    (1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 *
      (∑ j ∈ Finset.range n, s2pPolyA k α t P h j) -
    Polynomial.C (Polynomial.monicRecBeta h n) * s2pPolyA k α t P h n *
      s2pPolyA k α t P h (n - 1)

private lemma s2pPoly_zero_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    s2pPoly k α t P h n = 0 := by
  refine poly_eq_zero_of_large_eval_sq k (s2pPoly k α t P h n) fun z hz ↦ ?_
  obtain ⟨_, hz1, hzk, hz_mem⟩ := mem_diff_of_max_lt hz
  have hO_oo :
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t) P h :=
    (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hs2p := (hasLadderIBP_singularJacobi hk hα t).compatibility_s2prime hO_oo n hz_mem
  set D : ℝ := (1 - z ^ 2) * (z ^ 2 - k ^ 2) ^ 2
  have hD : D ≠ 0 := mul_ne_zero hz1 (pow_ne_zero 2 hzk)
  have hB : Polynomial.chenIsmailB (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (singularJacobiKernel k α t) P h n z = z * (s2pPolyB k P h α t n).eval (z ^ 2) / D := by
    rw [chenIsmailB_eq hk hα t hO n hz_mem]
    simp only [s2pPolyB, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hz1, hzk]
  have hV : singularJacobiPotDeriv k α t z = z * (s2pPolyV k α t).eval (z ^ 2) / D := by
    simp only [singularJacobiPotDeriv_apply, s2pPolyV, D, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hz1, hzk]
  have hA : ∀ j, Polynomial.chenIsmailA (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (singularJacobiKernel k α t) P h j z = (s2pPolyA k α t P h j).eval (z ^ 2) / D := by
    intro j
    rw [chenIsmailA_eq hk hα t hO j hz_mem]
    simp only [s2pPolyA, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hz1, hzk]
  have hsum : ∑ j ∈ Finset.range n,
      Polynomial.chenIsmailA (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
        (singularJacobiKernel k α t) P h j z =
      (∑ j ∈ Finset.range n, s2pPolyA k α t P h j).eval (z ^ 2) / D := by
    simp_rw [hA, ← Finset.sum_div, Polynomial.eval_finsetSum]
  rw [hB, hV, hsum, hA n, hA (n - 1)] at hs2p
  have hs2p' : D ^ 2 *
      ((z * (s2pPolyB k P h α t n).eval (z ^ 2) / D) ^ 2 +
        (z * (s2pPolyV k α t).eval (z ^ 2) / D) *
          (z * (s2pPolyB k P h α t n).eval (z ^ 2) / D) +
        (∑ j ∈ Finset.range n, s2pPolyA k α t P h j).eval (z ^ 2) / D -
        Polynomial.monicRecBeta h n * ((s2pPolyA k α t P h n).eval (z ^ 2) / D) *
          ((s2pPolyA k α t P h (n - 1)).eval (z ^ 2) / D)) = 0 := by
    rw [sub_eq_zero.mpr hs2p, mul_zero]
  rw [← hs2p']
  simp only [s2pPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [D]
  field_simp [hz1, hzk]

/-- First `(S_2')` identity (`main.tex:263, 273`, Eqs. `\eqref{s3-1}`/`\eqref{s3'-1}`):
`b_n^2 + 2α b_n = β_n a_n a_{n-1}`. -/
theorem s2prime_b_sq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (auxB k α t P h n) ^ 2 + 2 * α * auxB k α t P h n =
      Polynomial.monicRecBeta h n * auxA k α t P h n * auxA k α t P h (n - 1) := by
  have hQ := congrArg (Polynomial.eval 1) (s2pPoly_zero_eq hk hα t hO n)
  simp only [s2pPoly, s2pPolyB, s2pPolyV, s2pPolyA, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, sub_self, mul_zero, zero_mul, add_zero,
    one_mul] at hQ
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hne : (1 - k ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
  have hfac :
      (auxB k α t P h n) ^ 2 + 2 * α * auxB k α t P h n -
          Polynomial.monicRecBeta h n * auxA k α t P h n * auxA k α t P h (n - 1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hne
    linarith
  linarith

/-- Second `(S_2')` identity (`main.tex:264, 274`, Eqs. `\eqref{s3-2}`/`\eqref{s3'-2}`):
`r_n^2 - 2t r_n = k^2 β_n R_n R_{n-1}`. -/
theorem s2prime_r_sq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (auxLittleR k α t P h n) ^ 2 - 2 * t * auxLittleR k α t P h n =
      k ^ 2 * Polynomial.monicRecBeta h n * auxR k α t P h n * auxR k α t P h (n - 1) := by
  have hQ := congrArg (Polynomial.eval (k ^ 2)) (s2pPoly_zero_eq hk hα t hO n)
  simp only [s2pPoly, s2pPolyB, s2pPolyV, s2pPolyA, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, zero_add, add_zero] at hQ
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hne : k ^ 2 * (1 - k ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  have hfac :
      (auxLittleR k α t P h n) ^ 2 - 2 * t * auxLittleR k α t P h n -
          k ^ 2 * Polynomial.monicRecBeta h n * auxR k α t P h n * auxR k α t P h (n - 1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hne
    linarith
  linarith

/-- True `(z^2 - k^2)^{-3}` residue identity from `(S_2')`, replacing the paper's corrupted
`\eqref{s3-7}`/`\eqref{s3'-7}` (`main.tex:269, 279`):
`r_n^2 - 2t r_n + 2k^2 (b_n - n)(r_n - t) = β_n k^2 (R_n (a_{n-1} - 2(n-1) - 2α - 1) +
R_{n-1} (a_n - 2n - 2α - 1))`. -/
theorem s2prime_k_pole_three {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (auxLittleR k α t P h n) ^ 2 - 2 * t * auxLittleR k α t P h n +
        2 * k ^ 2 * (auxB k α t P h n - (n : ℝ)) * (auxLittleR k α t P h n - t) =
      Polynomial.monicRecBeta h n * k ^ 2 *
        (auxR k α t P h n *
            (auxA k α t P h (n - 1) - 2 * ((n - 1 : ℕ) : ℝ) - 2 * α - 1) +
          auxR k α t P h (n - 1) * (auxA k α t P h n - 2 * (n : ℝ) - 2 * α - 1)) := by
  have hQ := congrArg (fun q : ℝ[X] ↦ (Polynomial.derivative q).eval (k ^ 2))
    (s2pPoly_zero_eq hk hα t hO n)
  have hB_val : (s2pPolyB k P h α t n).eval (k ^ 2) = auxLittleR k α t P h n * (1 - k ^ 2) := by
    simp [s2pPolyB]
  have hV_val : (s2pPolyV k α t).eval (k ^ 2) = -(2 * t) * (1 - k ^ 2) := by
    simp [s2pPolyV]
  have hA_val : ∀ j, (s2pPolyA k α t P h j).eval (k ^ 2) =
      k ^ 2 * auxR k α t P h j * (1 - k ^ 2) := fun j ↦ by
    simp [s2pPolyA]
  have hB_der : (Polynomial.derivative (s2pPolyB k P h α t n)).eval (k ^ 2) =
      (auxB k α t P h n - (n : ℝ)) * (1 - k ^ 2) - auxLittleR k α t P h n := by
    simp [s2pPolyB, Polynomial.derivative_pow]
    ring
  have hV_der : (Polynomial.derivative (s2pPolyV k α t)).eval (k ^ 2) = 2 * t := by
    simp [s2pPolyV, Polynomial.derivative_pow]
  have hA_der : ∀ j, (Polynomial.derivative (s2pPolyA k α t P h j)).eval (k ^ 2) =
      (auxA k α t P h j - 2 * (j : ℝ) - 2 * α - 1) * (1 - k ^ 2) -
        k ^ 2 * auxR k α t P h j := fun j ↦ by
    simp [s2pPolyA, Polynomial.derivative_pow]
    ring
  have hS_der :
      (Polynomial.derivative ((1 - Polynomial.X) * (Polynomial.X - Polynomial.C (k ^ 2)) ^ 2 *
        (∑ j ∈ Finset.range n, s2pPolyA k α t P h j))).eval (k ^ 2) = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  rw [Polynomial.derivative_zero, Polynomial.eval_zero] at hQ
  simp only [s2pPoly, Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.eval_sub, Polynomial.eval_add, hS_der, add_zero] at hQ
  have hd1 :
      (Polynomial.derivative (Polynomial.X * (s2pPolyB k P h α t n) ^ 2)).eval (k ^ 2) =
        ((s2pPolyB k P h α t n).eval (k ^ 2)) ^ 2 +
          2 * k ^ 2 * (s2pPolyB k P h α t n).eval (k ^ 2) *
            (Polynomial.derivative (s2pPolyB k P h α t n)).eval (k ^ 2) := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    ring
  have hd2 :
      (Polynomial.derivative (Polynomial.X * s2pPolyV k α t * s2pPolyB k P h α t n)).eval (k ^ 2) =
        (s2pPolyV k α t).eval (k ^ 2) * (s2pPolyB k P h α t n).eval (k ^ 2) +
          k ^ 2 * (Polynomial.derivative (s2pPolyV k α t)).eval (k ^ 2) *
            (s2pPolyB k P h α t n).eval (k ^ 2) +
          k ^ 2 * (s2pPolyV k α t).eval (k ^ 2) *
            (Polynomial.derivative (s2pPolyB k P h α t n)).eval (k ^ 2) := by
    simp [Polynomial.derivative_mul]
    ring
  have hd3 :
      (Polynomial.derivative (Polynomial.C (Polynomial.monicRecBeta h n) *
          s2pPolyA k α t P h n * s2pPolyA k α t P h (n - 1))).eval (k ^ 2) =
        Polynomial.monicRecBeta h n *
          ((Polynomial.derivative (s2pPolyA k α t P h n)).eval (k ^ 2) *
              (s2pPolyA k α t P h (n - 1)).eval (k ^ 2) +
            (s2pPolyA k α t P h n).eval (k ^ 2) *
              (Polynomial.derivative (s2pPolyA k α t P h (n - 1))).eval (k ^ 2)) := by
    simp [Polynomial.derivative_mul]
    ring
  rw [hd1, hd2, hd3, hB_val, hV_val, hB_der, hV_der,
    hA_val n, hA_val (n - 1), hA_der n, hA_der (n - 1)] at hQ
  have hs2 := s2prime_r_sq hk hα t hO n
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hne : (1 - k ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hcomb :
      (1 - k ^ 2) ^ 2 *
        (((auxLittleR k α t P h n) ^ 2 - 2 * t * auxLittleR k α t P h n +
            2 * k ^ 2 * (auxB k α t P h n - (n : ℝ)) * (auxLittleR k α t P h n - t)) -
          Polynomial.monicRecBeta h n * k ^ 2 *
            (auxR k α t P h n *
                (auxA k α t P h (n - 1) - 2 * ((n - 1 : ℕ) : ℝ) - 2 * α - 1) +
              auxR k α t P h (n - 1) * (auxA k α t P h n - 2 * (n : ℝ) - 2 * α - 1))) = 0 := by
    linear_combination hQ + (2 * k ^ 2 * (1 - k ^ 2)) * hs2
  linarith [(mul_eq_zero.mp hcomb).resolve_left hne]

/-! ### Parameter derivatives with respect to `t` (`main.tex:296-333`, `\eqref{3.2}`--`\eqref{3.5}`)
-/

private lemma isMonicOrthogonalOn_Ioo_eventually {k α : ℝ} {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
        (P t) (h t) :=
  Filter.Eventually.of_forall fun t ↦
    (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) (P t) (h t)).mp (hO t)

private lemma integral_polySq_mul_wDeriv_eq (k α t₀ : ℝ) (Q : ℝ[X]) :
    ∫ y in Ioo (-1 : ℝ) 1,
        (Q.eval y) ^ 2 * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ y) =
      -∫ y in Icc (-1 : ℝ) 1,
        (1 / (y ^ 2 - k ^ 2)) * (Q.eval y) ^ 2 * singularJacobiWeight k α t₀ y := by
  rw [← setIntegral_Icc_eq_Ioo, ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  ring

/-- Derivative of `h_n(t)` with respect to `t` (`main.tex:298`):
`2 t h_n'(t) = -h_n(t) R_n(t)`. -/
theorem hasDerivAt_normSq_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    HasDerivAt (fun t ↦ h t n)
      (-∫ y in Icc (-1 : ℝ) 1,
        (1 / (y ^ 2 - k ^ 2)) * ((P t₀ n).eval y) ^ 2 * singularJacobiWeight k α t₀ y) t₀ := by
  have hraw := (hasWeightParamDeriv_singularJacobi hk hα t₀).hasDerivAt_normSq
    (isMonicOrthogonalOn_Ioo_eventually hO t₀) n
  rwa [integral_polySq_mul_wDeriv_eq] at hraw

/-- Logarithmic derivative of `h_n(t)` (`main.tex:303`):
`2 t d/dt log h_n(t) = -R_n(t)`. -/
theorem hasDerivAt_log_normSq_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    HasDerivAt (fun t ↦ Real.log (h t n))
      ((-(∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * ((P t₀ n).eval y) ^ 2 * singularJacobiWeight k α t₀ y)) /
        h t₀ n) t₀ :=
  (hasDerivAt_normSq_singularJacobi hk hα hO t₀ n).log ((hO t₀).normSq_ne_zero n)

/-- Parameter derivative of `β_n(t)` for `1 ≤ n` (`main.tex:313`, Eq. `\eqref{3.2}`). -/
theorem hasDerivAt_monicRecBeta_singularJacobi {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t ↦ Polynomial.monicRecBeta (h t) n)
      (Polynomial.monicRecBeta (h t₀) n *
        ((-(∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * ((P t₀ n).eval y) ^ 2 * singularJacobiWeight k α t₀ y)) /
          h t₀ n -
         (-(∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * ((P t₀ (n - 1)).eval y) ^ 2 *
              singularJacobiWeight k α t₀ y)) / h t₀ (n - 1))) t₀ := by
  have hraw := (hasWeightParamDeriv_singularJacobi hk hα t₀).hasDerivAt_monicRecBeta
    (isMonicOrthogonalOn_Ioo_eventually hO t₀) hn
  rw [integral_polySq_mul_wDeriv_eq, integral_polySq_mul_wDeriv_eq] at hraw
  exact hraw

/-- Differential identity `\eqref{3.2}` (`main.tex:313`):
`2 t β_n'(t) = β_n(t) R_{n-1}(t) - β_n(t) R_n(t)` for all `n : ℕ`. -/
theorem tderiv_monicRecBeta_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    2 * t₀ * deriv (fun t ↦ Polynomial.monicRecBeta (h t) n) t₀ =
      Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) (n - 1) -
        Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) n := by
  cases n with
  | zero =>
    simp [Polynomial.monicRecBeta_zero]
  | succ m =>
    have hd := (hasDerivAt_monicRecBeta_singularJacobi hk hα hO t₀ (Nat.succ_pos m)).deriv
    rw [Nat.succ_sub_one] at hd ⊢
    rw [hd, auxR_def, auxR_def]
    ring

/-- Parameter derivative of `p(n + 2, t)` (`main.tex:319`, Eq. `\eqref{3.3}`):
`d/dt p(n + 2, t)|_{t=t₀} = (1 / h_n(t₀)) ∫_{-1}^1 (y^2 - k^2)^{-1} P_{n+2}(y; t₀) P_n(y; t₀) w dy`.
-/
theorem hasDerivAt_subCoeffTwo {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    HasDerivAt (fun t ↦ subCoeffTwo (P t) (n + 2))
      ((1 / h t₀ n) *
        ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * (P t₀ (n + 2)).eval y * (P t₀ n).eval y *
            singularJacobiWeight k α t₀ y) t₀ := by
  obtain ⟨dP, _, hdP_deg, hdP⟩ :=
    (hasWeightParamDeriv_singularJacobi hk hα t₀).exists_hasDerivAt_poly
      (isMonicOrthogonalOn_Ioo_eventually hO t₀) (n + 2)
  have hdP_lt : dP.natDegree < n + 2 := hdP_deg (by omega)
  have hdP_succ : dP.coeff (n + 1) = 0 := by
    have hconst : ∀ t, (P t (n + 2)).coeff (n + 1) = 0 := fun t ↦ by
      refine poly_coeff_zero_of_ne_parity (hO t) ?_
      calc
        (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ (n + 1)
            = -((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) := by ring
        _ = -1 := by rw [← mul_pow]; norm_num
    have hfun : (fun t ↦ (P t (n + 2)).coeff (n + 1)) = fun _ ↦ 0 := funext hconst
    have hd0 := (hdP (n + 1))
    rw [hfun] at hd0
    exact ((hasDerivAt_const t₀ 0).unique hd0).symm
  let R : ℝ[X] := dP - Polynomial.C (dP.coeff n) * P t₀ n
  have hR_deg : R = 0 ∨ R.natDegree < n := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · refine Or.inr ?_
      have hcoeff : ∀ j, n ≤ j → R.coeff j = 0 := fun j hj ↦ by
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · have hPn1 : (P t₀ n).coeff n = 1 := by
            have hm := ((hO t₀).monic n).coeff_natDegree
            rwa [(hO t₀).natDegree n] at hm
          simp [hPn1]
        · have hd0 : dP.coeff j = 0 := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgt
            · exact hdP_succ
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdP_lt hgt)
          have hp0 : (P t₀ n).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hO t₀).natDegree n]; exact hlt)
          simp [hd0, hp0]
      by_contra hle
      push Not at hle
      exact (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        (by rw [Polynomial.leadingCoeff]; exact hcoeff _ hle)
  have hdP_int :
      ∫ y in Icc (-1 : ℝ) 1,
          dP.eval y * (P t₀ n).eval y * singularJacobiWeight k α t₀ y =
        dP.coeff n * h t₀ n := by
    have hzero := (hO t₀).integral_eval_mul_eq_zero_of_natDegree_lt hR_deg
    have hfun : (fun y ↦ R.eval y * (P t₀ n).eval y * singularJacobiWeight k α t₀ y) =
        fun y ↦ dP.eval y * (P t₀ n).eval y * singularJacobiWeight k α t₀ y -
          dP.coeff n * (((P t₀ n).eval y) ^ 2 * singularJacobiWeight k α t₀ y) := by
      ext y
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [hfun, MeasureTheory.integral_sub] at hzero
    · rw [MeasureTheory.integral_const_mul, (hO t₀).integral_sq_eq n] at hzero
      linarith
    · exact (hO t₀).integrableOn_eval_mul_eval_mul_weight dP (P t₀ n)
    · have h2 : IntegrableOn (fun y ↦ dP.coeff n * ((P t₀ n).eval y * (P t₀ n).eval y *
          singularJacobiWeight k α t₀ y)) (Icc (-1 : ℝ) 1) :=
        ((hO t₀).integrable n n).const_mul (dP.coeff n)
      refine MeasureTheory.IntegrableOn.congr_fun h2 (fun y _ ↦ ?_) measurableSet_Icc
      ring
  let M : ℕ → ℝ → ℝ := fun j t ↦
    ∫ y in Icc (-1 : ℝ) 1, (y ^ j * (P t₀ n).eval y) * singularJacobiWeight k α t y
  let M' : ℕ → ℝ := fun j ↦
    ∫ y in Icc (-1 : ℝ) 1,
      (y ^ j * (P t₀ n).eval y) * (-(1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t₀ y)
  have hM_deriv : ∀ j, HasDerivAt (M j) (M' j) t₀ := fun j ↦
    hasDerivAt_integral_singularJacobi_mul hk hα
      ((continuousOn_id.pow j).mul (P t₀ n).continuous.continuousOn) t₀
  have hsum_deriv :
      HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range (n + 3), (P t (n + 2)).coeff j * M j t)
        (∑ j ∈ Finset.range (n + 3),
          (dP.coeff j * M j t₀ + (P t₀ (n + 2)).coeff j * M' j)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦ (hdP j).mul (hM_deriv j)
  have hsum_zero : ∀ t,
      ∑ j ∈ Finset.range (n + 3), (P t (n + 2)).coeff j * M j t = 0 := by
    intro t
    have hdeg_le : (P t (n + 2)).natDegree < n + 3 := by
      rw [(hO t).natDegree (n + 2)]
      omega
    have hint_all : ∀ j, IntegrableOn (fun y ↦ (P t (n + 2)).coeff j *
        ((y ^ j * (P t₀ n).eval y) * singularJacobiWeight k α t y)) (Icc (-1 : ℝ) 1) := by
      intro j
      have h0 := (hO t).integrableOn_eval_mul_eval_mul_weight (Polynomial.X ^ j) (P t₀ n)
      refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
        measurableSet_Icc).const_mul ((P t (n + 2)).coeff j)
      simp [mul_assoc]
    have heq_sum :
        ∑ j ∈ Finset.range (n + 3), (P t (n + 2)).coeff j * M j t =
          ∫ y in Icc (-1 : ℝ) 1,
            (P t (n + 2)).eval y * (P t₀ n).eval y * singularJacobiWeight k α t y := by
      simp_rw [M, ← MeasureTheory.integral_const_mul]
      rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_all j]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [(P t (n + 2)).eval_eq_sum_range' hdeg_le y, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq_sum]
    have hcomm :
        (fun y ↦ (P t (n + 2)).eval y * (P t₀ n).eval y * singularJacobiWeight k α t y) =
          fun y ↦ (P t₀ n).eval y * (P t (n + 2)).eval y * singularJacobiWeight k α t y := by
      ext y; ring
    rw [hcomm]
    exact (hO t).integral_eval_mul_eq_zero_of_natDegree_lt
      (Or.inr (by rw [(hO t₀).natDegree n]; omega))
  have hsum_fun : (fun t ↦ ∑ j ∈ Finset.range (n + 3), (P t (n + 2)).coeff j * M j t) =
      fun _ ↦ 0 := funext hsum_zero
  rw [hsum_fun] at hsum_deriv
  have hderiv_eq :
      ∑ j ∈ Finset.range (n + 3), (dP.coeff j * M j t₀ + (P t₀ (n + 2)).coeff j * M' j) = 0 :=
    hsum_deriv.unique (hasDerivAt_const t₀ 0)
  rw [Finset.sum_add_distrib] at hderiv_eq
  have hsum1 :
      ∑ j ∈ Finset.range (n + 3), dP.coeff j * M j t₀ =
        ∫ y in Icc (-1 : ℝ) 1, dP.eval y * (P t₀ n).eval y * singularJacobiWeight k α t₀ y := by
    simp_rw [M, ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum (Finset.range (n + 3)) fun j _ ↦ ?_]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [dP.eval_eq_sum_range' (show dP.natDegree < n + 3 by omega) y,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · have h0 := (hO t₀).integrableOn_eval_mul_eval_mul_weight (Polynomial.X ^ j) (P t₀ n)
      refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
        measurableSet_Icc).const_mul (dP.coeff j)
      simp [mul_assoc]
  have hsum2 :
      ∑ j ∈ Finset.range (n + 3), (P t₀ (n + 2)).coeff j * M' j =
        -∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * (P t₀ (n + 2)).eval y * (P t₀ n).eval y *
            singularJacobiWeight k α t₀ y := by
    simp_rw [M', ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum (Finset.range (n + 3)) fun j _ ↦ ?_]
    · rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      have hlt : (P t₀ (n + 2)).natDegree < n + 3 := by
        rw [(hO t₀).natDegree (n + 2)]
        exact Nat.lt_succ_self (n + 2)
      rw [(P t₀ (n + 2)).eval_eq_sum_range' hlt y,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · have h0 := (integrableOn_pow_div_sub_sq_mul hk hα t₀ j 1 (P t₀ n)).neg
      refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
        measurableSet_Icc).const_mul ((P t₀ (n + 2)).coeff j)
      simp only [pow_one, Pi.neg_apply]
      ring
  rw [hsum1, hdP_int, hsum2] at hderiv_eq
  have hn0 : h t₀ n ≠ 0 := (hO t₀).normSq_ne_zero n
  set I : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (1 / (y ^ 2 - k ^ 2)) * (P t₀ (n + 2)).eval y * (P t₀ n).eval y *
      singularJacobiWeight k α t₀ y
  have hsub : dP.coeff n * h t₀ n = I := by linarith
  have hd_val : dP.coeff n = (1 / h t₀ n) * I := by
    have halg : ∀ j : ℝ, dP.coeff n * h t₀ n = j → dP.coeff n = (1 / h t₀ n) * j := fun j hj ↦ by
      field_simp [hn0]
      linarith
    exact halg I hsub
  have hd_sub : HasDerivAt (fun t ↦ subCoeffTwo (P t) (n + 2)) (dP.coeff n) t₀ := by
    simp_rw [subCoeffTwo_add_two]
    exact hdP n
  rwa [hd_val] at hd_sub

/-- Recurrence identity divided by `h_n` and `h_{n+1}` (`main.tex:325`, Eq. `\eqref{3.4}`):
`P_n(z) / h_n = z P_{n+1}(z) / h_{n+1} - P_{n+2}(z) / h_{n+1}`. -/
theorem recurrence_div_normSq_eq {k α : ℝ} (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) (y : ℝ) :
    (P n).eval y / h n = y * (P (n + 1)).eval y / h (n + 1) - (P (n + 2)).eval y / h (n + 1) := by
  have hrec := congrArg (Polynomial.eval y) (three_term_recurrence_even hO (n + 1))
  simp only [Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.monicRecBeta_succ] at hrec
  rw [show n + 1 + 1 = n + 2 from rfl] at hrec
  have hn0 : h n ≠ 0 := hO.normSq_ne_zero n
  have hn1 : h (n + 1) ≠ 0 := hO.normSq_ne_zero (n + 1)
  field_simp [hn0, hn1] at hrec ⊢
  linarith

/-- Differential identity `\eqref{3.5}` (`main.tex:331`):
`2 t p'(n, t) = r_n(t) - β_n(t) R_n(t)` for all `n : ℕ`. -/
theorem tderiv_subCoeffTwo_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    2 * t₀ * deriv (fun t ↦ subCoeffTwo (P t) n) t₀ =
      auxLittleR k α t₀ (P t₀) (h t₀) n -
        Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) n := by
  rcases n with _ | _ | m
  · simp
  · have hr := s2_r_sub hk hα t₀ (hO t₀) 0
    simp only [auxLittleR_zero, sub_zero, Polynomial.monicRecBeta_zero, zero_mul] at hr
    have hfun : (fun t ↦ subCoeffTwo (P t) 1) = fun _ ↦ 0 := funext fun _ ↦ subCoeffTwo_one _
    rw [hfun, deriv_const, mul_zero]
    linarith
  · have hd := (hasDerivAt_subCoeffTwo hk hα hO t₀ m).deriv
    have hfun :
        (fun y ↦ (1 / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y *
            ((P t₀ m).eval y / h t₀ m) * singularJacobiWeight k α t₀ y) =
          fun y ↦ (y / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y * (P t₀ (m + 1)).eval y *
              singularJacobiWeight k α t₀ y / h t₀ (m + 1) -
            (1 / (y ^ 2 - k ^ 2)) * ((P t₀ (m + 2)).eval y) ^ 2 *
              singularJacobiWeight k α t₀ y / h t₀ (m + 1) := by
      ext y
      rw [recurrence_div_normSq_eq t₀ (hO t₀) m y]
      ring
    have hint1 :
        IntegrableOn
          (fun y ↦ (y / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y * (P t₀ (m + 1)).eval y *
            singularJacobiWeight k α t₀ y / h t₀ (m + 1)) (Icc (-1 : ℝ) 1) := by
      have h0 := integrableOn_pow_div_sub_sq_mul hk hα t₀ 1 1 (P t₀ (m + 2) * P t₀ (m + 1))
      refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
        measurableSet_Icc).div_const (h t₀ (m + 1))
      simp only [pow_one, Polynomial.eval_mul]
      ring
    have hint2 :
        IntegrableOn
          (fun y ↦ (1 / (y ^ 2 - k ^ 2)) * ((P t₀ (m + 2)).eval y) ^ 2 *
            singularJacobiWeight k α t₀ y / h t₀ (m + 1)) (Icc (-1 : ℝ) 1) := by
      have h0 := integrableOn_pow_div_sub_sq_mul hk hα t₀ 0 1 (P t₀ (m + 2) * P t₀ (m + 2))
      refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
        measurableSet_Icc).div_const (h t₀ (m + 1))
      simp only [pow_zero, pow_one, Polynomial.eval_mul]
      ring
    have hsplit :
        (1 / h t₀ m) *
          ∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y * (P t₀ m).eval y *
              singularJacobiWeight k α t₀ y =
          (∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y * (P t₀ (m + 1)).eval y *
              singularJacobiWeight k α t₀ y) / h t₀ (m + 1) -
          (∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * ((P t₀ (m + 2)).eval y) ^ 2 *
              singularJacobiWeight k α t₀ y) / h t₀ (m + 1) := by
      rw [← MeasureTheory.integral_const_mul]
      have hcongr :
          (fun y ↦ (1 / h t₀ m) * ((1 / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y *
              (P t₀ m).eval y * singularJacobiWeight k α t₀ y)) =
            fun y ↦ (1 / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y *
              ((P t₀ m).eval y / h t₀ m) * singularJacobiWeight k α t₀ y := by
        ext y; ring
      rw [hcongr, hfun, MeasureTheory.integral_sub hint1 hint2,
        MeasureTheory.integral_div, MeasureTheory.integral_div]
    rw [hd, hsplit, auxLittleR_succ, auxR_def, Polynomial.monicRecBeta_succ]
    have hm1 : h t₀ (m + 1) ≠ 0 := (hO t₀).normSq_ne_zero (m + 1)
    have hm2 : h t₀ (m + 2) ≠ 0 := (hO t₀).normSq_ne_zero (m + 2)
    set I₁ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
      (y / (y ^ 2 - k ^ 2)) * (P t₀ (m + 2)).eval y * (P t₀ (m + 1)).eval y *
        singularJacobiWeight k α t₀ y
    set I₂ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
      (1 / (y ^ 2 - k ^ 2)) * ((P t₀ (m + 2)).eval y) ^ 2 * singularJacobiWeight k α t₀ y
    have halg : ∀ j₁ j₂ : ℝ,
        2 * t₀ * (j₁ / h t₀ (m + 1) - j₂ / h t₀ (m + 1)) =
          2 * t₀ / h t₀ (m + 1) * j₁ -
            h t₀ (m + 2) / h t₀ (m + 1) * (2 * t₀ / h t₀ (m + 2) * j₂) := fun j₁ j₂ ↦ by
      field_simp [hm1, hm2]
    exact halg I₁ I₂

end Papers.arxiv_2103_07816

end
