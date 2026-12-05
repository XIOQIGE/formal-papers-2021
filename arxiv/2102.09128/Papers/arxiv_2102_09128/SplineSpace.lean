module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.StepProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Piecewise Degree-`2k` Polynomial Splines and Sobolev Lift

This module formalizes under standard Lean axioms the piecewise degree-`2k` polynomial spline
spaces on the uniform coarse grid `Δ` of `(0, 1)`, their derivative and cell-average calculus,
and the canonical lift of a `C^{2k-1}` piecewise degree-`2k` spline into `H^k(0, 1)`.

## Main declarations

* `Papers.«arxiv-2102.09128».SplineCoeffs`, `Papers.«arxiv-2102.09128».splineCellPoly`,
  `Papers.«arxiv-2102.09128».splineCellDerivPoly`, `Papers.«arxiv-2102.09128».splineCellAvg`:
  coefficient table, cellwise normalized Taylor polynomials, formal derivatives, and exact
  coarse-cell averages.
* `Papers.«arxiv-2102.09128».splineEvalDeriv`, `Papers.«arxiv-2102.09128».splineEval`: global
  piecewise spline evaluation on `[0, 1]`.
* `Papers.«arxiv-2102.09128».splineToWkp`, `Papers.«arxiv-2102.09128».value_splineToWkp_ae`,
  `Papers.«arxiv-2102.09128».weakDerivLpL_splineToWkp_ae`,
  `Papers.«arxiv-2102.09128».contRep1DL_splineToWkp`,
  `Papers.«arxiv-2102.09128».cellAvgWkp_splineToWkp`: Sobolev lift of a `C^{2k-1}` spline into
  `TauCeti.Wkp volume unitIntervalOpen 2 k` and identification of its weak derivatives,
  continuous representatives, and coarse-cell averages.

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Theorem 3.1 (`\label{th1}`), Step 1 (`\eqref{polynomial}`–`\eqref{formula}`) and
    Remark 3.2: `SplineCoeffs`, `splineCellPoly`, `splineCellDerivPoly`, `splineEval`,
    `splineToWkp`.

-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2102_09128

/-- Coefficient table `(c_{i, 0}, ..., c_{i, 2k})` for a piecewise polynomial of degree `≤ 2k` on
the `M` coarse cells, expanded in the normalized Taylor basis `(x - x_i)^r / r!` on cell `i`. -/
abbrev SplineCoeffs (M k : ℕ) : Type := Fin M → Fin (2 * k + 1) → ℝ

/-- Polynomial on the `i`-th coarse cell `(x_i, x_{i+1})`:
`∑ r, c i r * (x - x_i)^r / r!`. -/
@[expose] def splineCellPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (x : ℝ) : ℝ :=
  ∑ r : Fin (2 * k + 1), c i r * (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ)

/-- Formal `j`-th derivative of the `i`-th cell polynomial on `ℝ`. -/
@[expose] def splineCellDerivPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ)
    (x : ℝ) : ℝ :=
  ∑ r : Fin (2 * k + 1),
    if j ≤ r.val then
      c i r * (x - coarseGrid M i.val) ^ (r.val - j) / ((r.val - j).factorial : ℝ)
    else 0

theorem splineCellDerivPoly_zero (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (x : ℝ) :
    splineCellDerivPoly M k c i 0 x = splineCellPoly M k c i x := by
  simp [splineCellDerivPoly, splineCellPoly]

theorem continuous_splineCellDerivPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ) :
    Continuous (splineCellDerivPoly M k c i j) := by
  unfold splineCellDerivPoly
  refine continuous_finsetSum Finset.univ fun r _ ↦ ?_
  by_cases h : j ≤ r.val
  · simp only [h, ↓reduceIte]; fun_prop
  · simp only [h, ↓reduceIte]; exact continuous_const

theorem hasDerivAt_splineCellDerivPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ)
    (x : ℝ) :
    HasDerivAt (splineCellDerivPoly M k c i j) (splineCellDerivPoly M k c i (j + 1) x) x := by
  unfold splineCellDerivPoly
  refine HasDerivAt.fun_sum fun r _ ↦ ?_
  by_cases hj : j ≤ r.val
  · simp only [hj, ↓reduceIte]
    rcases eq_or_lt_of_le hj with hjeq | hjlt
    · have hr0 : r.val - j = 0 := by omega
      have hj1 : ¬ (j + 1 ≤ r.val) := by omega
      simp only [hr0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hj1, ↓reduceIte]
      exact hasDerivAt_const x (c i r)
    · have hj1 : j + 1 ≤ r.val := hjlt
      simp only [hj1, ↓reduceIte]
      have hsub : r.val - j = (r.val - (j + 1)) + 1 := by omega
      have hd : HasDerivAt (fun t : ℝ ↦ (t - coarseGrid M i.val) ^ (r.val - j))
          (((r.val - j : ℕ) : ℝ) * (x - coarseGrid M i.val) ^ (r.val - (j + 1))) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t - coarseGrid M i.val) 1 x :=
          (hasDerivAt_id x).sub_const _
        have hcomp := (hasDerivAt_pow (r.val - j) (x - coarseGrid M i.val)).comp x hlin
        simpa only [Function.comp_def, hsub, Nat.add_sub_cancel, mul_one] using hcomp
      have hd2 := (hd.const_mul (c i r)).div_const ((r.val - j).factorial : ℝ)
      have hfac : ((r.val - j).factorial : ℝ) =
          ((r.val - j : ℕ) : ℝ) * ((r.val - (j + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      have hrpos : ((r.val - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac2 : ((r.val - (j + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      convert hd2 using 1
      rw [hfac]; field_simp [hrpos, hfac2]
  · have hj1 : ¬ (j + 1 ≤ r.val) := by omega
    simp only [hj, hj1, ↓reduceIte]
    exact hasDerivAt_const x 0

theorem contDiff_splineCellDerivPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j n : ℕ) :
    ContDiff ℝ n (splineCellDerivPoly M k c i j) := by
  unfold splineCellDerivPoly
  refine ContDiff.sum fun r _ ↦ ?_
  by_cases h : j ≤ r.val
  · simp only [h, ↓reduceIte]; fun_prop
  · simp only [h, ↓reduceIte]; exact contDiff_const

theorem deriv_splineCellDerivPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ) (x : ℝ) :
    deriv (splineCellDerivPoly M k c i j) x = splineCellDerivPoly M k c i (j + 1) x :=
  (hasDerivAt_splineCellDerivPoly M k c i j x).deriv

theorem splineCellDerivPoly_left (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ) :
    splineCellDerivPoly M k c i j (coarseGrid M i.val) =
      if hj : j < 2 * k + 1 then c i ⟨j, hj⟩ else 0 := by
  unfold splineCellDerivPoly
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (2 * k + 1))]
    · simp
    · intro r _ hr
      by_cases hjr : j ≤ r.val
      · have hne : r.val - j ≠ 0 := by intro heq; apply hr; ext; dsimp; omega
        simp [hjr, zero_pow hne]
      · simp [hjr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero]
    intro r _
    have hnot : ¬ (j ≤ r.val) := by omega
    simp [hnot]

theorem splineCellDerivPoly_two_mul (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (x : ℝ) :
    splineCellDerivPoly M k c i (2 * k) x = c i ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
  unfold splineCellDerivPoly
  rw [Finset.sum_eq_single (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1))]
  · simp
  · intro r _ hr
    have hnot : ¬ (2 * k ≤ r.val) := by intro hle; apply hr; ext; dsimp; omega
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem splineCellDerivPoly_add (M k : ℕ) (c₁ c₂ : SplineCoeffs M k) (i : Fin M) (j : ℕ)
    (x : ℝ) :
    splineCellDerivPoly M k (c₁ + c₂) i j x =
      splineCellDerivPoly M k c₁ i j x + splineCellDerivPoly M k c₂ i j x := by
  simp only [splineCellDerivPoly, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : j ≤ r.val <;> simp [h, add_mul, add_div]

theorem splineCellDerivPoly_smul (M k : ℕ) (a : ℝ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ)
    (x : ℝ) :
    splineCellDerivPoly M k (a • c) i j x = a * splineCellDerivPoly M k c i j x := by
  simp only [splineCellDerivPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : j ≤ r.val <;> simp [h, mul_assoc, mul_div_assoc]

/-- Exact average value `(1 / h_M) * ∫_{x_i}^{x_{i+1}} P_i(x) dx` of the `i`-th cell polynomial. -/
@[expose] def splineCellAvg (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) : ℝ :=
  ∑ r : Fin (2 * k + 1), c i r * (coarseMesh M) ^ r.val / ((r.val + 1).factorial : ℝ)

theorem splineCellAvg_eq_integral {M : ℕ} (hM : 1 ≤ M) (k : ℕ) (c : SplineCoeffs M k)
    (i : Fin M) :
    splineCellAvg M k c i =
      (1 / coarseMesh M) *
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), splineCellPoly M k c i x := by
  have hh : 0 < coarseMesh M := coarseMesh_pos hM
  unfold splineCellPoly splineCellAvg
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let F : ℝ → ℝ := fun x ↦
      c i r * (x - coarseGrid M i.val) ^ (r.val + 1) / ((r.val + 1).factorial : ℝ)
    have hderiv : ∀ x ∈ Set.uIcc (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
        HasDerivAt F (c i r * (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ t - coarseGrid M i.val) 1 x :=
        (hasDerivAt_id x).sub_const _
      have hp := (hasDerivAt_pow (r.val + 1) (x - coarseGrid M i.val)).comp x hlin
      have hf := (hp.const_mul (c i r)).div_const ((r.val + 1).factorial : ℝ)
      have hfac : ((r.val + 1).factorial : ℝ) = ((r.val + 1 : ℕ) : ℝ) * (r.val.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hr0 : ((r.val + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hrf : (r.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hderiv_eval : c i r * (↑(r.val + 1) * (x - coarseGrid M i.val) ^ (r.val + 1 - 1) * 1) /
          ↑(r.val + 1).factorial =
          c i r * (x - coarseGrid M i.val) ^ r.val / ↑r.val.factorial := by
        rw [hfac, Nat.add_sub_cancel]; field_simp [hr0, hrf]
      rw [hderiv_eval] at hf
      exact hf
    have hint : IntervalIntegrable
        (fun x ↦ c i r * (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ))
        volume (coarseGrid M i.val) (coarseGrid M (i.val + 1)) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow r.val)).div_const
        _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, mul_zero, zero_div, sub_zero, coarseGrid_succ_sub, pow_succ]
    field_simp [hh.ne']
  · intro r _
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).pow r.val)).div_const
      _).intervalIntegrable _ _

theorem splineCellAvg_add (M k : ℕ) (c₁ c₂ : SplineCoeffs M k) (i : Fin M) :
    splineCellAvg M k (c₁ + c₂) i = splineCellAvg M k c₁ i + splineCellAvg M k c₂ i := by
  simp only [splineCellAvg, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]

theorem splineCellAvg_smul (M k : ℕ) (a : ℝ) (c : SplineCoeffs M k) (i : Fin M) :
    splineCellAvg M k (a • c) i = a * splineCellAvg M k c i := by
  simp only [splineCellAvg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_div_assoc]

private def cellIdxAt (M : ℕ) (hM : 1 ≤ M) (x : ℝ) : Fin M :=
  if _ : 0 ≤ x then ⟨min (M - 1) ⌊x * (M : ℝ)⌋₊, by omega⟩ else ⟨0, hM⟩

private lemma cellIdxAt_eq_of_mem_Ico {M : ℕ} (hM : 1 ≤ M) {i : Fin M} {x : ℝ}
    (hx : x ∈ Set.Ico (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    cellIdxAt M hM x = i := by
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hx0 : 0 ≤ x := (coarseGrid_mem_Icc i.isLt.le).1.trans hx.1
  have hxlow : (i.val : ℝ) ≤ x * (M : ℝ) := by
    have h1 := hx.1
    rw [coarseGrid_def] at h1
    exact (div_le_iff₀ hMpos).mp h1
  have hxhigh : x * (M : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
    have h2 := hx.2
    rw [coarseGrid_def] at h2
    exact (lt_div_iff₀ hMpos).mp h2
  have hfloor : ⌊x * (M : ℝ)⌋₊ = i.val :=
    (Nat.floor_eq_iff (mul_nonneg hx0 hMpos.le)).mpr ⟨hxlow, by exact_mod_cast hxhigh⟩
  ext; simp [cellIdxAt, hx0, hfloor]; omega

private lemma cellIdxAt_one {M : ℕ} (hM : 1 ≤ M) : cellIdxAt M hM 1 = ⟨M - 1, by omega⟩ := by
  ext; simp [cellIdxAt]

/-- Global `j`-th derivative evaluation of the piecewise polynomial spline on `[0, 1]`. -/
def splineEvalDeriv (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ)
    (x : ℝ) : ℝ :=
  splineCellDerivPoly M k c (cellIdxAt M hM x) j x

/-- Global evaluation of the piecewise degree-`2k` spline on `[0, 1]`. -/
def splineEval (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k) (x : ℝ) : ℝ :=
  splineEvalDeriv M k hM c 0 x

theorem splineEval_def (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k) (x : ℝ) :
    splineEval M k hM c x = splineEvalDeriv M k hM c 0 x := by unfold splineEval; rfl

theorem splineEvalDeriv_eq_on_Ico {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ)
    (i : Fin M) {x : ℝ} (hx : x ∈ Set.Ico (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    splineEvalDeriv M k hM c j x = splineCellDerivPoly M k c i j x := by
  unfold splineEvalDeriv; rw [cellIdxAt_eq_of_mem_Ico hM hx]

theorem splineEvalDeriv_eq_on_Ioo {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ)
    (i : Fin M) {x : ℝ} (hx : x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    splineEvalDeriv M k hM c j x = splineCellDerivPoly M k c i j x :=
  splineEvalDeriv_eq_on_Ico hM c j i ⟨hx.1.le, hx.2⟩

theorem splineEvalDeriv_zero {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ) :
    splineEvalDeriv M k hM c j 0 = splineCellDerivPoly M k c ⟨0, hM⟩ j 0 := by
  apply splineEvalDeriv_eq_on_Ico hM c j ⟨0, hM⟩
  exact ⟨by simp, by simpa using coarseGrid_lt_succ hM 0⟩

theorem splineEvalDeriv_one {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ) :
    splineEvalDeriv M k hM c j 1 = splineCellDerivPoly M k c ⟨M - 1, by omega⟩ j 1 := by
  unfold splineEvalDeriv; rw [cellIdxAt_one hM]

theorem splineEvalDeriv_eq_on_Icc_of_knot {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (j : ℕ)
    (hknot : ∀ i : Fin (M - 1),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1)))
    (i : Fin M) {x : ℝ} (hx : x ∈ Set.Icc (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    splineEvalDeriv M k hM c j x = splineCellDerivPoly M k c i j x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · by_cases hi : i.val + 1 < M
    · let inext : Fin (M - 1) := ⟨i.val, by omega⟩
      have heval := splineEvalDeriv_eq_on_Ico hM c j ⟨i.val + 1, hi⟩
        ⟨le_rfl, coarseGrid_lt_succ hM (i.val + 1)⟩
      exact heval.trans (hknot inext)
    · have hiM : i.val = M - 1 := by omega
      have h1 : coarseGrid M (i.val + 1) = 1 := by
        rw [show i.val + 1 = M by omega, coarseGrid_self hM]
      rw [h1, splineEvalDeriv_one hM c j]
      congr 1; ext; exact hiM.symm
  · exact splineEvalDeriv_eq_on_Ico hM c j i ⟨hx.1, hlt⟩

private lemma splineEvalDeriv_cell_integral {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (j : ℕ) (i : Fin M) {a b : ℝ}
    (ha : a ∈ Set.Icc (coarseGrid M i.val) (coarseGrid M (i.val + 1)))
    (hb : b ∈ Set.Icc (coarseGrid M i.val) (coarseGrid M (i.val + 1))) (hab : a ≤ b) :
    ∫ t in a..b, splineEvalDeriv M k hM c (j + 1) t =
      splineCellDerivPoly M k c i j b - splineCellDerivPoly M k c i j a := by
  have hint : IntervalIntegrable (splineCellDerivPoly M k c i (j + 1)) volume a b :=
    (continuous_splineCellDerivPoly M k c i (j + 1)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_splineCellDerivPoly M k c i j t) hint
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with t htb htI
  rw [Set.uIoc_of_le hab] at htI
  have hmem : t ∈ Set.Ico (coarseGrid M i.val) (coarseGrid M (i.val + 1)) :=
    ⟨ha.1.trans htI.1.le, (lt_of_le_of_ne htI.2 htb).trans_le hb.2⟩
  exact splineEvalDeriv_eq_on_Ico hM c (j + 1) i hmem

private lemma measurable_splineEvalDeriv (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (j : ℕ) :
    Measurable (splineEvalDeriv M k hM c j) := by
  have hfun : splineEvalDeriv M k hM c j = fun x ↦
      ∑ i : Fin M, if cellIdxAt M hM x = i then splineCellDerivPoly M k c i j x else 0 := by
    ext x
    rw [splineEvalDeriv, Finset.sum_eq_single (cellIdxAt M hM x)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hset : MeasurableSet {x : ℝ | cellIdxAt M hM x = i} := by
    have h1 : Measurable (fun x : ℝ ↦ ⌊x * (M : ℝ)⌋₊) :=
      Nat.measurable_floor.comp (measurable_id.mul_const _)
    have h2 : Measurable (fun x : ℝ ↦ if 0 ≤ x then min (M - 1) ⌊x * (M : ℝ)⌋₊ else 0) :=
      Measurable.ite measurableSet_Ici (measurable_const.min h1) measurable_const
    have heq : {x : ℝ | cellIdxAt M hM x = i} =
        (fun x : ℝ ↦ if 0 ≤ x then min (M - 1) ⌊x * (M : ℝ)⌋₊ else 0) ⁻¹' {i.val} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, cellIdxAt]
      split_ifs <;> simp [Fin.ext_iff]
    rw [heq]; exact h2 (measurableSet_singleton i.val)
  exact Measurable.ite hset (continuous_splineCellDerivPoly M k c i j).measurable measurable_const

lemma memLp_splineEvalDeriv (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k) (j : ℕ) :
    MemLp (splineEvalDeriv M k hM c j) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  have hbound_i : ∀ i : Fin M, ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |splineCellDerivPoly M k c i j x| ≤ B := fun i ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_splineCellDerivPoly M k c i j).abs.continuousOn).bddAbove
    exact ⟨B, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩
  choose B hB using hbound_i
  refine MemLp.of_bound (measurable_splineEvalDeriv M k hM c j).aestronglyMeasurable
    (∑ i : Fin M, max 0 (B i)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, splineEvalDeriv]
  exact (hB (cellIdxAt M hM x) x (Set.Ioo_subset_Icc_self hx)).trans
    ((le_max_right 0 _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _)
      (Finset.mem_univ (cellIdxAt M hM x))))

private lemma splineEvalDeriv_integral_telescoping {M k : ℕ} (hM : 1 ≤ M)
    (c : SplineCoeffs M k) (j : ℕ)
    (hknot : ∀ i : Fin (M - 1),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      splineEvalDeriv M k hM c j t - splineEvalDeriv M k hM c j 0 =
        ∫ s in (0 : ℝ)..t, splineEvalDeriv M k hM c (j + 1) s := by
  intro t ht
  have hint_full : IntervalIntegrable (splineEvalDeriv M k hM c (j + 1)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((memLp_splineEvalDeriv M k hM c (j + 1)).integrable one_le_two)
  have hprefix : ∀ (m : ℕ) (hm : m ≤ M) (u : ℝ)
      (hu : u ∈ Set.Icc (0 : ℝ) (coarseGrid M m)),
      ∫ s in (0 : ℝ)..u, splineEvalDeriv M k hM c (j + 1) s =
        splineEvalDeriv M k hM c j u - splineEvalDeriv M k hM c j 0 := by
    intro m
    induction m with
    | zero =>
      intro _ u hu
      have hu0 : u = 0 := le_antisymm (by simpa using hu.2) hu.1
      subst hu0; simp
    | succ m ih =>
      intro hm u hu
      by_cases hum : u ≤ coarseGrid M m
      · exact ih (Nat.le_of_succ_le hm) u ⟨hu.1, hum⟩
      · have hmlt : coarseGrid M m < u := lt_of_not_ge hum
        let idx : Fin M := ⟨m, hm⟩
        have hx_m_sub := coarseGrid_mem_Icc (Nat.le_of_succ_le hm)
        have hI1 : IntervalIntegrable (splineEvalDeriv M k hM c (j + 1)) volume 0
            (coarseGrid M m) :=
          hint_full.mono_set (by
            rw [Set.uIcc_of_le hx_m_sub.1, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc le_rfl hx_m_sub.2)
        have hI2 : IntervalIntegrable (splineEvalDeriv M k hM c (j + 1)) volume
            (coarseGrid M m) u :=
          hint_full.mono_set (by
            rw [Set.uIcc_of_le hmlt.le, Set.uIcc_of_le zero_le_one]
            exact Set.Icc_subset_Icc hx_m_sub.1 (hu.2.trans (coarseGrid_mem_Icc hm).2))
        rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
          ih (Nat.le_of_succ_le hm) (coarseGrid M m) ⟨hx_m_sub.1, le_rfl⟩,
          splineEvalDeriv_cell_integral hM c j idx ⟨le_rfl, (coarseGrid_lt_succ hM m).le⟩
            ⟨hmlt.le, hu.2⟩ hmlt.le]
        have hleft : splineEvalDeriv M k hM c j (coarseGrid M m) =
            splineCellDerivPoly M k c idx j (coarseGrid M m) :=
          splineEvalDeriv_eq_on_Ico hM c j idx ⟨le_rfl, coarseGrid_lt_succ hM m⟩
        have hright : splineEvalDeriv M k hM c j u = splineCellDerivPoly M k c idx j u :=
          splineEvalDeriv_eq_on_Icc_of_knot hM c j hknot idx ⟨hmlt.le, hu.2⟩
        rw [hleft, hright]; ring
  exact (hprefix M le_rfl t ⟨ht.1, by simpa [coarseGrid_self hM] using ht.2⟩).symm

private lemma continuousOn_splineEvalDeriv_Icc {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (j : ℕ)
    (hknot : ∀ i : Fin (M - 1),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1))) :
    ContinuousOn (splineEvalDeriv M k hM c j) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntegrableOn (splineEvalDeriv M k hM c (j + 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    (memLp_splineEvalDeriv M k hM c (j + 1)).integrable one_le_two
  have hprim : ContinuousOn
      (fun t ↦ splineEvalDeriv M k hM c j 0 + ∫ s in (0 : ℝ)..t, splineEvalDeriv M k hM c (j + 1) s)
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
        (Set.left_mem_Icc.mpr zero_le_one))
  refine hprim.congr fun t ht ↦ ?_
  dsimp only
  linarith [splineEvalDeriv_integral_telescoping hM c j hknot t ht]

private lemma hasWeakLineDerivOn_splineEvalDeriv {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (j : ℕ)
    (hknot : ∀ i : Fin (M - 1),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1))) :
    TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (splineEvalDeriv M k hM c j) (splineEvalDeriv M k hM c (j + 1)) 1 := by
  have hint : IntegrableOn (splineEvalDeriv M k hM c (j + 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    (memLp_splineEvalDeriv M k hM c (j + 1)).integrable one_le_two
  have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := unitIntervalOpen) (v := 1)
    (splineEvalDeriv M k hM c j 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)
  refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have heq := splineEvalDeriv_integral_telescoping hM c j hknot t (Set.Ioo_subset_Icc_self ht)
  change splineEvalDeriv M k hM c j 0 + ∫ s in (0 : ℝ)..t, splineEvalDeriv M k hM c (j + 1) s =
    splineEvalDeriv M k hM c j t
  linarith

private lemma exists_wkp_splineEvalDeriv {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1))) :
    ∀ (m j : ℕ), j + m ≤ 2 * k →
      ∃ w : TauCeti.Wkp volume unitIntervalOpen 2 m,
        (TauCeti.Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          splineEvalDeriv M k hM c j
  | 0, j, _ =>
    ⟨(memLp_splineEvalDeriv M k hM c j).toLp (splineEvalDeriv M k hM c j), by
      rw [TauCeti.Wkp.value_zero]; exact (memLp_splineEvalDeriv M k hM c j).coeFn_toLp⟩
  | m + 1, j, hjm => by
    obtain ⟨d, hd⟩ := exists_wkp_splineEvalDeriv hM c hknot m (j + 1) (by omega)
    have hknot_j : ∀ i : Fin (M - 1),
        splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
          splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1)) :=
      fun i ↦ hknot i ⟨j, by omega⟩
    have hweak1 := hasWeakLineDerivOn_splineEvalDeriv hM c j hknot_j
    refine TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn m
      (memLp_splineEvalDeriv M k hM c j) (fun v ↦ v • d) fun v ↦ ?_
    have hwv := hweak1.smul_direction v
    rw [smul_eq_mul, mul_one] at hwv
    refine hwv.congr_ae_deriv ?_
    have hsm : (TauCeti.Wkp.value m (v • d) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ v * TauCeti.Wkp.value m d x := by
      rw [TauCeti.Wkp.value_smul]; exact Lp.coeFn_smul v (TauCeti.Wkp.value m d)
    filter_upwards [hsm, hd] with x hx1 hx2
    rw [Pi.smul_apply, smul_eq_mul, hx1, hx2]

/-- Canonical `H^k(0, 1)` Sobolev lift of a piecewise degree-`2k` spline satisfying `C^{2k-1}`
continuity across the interior coarse knots. -/
def splineToWkp (M k : ℕ) (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1))) :
    TauCeti.Wkp volume unitIntervalOpen 2 k :=
  (exists_wkp_splineEvalDeriv hM c hknot k 0 (by omega)).choose

theorem value_splineToWkp_ae {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1))) :
    (TauCeti.Wkp.value k (splineToWkp M k hM c hknot) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] splineEval M k hM c :=
  (exists_wkp_splineEvalDeriv hM c hknot k 0 (by omega)).choose_spec

theorem weakDerivLpL_splineToWkp_ae {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1))) :
    ∀ (j : ℕ) (hjk : j ≤ k),
      (weakDerivLpL j k hjk (splineToWkp M k hM c hknot) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] splineEvalDeriv M k hM c j
  | 0, hjk => by
    rw [weakDerivLpL_zero]; exact value_splineToWkp_ae hM c hknot
  | j + 1, hjk => by
    have ih := weakDerivLpL_splineToWkp_ae hM c hknot j (Nat.le_of_succ_le hjk)
    have hw1 := (hasWeakLineDerivOn_weakDerivLpL j k hjk (splineToWkp M k hM c hknot)).congr_ae ih
    have hknot_j : ∀ i : Fin (M - 1),
        splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
          splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1)) :=
      fun i ↦ hknot i ⟨j, by omega⟩
    exact hw1.ae_eq (hasWeakLineDerivOn_splineEvalDeriv hM c j hknot_j)

theorem contRep1DL_splineToWkp {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)))
    (j : ℕ) (hjk : j < k) (t : Set.Icc (0 : ℝ) 1) :
    contRep1DL j k hjk (splineToWkp M k hM c hknot) t = splineEvalDeriv M k hM c j t.val := by
  have hknot_j : ∀ i : Fin (M - 1),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j (coarseGrid M (i.val + 1)) :=
    fun i ↦ hknot i ⟨j, by omega⟩
  have hcont := continuousOn_splineEvalDeriv_Icc hM c j hknot_j
  have hae : (fun x ↦ contRep1DL j k hjk (splineToWkp M k hM c hknot)
      (Set.projIcc (0 : ℝ) 1 zero_le_one x)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      splineEvalDeriv M k hM c j := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (weakDerivLpL_ae_eq_contRep1DL j k hjk (splineToWkp M k hM c hknot)).symm.trans
      (weakDerivLpL_splineToWkp_ae hM c hknot j hjk.le)
  have heq := Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hae
    ((contRep1DL j k hjk (splineToWkp M k hM c hknot)).continuous.comp
      continuous_projIcc).continuousOn hcont
  simpa only [Function.comp_apply, Set.projIcc_of_mem zero_le_one t.property] using heq t.property

theorem cellAvgWkp_splineToWkp {M k : ℕ} (hM : 1 ≤ M) (c : SplineCoeffs M k)
    (hknot : ∀ (i : Fin (M - 1)) (j : Fin (2 * k)),
      splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)))
    (i : Fin M) :
    cellAvgWkp M k i (splineToWkp M k hM c hknot) = splineCellAvg M k c i := by
  rw [cellAvgWkp_def, cellAvgLp_eq_setIntegral, splineCellAvg_eq_integral hM k c i,
    intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le, integral_Ioc_eq_integral_Ioo]
  have hae1 := ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
    (value_splineToWkp_ae hM c hknot)
  have hae2 : (splineEval M k hM c) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      splineCellPoly M k c i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [splineEval, splineEvalDeriv_eq_on_Ioo hM c 0 i hx, splineCellDerivPoly_zero]
  have hae : (fun x ↦ (TauCeti.Wkp.value k (splineToWkp M k hM c hknot) : ℝ → ℝ) x) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      splineCellPoly M k c i := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact hx1.trans hx2
  exact congrArg (1 / coarseMesh M * ·) (MeasureTheory.integral_congr_ae hae)

end Papers.arxiv_2102_09128

end
