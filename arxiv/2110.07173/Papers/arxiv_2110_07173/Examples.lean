module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07173.PiecewisePadeChebyshev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Numerical Benchmark Functions and Multi-Cell PiPCT Witness

Formalization under standard Lean axioms of Section 4 of Akansha and Baskar, *"Adaptive
Padé-Chebyshev Type Approximation of Piecewise Smooth Functions"* (`arXiv:2110.07173`,
`arXiv:2110.07173v1`), including verified refutations of the Theorem 3.2 invocations in
Examples 4.1–4.2, the valid `k = 1` piecewise Chebyshev bound on `x |x|`, and a multi-cell
(`N = 2`, `k = 2 > 1`) witness for `pipct_error_estimate`.

## Main declarations

* `exampleDisconDegFun`, `tendsto_exampleDisconDegFun_nhdsLT_neg_two_fifths`,
  `tendsto_exampleDisconDegFun_nhdsGE_neg_two_fifths`,
  `not_continuousAt_exampleDisconDegFun_neg_two_fifths`,
  `continuousAt_exampleDisconDegFun_two_fifths`,
  `not_differentiableAt_exampleDisconDegFun_two_fifths`,
  `contDiffOn_exampleDisconDegFun_pieces`, `intervalIntegrable_exampleDisconDegFun`,
  `absolutelyContinuousOnInterval_exampleDisconDegFun`,
  `iteratedDeriv_one_exampleDisconDegFun_of_gt_two_fifths`,
  `not_absolutelyContinuousOnInterval_iteratedDeriv_one_exampleDisconDegFun`
* `exampleSmoothC1Fun`, `hasDerivAt_exampleSmoothC1Fun`, `deriv_exampleSmoothC1Fun`,
  `contDiff_one_exampleSmoothC1Fun`, `not_differentiableAt_deriv_exampleSmoothC1Fun_zero`,
  `absolutelyContinuousOnInterval_exampleSmoothC1Fun`, `chebyshevTNorm_deriv_exampleSmoothC1Fun`,
  `iteratedDeriv_two_exampleSmoothC1Fun_of_pos`,
  `iteratedDeriv_two_exampleSmoothC1Fun_of_neg`,
  `not_absolutelyContinuousOnInterval_iteratedDeriv_two_exampleSmoothC1Fun`,
  `uniform_even_pts_mid`, `exampleSmoothC1Fun_eqOn_uniform_even`,
  `chebyshevQuadCoeff_quad_eq_zero`, `pctAMatrix_det_eq_zero_of_eqOn_quad`,
  `pctAMatrix_det_exampleSmoothC1Fun_uniform_even_eq_zero`,
  `pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_ten_eq_zero`,
  `pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_twoHundred_eq_zero`,
  `deriv_iteratedDeriv_one_exampleSmoothC1Fun_apply`,
  `abs_deriv_iteratedDeriv_one_exampleSmoothC1Fun_le`,
  `intervalIntegrable_deriv_iteratedDeriv_one_exampleSmoothC1Fun`,
  `pipctConstK'_exampleSmoothC1Fun_le`,
  `sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun`,
  `sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun_uniform`
* `pipctWitnessFun`, `pctDenPoly_pipctWitness_cell0`, `pctDenPoly_pipctWitness_cell1`,
  `isRoot_pctDenPoly_pipctWitness_cell0`, `isRoot_pctDenPoly_pipctWitness_cell1`,
  `boutrouxCover_pipctWitness_I_nq_eq_Icc`, `pipctWitnessFun_joint_nonvacuous`

## Source correspondence

* `lpca_paper.tex` (`numerical.comparison.sec`, lines 672–782):
  `discondeg.eq`, `SmoothPPC.ex`, `SmoothPPC.tab`, and multi-cell non-vacuity for
  `errorestimate.thm`.

## Formalization Notes

* Example 4.1 (`lpca_paper.tex:707`): asserts agreement with Theorem 3.2 (`errorestimate.thm`) at
  `k = 1` on `[0.2, 1]`, but `iteratedDeriv 1 exampleDisconDegFun` equals
  `-(1 / 2) * (x - 2 / 5) ^ (-1 / 2)` on `(2 / 5, 1]` and is unbounded near `x = 2 / 5`, so
  `¬ AbsolutelyContinuousOnInterval (iteratedDeriv 1 exampleDisconDegFun) (1 / 5) 1` (only `m = 0`
  AC holds).
* Example 4.2 (`SmoothPPC.ex`, `lpca_paper.tex:755–761`, `SmoothPPC.tab`): asserts agreement with
  Theorem 3.2 for `exampleSmoothC1Fun x = x |x|` at `k = 2`. However,
  `iteratedDeriv 2 exampleSmoothC1Fun` jumps from `-2` to `2` at `x = 0` (so
  `¬ AbsolutelyContinuousOnInterval (iteratedDeriv 2 exampleSmoothC1Fun) (-1) 1`), and on every
  even uniform subdivision `N = 2 * M` (`M ≥ 1`) cellwise Toeplitz normality fails:
  `(pctAMatrix (cellLeftPt P j) (cellRightPt P j) exampleSmoothC1Fun n n_p n_q).det = 0`
  whenever `3 ≤ n_p`, `1 ≤ n_q`, and `n_p + n_q ≤ 2 * n - 2` (in particular for Table 2's
  `n = 200, n_p = 20, n_q = 20`). On the other hand, the `k = 1` piecewise Chebyshev `L^1` error
  estimate `sum_chebIntervalApprox_l1_le` holds across every strict subdivision of `[-1, 1]`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Polynomial PowerSeries Real

namespace Papers.arxiv_2110_07173

/-! ### 1. Piecewise smooth benchmark with jump and point singularity -/

/-- Piecewise smooth benchmark function equal to `x ^ 3` on `(-∞, -2 / 5)`, `x ^ 2 + 1` on
`[-2 / 5, 2 / 5)`, and `29 / 25 - √(x - 2 / 5)` on `[2 / 5, ∞)`. -/
noncomputable def exampleDisconDegFun (x : ℝ) : ℝ :=
  if x < -2 / 5 then x ^ 3 else if x < 2 / 5 then x ^ 2 + 1 else 29 / 25 - Real.sqrt (x - 2 / 5)

/-- Definitional formula for `exampleDisconDegFun`. -/
theorem exampleDisconDegFun_def : exampleDisconDegFun = fun x ↦
    if x < -2 / 5 then x ^ 3 else if x < 2 / 5 then x ^ 2 + 1
    else 29 / 25 - Real.sqrt (x - 2 / 5) := by rfl

/-- Pointwise evaluation formula for `exampleDisconDegFun`. -/
theorem exampleDisconDegFun_apply (x : ℝ) : exampleDisconDegFun x =
    if x < -2 / 5 then x ^ 3 else if x < 2 / 5 then x ^ 2 + 1
    else 29 / 25 - Real.sqrt (x - 2 / 5) := by rfl

/-- Evaluation of `exampleDisconDegFun` on `(-∞, -2 / 5)`. -/
theorem exampleDisconDegFun_of_lt_neg_two_fifths {x : ℝ} (hx : x < -2 / 5) :
    exampleDisconDegFun x = x ^ 3 := by
  rw [exampleDisconDegFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `exampleDisconDegFun` on `[-2 / 5, 2 / 5)`. -/
theorem exampleDisconDegFun_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-2 / 5) (2 / 5)) :
    exampleDisconDegFun x = x ^ 2 + 1 := by
  rw [exampleDisconDegFun_apply]; split_ifs <;> first | rfl | linarith [hx.1, hx.2]

/-- Evaluation of `exampleDisconDegFun` on `[2 / 5, ∞)`. -/
theorem exampleDisconDegFun_of_two_fifths_le {x : ℝ} (hx : 2 / 5 ≤ x) :
    exampleDisconDegFun x = 29 / 25 - Real.sqrt (x - 2 / 5) := by
  rw [exampleDisconDegFun_apply]; split_ifs <;> first | rfl | linarith

/-- Power-exponent form `29 / 25 - (x - 2 / 5) ^ (1 / 2)` on `[2 / 5, ∞)`. -/
theorem exampleDisconDegFun_of_two_fifths_le_rpow {x : ℝ} (hx : 2 / 5 ≤ x) :
    exampleDisconDegFun x = 29 / 25 - (x - 2 / 5) ^ (1 / 2 : ℝ) := by
  rw [exampleDisconDegFun_of_two_fifths_le hx, Real.sqrt_eq_rpow]

/-- Left limit of `exampleDisconDegFun` at `x = -2 / 5` equals `-8 / 125`. -/
theorem tendsto_exampleDisconDegFun_nhdsLT_neg_two_fifths :
    Tendsto exampleDisconDegFun (𝓝[<] (-2 / 5 : ℝ)) (𝓝 (-8 / 125 : ℝ)) :=
  (((continuous_pow 3).continuousAt (x := (-2 / 5 : ℝ))).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun _ hx ↦
      (exampleDisconDegFun_of_lt_neg_two_fifths hx).symm) |>.trans_eq (by norm_num)

/-- Right limit of `exampleDisconDegFun` at `x = -2 / 5` equals `29 / 25`. -/
theorem tendsto_exampleDisconDegFun_nhdsGE_neg_two_fifths :
    Tendsto exampleDisconDegFun (𝓝[≥] (-2 / 5 : ℝ)) (𝓝 (29 / 25 : ℝ)) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ 2 + 1) (-2 / 5 : ℝ) :=
    ((continuous_pow 2).add continuous_const).continuousAt
  refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans_eq (by norm_num)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-2 / 5 : ℝ) < 2 / 5)),
    self_mem_nhdsWithin] with _ h1 h2
  exact (exampleDisconDegFun_of_mem_Ico ⟨h2, h1⟩).symm

/-- Jump discontinuity of `exampleDisconDegFun` at `x = -2 / 5` (`29 / 25 ≠ -8 / 125`). -/
theorem not_continuousAt_exampleDisconDegFun_neg_two_fifths :
    ¬ ContinuousAt exampleDisconDegFun (-2 / 5) := by
  intro hc
  have heq := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_exampleDisconDegFun_nhdsLT_neg_two_fifths
  rw [exampleDisconDegFun_of_mem_Ico ⟨le_rfl, by norm_num⟩] at heq; norm_num at heq

/-- Continuity of `exampleDisconDegFun` at `x = 2 / 5`. -/
theorem continuousAt_exampleDisconDegFun_two_fifths :
    ContinuousAt exampleDisconDegFun (2 / 5) := by
  rw [ContinuousAt, exampleDisconDegFun_of_two_fifths_le le_rfl, ← nhdsLT_sup_nhdsGE (2 / 5 : ℝ)]
  refine Tendsto.sup ?_ ?_
  · have hc : ContinuousAt (fun x : ℝ ↦ x ^ 2 + 1) (2 / 5) :=
      ((continuous_pow 2).add continuous_const).continuousAt
    refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans_eq (by norm_num)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (-2 / 5 : ℝ) < 2 / 5)),
      self_mem_nhdsWithin] with _ h1 h2
    exact (exampleDisconDegFun_of_mem_Ico ⟨h1.le, h2⟩).symm
  · have hc : ContinuousAt (fun x : ℝ ↦ 29 / 25 - Real.sqrt (x - 2 / 5)) (2 / 5) :=
      (continuous_const.sub (continuous_id.sub continuous_const).sqrt).continuousAt
    exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        (exampleDisconDegFun_of_two_fifths_le hx).symm)).trans_eq (by norm_num)

/-- Non-differentiability (point singularity) of `exampleDisconDegFun` at `x = 2 / 5`. -/
theorem not_differentiableAt_exampleDisconDegFun_two_fifths :
    ¬ DifferentiableAt ℝ exampleDisconDegFun (2 / 5) := by
  intro hdiff
  let seq : ℕ → ℝ := fun m ↦ 2 / 5 + (1 / ((m : ℝ) + 1)) ^ 2
  have hsq : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).pow 2
  have hseq_tend : Tendsto seq atTop (𝓝 (2 / 5 : ℝ)) := by
    convert (tendsto_const_nhds (x := (2 / 5 : ℝ))).add hsq using 2; norm_num
  have hlim : Tendsto (fun m : ℕ ↦ slope exampleDisconDegFun (2 / 5) (seq m))
      atTop (𝓝 (deriv exampleDisconDegFun (2 / 5))) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hseq_tend, Eventually.of_forall fun m ↦ ne_of_gt <| by
        dsimp [seq]; linarith [show 0 < (1 / ((m : ℝ) + 1)) ^ 2 by positivity]⟩)
  have hval : ∀ m : ℕ, slope exampleDisconDegFun (2 / 5) (seq m) = -(m + 1 : ℝ) := fun m ↦ by
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [slope_def_field, exampleDisconDegFun_of_two_fifths_le
        (by dsimp [seq]; linarith [sq_nonneg (1 / ((m : ℝ) + 1))]),
      exampleDisconDegFun_of_two_fifths_le le_rfl, sub_self, Real.sqrt_zero, sub_zero,
      show seq m - 2 / 5 = (1 / ((m : ℝ) + 1)) ^ 2 by dsimp [seq]; ring,
      Real.sqrt_sq (by positivity)]
    field_simp [hm]; ring
  simp_rw [hval] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let m : ℕ := max N (Nat.ceil |deriv exampleDisconDegFun (2 / 5)| + 2)
  have h2 : (Nat.ceil |deriv exampleDisconDegFun (2 / 5)| + 2 : ℝ) ≤ m := by
    exact_mod_cast le_max_right N _
  have hdist := hN m (le_max_left _ _)
  rw [Real.dist_eq] at hdist
  linarith [abs_lt.mp hdist, Nat.le_ceil |deriv exampleDisconDegFun (2 / 5)|,
    neg_abs_le (deriv exampleDisconDegFun (2 / 5))]

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `exampleDisconDegFun` on `(-1, -2 / 5)`,
`(-2 / 5, 2 / 5)`, and `(2 / 5, 1)`. -/
theorem contDiffOn_exampleDisconDegFun_pieces :
    ContDiffOn ℝ (⊤ : ℕ∞) exampleDisconDegFun (Set.Ioo (-1) (-2 / 5)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) exampleDisconDegFun (Set.Ioo (-2 / 5) (2 / 5)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) exampleDisconDegFun (Set.Ioo (2 / 5) 1) :=
  ⟨(contDiffOn_id.pow 3).congr fun _ hx ↦ exampleDisconDegFun_of_lt_neg_two_fifths hx.2,
    ((contDiffOn_id.pow 2).add (contDiffOn_const (c := (1 : ℝ)))).congr
      fun _ hx ↦ exampleDisconDegFun_of_mem_Ico ⟨hx.1.le, hx.2⟩,
    (contDiffOn_const.sub ((contDiffOn_id.sub contDiffOn_const).sqrt fun _ hx ↦ by
      dsimp; linarith [hx.1])).congr fun _ hx ↦ exampleDisconDegFun_of_two_fifths_le hx.1.le⟩

/-- Global interval integrability of `exampleDisconDegFun` on `[-1, 1]`. -/
theorem intervalIntegrable_exampleDisconDegFun :
    IntervalIntegrable exampleDisconDegFun volume (-1) 1 := by
  have ii {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g)
      (heq : Set.EqOn g exampleDisconDegFun (Set.Ioo a b)) :
      IntervalIntegrable exampleDisconDegFun volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr <|
      (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        heq measurableSet_Ioo
  exact ((ii (by norm_num) (continuous_pow 3) fun _ hx ↦
      (exampleDisconDegFun_of_lt_neg_two_fifths hx.2).symm).trans
    (ii (by norm_num) ((continuous_pow 2).add continuous_const) fun _ hx ↦
      (exampleDisconDegFun_of_mem_Ico ⟨hx.1.le, hx.2⟩).symm)).trans
    (ii (by norm_num) (continuous_const.sub (continuous_id.sub continuous_const).sqrt)
      fun _ hx ↦ (exampleDisconDegFun_of_two_fifths_le hx.1.le).symm)

/-- Absolute continuity of `exampleDisconDegFun` on `[1 / 5, 1]`, despite its interior point
singularity at `x = 2 / 5`. -/
theorem absolutelyContinuousOnInterval_exampleDisconDegFun :
    AbsolutelyContinuousOnInterval exampleDisconDegFun (1 / 5) 1 := by
  let g' : ℝ → ℝ := fun t ↦
    if t < 2 / 5 then 2 * t else -(1 / 2 : ℝ) * (t - 2 / 5) ^ (-1 / 2 : ℝ)
  have hcontL : ContinuousOn exampleDisconDegFun (Set.Icc (1 / 5) (2 / 5)) := by
    refine ((continuous_pow 2).add (continuous_const (y := (1 : ℝ)))).continuousOn.congr
      fun _ hx ↦ ?_
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact exampleDisconDegFun_of_mem_Ico ⟨by linarith [hx.1], hlt⟩
    · rw [exampleDisconDegFun_of_two_fifths_le le_rfl]; norm_num
  have hcontR : ContinuousOn exampleDisconDegFun (Set.Icc (2 / 5) 1) :=
    (continuous_const.sub (continuous_id.sub continuous_const).sqrt).continuousOn.congr
      fun _ hx ↦ exampleDisconDegFun_of_two_fifths_le hx.1
  have hcont : ContinuousOn exampleDisconDegFun (Set.uIcc (1 / 5) 1) := by
    rw [Set.uIcc_of_le (by norm_num),
      ← Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5) (by norm_num)]
    exact hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  have hderiv : ∀ t ∈ Set.Ioo (min (1 / 5 : ℝ) 1) (max (1 / 5 : ℝ) 1) \ {2 / 5},
      HasDerivAt exampleDisconDegFun (g' t) t := by
    intro t ⟨ht_oo, ht_ne⟩
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at ht_oo
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp ht_ne) with hlt | hgt
    · rw [show g' t = 2 * t from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      refine (by simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ) :
        HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [ht_oo.1] : (-2 / 5 : ℝ) < t) hlt] with _ hx
      exact exampleDisconDegFun_of_mem_Ico ⟨hx.1.le, hx.2⟩
    · rw [show g' t = -(1 / 2 : ℝ) * (t - 2 / 5) ^ (-1 / 2 : ℝ) from
        ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h.le)]
      have hdr := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
        (Or.inl (sub_pos.mpr hgt).ne')).comp t ((hasDerivAt_id t).sub_const _)).const_sub
        (29 / 25 : ℝ)
      refine (hdr.congr_deriv (by rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring)
        ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with _ hx
      exact exampleDisconDegFun_of_two_fifths_le_rpow hx.le
  have hintL : IntervalIntegrable g' volume (1 / 5) (2 / 5) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr <|
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).congr_fun
        (fun _ ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h).symm) measurableSet_Ioo
  have hintR : IntervalIntegrable g' volume (2 / 5) 1 := by
    have hr := ((intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := (3 / 5 : ℝ)) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right
      (2 / 5 : ℝ)).const_mul (-(1 / 2 : ℝ))
    simp only [zero_add, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num] at hr
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hr ⊢
    exact hr.congr_fun (fun _ ht ↦ (ite_eq_right_iff.mpr
      fun h ↦ absurd ht.1 (not_lt.mpr h.le)).symm) measurableSet_Ioo
  exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (Set.countable_singleton (2 / 5)) hderiv (hintL.trans hintR)

/-- Classical first derivative `-(1 / 2) * (x - 2 / 5) ^ (-1 / 2)` of `exampleDisconDegFun` on
`(2 / 5, ∞)`. -/
theorem iteratedDeriv_one_exampleDisconDegFun_of_gt_two_fifths {x : ℝ} (hx : 2 / 5 < x) :
    iteratedDeriv 1 exampleDisconDegFun x = -(1 / 2 : ℝ) * (x - 2 / 5) ^ (-1 / 2 : ℝ) := by
  have hdr := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
    (Or.inl (sub_pos.mpr hx).ne')).comp x ((hasDerivAt_id x).sub_const _)).const_sub
    (29 / 25 : ℝ)
  have hderiv : HasDerivAt exampleDisconDegFun
      (-(1 / 2 : ℝ) * (x - 2 / 5) ^ (-1 / 2 : ℝ)) x := by
    refine (hdr.congr_deriv (by rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring)
      ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with _ ht
    exact exampleDisconDegFun_of_two_fifths_le_rpow ht.le
  rw [iteratedDeriv_one, hderiv.deriv]

/-- Failure of `k = 1` absolute continuity on `[1 / 5, 1]` for `exampleDisconDegFun`: since
`iteratedDeriv 1 exampleDisconDegFun x = -(1 / 2) * (x - 2 / 5) ^ (-1 / 2)` is unbounded below on
`(2 / 5, 1]`, Theorem 3.2 (`errorestimate.thm`) does not apply at `k = 1` in Example 4.1
(`lpca_paper.tex:707`). -/
theorem not_absolutelyContinuousOnInterval_iteratedDeriv_one_exampleDisconDegFun :
    ¬ AbsolutelyContinuousOnInterval (iteratedDeriv 1 exampleDisconDegFun) (1 / 5) 1 := by
  intro hac
  have hcont : ContinuousOn (iteratedDeriv 1 exampleDisconDegFun) (Set.Icc (1 / 5) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1)] using hac.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddBelow_image hcont
  obtain ⟨m, hm⟩ := exists_nat_gt (-2 * B)
  let x : ℝ := 2 / 5 + (1 / ((m : ℝ) + 3)) ^ 2
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx_gt : 2 / 5 < x := by
    dsimp only [x]; linarith [show (0 : ℝ) < (1 / ((m : ℝ) + 3)) ^ 2 by positivity]
  have hx_le : x ≤ 1 := by
    have hsq : (1 / ((m : ℝ) + 3)) ^ 2 ≤ 1 / 9 := by
      have h1 : 1 / ((m : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm3
      nlinarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 3) by positivity]
    dsimp only [x]; linarith
  have hx_mem : x ∈ Set.Icc (1 / 5 : ℝ) 1 := ⟨by linarith, hx_le⟩
  have hBx : B ≤ iteratedDeriv 1 exampleDisconDegFun x := hB ⟨x, hx_mem, rfl⟩
  have hval : iteratedDeriv 1 exampleDisconDegFun x = -((m : ℝ) + 3) / 2 := by
    rw [iteratedDeriv_one_exampleDisconDegFun_of_gt_two_fifths hx_gt]
    have hsub : x - 2 / 5 = (1 / ((m : ℝ) + 3)) ^ 2 := by dsimp only [x]; ring
    have hinv_nn : 0 ≤ 1 / ((m : ℝ) + 3) := div_nonneg zero_le_one (by linarith)
    rw [hsub, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hinv_nn]
    simp only [one_div, inv_inv]; ring
  rw [hval] at hBx; linarith

/-! ### 2. Smooth $C^1$ benchmark $x |x|$ -/

/-- Smooth $C^1$ benchmark function `f(x) = x |x|` on `ℝ`. -/
def exampleSmoothC1Fun (x : ℝ) : ℝ := x * |x|

/-- Definitional formula for `exampleSmoothC1Fun`. -/
theorem exampleSmoothC1Fun_def : exampleSmoothC1Fun = fun x ↦ x * |x| := by rfl

/-- Pointwise evaluation formula for `exampleSmoothC1Fun`. -/
@[simp, grind =]
theorem exampleSmoothC1Fun_apply (x : ℝ) : exampleSmoothC1Fun x = x * |x| := by rfl

/-- Classical derivative `f'(x) = 2 |x|` of `exampleSmoothC1Fun` everywhere on `ℝ`. -/
theorem hasDerivAt_exampleSmoothC1Fun (x : ℝ) : HasDerivAt exampleSmoothC1Fun (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    refine (((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * t ^ 2) _ x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with t ht
    rw [exampleSmoothC1Fun_apply, abs_of_neg ht]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_abs : Continuous (abs : ℝ → ℝ)).continuousAt (x := 0)
        ).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    dsimp only; rw [zero_add, exampleSmoothC1Fun_apply, exampleSmoothC1Fun_apply, abs_zero,
      mul_zero, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]
  · rw [abs_of_pos hx]
    refine (by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [exampleSmoothC1Fun_apply, abs_of_pos ht]; ring

/-- Formula `deriv exampleSmoothC1Fun = fun x ↦ 2 * |x|` on `ℝ`. -/
theorem deriv_exampleSmoothC1Fun : deriv exampleSmoothC1Fun = fun x ↦ 2 * |x| :=
  funext fun x ↦ (hasDerivAt_exampleSmoothC1Fun x).deriv

/-- `exampleSmoothC1Fun` is continuously differentiable (`ContDiff ℝ 1`) on `ℝ`. -/
theorem contDiff_one_exampleSmoothC1Fun : ContDiff ℝ 1 exampleSmoothC1Fun :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_exampleSmoothC1Fun x).differentiableAt,
    by rw [deriv_exampleSmoothC1Fun]; exact continuous_const.mul continuous_abs⟩

/-- Second-order non-differentiability of `exampleSmoothC1Fun` at `x = 0`. -/
theorem not_differentiableAt_deriv_exampleSmoothC1Fun_zero :
    ¬ DifferentiableAt ℝ (deriv exampleSmoothC1Fun) 0 := by
  rw [deriv_exampleSmoothC1Fun]; intro hdiff
  exact not_differentiableAt_abs_zero (by simpa [mul_assoc] using hdiff.const_mul (1 / 2 : ℝ))

/-- Absolute continuity of `iteratedDeriv m exampleSmoothC1Fun` on `[-1, 1]` for all `m ≤ 1`. -/
theorem absolutelyContinuousOnInterval_exampleSmoothC1Fun :
    ∀ m ≤ 1, AbsolutelyContinuousOnInterval (iteratedDeriv m exampleSmoothC1Fun) (-1) 1 := by
  intro m hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · rw [iteratedDeriv_zero]
    exact contDiff_one_exampleSmoothC1Fun.contDiffOn.absolutelyContinuousOnInterval
  · rw [iteratedDeriv_one, deriv_exampleSmoothC1Fun]
    exact (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y)
        zero_le_two).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Exact Chebyshev variation seminorm `‖f'‖_T = 2π` of `iteratedDeriv 1 exampleSmoothC1Fun` on
`[-1, 1]`. -/
theorem chebyshevTNorm_deriv_exampleSmoothC1Fun :
    Polynomial.Chebyshev.chebyshevTNorm (-1) 1 (iteratedDeriv 1 exampleSmoothC1Fun) =
      2 * Real.pi := by
  rw [Polynomial.Chebyshev.chebyshevTNorm_def, iteratedDeriv_one, deriv_exampleSmoothC1Fun]
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
      |deriv (fun x : ℝ ↦ 2 * |x|)
        (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))| = 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with θ hne hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    rw [Polynomial.Chebyshev.affineIntervalMap_neg_one_one]
    have hcos_ne : Real.cos θ ≠ 0 := by
      rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hne) with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hlt⟩).ne'
      · have hp := Real.cos_pos_of_mem_Ioo (x := Real.pi - θ) ⟨by linarith [hmem.2], by linarith⟩
        rw [Real.cos_pi_sub] at hp; linarith
    rcases lt_or_gt_of_ne hcos_ne with hlt | hgt
    · have hd : HasDerivAt (fun x : ℝ ↦ 2 * |x|) (-2) (Real.cos θ) :=
        ((((hasDerivAt_id' (Real.cos θ)).const_mul (-2 : ℝ)).congr_deriv
          (by ring)).congr_of_eventuallyEq <| by
          filter_upwards [Iio_mem_nhds hlt] with x hx; rw [abs_of_neg hx]; ring)
      rw [hd.deriv]; norm_num
    · have hd : HasDerivAt (fun x : ℝ ↦ 2 * |x|) 2 (Real.cos θ) :=
        ((((hasDerivAt_id' (Real.cos θ)).const_mul (2 : ℝ)).congr_deriv
          (by ring)).congr_of_eventuallyEq <| by
          filter_upwards [Ioi_mem_nhds hgt] with x hx; rw [abs_of_pos hx])
      rw [hd.deriv]; norm_num
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm]

/-- Classical second derivative of `exampleSmoothC1Fun` equals `2` on `(0, ∞)`. -/
theorem iteratedDeriv_two_exampleSmoothC1Fun_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 exampleSmoothC1Fun x = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_exampleSmoothC1Fun]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * |t|) 2 x :=
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hx] with t ht; rw [abs_of_pos ht]
  exact hd.deriv

/-- Classical second derivative of `exampleSmoothC1Fun` equals `-2` on `(-∞, 0)`. -/
theorem iteratedDeriv_two_exampleSmoothC1Fun_of_neg {x : ℝ} (hx : x < 0) :
    iteratedDeriv 2 exampleSmoothC1Fun x = -2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_exampleSmoothC1Fun]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * |t|) (-2) x :=
    (((hasDerivAt_id' x).const_mul (-2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hx] with t ht; rw [abs_of_neg ht]; ring
  exact hd.deriv

/-- Failure of `k = 2` absolute continuity on `[-1, 1]` for `exampleSmoothC1Fun`: since
`iteratedDeriv 2 exampleSmoothC1Fun` jumps from `-2` to `2` at `x = 0`, Theorem 3.2
(`errorestimate.thm`) does not apply at `k = 2` in Example 4.2 (`SmoothPPC.ex`,
`lpca_paper.tex:755–761`). -/
theorem not_absolutelyContinuousOnInterval_iteratedDeriv_two_exampleSmoothC1Fun :
    ¬ AbsolutelyContinuousOnInterval (iteratedDeriv 2 exampleSmoothC1Fun) (-1) 1 := by
  intro hac
  have hcont : ContinuousOn (iteratedDeriv 2 exampleSmoothC1Fun) (Set.Icc (-1) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hac.continuousOn
  have h0 : ContinuousWithinAt (iteratedDeriv 2 exampleSmoothC1Fun) (Set.Icc (-1) 1) 0 :=
    hcont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  have hseq_pos : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝[Set.Icc (-1) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun m ↦ ⟨by
        linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity],
        div_le_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩⟩
  have hseq_neg : Tendsto (fun m : ℕ ↦ -(1 / ((m : ℝ) + 1))) atTop (𝓝[Set.Icc (-1) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
        Eventually.of_forall fun m ↦ ⟨by
          have h1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
            div_le_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
          linarith, by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]⟩⟩
  have hlim_pos : Tendsto (fun m : ℕ ↦ iteratedDeriv 2 exampleSmoothC1Fun (1 / ((m : ℝ) + 1)))
      atTop (𝓝 (iteratedDeriv 2 exampleSmoothC1Fun 0)) := h0.tendsto.comp hseq_pos
  have hlim_neg : Tendsto (fun m : ℕ ↦ iteratedDeriv 2 exampleSmoothC1Fun (-(1 / ((m : ℝ) + 1))))
      atTop (𝓝 (iteratedDeriv 2 exampleSmoothC1Fun 0)) := h0.tendsto.comp hseq_neg
  have h2 : iteratedDeriv 2 exampleSmoothC1Fun 0 = 2 := tendsto_nhds_unique hlim_pos
    (tendsto_const_nhds.congr fun m ↦
      (iteratedDeriv_two_exampleSmoothC1Fun_of_pos (by positivity)).symm)
  have hn2 : iteratedDeriv 2 exampleSmoothC1Fun 0 = -2 := tendsto_nhds_unique hlim_neg
    (tendsto_const_nhds.congr fun m ↦
      (iteratedDeriv_two_exampleSmoothC1Fun_of_neg (neg_lt_zero.mpr (by positivity))).symm)
  linarith

/-- For every `M ≥ 1`, the midpoint node of the uniform `(2 * M)`-cell subdivision of `[-1, 1]`
equals `0`. -/
theorem uniform_even_pts_mid {M : ℕ} (hM : 1 ≤ M) :
    (IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) (2 * M) (by omega)).pts
      ⟨M, by rw [IntervalSubdivision.uniform_n]; omega⟩ = 0 := by
  change (IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) (2 * M) (by omega)).pts
    (⟨M, by omega⟩ : Fin (2 * M + 1)) = 0
  rw [IntervalSubdivision.uniform_pts]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hM0]; ring

/-- On every even uniform subdivision of `[-1, 1]` (`N = 2 * M`), `exampleSmoothC1Fun` restricts
on each cell `j` to `-x ^ 2` when `j < M` and to `x ^ 2` when `M ≤ j`. -/
theorem exampleSmoothC1Fun_eqOn_uniform_even {M : ℕ} (hM : 1 ≤ M) (j : Fin (2 * M)) :
    let P := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) (2 * M) (by omega)
    (j.1 < M ∧ Set.EqOn exampleSmoothC1Fun (fun x ↦ -x ^ 2) (cellIcc P j)) ∨
      (M ≤ j.1 ∧ Set.EqOn exampleSmoothC1Fun (fun x ↦ x ^ 2) (cellIcc P j)) := by
  intro P; have hmid := uniform_even_pts_mid hM
  let jP : Fin P.n := j.cast (IntervalSubdivision.uniform_n _ (2 * M) _).symm
  let midIdx : Fin (P.n + 1) := ⟨M, by rw [IntervalSubdivision.uniform_n]; omega⟩
  have hcc : cellIcc P j = Set.Icc (cellLeftPt P jP) (cellRightPt P jP) := cellIcc_def P jP
  rcases lt_or_ge j.1 M with hlt | hge
  · refine Or.inl ⟨hlt, fun x hx ↦ ?_⟩
    rw [hcc, cellRightPt_def] at hx
    have hle : x ≤ 0 := hx.2.trans ((P.monotone (show jP.succ ≤ midIdx from
      Fin.le_def.mpr hlt)).trans_eq hmid)
    rw [exampleSmoothC1Fun_apply, abs_of_nonpos hle]; ring
  · refine Or.inr ⟨hge, fun x hx ↦ ?_⟩
    rw [hcc, cellLeftPt_def] at hx
    have hle : 0 ≤ x := (hmid.symm.trans_le (P.monotone
      (show midIdx ≤ jP.castSucc from Fin.le_def.mpr hge))).trans hx.1
    rw [exampleSmoothC1Fun_apply, abs_of_nonneg hle]; ring

/-- Any quadratic polynomial `y ↦ a₀ + a₁ * y + a₂ * y ^ 2` has vanishing discrete Chebyshev
quadrature coefficient `chebyshevQuadCoeff _ n d = 0` whenever `3 ≤ d` and `d + 2 < 2 * n`. -/
theorem chebyshevQuadCoeff_quad_eq_zero (a₀ a₁ a₂ : ℝ) {n d : ℕ}
    (hd1 : 3 ≤ d) (hd2 : d + 2 < 2 * n) :
    Polynomial.Chebyshev.chebyshevQuadCoeff (fun y : ℝ ↦ a₀ + a₁ * y + a₂ * y ^ 2) n d = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hT_zero : ∀ m ≤ 2, Polynomial.Chebyshev.chebyshevQuadCoeff
      (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval y) n d = 0 := by
    intro m hm
    have h1 : ¬ (2 * n) ∣ (m + d) := by
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp only [mul_zero] at hk; omega
      · have hle : 2 * n ≤ 2 * n * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        omega
    have h2 : ¬ (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) := by
      rintro ⟨k, hk⟩
      rcases le_or_gt 0 k with hk0 | hk0
      · have : 0 ≤ 2 * (n : ℤ) * k := mul_nonneg (by omega) hk0
        omega
      · have hle : k ≤ -1 := by omega
        have : 2 * (n : ℤ) * k ≤ -(2 * (n : ℤ)) := by nlinarith
        omega
    rw [Polynomial.Chebyshev.chebyshevQuadCoeff_eval_T hn1 m d,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
  have heq : (fun y : ℝ ↦ a₀ + a₁ * y + a₂ * y ^ 2) = fun y : ℝ ↦
      (a₀ + a₂ / 2) * (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval y +
        a₁ * (Polynomial.Chebyshev.T ℝ (1 : ℕ)).eval y +
        (a₂ / 2) * (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval y := by
    ext y
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.T_zero,
      Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow]
    ring
  rw [heq]
  simp only [Polynomial.Chebyshev.chebyshevQuadCoeff_add,
    Polynomial.Chebyshev.chebyshevQuadCoeff_const_mul,
    hT_zero 0 (by omega), hT_zero 1 (by omega), hT_zero 2 (by omega), mul_zero, add_zero]

/-- If `g` agrees with a quadratic polynomial `x ↦ a₀ + a₁ * x + a₂ * x ^ 2` on `[c, d]`
(`c ≤ d`), then for every `3 ≤ n_p`, `1 ≤ n_q`, and `n_p + n_q ≤ 2 * n - 2`, the last row of
`pctAMatrix c d g n n_p n_q` vanishes identically and hence its determinant is `0`. -/
theorem pctAMatrix_det_eq_zero_of_eqOn_quad {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ℝ}
    (a₀ a₁ a₂ : ℝ) (heq : Set.EqOn g (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) (Set.Icc c d))
    {n n_p n_q : ℕ} (hnp : 3 ≤ n_p) (hnq : 1 ≤ n_q) (hd : n_p + n_q ≤ 2 * n - 2) :
    (pctAMatrix c d g n n_p n_q).det = 0 := by
  let r₀ : Fin n_q := ⟨n_q - 1, by omega⟩
  refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ ?_
  let k : ℕ := n_p + (n_q - 1 - s.1)
  have hk_ge : 3 ≤ k := by dsimp only [k]; omega
  have hk_lt : k + 2 < 2 * n := by have := s.isLt; dsimp only [k]; omega
  have hidx : (n_p : ℤ) + (r₀.1 : ℤ) - (s.1 : ℤ) = (k : ℤ) := by
    have := s.isLt; dsimp only [r₀, k]; omega
  rw [pctAMatrix_apply, hidx, PowerSeries.seqCoeff_ofNat, pctSeq_of_pos _ _ _ _ (by omega)]
  have hcongr : Polynomial.Chebyshev.chebyshevQuadCoeff
      (g ∘ Polynomial.Chebyshev.affineIntervalMap c d) n k =
      Polynomial.Chebyshev.chebyshevQuadCoeff
        ((fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2) ∘
          Polynomial.Chebyshev.affineIntervalMap c d) n k := by
    rw [Polynomial.Chebyshev.chebyshevQuadCoeff_def, Polynomial.Chebyshev.chebyshevQuadCoeff_def]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply,
      heq (Polynomial.Chebyshev.affineIntervalMap_mem_Icc hcd
        (Polynomial.Chebyshev.chebyshevQuadNode_mem_Icc n l))]
  let u : ℝ := c + (d - c) / 2
  let v : ℝ := (d - c) / 2
  have hquad : ((fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2) ∘
      Polynomial.Chebyshev.affineIntervalMap c d) =
      fun y : ℝ ↦ (a₀ + a₁ * u + a₂ * u ^ 2) + (a₁ * v + 2 * a₂ * u * v) * y +
        (a₂ * v ^ 2) * y ^ 2 := by
    ext y; simp only [Function.comp_apply, Polynomial.Chebyshev.affineIntervalMap_def, u, v]
    ring
  rw [hcongr, hquad]
  exact chebyshevQuadCoeff_quad_eq_zero _ _ _ hk_ge hk_lt

/-- On every cell `j` of every even uniform subdivision `N = 2 * M` (`M ≥ 1`) of `[-1, 1]`,
`exampleSmoothC1Fun` agrees with `-x ^ 2` or `x ^ 2`, causing Toeplitz rank collapse
`(pctAMatrix (cellLeftPt P j) (cellRightPt P j) exampleSmoothC1Fun n n_p n_q).det = 0` whenever
`3 ≤ n_p`, `1 ≤ n_q`, and `n_p + n_q ≤ 2 * n - 2`. -/
theorem pctAMatrix_det_exampleSmoothC1Fun_uniform_even_eq_zero {M : ℕ} (hM : 1 ≤ M)
    (j : Fin (2 * M)) {n n_p n_q : ℕ} (hnp : 3 ≤ n_p) (hnq : 1 ≤ n_q)
    (hd : n_p + n_q ≤ 2 * n - 2) :
    let P := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) (2 * M) (by omega)
    (pctAMatrix (cellLeftPt P j) (cellRightPt P j) exampleSmoothC1Fun n n_p n_q).det = 0 := by
  intro P
  let jP : Fin P.n := j.cast (IntervalSubdivision.uniform_n _ (2 * M) _).symm
  have hcc : cellIcc P j = Set.Icc (cellLeftPt P jP) (cellRightPt P jP) := cellIcc_def P jP
  change (pctAMatrix (cellLeftPt P jP) (cellRightPt P jP) exampleSmoothC1Fun n n_p n_q).det = 0
  rcases exampleSmoothC1Fun_eqOn_uniform_even hM j with ⟨_, heq⟩ | ⟨_, heq⟩
  · exact pctAMatrix_det_eq_zero_of_eqOn_quad (cellLeftPt_le_cellRightPt P jP) 0 0 (-1)
      (fun x hx ↦ by rw [← hcc] at hx; rw [heq hx]; ring) hnp hnq hd
  · exact pctAMatrix_det_eq_zero_of_eqOn_quad (cellLeftPt_le_cellRightPt P jP) 0 0 1
      (fun x hx ↦ by rw [← hcc] at hx; rw [heq hx]; ring) hnp hnq hd

/-- Concrete Toeplitz rank collapse on cell `[-1, 0]` of `exampleSmoothC1Fun` for
`(n, n_p, n_q) = (10, 3, 1)`. -/
theorem pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_ten_eq_zero :
    (pctAMatrix (-1) 0 exampleSmoothC1Fun 10 3 1).det = 0 :=
  pctAMatrix_det_eq_zero_of_eqOn_quad (by norm_num : (-1 : ℝ) ≤ 0) 0 0 (-1)
    (fun x hx ↦ by rw [exampleSmoothC1Fun_apply, abs_of_nonpos hx.2]; ring)
    (by decide) (by decide) (by decide)

/-- Concrete Toeplitz rank collapse on cell `[-1, 0]` of `exampleSmoothC1Fun` for Table 2's
parameters `(n, n_p, n_q) = (200, 20, 20)` (`SmoothPPC.tab`, `lpca_paper.tex:764`). -/
theorem pctAMatrix_det_exampleSmoothC1Fun_neg_one_zero_twoHundred_eq_zero :
    (pctAMatrix (-1) 0 exampleSmoothC1Fun 200 20 20).det = 0 :=
  pctAMatrix_det_eq_zero_of_eqOn_quad (by norm_num : (-1 : ℝ) ≤ 0) 0 0 (-1)
    (fun x hx ↦ by rw [exampleSmoothC1Fun_apply, abs_of_nonpos hx.2]; ring)
    (by decide) (by decide) (by decide)

/-- Exact pointwise classical derivative of `iteratedDeriv 1 exampleSmoothC1Fun` on `ℝ`. -/
theorem deriv_iteratedDeriv_one_exampleSmoothC1Fun_apply (x : ℝ) :
    deriv (iteratedDeriv 1 exampleSmoothC1Fun) x =
      if 0 < x then (2 : ℝ) else if x < 0 then -2 else 0 := by
  rw [iteratedDeriv_one, deriv_exampleSmoothC1Fun]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * |t|) (-2) x :=
      (((hasDerivAt_id' x).const_mul (-2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds hx] with t ht; rw [abs_of_neg ht]; ring
    exact hd.deriv
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    exact deriv_zero_of_not_differentiableAt (by
      rw [← deriv_exampleSmoothC1Fun]; exact not_differentiableAt_deriv_exampleSmoothC1Fun_zero)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * |t|) 2 x :=
      (((hasDerivAt_id' x).const_mul (2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hx] with t ht; rw [abs_of_pos ht]
    exact hd.deriv

/-- Global bound `|deriv (iteratedDeriv 1 exampleSmoothC1Fun) x| ≤ 2` on `ℝ`. -/
theorem abs_deriv_iteratedDeriv_one_exampleSmoothC1Fun_le (x : ℝ) :
    |deriv (iteratedDeriv 1 exampleSmoothC1Fun) x| ≤ 2 := by
  rw [deriv_iteratedDeriv_one_exampleSmoothC1Fun_apply]; split_ifs <;> norm_num

/-- Cellwise interval integrability of `(iteratedDeriv 1 exampleSmoothC1Fun)' ∘ G_{c, d} ∘ cos`
on `[0, π]` for any `[c, d]`. -/
theorem intervalIntegrable_deriv_iteratedDeriv_one_exampleSmoothC1Fun (c d : ℝ) :
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 1 exampleSmoothC1Fun)
      (Polynomial.Chebyshev.affineIntervalMap c d (Real.cos θ))) volume 0 Real.pi := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun ?_ ?_
  · exact ((measurable_deriv (iteratedDeriv 1 exampleSmoothC1Fun)).comp
      ((Polynomial.Chebyshev.continuous_affineIntervalMap c d).comp
        Real.continuous_cos).measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    simpa only [Real.norm_eq_abs, abs_two] using
      abs_deriv_iteratedDeriv_one_exampleSmoothC1Fun_le _

/-- Upper bound `pipctConstK' P exampleSmoothC1Fun 1 ≤ 12` for every subdivision `P` of
`[-1, 1]`. -/
theorem pipctConstK'_exampleSmoothC1Fun_le (P : IntervalSubdivision (-1) 1) :
    pipctConstK' P exampleSmoothC1Fun 1 ≤ 12 := by
  rw [pipctConstK'_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hT : Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j)
      (iteratedDeriv 1 exampleSmoothC1Fun) ≤ Real.pi * 2 :=
    chebyshevTNorm_le_pi_mul_bound (a_le_cellLeftPt P j) (cellLeftPt_le_cellRightPt P j)
      (cellRightPt_le_b P j) (fun x _ ↦ abs_deriv_iteratedDeriv_one_exampleSmoothC1Fun_le x)
      (intervalIntegrable_deriv_iteratedDeriv_one_exampleSmoothC1Fun _ _)
  have hpi : 0 ≤ ((1 : ℕ) : ℝ) * Real.pi := by positivity
  have hdiv : 6 * Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j)
      (iteratedDeriv 1 exampleSmoothC1Fun) / (((1 : ℕ) : ℝ) * Real.pi) ≤
      6 * (Real.pi * 2) / (((1 : ℕ) : ℝ) * Real.pi) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num)) hpi
  refine hdiv.trans_eq ?_; field_simp [Real.pi_ne_zero]; norm_num

/-- Valid `k = 1` piecewise Chebyshev `L^1` error estimate (`sum_chebIntervalApprox_l1_le`) for
`exampleSmoothC1Fun` across any strict subdivision `P` of `[-1, 1]`. -/
theorem sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun (P : IntervalSubdivision (-1) 1)
    (hstrict : StrictMono P.pts) {n : ℕ} (hn : 3 ≤ n) {n_p n_q : Fin P.n → ℕ}
    (hnp : ∀ j, 2 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j) (hd : ∀ j, n_p j + n_q j ≤ n + 1) :
    ∑ j : Fin P.n,
        (∫ t in cellLeftPt P j..cellRightPt P j,
          |exampleSmoothC1Fun t - chebIntervalApprox (cellLeftPt P j) (cellRightPt P j)
            exampleSmoothC1Fun (n_p j + n_q j) n t|) ≤
      6 * P.mesh ^ 2 * pipctDeltaStar P.hn 1 3 n n_p n_q := by
  have hbase := sum_chebIntervalApprox_l1_le P hstrict (k := 1) (n₀ := 3) (n := n)
    le_rfl (by omega) hn hnp hnq1 (fun j ↦ by have := hd j; omega)
    absolutelyContinuousOnInterval_exampleSmoothC1Fun
    (fun j ↦ intervalIntegrable_deriv_iteratedDeriv_one_exampleSmoothC1Fun _ _)
  have hδ : 0 ≤ pipctDeltaStar P.hn 1 3 n n_p n_q := (pipctDeltaStar_pos P.hn hn hnp).le
  have hK := pipctConstK'_exampleSmoothC1Fun_le P
  have hpre : 0 ≤ (P.mesh / 2) ^ (1 + 1) * (1 - (-1 : ℝ)) :=
    mul_nonneg (pow_nonneg (div_nonneg P.mesh_nonneg zero_le_two) _) (by norm_num)
  refine hbase.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hpre) hδ).trans_eq
    ?_)
  ring

/-- Uniform-mesh specialization (`N ≥ 1`) of the valid `k = 1` piecewise Chebyshev `L^1` error
estimate for `exampleSmoothC1Fun`, yielding explicit `O(N⁻²)` convergence. -/
theorem sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun_uniform {N : ℕ} (hN : 0 < N)
    {n : ℕ} (hn : 3 ≤ n) {n_p n_q : Fin N → ℕ}
    (hnp : ∀ j, 2 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j) (hd : ∀ j, n_p j + n_q j ≤ n + 1) :
    let P := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) N hN
    ∑ j : Fin N,
        (∫ t in cellLeftPt P j..cellRightPt P j,
          |exampleSmoothC1Fun t - chebIntervalApprox (cellLeftPt P j) (cellRightPt P j)
            exampleSmoothC1Fun (n_p j + n_q j) n t|) ≤
      (24 / (N : ℝ) ^ 2) * pipctDeltaStar hN 1 3 n n_p n_q := by
  intro P
  have hbase := sum_chebIntervalApprox_l1_le_exampleSmoothC1Fun P
    (IntervalSubdivision.strictMono_uniform (by norm_num : (-1 : ℝ) < 1) N hN) hn hnp hnq1 hd
  refine hbase.trans_eq ?_
  dsimp only [P]
  exact congrArg (· * pipctDeltaStar hN 1 3 n n_p n_q)
    (by rw [IntervalSubdivision.mesh_uniform (by norm_num : (-1 : ℝ) ≤ 1) N hN]; ring)

/-! ### 3. Multi-cell (`N = 2`, `k = 2 > 1`) intended-domain joint non-vacuity witness -/

/-- Multi-cell intended-domain witness function `f(x) = x ^ 7` on `[-1, 1]`. -/
def pipctWitnessFun (x : ℝ) : ℝ := x ^ 7

/-- Definitional formula for `pipctWitnessFun`. -/
theorem pipctWitnessFun_def : pipctWitnessFun = fun x ↦ x ^ 7 := by rfl

/-- Pointwise evaluation formula for `pipctWitnessFun`. -/
@[simp, grind =]
theorem pipctWitnessFun_apply (x : ℝ) : pipctWitnessFun x = x ^ 7 := by rfl

private lemma chebQuadCoeff_T_ten {m d : ℕ} (hd : 1 ≤ d ∧ d ≤ 12) (hm : m ≤ 7) :
    Polynomial.Chebyshev.chebyshevQuadCoeff
        (fun x ↦ (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval x) 10 d =
      if d = m then 1 else 0 := by
  have h1 : ¬ 2 * 10 ∣ m + d := fun ⟨_, _⟩ ↦ by omega
  rw [Polynomial.Chebyshev.chebyshevQuadCoeff_eval_T (by omega) m d,
    ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_add]
  by_cases hdm : d = m
  · subst hdm; simp
  · have h2 : ¬ (2 * (10 : ℤ)) ∣ ((m : ℤ) - d) := fun ⟨_, _⟩ ↦ by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hdm]

private lemma det_pipctWitness_cell_6_7 {a b s : ℝ} (hs : s ^ 2 = 1)
    (hmap : ∀ y : ℝ, Polynomial.Chebyshev.affineIntervalMap a b y = (y + s) / 2) :
    (pctAMatrix a b pipctWitnessFun 10 6 1).det = s * 7 / 4096 ∧
      (pctAMatrix a b pipctWitnessFun 10 7 1).det = 1 / 8192 := by
  have step : ∀ (n : ℕ) (y : ℝ), (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)).eval y =
      2 * y * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval y -
        (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval y := fun n y ↦ by
    have h := congrArg (fun p : ℝ[X] ↦ p.eval y) (Polynomial.Chebyshev.T_add_two (R := ℝ) n)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h
    push_cast; exact h
  have heq : (pipctWitnessFun ∘ Polynomial.Chebyshev.affineIntervalMap a b) = fun y ↦
      (1 / 8192 : ℝ) * (Polynomial.Chebyshev.T ℝ (7 : ℕ)).eval y +
        (s * 7 / 4096) * (Polynomial.Chebyshev.T ℝ (6 : ℕ)).eval y +
        (91 / 8192) * (Polynomial.Chebyshev.T ℝ (5 : ℕ)).eval y +
        (s * 91 / 2048) * (Polynomial.Chebyshev.T ℝ (4 : ℕ)).eval y +
        (1001 / 8192) * (Polynomial.Chebyshev.T ℝ (3 : ℕ)).eval y +
        (s * 1001 / 4096) * (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval y +
        (3003 / 8192) * (Polynomial.Chebyshev.T ℝ (1 : ℕ)).eval y +
        (s * 429 / 2048) * (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval y := by
    ext y; rw [Function.comp_apply, pipctWitnessFun_apply, hmap]
    let T (k : ℤ) : ℝ := (Polynomial.Chebyshev.T ℝ k).eval y
    have h0 : T 0 = 1 := by simp [T, Polynomial.Chebyshev.T_zero]
    have h1 : T 1 = y := by simp [T, Polynomial.Chebyshev.T_one]
    have h2 : T 2 = 2 * y ^ 2 - 1 := by simp [T, Polynomial.Chebyshev.T_two]
    have h3 : T 3 = 4 * y ^ 3 - 3 * y :=
      (step 1 y).trans (by change 2 * y * T 2 - T 1 = _; rw [h2, h1]; ring)
    have h4 : T 4 = 8 * y ^ 4 - 8 * y ^ 2 + 1 :=
      (step 2 y).trans (by change 2 * y * T 3 - T 2 = _; rw [h3, h2]; ring)
    have h5 : T 5 = 16 * y ^ 5 - 20 * y ^ 3 + 5 * y :=
      (step 3 y).trans (by change 2 * y * T 4 - T 3 = _; rw [h4, h3]; ring)
    have h6 : T 6 = 32 * y ^ 6 - 48 * y ^ 4 + 18 * y ^ 2 - 1 :=
      (step 4 y).trans (by change 2 * y * T 5 - T 4 = _; rw [h5, h4]; ring)
    have h7 : T 7 = 64 * y ^ 7 - 112 * y ^ 5 + 56 * y ^ 3 - 7 * y :=
      (step 5 y).trans (by change 2 * y * T 6 - T 5 = _; rw [h6, h5]; ring)
    change _ = (1 / 8192 : ℝ) * T 7 + (s * 7 / 4096) * T 6 + (91 / 8192) * T 5 +
      (s * 91 / 2048) * T 4 + (1001 / 8192) * T 3 + (s * 1001 / 4096) * T 2 +
      (3003 / 8192) * T 1 + (s * 429 / 2048) * T 0
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  have det_eq (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 12) :
      (pctAMatrix a b pipctWitnessFun 10 d 1).det =
        (1 / 8192 : ℝ) * (if d = 7 then 1 else 0) + (s * 7 / 4096) * (if d = 6 then 1 else 0) +
          (91 / 8192) * (if d = 5 then 1 else 0) + (s * 91 / 2048) * (if d = 4 then 1 else 0) +
          (1001 / 8192) * (if d = 3 then 1 else 0) +
          (s * 1001 / 4096) * (if d = 2 then 1 else 0) +
          (3003 / 8192) * (if d = 1 then 1 else 0) +
          (s * 429 / 2048) * (if d = 0 then 1 else 0) := by
    have c := fun m hm ↦ chebQuadCoeff_T_ten ⟨hd1, hd2⟩ (m := m) hm
    rw [Matrix.det_fin_one, pctAMatrix_apply, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero,
      PowerSeries.seqCoeff_ofNat, pctSeq_of_pos _ _ _ _ hd1, heq]
    simp only [Polynomial.Chebyshev.chebyshevQuadCoeff_add,
      Polynomial.Chebyshev.chebyshevQuadCoeff_const_mul,
      c 7 (by omega), c 6 (by omega), c 5 (by omega), c 4 (by omega),
      c 3 (by omega), c 2 (by omega), c 1 (by omega), c 0 (by omega)]
  exact ⟨by rw [det_eq 6 (by omega) (by omega)]; norm_num,
    by rw [det_eq 7 (by omega) (by omega)]; norm_num⟩

private lemma det_pipctWitness_cells :
    (pctAMatrix (-1) 0 pipctWitnessFun 10 6 1).det = -7 / 4096 ∧
      (pctAMatrix (-1) 0 pipctWitnessFun 10 7 1).det = 1 / 8192 ∧
      (pctAMatrix 0 1 pipctWitnessFun 10 6 1).det = 7 / 4096 ∧
      (pctAMatrix 0 1 pipctWitnessFun 10 7 1).det = 1 / 8192 := by
  have h0 := det_pipctWitness_cell_6_7 (a := -1) (b := 0) (s := -1) (by norm_num) fun y ↦ by
    rw [Polynomial.Chebyshev.affineIntervalMap_def]; ring
  have h1 := det_pipctWitness_cell_6_7 (a := 0) (b := 1) (s := 1) (by norm_num) fun y ↦ by
    rw [Polynomial.Chebyshev.affineIntervalMap_def]; ring
  rw [show (-1 : ℝ) * 7 / 4096 = -7 / 4096 by norm_num] at h0
  rw [show (1 : ℝ) * 7 / 4096 = 7 / 4096 by norm_num] at h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

private lemma pctDenPoly_one_eq_cell (a b : ℝ) (f : ℝ → ℝ) {n n_p : ℕ}
    (hA : (pctAMatrix a b f n n_p 1).det ≠ 0) :
    pctDenPoly a b f n n_p 1 = 1 - Polynomial.C ((pctAMatrix a b f n (n_p + 1) 1).det /
      (pctAMatrix a b f n n_p 1).det) * Polynomial.X := by
  let Q := pctDenPoly a b f n n_p 1
  have h0 : Q.coeff 0 = 1 :=
    (Polynomial.coeff_zero_eq_eval_zero Q).trans (eval_zero_pctDenPoly hA)
  have h1 : Q.coeff 1 = -((pctAMatrix a b f n (n_p + 1) 1).det /
      (pctAMatrix a b f n n_p 1).det) := by dsimp only [Q]; rw [coeff_n_q_pctDenPoly]; ring
  ext j; rcases j with _ | _ | j
  · simp [Q, h0]
  · simp [Q, h1, Polynomial.coeff_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_pctDenPoly_le a b f n n_p 1) (by omega))]
    simp [Polynomial.coeff_one]

/-- Exact `[6 / 1]` PCT denominator `Q_1(z) = 1 + (1 / 14) z` on cell `0` (`[-1, 0]`) for
`pipctWitnessFun` (`n = 10`). -/
theorem pctDenPoly_pipctWitness_cell0 :
    pctDenPoly (-1) 0 pipctWitnessFun 10 6 1 =
      1 + Polynomial.C (1 / 14 : ℝ) * Polynomial.X := by
  obtain ⟨hd6, hd7, -, -⟩ := det_pipctWitness_cells
  rw [pctDenPoly_one_eq_cell (-1) 0 pipctWitnessFun (by rw [hd6]; norm_num), hd6, hd7,
    show (1 / 8192 : ℝ) / (-7 / 4096) = -(1 / 14) by norm_num, map_neg, neg_mul, sub_neg_eq_add]

/-- Exact `[6 / 1]` PCT denominator `Q_1(z) = 1 - (1 / 14) z` on cell `1` (`[0, 1]`) for
`pipctWitnessFun` (`n = 10`). -/
theorem pctDenPoly_pipctWitness_cell1 :
    pctDenPoly 0 1 pipctWitnessFun 10 6 1 =
      1 - Polynomial.C (1 / 14 : ℝ) * Polynomial.X := by
  obtain ⟨-, -, hd6, hd7⟩ := det_pipctWitness_cells
  rw [pctDenPoly_one_eq_cell 0 1 pipctWitnessFun (by rw [hd6]; norm_num), hd6, hd7,
    show (1 / 8192 : ℝ) / (7 / 4096) = 1 / 14 by norm_num]

/-- Unique complex root `-14` of `pctDenPoly` on cell `0` (`[-1, 0]`). -/
theorem isRoot_pctDenPoly_pipctWitness_cell0 {z : ℂ} :
    ((pctDenPoly (-1) 0 pipctWitnessFun 10 6 1).map Complex.ofRealHom).IsRoot z ↔ z = -14 := by
  rw [pctDenPoly_pipctWitness_cell0, Polynomial.IsRoot.def]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    show Complex.ofRealHom (1 / 14 : ℝ) = (1 / 14 : ℂ) by norm_num]
  exact ⟨fun h ↦ by linear_combination 14 * h, fun h ↦ by rw [h]; norm_num⟩

/-- Unique complex root `14` of `pctDenPoly` on cell `1` (`[0, 1]`). -/
theorem isRoot_pctDenPoly_pipctWitness_cell1 {z : ℂ} :
    ((pctDenPoly 0 1 pipctWitnessFun 10 6 1).map Complex.ofRealHom).IsRoot z ↔ z = 14 := by
  rw [pctDenPoly_pipctWitness_cell1, Polynomial.IsRoot.def]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    show Complex.ofRealHom (1 / 14 : ℝ) = (1 / 14 : ℂ) by norm_num]
  exact ⟨fun h ↦ by linear_combination -14 * h, fun h ↦ by rw [h]; norm_num⟩

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 := mul_lt_mul'' h1 h1 (by positivity) (by positivity)
  rw [← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.exp_neg] at h2
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h3; linarith

private lemma uniform2_pts :
    let P₂ := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)
    cellLeftPt P₂ (0 : Fin 2) = -1 ∧ cellRightPt P₂ (0 : Fin 2) = 0 ∧
      cellLeftPt P₂ (1 : Fin 2) = 0 ∧ cellRightPt P₂ (1 : Fin 2) = 1 := by
  intro P₂; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · first | rw [cellLeftPt_uniform] | rw [cellRightPt_uniform]
      norm_num

/-- Every Boutroux–Cartan exceptional cover `(m, c, r)` produced on the two-cell subdivision `P₂`
for `pipctWitnessFun` (`k = 2, n = 10, n_p = 6, n_q = 1`) avoids the unit circle on both cells,
so `I_nq = Set.Icc (-1) 1`. -/
theorem boutrouxCover_pipctWitness_I_nq_eq_Icc (m : Fin 2 → ℕ) (hm1 : ∀ j, 1 ≤ m j)
    (hmn : ∀ j, m j ≤ 1) (c : ∀ j, Fin (m j) → ℂ) (r : ∀ j, Fin (m j) → ℝ)
    (hr_sum : ∀ j, ∑ i, r j i ≤ 2 * Real.exp 1 * (1 / 16 : ℝ))
    (hcov : ∀ j (z : ℂ),
      ((pctDenPoly
        (cellLeftPt (IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)) j)
        (cellRightPt (IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)) j)
        pipctWitnessFun 10 6 1).map Complex.ofRealHom).IsRoot z →
      ∃ i, z ∈ Metric.closedBall (c j i) (r j i)) :
    let P₂ := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)
    (⋃ j : Fin 2, {t ∈ cellIcc P₂ j |
      Complex.exp (Complex.I * Real.arccos
        (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P₂ j) (cellRightPt P₂ j) t)) ∉
        ⋃ i, Metric.closedBall (c j i) (r j i)}) = Set.Icc (-1 : ℝ) 1 := by
  intro P₂; obtain ⟨hl0, hr0, hl1, hr1⟩ := uniform2_pts
  have hr_lt : ∀ j : Fin 2, r j ⟨0, hm1 j⟩ < 1 / 2 := fun j ↦ by
    have hsum1 : ∑ i : Fin (m j), r j i = r j ⟨0, hm1 j⟩ := Finset.sum_eq_single ⟨0, hm1 j⟩
      (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; have := hmn j; omega)) hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    linarith [hr_sum j, hsum1, exp_one_lt_four]
  have hout : ∀ (j : Fin 2) (t : ℝ), Complex.exp (Complex.I * Real.arccos
      (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P₂ j) (cellRightPt P₂ j) t)) ∉
      ⋃ i, Metric.closedBall (c j i) (r j i) := by
    intro j t hmem; rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    obtain rfl : i = ⟨0, hm1 j⟩ := Fin.ext (by have := i.isLt; have := hmn j; omega)
    let z : ℂ := Complex.exp (Complex.I * Real.arccos
      (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P₂ j) (cellRightPt P₂ j) t))
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hroot : ∃ ζ : ℂ, ‖ζ‖ = 14 ∧ ∃ k, ζ ∈ Metric.closedBall (c j k) (r j k) := by
      fin_cases j
      · exact ⟨-14, by norm_num, hcov 0 (-14)
          (by rw [hl0, hr0]; exact isRoot_pctDenPoly_pipctWitness_cell0.mpr rfl)⟩
      · exact ⟨14, by norm_num, hcov 1 14
          (by rw [hl1, hr1]; exact isRoot_pctDenPoly_pipctWitness_cell1.mpr rfl)⟩
    rcases hroot with ⟨ζ, hζ, k, hk⟩
    obtain rfl : k = ⟨0, hm1 j⟩ := Fin.ext (by have := k.isLt; have := hmn j; omega)
    have htri := dist_triangle ζ (c j ⟨0, hm1 j⟩) z
    have h13 : (13 : ℝ) ≤ dist ζ z := by
      rw [Complex.dist_eq]; linarith [(abs_le.mp (abs_norm_sub_norm_le ζ z)).2]
    rw [dist_comm (c j ⟨0, hm1 j⟩) z] at htri
    linarith [Metric.mem_closedBall.mp hk, Metric.mem_closedBall.mp hi, hr_lt j]
  have hsep : (⋃ j : Fin 2, {t ∈ cellIcc P₂ j |
      Complex.exp (Complex.I * Real.arccos
        (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P₂ j) (cellRightPt P₂ j) t)) ∉
        ⋃ i, Metric.closedBall (c j i) (r j i)}) = ⋃ j : Fin 2, cellIcc P₂ j :=
    Set.iUnion_congr fun j ↦ Set.sep_eq_self_iff_mem_true.mpr fun t _ ↦ hout j t
  have hu : (⋃ j : Fin 2, cellIcc P₂ j) = cellIcc P₂ (0 : Fin 2) ∪ cellIcc P₂ (1 : Fin 2) := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ ?_)
      (Set.union_subset (Set.subset_iUnion (fun j : Fin 2 ↦ cellIcc P₂ j) (0 : Fin 2))
        (Set.subset_iUnion (fun j : Fin 2 ↦ cellIcc P₂ j) (1 : Fin 2)))
    rcases j with ⟨_ | _ | _, hjlt⟩
    · exact Set.subset_union_left
    · exact Set.subset_union_right
    · omega
  have hcc0 : cellIcc P₂ (0 : Fin 2) = Set.Icc (cellLeftPt P₂ (0 : Fin 2))
      (cellRightPt P₂ (0 : Fin 2)) := cellIcc_def P₂ (0 : Fin 2)
  have hcc1 : cellIcc P₂ (1 : Fin 2) = Set.Icc (cellLeftPt P₂ (1 : Fin 2))
      (cellRightPt P₂ (1 : Fin 2)) := cellIcc_def P₂ (1 : Fin 2)
  rw [hsep, hu, hcc0, hcc1, hl0, hr0, hl1, hr1]
  exact Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)

/-- Multi-cell (`N = 2`, `k = 2 > 1`) intended-domain joint non-vacuity witness for
`pipct_error_estimate` using `pipctWitnessFun x = x ^ 7` on the uniform subdivision `P₂` of
`[-1, 1]` with `n₀ = 8, n = 10, n_p = 6, n_q = 1`. -/
theorem pipctWitnessFun_joint_nonvacuous :
    let P₂ := IntervalSubdivision.uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)
    (∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m pipctWitnessFun) (-1) 1) ∧
    (∀ j : Fin 2, IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv 2 pipctWitnessFun)
        (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P₂ j) (cellRightPt P₂ j)
          (Real.cos θ)))
      volume 0 Real.pi) ∧
    (pctAMatrix (cellLeftPt P₂ (0 : Fin 2)) (cellRightPt P₂ (0 : Fin 2))
      pipctWitnessFun 10 6 1).det = -7 / 4096 ∧
    (pctAMatrix (cellLeftPt P₂ (0 : Fin 2)) (cellRightPt P₂ (0 : Fin 2))
      pipctWitnessFun 10 7 1).det = 1 / 8192 ∧
    (pctAMatrix (cellLeftPt P₂ (1 : Fin 2)) (cellRightPt P₂ (1 : Fin 2))
      pipctWitnessFun 10 6 1).det = 7 / 4096 ∧
    (pctAMatrix (cellLeftPt P₂ (1 : Fin 2)) (cellRightPt P₂ (1 : Fin 2))
      pipctWitnessFun 10 7 1).det = 1 / 8192 ∧
    (∃ K > 0, ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
      ∫ t in Set.Icc (-1 : ℝ) 1,
        |pipctWitnessFun t - pipctEval P₂ pipctWitnessFun 10 (fun _ ↦ 6) (fun _ ↦ 1) t| <
          K * 2 * pipctDelta (by decide : 0 < 2) 2 8 10 (fun _ ↦ 6) (fun _ ↦ 1) ν *
            (P₂.mesh / 2) ^ ((2 : ℝ) + 1 - ν)) := by
  intro P₂; obtain ⟨hl0, hr0, hl1, hr1⟩ := uniform2_pts
  have hd1 : iteratedDeriv 1 pipctWitnessFun = fun x : ℝ ↦ 7 * x ^ 6 := by
    ext x; rw [iteratedDeriv_one, pipctWitnessFun_def]; simp
  have hd2 : iteratedDeriv 2 pipctWitnessFun = fun x : ℝ ↦ 42 * x ^ 5 := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd1]
    simp [show (7 : ℝ) * (6 * x ^ 5) = 42 * x ^ 5 by ring]
  have hac :
      ∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m pipctWitnessFun) (-1) 1 := by
    intro m hm; rcases m with _ | _ | _ | m
    · rw [iteratedDeriv_zero, pipctWitnessFun_def]
      exact (contDiff_id.pow 7).contDiffOn.absolutelyContinuousOnInterval
    · rw [hd1]
      exact (contDiff_const.mul (contDiff_id.pow 6)).contDiffOn.absolutelyContinuousOnInterval
    · rw [hd2]
      exact (contDiff_const.mul (contDiff_id.pow 5)).contDiffOn.absolutelyContinuousOnInterval
    · omega
  have hint_cell : ∀ j : Fin 2, IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv 2 pipctWitnessFun)
        (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P₂ j) (cellRightPt P₂ j)
          (Real.cos θ)))
      volume 0 Real.pi := fun j ↦ by
    have hd3 : deriv (iteratedDeriv 2 pipctWitnessFun) = fun x : ℝ ↦ 210 * x ^ 4 := by
      ext x; rw [hd2]; simp [show (42 : ℝ) * (5 * x ^ 4) = 210 * x ^ 4 by ring]
    rw [hd3]
    exact ((continuous_const.mul (continuous_pow 4)).comp
      ((Polynomial.Chebyshev.continuous_affineIntervalMap _ _).comp
        Real.continuous_cos)).intervalIntegrable 0 Real.pi
  obtain ⟨hd06, hd07, hd16, hd17⟩ := det_pipctWitness_cells
  have h06 : (pctAMatrix (cellLeftPt P₂ (0 : Fin 2)) (cellRightPt P₂ (0 : Fin 2))
      pipctWitnessFun 10 6 1).det = -7 / 4096 := by rw [hl0, hr0]; exact hd06
  have h07 : (pctAMatrix (cellLeftPt P₂ (0 : Fin 2)) (cellRightPt P₂ (0 : Fin 2))
      pipctWitnessFun 10 7 1).det = 1 / 8192 := by rw [hl0, hr0]; exact hd07
  have h16 : (pctAMatrix (cellLeftPt P₂ (1 : Fin 2)) (cellRightPt P₂ (1 : Fin 2))
      pipctWitnessFun 10 6 1).det = 7 / 4096 := by rw [hl1, hr1]; exact hd16
  have h17 : (pctAMatrix (cellLeftPt P₂ (1 : Fin 2)) (cellRightPt P₂ (1 : Fin 2))
      pipctWitnessFun 10 7 1).det = 1 / 8192 := by rw [hl1, hr1]; exact hd17
  have hA : ∀ j : Fin 2,
      (pctAMatrix (cellLeftPt P₂ j) (cellRightPt P₂ j) pipctWitnessFun 10 6 1).det ≠ 0 := by
    intro j; rcases j with ⟨_ | _ | _, hj⟩
    · exact h06.trans_ne (by norm_num)
    · exact h16.trans_ne (by norm_num)
    · omega
  have hA1 : ∀ j : Fin 2,
      (pctAMatrix (cellLeftPt P₂ j) (cellRightPt P₂ j) pipctWitnessFun 10 7 1).det ≠ 0 := by
    intro j; rcases j with ⟨_ | _ | _, hj⟩
    · exact h07.trans_ne (by norm_num)
    · exact h17.trans_ne (by norm_num)
    · omega
  refine ⟨hac, hint_cell, h06, h07, h16, h17, ?_⟩
  obtain ⟨K, hK, m, hm1, hmn, c, r, -, hr_sum, hcov, -, -, hbd⟩ :=
    pipct_error_estimate P₂
      (IntervalSubdivision.strictMono_uniform (by norm_num : (-1 : ℝ) < 1) 2 (by decide))
      (k := 2) (n₀ := 8) (n := 10) (by omega) (by omega) (by omega) (fun _ ↦ by omega)
      (fun _ ↦ le_rfl) (fun _ ↦ by omega) hac hint_cell hA hA1
  have hr_sum' : ∀ j : Fin 2, ∑ i, r j i ≤ 2 * Real.exp 1 * (1 / 16 : ℝ) := fun j ↦ by
    have hcl : cellLen P₂ j = 1 := by
      rw [cellLen_uniform (by norm_num : (-1 : ℝ) ≤ 1) 2 (by decide)]; norm_num
    simpa only [hcl, show (if 6 + 1 < 10 then 6 else min (6 + 1) (2 * 10 - (6 + 1)) : ℕ) = 6 by
      decide, Nat.cast_one, Nat.cast_ofNat, mul_one, max_self, one_div, inv_one, Real.rpow_one,
      show ((6 : ℝ) - 2) ^ 2 = 16 by norm_num] using hr_sum j
  have h_inq : pipctGoodSet P₂ c r = Set.Icc (-1 : ℝ) 1 := by
    rw [pipctGoodSet_def]
    exact boutrouxCover_pipctWitness_I_nq_eq_Icc m hm1 hmn c r hr_sum' hcov
  refine ⟨K, hK, fun ν hν ↦ ?_⟩
  have hbdν := hbd ν hν
  rw [h_inq, show (1 - (-1 : ℝ)) = 2 by norm_num] at hbdν
  exact hbdν

end Papers.arxiv_2110_07173
