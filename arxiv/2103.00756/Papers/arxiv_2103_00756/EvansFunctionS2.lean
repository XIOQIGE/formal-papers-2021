module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2103_00756.AsymptoticJostPos
public import Papers.arxiv_2103_00756.HalfLineModesS2
public import Papers.arxiv_2103_00756.LinearizedOperator

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Positive-Half-Line Jost Eigenmode and Genuine Evans Function for Wave S2

This module formalizes under standard Lean axioms the asymptotic Evans-matrix limits
$B^\pm(\zeta) = \lim_{z \to \pm\infty} A_{\mathrm{S2}}(z, \zeta)$, the positive-half-line
exponential tail bounds and variable-coefficient Evans ODE generator on $[0, \infty)$, the
positive-half-line Levinson–Jost eigenmode $X^+_{\mathrm{S2}}(z, \zeta)$, and the genuine Evans
function $D_{\mathrm{S2}}(\alpha, \kappa, \zeta)$ with its holomorphicity and complex analyticity
on `evansDomain` from Nizhum Rahman, Robert Marangell, and Dietmar Oelz, *Classification and
stability analysis of polarising and depolarising travelling wave solutions for a model of
collective cell migration* (`arXiv:2103.00756v1`), Appendix B.

## Main declarations

- **S2 profile derivatives & asymptotic Evans-matrix limits (`\eqref{eq6_S2}`)**:
  `alpha_mem_Ioo_of_one_lt_speedS2`, `hasDerivAt_densityS2_of_lt`, `hasDerivAt_polarityS2_of_lt`,
  `hasDerivAt_densityS2_of_gt`, `hasDerivAt_polarityS2_of_gt`,
  `evansMatrix_S2_eq_constDensityMatrix_of_lt`, `tendsto_evansMatrix_S2_atBot`,
  `tendsto_evansMatrix_S2_atTop`.
- **Positive-half-line S2 tail bounds & Evans ODE generator (`\eqref{final_A}`)**:
  `densityS2_le_speedS2_div_sub_one`, `densityS2_mem_Ioc`, `densityS2_sub_one_le_exp`,
  `tendsto_exp_mul_densityS2_sub_one_atTop`, `evansGeneratorS2Pos`,
  `evansGeneratorS2Pos_eq_evansMatrix_of_gt`, `continuous_evansGeneratorS2Pos_uncurry`,
  `continuous_evansGeneratorS2Pos`, `differentiableAt_evansGeneratorS2Pos_zeta`,
  `continuous_deriv_evansGeneratorS2Pos_zeta`, `exists_ball_tail_bound_evansGeneratorS2Pos`.
- **Positive-half-line Jost mode & genuine S2 Evans function (`\eqref{equ_evans2}`)**:
  `mem_evansDomain_neg_iff`, `evansDomain_speedS1_eq`, `re_spatialEigMinus3_neg_of_one_lt`,
  `differentiableOn_evansVecYMinusS2`, `evansModePosS2`, `evansVecXPlusS2`, `evansFunctionS2`,
  `hasDerivAt_evansModePosS2`, `tendsto_exp_neg_smul_evansModePosS2_atTop`,
  `evansVecXPlusS2_ne_zero`, `exists_exp_decay_evansModePosS2`, `memLp_two_evansModePosS2`,
  `tendsto_shootingDetS2_atTop`, `differentiableOn_evansVecXPlusS2`,
  `differentiableOn_evansFunctionS2`, `analyticOnNhd_evansFunctionS2`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Appendix B (``, `lines 729–769, 849–863`, ``,
  ``, ``): asymptotic limits $B^\pm(\zeta)$, positive-half-line
  Levinson–Jost mode $X^+_{\mathrm{S2}}(z, \zeta)$, finite-horizon shooting convergence, and
  holomorphicity of $D_{\mathrm{S2}}(\alpha, \kappa, \zeta)$ on `evansDomain`.

## Formalization Notes

None in this module (see `HalfLineModesS2` and `TranslationalModeS2` for `\eqref{equ_XY_2}`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.Operator Real

namespace Papers.arxiv_2103_00756

private theorem continuous_matrix_linfty {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 3) (Fin 3) ℂ} (hf : ∀ i j, Continuous fun x ↦ f x i j) :
    @Continuous X (Matrix (Fin 3) (Fin 3) ℂ) _
      (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℂ) f := by
  rw [Matrix.linftyOpTopologicalSpace_eq]; exact continuous_matrix hf

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem linfty_opNorm_three_le_sum (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖M‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖M i j‖₊) ≤
      ∑ i' : Fin 3, ∑ j : Fin 3, ‖M i' j‖₊ :=
    Finset.sup_le fun i _ ↦ Finset.single_le_sum (f := fun i' : Fin 3 ↦ ∑ j : Fin 3, ‖M i' j‖₊)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact_mod_cast hsup

/-! ### 1. S2 Profile Derivatives and Asymptotic Evans-Matrix Limits (`\eqref{eq6_S2}`) -/

/-- Whenever $\kappa > 0$ and $s_2(\alpha, \kappa) > 1$, the switching threshold satisfies
$\alpha \in (0, 1)$. -/
theorem alpha_mem_Ioo_of_one_lt_speedS2 {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    α ∈ Set.Ioo 0 1 := by
  have hsqrt_pos : 0 < Real.sqrt (κ * (1 / α - 1)) := by
    simpa only [speedS2_def] using zero_lt_one.trans hs₂
  have h1_lt : 1 < 1 / α :=
    sub_pos.mp ((mul_pos_iff_of_pos_left hκ).mp (Real.sqrt_pos.mp hsqrt_pos))
  have hα₀ : 0 < α := one_div_pos.mp (zero_lt_one.trans h1_lt)
  exact ⟨hα₀, (one_lt_div hα₀).mp h1_lt⟩

/-- On $(-\infty, 0)$, $R_2'(z) = 0$. -/
theorem hasDerivAt_densityS2_of_lt {α κ z : ℝ} (hz : z < 0) :
    HasDerivAt (densityS2 α κ) 0 z := by
  refine (hasDerivAt_const z (speedS2 α κ / (speedS2 α κ - 1))).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0); exact densityS2_of_lt hu

/-- On $(-\infty, 0)$, $A_2'(z) = ((\alpha - 1) / (s_2 - 1)) \exp(z / (s_2 - 1))$. -/
theorem hasDerivAt_polarityS2_of_lt {α κ z : ℝ} (hz : z < 0) :
    HasDerivAt (polarityS2 α κ)
      ((α - 1) / (speedS2 α κ - 1) * Real.exp (z / (speedS2 α κ - 1))) z := by
  have hlin : HasDerivAt (fun u ↦ u / (speedS2 α κ - 1)) (1 / (speedS2 α κ - 1)) z := by
    simpa [one_div] using (hasDerivAt_id z).div_const (speedS2 α κ - 1)
  have hm : HasDerivAt (fun u ↦ (α - 1) * Real.exp (u / (speedS2 α κ - 1)))
      ((α - 1) / (speedS2 α κ - 1) * Real.exp (z / (speedS2 α κ - 1))) z := by
    convert ((Real.hasDerivAt_exp _).comp z hlin).const_mul (α - 1) using 1 <;> [rfl; ring]
  refine (by simpa using hm.const_add 1 :
    HasDerivAt (fun u ↦ 1 + (α - 1) * Real.exp (u / (speedS2 α κ - 1))) _ z)
      |>.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0); exact polarityS2_of_lt hu

/-- On $(0, \infty)$, $R_2'(z) = (R_2(z)^2 / \kappa) (-s_2 R_2(z) + s_2)$ when $\kappa > 0$ and
$s_2 > 1$. -/
theorem hasDerivAt_densityS2_of_gt {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hz : 0 < z) :
    HasDerivAt (densityS2 α κ)
      ((densityS2 α κ z) ^ 2 / κ * (-speedS2 α κ * densityS2 α κ z + speedS2 α κ)) z := by
  obtain ⟨hα₀, hα₁⟩ := alpha_mem_Ioo_of_one_lt_speedS2 hκ hs₂
  have hsol := (isTravellingWaveODESolutionOn_iff.mp
    (isTravellingWaveODESolutionOn_Ioi_S2 hα₀ hα₁ hκ hs₂) z hz).2.1
  exact hsol.congr_deriv ((travWaveDensityRHS_of_le
    ((polarityS2_le_alpha_iff hα₀ hα₁ hκ hs₂).mpr hz.le)).trans (by ring))

/-- On $(0, \infty)$, $A_2'(z) = (1 - \alpha)(1 - R_2(z))$ when $\alpha \in (0, 1)$, $\kappa > 0$,
and $s_2 > 1$. -/
theorem hasDerivAt_polarityS2_of_gt {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (hz : 0 < z) :
    HasDerivAt (polarityS2 α κ) ((1 - α) * (1 - densityS2 α κ z)) z := by
  have hsol := (isTravellingWaveODESolutionOn_iff.mp
    (isTravellingWaveODESolutionOn_Ioi_S2 hα₀ hα₁ hκ hs₂) z hz).2.2
  refine hsol.congr_deriv ?_
  have hs_ne : speedS2 α κ ≠ 0 := by linarith
  have hR_ne : densityS2 α κ z ≠ 0 := (densityS2_pos hκ hs₂ z).ne'
  rw [travWavePolarityRHS_def, polarityS2_of_nonneg hz.le, ← densityS2_of_nonneg hz.le]
  field_simp; ring

/-- On $z < 0$ ($s_2 > 1$), `evansMatrix` along the S2 profile coincides with
`constDensityMatrix α (speedS2 α κ) κ ζ z` (`main.tex` line 772). -/
theorem evansMatrix_S2_eq_constDensityMatrix_of_lt {α κ z : ℝ} (hs₂ : 1 < speedS2 α κ)
    (hz : z < 0) (ζ : ℂ) :
    evansMatrix (speedS2 α κ) κ (densityS2 α κ z) (deriv (densityS2 α κ) z)
      (deriv (polarityS2 α κ) z) 0 ζ = constDensityMatrix α (speedS2 α κ) κ ζ z := by
  rw [densityS2_of_lt hz, (hasDerivAt_densityS2_of_lt hz).deriv,
    (hasDerivAt_polarityS2_of_lt hz).deriv]
  exact evansMatrix_constDensity (by linarith) (by linarith) α κ ζ z

private theorem tendsto_evansMatrix_S2_aux {l : Filter ℝ} {s κ R₀ R'₀ A'₀ : ℝ}
    {R R' A' : ℝ → ℝ} (hR₀ : R₀ ≠ 0) (hR : Tendsto R l (𝓝 R₀)) (hR' : Tendsto R' l (𝓝 R'₀))
    (hA' : Tendsto A' l (𝓝 A'₀)) (ζ : ℂ) :
    Tendsto (fun z ↦ evansMatrix s κ (R z) (R' z) (A' z) 0 ζ) l
      (𝓝 (evansMatrix s κ R₀ R'₀ A'₀ 0 ζ)) := by
  have hR₀c : ((R₀ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hR₀)
  let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
  have ht0 : @Tendsto ℝ (Matrix (Fin 3) (Fin 3) ℂ)
      (fun z ↦ evansMatrix s κ (R z) (R' z) (A' z) 0 ζ) l
      (@nhds (Matrix (Fin 3) (Fin 3) ℂ) t0 (evansMatrix s κ R₀ R'₀ A'₀ 0 ζ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [evansMatrix_def]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, zero_div, Complex.ofReal_zero]
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((hR'.const_mul 3).div hR hR₀)
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp (((hR.pow 3).div_const κ).neg)
    · exact tendsto_const_nhds
    · exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((hR'.const_mul 2).mul_const s)).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.pow 2)).mul_const ζ)).div
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.pow 3)) hR₀c
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hR'.neg.div hR hR₀).sub ((hR.mul_const s).div_const κ))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((hA'.sub_const 1).mul hR).div_const s)
    · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hR.div_const s)).mul_const (ζ + 1)
  simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using ht0

/-- Upstream asymptotic limit $\lim_{z \to -\infty} A(z, \zeta) = B^-(\zeta)$ (`\eqref{eq6_S2}`)
along the S2 travelling wave profile for $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$. -/
theorem tendsto_evansMatrix_S2_atBot {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (ζ : ℂ) :
    Tendsto (fun z : ℝ ↦ evansMatrix (speedS2 α κ) κ (densityS2 α κ z)
      (deriv (densityS2 α κ) z) (deriv (polarityS2 α κ) z) 0 ζ)
      atBot (𝓝 (asymptoticMatrixS2Minus (speedS2 α κ) κ ζ)) := by
  have hs_pos : 0 < speedS2 α κ := speedS2_pos hα₀ hα₁ hκ
  rw [asymptoticMatrixS2Minus_eq, ← evansMatrix_const_migrating hs_pos.ne' hs₂.ne' κ ζ]
  have hA'_exp : Tendsto
      (fun z : ℝ ↦ (α - 1) / (speedS2 α κ - 1) * Real.exp (z / (speedS2 α κ - 1)))
      atBot (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ z * (1 / (speedS2 α κ - 1))) atBot atBot :=
      tendsto_id.atBot_mul_const (one_div_pos.mpr (by linarith))
    simpa [div_eq_mul_inv] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul ((α - 1) / (speedS2 α κ - 1))
  have hr_ne : speedS2 α κ / (speedS2 α κ - 1) ≠ 0 :=
    (zero_lt_one.trans (one_lt_speedS2_div_sub_one hs₂)).ne'
  refine (tendsto_evansMatrix_S2_aux hr_ne
    (tendsto_const_nhds (x := speedS2 α κ / (speedS2 α κ - 1)))
    (tendsto_const_nhds (x := (0 : ℝ))) hA'_exp ζ).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [densityS2_of_lt hz, (hasDerivAt_densityS2_of_lt hz).deriv,
    (hasDerivAt_polarityS2_of_lt hz).deriv]

/-- Downstream asymptotic limit $\lim_{z \to +\infty} A(z, \zeta) = B^+(\zeta)$ (`\eqref{eq6_S2}`)
along the S2 travelling wave profile for $\alpha \in (0, 1)$, $\kappa > 0$, and $s_2 > 1$. -/
theorem tendsto_evansMatrix_S2_atTop {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (ζ : ℂ) :
    Tendsto (fun z : ℝ ↦ evansMatrix (speedS2 α κ) κ (densityS2 α κ z)
      (deriv (densityS2 α κ) z) (deriv (polarityS2 α κ) z) 0 ζ)
      atTop (𝓝 (asymptoticMatrixS2Plus (speedS2 α κ) κ ζ)) := by
  rw [asymptoticMatrixS2Plus_eq, ← evansMatrix_const_one_zero (speedS2 α κ) κ ζ]
  have hR := tendsto_densityS2_atTop (α := α) hκ hs₂
  have hR' : Tendsto (deriv (densityS2 α κ)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun z ↦ -speedS2 α κ * densityS2 α κ z + speedS2 α κ) atTop (𝓝 0) := by
      simpa using (hR.const_mul (-speedS2 α κ)).add_const (speedS2 α κ)
    have hlim : Tendsto
        (fun z ↦ (densityS2 α κ z) ^ 2 / κ * (-speedS2 α κ * densityS2 α κ z + speedS2 α κ))
        atTop (𝓝 0) := by simpa using ((hR.pow 2).div_const κ).mul hsub
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
      (hasDerivAt_densityS2_of_gt hκ hs₂ hz).deriv.symm)
  have hA' : Tendsto (deriv (polarityS2 α κ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ (1 - α) * (1 - densityS2 α κ z)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hR).const_mul (1 - α)
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
      (hasDerivAt_polarityS2_of_gt hα₀ hα₁ hκ hs₂ hz).deriv.symm)
  exact tendsto_evansMatrix_S2_aux one_ne_zero hR hR' hA' ζ

/-! ### 2. Positive-Half-Line S2 Tail Bounds and Evans ODE Generator -/

/-- Global upper bound $R_2(z) \le s_2 / (s_2 - 1)$ for all $z \in \mathbb{R}$ when $\kappa > 0$
and $s_2 > 1$. -/
theorem densityS2_le_speedS2_div_sub_one {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (z : ℝ) :
    densityS2 α κ z ≤ speedS2 α κ / (speedS2 α κ - 1) := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [densityS2_of_lt hz]
  · rw [densityS2_of_nonneg hz]
    have hN_neg : collidingConstS2 α κ < 0 := collidingConstS2_neg hs₂
    have hshift : 0 ≤ z * speedS2 α κ / κ := div_nonneg (mul_nonneg hz (by linarith)) hκ.le
    have hmono := strictMonoOn_collidingAuxInv.monotoneOn
      (show collidingConstS2 α κ - z * speedS2 α κ / κ < 0 by linarith) hN_neg (by linarith)
    have hval : collidingAuxInv (collidingConstS2 α κ) = speedS2 α κ / (speedS2 α κ - 1) := by
      rw [collidingConstS2_def, collidingAuxInv_collidingAux (one_lt_speedS2_div_sub_one hs₂)]
    rwa [hval] at hmono

/-- When $\kappa > 0$ and $s_2 > 1$, $R_2(z) \in (1, s_2 / (s_2 - 1)]$ for all $z \in
\mathbb{R}$. -/
theorem densityS2_mem_Ioc {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    densityS2 α κ z ∈ Set.Ioc 1 (speedS2 α κ / (speedS2 α κ - 1)) :=
  ⟨one_lt_densityS2 hκ hs₂ z, densityS2_le_speedS2_div_sub_one hκ hs₂ z⟩

private lemma densityS2_sub_one_eq_mul_exp {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hz : 0 ≤ z) :
    densityS2 α κ z - 1 =
      Real.exp (collidingConstS2 α κ - 1 / densityS2 α κ z) *
        Real.exp (-(speedS2 α κ / κ) * z) * densityS2 α κ z := by
  set y := densityS2 α κ z
  have hy1 : 1 < y := one_lt_densityS2 hκ hs₂ z
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hw_neg : collidingConstS2 α κ - z * speedS2 α κ / κ < 0 := by
    have hshift : 0 ≤ z * speedS2 α κ / κ := div_nonneg (mul_nonneg hz (by linarith)) hκ.le
    linarith [collidingConstS2_neg hs₂]
  have hh : collidingAux y = collidingConstS2 α κ - z * speedS2 α κ / κ := by
    rw [show y = densityS2 α κ z from rfl, densityS2_of_nonneg hz,
      collidingAux_collidingAuxInv hw_neg]
  rw [collidingAux_def] at hh
  have hpos : 0 < 1 - 1 / y := sub_pos.mpr ((div_lt_one hy0).mpr hy1)
  have hlog : Real.log (1 - 1 / y) = collidingConstS2 α κ - 1 / y + -(speedS2 α κ / κ) * z := by
    have : z * speedS2 α κ / κ = -(-(speedS2 α κ / κ) * z) := by ring
    linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hpos, Real.exp_add] at hexp
  have hdiv : 1 - 1 / y = (y - 1) / y := by have := hy0.ne'; field_simp
  rwa [hdiv, div_eq_iff hy0.ne'] at hexp

/-- Exponential upper bound on $R_2(z) - 1$ for $z \ge 0$: when $\kappa > 0$ and $s_2 > 1$,
$0 < R_2(z) - 1 \le (s_2 / (s_2 - 1)) e^{N} e^{-(s_2 / \kappa) z}$ on $[0, \infty)$. -/
theorem densityS2_sub_one_le_exp {α κ z : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 ≤ z) :
    0 < densityS2 α κ z - 1 ∧
      densityS2 α κ z - 1 ≤
        (speedS2 α κ / (speedS2 α κ - 1)) * Real.exp (collidingConstS2 α κ) *
          Real.exp (-(speedS2 α κ / κ) * z) := by
  set y := densityS2 α κ z
  have hy1 : 1 < y := one_lt_densityS2 hκ hs₂ z
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hy_ub : y ≤ speedS2 α κ / (speedS2 α κ - 1) := densityS2_le_speedS2_div_sub_one hκ hs₂ z
  have hexp_le : Real.exp (collidingConstS2 α κ - 1 / y) ≤ Real.exp (collidingConstS2 α κ) :=
    Real.exp_le_exp.mpr (by linarith [one_div_pos.mpr hy0])
  refine ⟨sub_pos.mpr hy1, ?_⟩
  calc
    y - 1 = Real.exp (collidingConstS2 α κ - 1 / y) * Real.exp (-(speedS2 α κ / κ) * z) * y :=
        densityS2_sub_one_eq_mul_exp hκ hs₂ hz
    _ ≤ Real.exp (collidingConstS2 α κ) * Real.exp (-(speedS2 α κ / κ) * z) *
          (speedS2 α κ / (speedS2 α κ - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le) hy_ub hy0.le
          (by positivity)
    _ = (speedS2 α κ / (speedS2 α κ - 1)) * Real.exp (collidingConstS2 α κ) *
          Real.exp (-(speedS2 α κ / κ) * z) := by ring

/-- Exact downstream exponential asymptotics of $R_2(z) - 1$ as $z \to +\infty$:
$\exp(s_2 z / \kappa) (R_2(z) - 1) \to \exp(N - 1)$ when $\kappa > 0$ and $s_2 > 1$. -/
theorem tendsto_exp_mul_densityS2_sub_one_atTop {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Tendsto (fun z ↦ Real.exp (speedS2 α κ * z / κ) * (densityS2 α κ z - 1)) atTop
      (𝓝 (Real.exp (collidingConstS2 α κ - 1))) := by
  have hR := tendsto_densityS2_atTop (α := α) hκ hs₂
  have hinv : Tendsto (fun z ↦ 1 / densityS2 α κ z) atTop (𝓝 1) := by
    simpa [one_div] using hR.inv₀ one_ne_zero
  have hrhs : Tendsto (fun z ↦ densityS2 α κ z *
      Real.exp (collidingConstS2 α κ - 1 / densityS2 α κ z)) atTop
      (𝓝 (Real.exp (collidingConstS2 α κ - 1))) := by
    simpa using hR.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := collidingConstS2 α κ)).sub hinv))
  refine hrhs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [densityS2_sub_one_eq_mul_exp hκ hs₂ hz]
  calc
    densityS2 α κ z * Real.exp (collidingConstS2 α κ - 1 / densityS2 α κ z)
      = Real.exp (speedS2 α κ * z / κ) * Real.exp (-(speedS2 α κ / κ) * z) *
          (densityS2 α κ z * Real.exp (collidingConstS2 α κ - 1 / densityS2 α κ z)) := by
          rw [← Real.exp_add, show speedS2 α κ * z / κ + -(speedS2 α κ / κ) * z = 0 by ring,
            Real.exp_zero, one_mul]
    _ = Real.exp (speedS2 α κ * z / κ) *
          (Real.exp (collidingConstS2 α κ - 1 / densityS2 α κ z) *
            Real.exp (-(speedS2 α κ / κ) * z) * densityS2 α κ z) := by ring

/-- Continuous positive-half-line Evans ODE generator $A_{\mathrm{S2},+}(z, \zeta)$
(`\eqref{final_A}` for $z > 0$, with $M'(A_2(z)) = 0$, $R = R_2(z)$,
$R' = (R^2 / \kappa)(-s_2 R + s_2)$, and $A' = (1 - \alpha)(1 - R)$). -/
noncomputable def evansGeneratorS2Pos (α κ : ℝ) (ζ : ℂ) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s := speedS2 α κ; let R := densityS2 α κ z
  let R' := R ^ 2 / κ * (-s * R + s); let A' := (1 - α) * (1 - R)
  Matrix.of ![![((3 * R' / R : ℝ) : ℂ), ((-R ^ 3 / κ : ℝ) : ℂ), 0],
    ![(((2 * R' * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) / (R : ℂ) ^ 3, ((-R' / R - R * s / κ : ℝ) : ℂ), 0],
    ![0, (((A' - 1) * R / s : ℝ) : ℂ), (R : ℂ) * (ζ + 1) / (s : ℂ)] ]

theorem evansGeneratorS2Pos_def (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    evansGeneratorS2Pos α κ ζ z =
      let s := speedS2 α κ; let R := densityS2 α κ z
      let R' := R ^ 2 / κ * (-s * R + s); let A' := (1 - α) * (1 - R)
      Matrix.of ![![((3 * R' / R : ℝ) : ℂ), ((-R ^ 3 / κ : ℝ) : ℂ), 0],
        ![(((2 * R' * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) / (R : ℂ) ^ 3,
          ((-R' / R - R * s / κ : ℝ) : ℂ), 0],
        ![0, (((A' - 1) * R / s : ℝ) : ℂ), (R : ℂ) * (ζ + 1) / (s : ℂ)] ] := by rfl

/-- On $(0, \infty)$, `evansGeneratorS2Pos α κ ζ z` agrees identically with `evansMatrix` along the
S2 travelling wave profile (`main.tex` line 729). -/
theorem evansGeneratorS2Pos_eq_evansMatrix_of_gt {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (hz : 0 < z) (ζ : ℂ) :
    evansGeneratorS2Pos α κ ζ z =
      evansMatrix (speedS2 α κ) κ (densityS2 α κ z) (deriv (densityS2 α κ) z)
        (deriv (polarityS2 α κ) z) 0 ζ := by
  rw [(hasDerivAt_densityS2_of_gt hκ hs₂ hz).deriv,
    (hasDerivAt_polarityS2_of_gt hα₀ hα₁ hκ hs₂ hz).deriv, evansGeneratorS2Pos_def, evansMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    push_cast <;> ring

private theorem continuous_evansGeneratorS2Pos_entry {α κ : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (i j : Fin 3) :
    Continuous (fun p : ℂ × ℝ ↦ evansGeneratorS2Pos α κ p.1 p.2 i j) := by
  have hR : Continuous (fun p : ℂ × ℝ ↦ densityS2 α κ p.2) :=
    (continuous_densityS2 hκ hs₂).comp continuous_snd
  have hRc : Continuous (fun p : ℂ × ℝ ↦ (densityS2 α κ p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp hR
  have hR_ne : ∀ p : ℂ × ℝ, ((densityS2 α κ p.2 : ℝ) : ℂ) ^ 3 ≠ 0 := fun p ↦
    pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (densityS2_pos hκ hs₂ p.2).ne')
  have hR_real_ne : ∀ p : ℂ × ℝ, densityS2 α κ p.2 ≠ 0 := fun p ↦ (densityS2_pos hκ hs₂ p.2).ne'
  have hR' : Continuous (fun p : ℂ × ℝ ↦
      (densityS2 α κ p.2) ^ 2 / κ * (-speedS2 α κ * densityS2 α κ p.2 + speedS2 α κ)) :=
    ((hR.pow 2).div_const κ).mul ((continuous_const.mul hR).add continuous_const)
  have hA' : Continuous (fun p : ℂ × ℝ ↦ (1 - α) * (1 - densityS2 α κ p.2)) :=
    continuous_const.mul (continuous_const.sub hR)
  fin_cases i <;> fin_cases j <;> simp only [evansGeneratorS2Pos_def, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals try exact continuous_const
  · exact Complex.continuous_ofReal.comp ((continuous_const.mul hR').div hR hR_real_ne)
  · exact Complex.continuous_ofReal.comp ((hR.pow 3).neg.div_const κ)
  · exact ((Complex.continuous_ofReal.comp ((continuous_const.mul hR').mul continuous_const)).sub
      ((hRc.pow 2).mul continuous_fst)).div (hRc.pow 3) hR_ne
  · exact Complex.continuous_ofReal.comp
      ((hR'.neg.div hR hR_real_ne).sub ((hR.mul continuous_const).div_const κ))
  · exact Complex.continuous_ofReal.comp
      (((hA'.sub continuous_const).mul hR).div_const (speedS2 α κ))
  · exact (hRc.mul (continuous_fst.add continuous_const)).div_const (speedS2 α κ : ℂ)

/-- Joint continuity of `(ζ, z) ↦ evansGeneratorS2Pos α κ ζ z` on $\mathbb{C} \times \mathbb{R}$. -/
theorem continuous_evansGeneratorS2Pos_uncurry {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) :
    Continuous (fun p : ℂ × ℝ ↦ evansGeneratorS2Pos α κ p.1 p.2) :=
  continuous_matrix_linfty (continuous_evansGeneratorS2Pos_entry hκ hs₂)

/-- Spatial continuity of `evansGeneratorS2Pos α κ ζ` on $\mathbb{R}$ ($\kappa > 0, s_2 > 1$). -/
theorem continuous_evansGeneratorS2Pos {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (ζ : ℂ) :
    Continuous (evansGeneratorS2Pos α κ ζ) := by
  refine continuous_matrix_linfty fun i j ↦ ?_
  have hcomp : (fun z : ℝ ↦ evansGeneratorS2Pos α κ ζ z i j) =
      (fun p : ℂ × ℝ ↦ evansGeneratorS2Pos α κ p.1 p.2 i j) ∘ (fun z : ℝ ↦ (ζ, z)) := rfl
  rw [hcomp]
  exact (continuous_evansGeneratorS2Pos_entry hκ hs₂ i j).comp
    (continuous_const.prodMk continuous_id)

/-- Spectral $\zeta$-derivative matrix $\partial_\zeta A_{\mathrm{S2},+}(z, \zeta)$. -/
noncomputable def evansGeneratorS2PosDeriv (α κ z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![-1 / (densityS2 α κ z : ℂ), 0, 0],
    ![0, 0, (densityS2 α κ z : ℂ) / (speedS2 α κ : ℂ)] ]

private theorem hasFDerivAt_evansGeneratorS2Pos_zeta {α κ : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (ζ : ℂ) (z : ℝ) :
    HasFDerivAt (fun w ↦ evansGeneratorS2Pos α κ w z)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (evansGeneratorS2PosDeriv α κ z)) ζ := by
  have hR_ne : (densityS2 α κ z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (densityS2_pos hκ hs₂ z).ne'
  have hlin : ∀ w : ℂ, evansGeneratorS2Pos α κ w z =
      evansGeneratorS2Pos α κ 0 z + w • evansGeneratorS2PosDeriv α κ z := by
    intro w; ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, evansGeneratorS2Pos_def,
      evansGeneratorS2Pos_def, evansGeneratorS2PosDeriv]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    all_goals try ring1
    · field_simp [hR_ne]; ring
  have hf : HasFDerivAt (fun w : ℂ ↦ evansGeneratorS2Pos α κ 0 z +
      w • evansGeneratorS2PosDeriv α κ z)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (evansGeneratorS2PosDeriv α κ z)) ζ := by
    simpa using (hasFDerivAt_id ζ).smul_const (evansGeneratorS2PosDeriv α κ z)
      |>.const_add (evansGeneratorS2Pos α κ 0 z)
  exact hf.congr_of_eventuallyEq (Eventually.of_forall hlin)

/-- Complex differentiability of `ζ ↦ evansGeneratorS2Pos α κ ζ z` ($\kappa > 0, s_2 > 1$). -/
theorem differentiableAt_evansGeneratorS2Pos_zeta {α κ : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (ζ : ℂ) (z : ℝ) :
    DifferentiableAt ℂ (fun w ↦ evansGeneratorS2Pos α κ w z) ζ :=
  (hasFDerivAt_evansGeneratorS2Pos_zeta hκ hs₂ ζ z).differentiableAt

theorem deriv_evansGeneratorS2Pos_zeta {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (ζ : ℂ) (z : ℝ) :
    deriv (fun w ↦ evansGeneratorS2Pos α κ w z) ζ = evansGeneratorS2PosDeriv α κ z := by
  simpa using (hasFDerivAt_evansGeneratorS2Pos_zeta hκ hs₂ ζ z).hasDerivAt.deriv

/-- Joint continuity of `(ζ, z) ↦ deriv (fun w ↦ evansGeneratorS2Pos α κ w z) ζ` ($\kappa > 0,
s_2 > 1$). -/
theorem continuous_deriv_evansGeneratorS2Pos_zeta {α κ : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    Continuous (fun p : ℂ × ℝ ↦ deriv (fun w ↦ evansGeneratorS2Pos α κ w p.2) p.1) := by
  rw [funext fun p : ℂ × ℝ ↦ deriv_evansGeneratorS2Pos_zeta hκ hs₂ p.1 p.2]
  refine continuous_matrix_linfty fun i j ↦ ?_
  have hR : Continuous (fun p : ℂ × ℝ ↦ (densityS2 α κ p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_densityS2 hκ hs₂).comp continuous_snd)
  have hR_ne : ∀ p : ℂ × ℝ, (densityS2 α κ p.2 : ℂ) ≠ 0 := fun p ↦
    Complex.ofReal_ne_zero.mpr (densityS2_pos hκ hs₂ p.2).ne'
  fin_cases i <;> fin_cases j <;>
    simp only [evansGeneratorS2PosDeriv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  all_goals try exact continuous_const
  · exact continuous_const.div hR hR_ne
  · exact hR.div_const _

/-- Locally uniform exponential tail bound for `evansGeneratorS2Pos` on `Metric.ball ζ₀ 1`:
$\|A_{\mathrm{S2},+}(z, \zeta) - B^+(s_2, \kappa, \zeta)\| \le C_R e^{-(s_2 / \kappa) z}$ for all
$\zeta \in B(\zeta_0, 1)$ and $z \ge 0$. -/
theorem exists_ball_tail_bound_evansGeneratorS2Pos {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) (ζ₀ : ℂ) :
    ∃ C_R ≥ 0, ∀ ζ ∈ Metric.ball ζ₀ 1, ∀ z ≥ 0,
      ‖evansGeneratorS2Pos α κ ζ z - asymptoticMatrixS2Plus (speedS2 α κ) κ ζ‖ ≤
        C_R * Real.exp (-(speedS2 α κ / κ) * z) := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  set r₁ : ℝ := s / (s - 1)
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans (one_lt_speedS2_div_sub_one hs₂)
  set E₀ : ℝ := r₁ * Real.exp (collidingConstS2 α κ)
  set Z_max : ℝ := ‖ζ₀‖ + 1
  set K_coeff : ℝ := 3 * s * r₁ / κ + (r₁ ^ 2 + r₁ + 1) / κ + (2 * s ^ 2 / κ + Z_max) +
    s * r₁ / κ + ((1 - α) * r₁ + 1) / s + (Z_max + 1) / s
  have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
  have hKcoeff_nn : 0 ≤ K_coeff := by dsimp [K_coeff, Z_max]; positivity
  refine ⟨K_coeff * E₀, mul_nonneg hKcoeff_nn (by dsimp [E₀]; positivity), fun ζ hζ z hz ↦ ?_⟩
  have hζ_le : ‖ζ‖ ≤ Z_max := by
    have hd : ‖ζ - ζ₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hζ
    have htri := norm_le_norm_sub_add ζ ζ₀; dsimp [Z_max]; linarith
  set R := densityS2 α κ z
  have hR_gt1 : 1 < R := one_lt_densityS2 hκ hs₂ z
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hR_ub : R ≤ r₁ := densityS2_le_speedS2_div_sub_one hκ hs₂ z
  obtain ⟨hδ_pos, hδ_le⟩ := densityS2_sub_one_le_exp hκ hs₂ hz
  set δ : ℝ := R - 1
  rw [asymptoticMatrixS2Plus_eq]
  set D := evansGeneratorS2Pos α κ ζ z - asymptoticMatrixMinus s κ ζ
  have hRc : (densityS2 α κ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (speedS2 α κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have h00 : ‖D 0 0‖ ≤ (3 * s * r₁ / κ) * δ := by
    have heq : D 0 0 = ((-(3 * s * R / κ * δ) : ℝ) : ℂ) := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, sub_zero]
      dsimp [s, R, δ]; push_cast; field_simp [hRc, hκc]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_ub (by positivity)) hκ.le) hδ_pos.le
  have h01 : ‖D 0 1‖ ≤ ((r₁ ^ 2 + r₁ + 1) / κ) * δ := by
    have heq : D 0 1 = ((-((R ^ 2 + R + 1) / κ * δ) : ℝ) : ℂ) := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [R, δ]; push_cast; field_simp [hκc]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hsq : R ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hR_pos.le hR_ub 2
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hκ.le) hδ_pos.le
  have h02 : ‖D 0 2‖ = 0 := by simp [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def]
  have h10 : ‖D 1 0‖ ≤ (2 * s ^ 2 / κ + Z_max) * δ := by
    have hsplit : D 1 0 = (((-(2 * s ^ 2 / (κ * R) * δ) : ℝ) : ℂ)) + ((δ / R : ℝ) : ℂ) * ζ := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [s, R, δ]; push_cast; field_simp [hRc, hκc]; ring
    rw [hsplit]
    have hd_le : 2 * s ^ 2 / (κ * R) ≤ 2 * s ^ 2 / κ :=
      div_le_div_of_nonneg_left (by positivity) hκ (by nlinarith)
    have ht1 : ‖(((-(2 * s ^ 2 / (κ * R) * δ) : ℝ) : ℂ))‖ ≤ (2 * s ^ 2 / κ) * δ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hd_le hδ_pos.le
    have ht2 : ‖((δ / R : ℝ) : ℂ) * ζ‖ ≤ Z_max * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (δ / R) * ‖ζ‖ ≤ δ * Z_max :=
            mul_le_mul (div_le_self hδ_pos.le hR_gt1.le) hζ_le (norm_nonneg _) hδ_pos.le
        _ = Z_max * δ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have h11 : ‖D 1 1‖ ≤ (s * r₁ / κ) * δ := by
    have heq : D 1 1 = (((s * (R - 1) / κ * δ : ℝ) : ℂ)) := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [s, R, δ]; push_cast; field_simp [hRc, hκc]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hs_pos.le hδ_pos.le) hκ.le) hδ_pos.le)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs_pos.le) hκ.le)
      hδ_pos.le
  have h12 : ‖D 1 2‖ = 0 := by simp [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def]
  have h20 : ‖D 2 0‖ = 0 := by simp [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def]
  have h21 : ‖D 2 1‖ ≤ (((1 - α) * r₁ + 1) / s) * δ := by
    have heq : D 2 1 = ((-(((1 - α) * R + 1) / s * δ) : ℝ) : ℂ) := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      dsimp [s, R, δ]; push_cast; field_simp [hsc]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith) hs_pos.le) hδ_pos.le
  have h22 : ‖D 2 2‖ ≤ ((Z_max + 1) / s) * δ := by
    have halg : D 2 2 = ((δ : ℂ) / (s : ℂ)) * (ζ + 1) := by
      simp only [D, evansGeneratorS2Pos_def, asymptoticMatrixMinus_def, Fin.isValue,
        Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      dsimp [s, R, δ]; push_cast; field_simp [hsc]
    rw [halg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hδ_pos, abs_of_pos hs_pos]
    have hζ1 : ‖ζ + 1‖ ≤ Z_max + 1 := (norm_add_le ζ 1).trans (by rw [norm_one]; linarith)
    calc (δ / s) * ‖ζ + 1‖ ≤ (δ / s) * (Z_max + 1) :=
          mul_le_mul_of_nonneg_left hζ1 (div_nonneg hδ_pos.le hs_pos.le)
      _ = ((Z_max + 1) / s) * δ := by ring
  have hsum := linfty_opNorm_three_le_sum D
  rw [Fin.sum_univ_three] at hsum; simp only [Fin.sum_univ_three] at hsum
  have htot : ‖D‖ ≤ K_coeff * δ := by
    dsimp [K_coeff]; linarith [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  calc ‖D‖ ≤ K_coeff * δ := htot
    _ ≤ K_coeff * (E₀ * Real.exp (-(s / κ) * z)) := mul_le_mul_of_nonneg_left hδ_le hKcoeff_nn
    _ = (K_coeff * E₀) * Real.exp (-(s / κ) * z) := by ring

/-! ### 3. Positive-Half-Line Levinson–Jost Mode and Genuine S2 Evans Function -/

/-- Spectral-gap characterization of `evansDomain (-s) κ`: $\zeta \in \mathrm{evansDomain}\ (-s)\
\kappa \iff \mathrm{Re}(\mu_3^-(s, \kappa, \zeta)) < \min(\mathrm{Re}(\mu_1^-(s, \zeta)),
\mathrm{Re}(\mu_2^-(s, \kappa, \zeta)))$. -/
theorem mem_evansDomain_neg_iff {s κ : ℝ} {ζ : ℂ} :
    ζ ∈ evansDomain (-s) κ ↔
      (spatialEigMinus3 s κ ζ).re < min (spatialEigMinus1 s ζ).re (spatialEigMinus2 s κ ζ).re := by
  rw [mem_evansDomain_iff, spatialEigMinus1_neg, spatialEigMinus2_neg, spatialEigMinus3_neg,
    Complex.neg_re, Complex.neg_re, Complex.neg_re, max_lt_iff, lt_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Speed-reflection identity `evansDomain (speedS1 α κ) κ = evansDomain (-speedS2 α κ) κ`. -/
theorem evansDomain_speedS1_eq (α κ : ℝ) :
    evansDomain (speedS1 α κ) κ = evansDomain (-speedS2 α κ) κ := by
  rw [speedS2_eq_neg_speedS1, neg_neg]

/-- For $1 < s$ and $\kappa > 0$, $\mathrm{Re}(\mu_3^-(s, \kappa, \zeta)) < 0$ for all $\zeta$. -/
theorem re_spatialEigMinus3_neg_of_one_lt {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) (ζ : ℂ) :
    (spatialEigMinus3 s κ ζ).re < 0 := by
  rw [re_spatialEigMinus3]
  exact div_neg_of_neg_of_pos (by linarith [principalSqrt_re_nonneg (spectralDisc s κ ζ)])
    (by positivity)

/-- Holomorphicity of every entry of `evansVecYMinusS2 s κ` on `evansDomain (-s) κ` ($\kappa > 0$).
-/
theorem differentiableOn_evansVecYMinusS2 {s κ : ℝ} (hκ : 0 < κ) (i : Fin 3) :
    DifferentiableOn ℂ (fun ζ ↦ evansVecYMinusS2 s κ ζ i) (evansDomain (-s) κ) := by
  intro ζ hζ
  have hslit : spectralDisc s κ ζ ∈ Complex.slitPlane := by
    rw [← spectralDisc_neg_speed]
    exact spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ
  have hsqrt : DifferentiableAt ℂ (fun w ↦ principalSqrt (spectralDisc s κ w)) ζ :=
    (differentiableAt_principalSqrt hslit).comp ζ (differentiableAt_spectralDisc s κ ζ)
  fin_cases i <;> simp only [evansVecYMinusS2_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  · exact (((differentiableAt_const _).mul
      ((differentiableAt_const _).add hsqrt)).div_const _).differentiableWithinAt
  · exact (differentiableAt_id.const_mul 2).differentiableWithinAt
  · exact differentiableWithinAt_const _

/-- Positive-half-line Levinson–Jost eigenmode $X^+_{\mathrm{S2}}(z, \zeta)$ of the linearised S2
system propagating the stable $\mu_3^-(\zeta)$-eigenvector $v_3(\zeta)$ from $z = +\infty$. -/
noncomputable def evansModePosS2 (α κ : ℝ) (ζ : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  jostModePos (evansGeneratorS2Pos α κ ζ) (spatialEigMinus3 (speedS2 α κ) κ ζ)
    (asymptoticEigvecS2 (speedS2 α κ) κ ζ) z

theorem evansModePosS2_def (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    evansModePosS2 α κ ζ z =
      jostModePos (evansGeneratorS2Pos α κ ζ) (spatialEigMinus3 (speedS2 α κ) κ ζ)
        (asymptoticEigvecS2 (speedS2 α κ) κ ζ) z := by rfl

/-- Initial Jost vector $X^+_{\mathrm{S2}}(0, \zeta)$ at the threshold interface $z = 0^+$. -/
noncomputable def evansVecXPlusS2 (α κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  evansModePosS2 α κ ζ 0

theorem evansVecXPlusS2_def (α κ : ℝ) (ζ : ℂ) :
    evansVecXPlusS2 α κ ζ = evansModePosS2 α κ ζ 0 := by rfl

/-- Genuine Evans function $D_{\mathrm{S2}}(\alpha, \kappa, \zeta) = \det [X^+(0, \zeta),
X^-(0, \zeta), Y^-(0, \zeta)]$ (`\eqref{equ_evans2}`) for the S2 wave. -/
noncomputable def evansFunctionS2 (α κ : ℝ) (ζ : ℂ) : ℂ :=
  Matrix.det (Matrix.of ![evansVecXPlusS2 α κ ζ, evansVecXMinusS2 α (speedS2 α κ) κ,
    evansVecYMinusS2 (speedS2 α κ) κ ζ])ᵀ

theorem evansFunctionS2_def (α κ : ℝ) (ζ : ℂ) :
    evansFunctionS2 α κ ζ =
      Matrix.det (Matrix.of ![evansVecXPlusS2 α κ ζ, evansVecXMinusS2 α (speedS2 α κ) κ,
        evansVecYMinusS2 (speedS2 α κ) κ ζ])ᵀ := by rfl

/-- `evansModePosS2 α κ ζ` solves $Y'(z) = A_{\mathrm{S2},+}(z, \zeta) *ᵥ Y(z)$ on $\mathbb{R}$
when $\kappa > 0$ and $s_2 > 1$. -/
theorem hasDerivAt_evansModePosS2 {α κ : ℝ} (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (ζ : ℂ) (z : ℝ) :
    HasDerivAt (evansModePosS2 α κ ζ)
      (evansGeneratorS2Pos α κ ζ z *ᵥ evansModePosS2 α κ ζ z) z :=
  hasDerivAt_jostModePos (continuous_evansGeneratorS2Pos hκ hs₂ ζ) _ _ z

/-- Exact downstream asymptotic limit $e^{-\mu_3^-(\zeta) z} X^+_{\mathrm{S2}}(z, \zeta) \to
v_3(\zeta)$ as $z \to +\infty$. -/
theorem tendsto_exp_neg_smul_evansModePosS2_atTop {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    Tendsto (fun z : ℝ ↦
      Complex.exp (-spatialEigMinus3 (speedS2 α κ) κ ζ * (z : ℂ)) • evansModePosS2 α κ ζ z)
      atTop (𝓝 (asymptoticEigvecS2 (speedS2 α κ) κ ζ)) := by
  have hs_pos : 0 < speedS2 α κ := speedS2_pos hα₀ hα₁ hκ
  have hζ_neg : ζ ∈ evansDomain (-speedS2 α κ) κ := by rwa [← evansDomain_speedS1_eq]
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ ζ
  have hv : asymptoticMatrixMinus (speedS2 α κ) κ ζ *ᵥ asymptoticEigvecS2 (speedS2 α κ) κ ζ =
      spatialEigMinus3 (speedS2 α κ) κ ζ • asymptoticEigvecS2 (speedS2 α κ) κ ζ := by
    simpa only [asymptoticMatrixS2Plus_eq] using
      asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ hζ_neg
  exact tendsto_exp_neg_smul_jostModePos_atTop
    (continuous_evansGeneratorS2Pos hκ hs₂ ζ)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' ζ)
    (mem_evansDomain_neg_iff.mp hζ_neg) hv hCR (div_pos hs_pos hκ)
    (fun z hz ↦ by
      simpa only [asymptoticMatrixS2Plus_eq, neg_mul] using
        htail ζ (Metric.mem_ball_self zero_lt_one) z hz)

/-- For $\alpha \in (0, 1)$, $\kappa > 0$, $s_2 > 1$, and $\zeta \in \mathrm{evansDomain}(s_1,
\kappa)$, `evansVecXPlusS2 α κ ζ` is nonzero. -/
theorem evansVecXPlusS2_ne_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    evansVecXPlusS2 α κ ζ ≠ 0 := by
  intro h0
  have hcont := continuous_evansGeneratorS2Pos hκ hs₂ ζ
  have hmode0 : ∀ z : ℝ, evansModePosS2 α κ ζ z = 0 := fun z ↦ by
    rw [evansModePosS2_def, jostModePos_eq_linearPropagator hcont]
    have hinit : jostInitialValPos (evansGeneratorS2Pos α κ ζ)
        (spatialEigMinus3 (speedS2 α κ) κ ζ) (asymptoticEigvecS2 (speedS2 α κ) κ ζ) = 0 := by
      rw [← jostModePos_zero hcont, ← evansModePosS2_def, ← evansVecXPlusS2_def]; exact h0
    rw [hinit, Matrix.mulVec_zero]
  have htend := tendsto_exp_neg_smul_evansModePosS2_atTop hα₀ hα₁ hκ hs₂ hζ
  simp only [hmode0, smul_zero] at htend
  have hv1 := congrFun (tendsto_nhds_unique htend tendsto_const_nhds) 1
  rw [asymptoticEigvecS2_eq_nonsingular hs₂ hκ ζ] at hv1
  exact one_ne_zero hv1

/-- Uniform exponential decay of `evansModePosS2 α κ ζ` on $[0, \infty)$ at rate
$\mathrm{Re}(\mu_3^-(s_2, \kappa, \zeta)) < 0$. -/
theorem exists_exp_decay_evansModePosS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    ∃ M ≥ 0, ∀ z ≥ 0,
      ‖evansModePosS2 α κ ζ z‖ ≤
        M * Real.exp ((spatialEigMinus3 (speedS2 α κ) κ ζ).re * z) := by
  set μ₃ := spatialEigMinus3 (speedS2 α κ) κ ζ
  set v₃ := asymptoticEigvecS2 (speedS2 α κ) κ ζ
  have htend := tendsto_exp_neg_smul_evansModePosS2_atTop hα₀ hα₁ hκ hs₂ hζ
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp htend).eventually (gt_mem_nhds zero_lt_one))
  let F : ℝ → ℝ := fun z ↦ Real.exp (-μ₃.re * z) * ‖evansModePosS2 α κ ζ z‖
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_evansModePosS2 hκ hs₂ ζ z).continuousAt).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Set.Icc 0 (max Z₁ 0)))
  let M : ℝ := max (max B 0) (‖v₃‖ + 1)
  refine ⟨M, (le_max_right B 0).trans (le_max_left _ _), fun z hz0 ↦ ?_⟩
  have hnorm_F : F z ≤ M := by
    rcases le_total (max Z₁ 0) z with hzZ | hzZ
    · have h1 := hZ₁ z ((le_max_left _ _).trans hzZ)
      have htri := norm_le_norm_sub_add (Complex.exp (-μ₃ * (z : ℂ)) • evansModePosS2 α κ ζ z) v₃
      have hF_eq : F z = ‖Complex.exp (-μ₃ * (z : ℂ)) • evansModePosS2 α κ ζ z‖ := by
        dsimp [F]; rw [norm_smul, Complex.norm_exp, show (-μ₃ * (z : ℂ)).re = -μ₃.re * z by simp]
      rw [hF_eq]
      exact (by linarith : ‖Complex.exp (-μ₃ * (z : ℂ)) • evansModePosS2 α κ ζ z‖ ≤ ‖v₃‖ + 1).trans
        (le_max_right _ _)
    · have hBz := hB z ⟨hz0, hzZ⟩
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)] at hBz
      exact (hBz.trans (le_max_left B 0)).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hnorm_F (Real.exp_pos (μ₃.re * z)).le
  have hcancel : F z * Real.exp (μ₃.re * z) = ‖evansModePosS2 α κ ζ z‖ := by
    dsimp [F]
    rw [mul_comm (Real.exp (-μ₃.re * z)), mul_assoc, ← Real.exp_add,
      show -μ₃.re * z + μ₃.re * z = 0 by ring, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- Square-integrability `MemLp (evansModePosS2 α κ ζ) 2 (volume.restrict (Set.Ioi 0))`. -/
theorem memLp_two_evansModePosS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    MemLp (evansModePosS2 α κ ζ) 2 (volume.restrict (Set.Ioi 0)) := by
  have hμ3_neg : (spatialEigMinus3 (speedS2 α κ) κ ζ).re < 0 :=
    re_spatialEigMinus3_neg_of_one_lt hs₂ hκ ζ
  obtain ⟨M, _, hdecay⟩ := exists_exp_decay_evansModePosS2 hα₀ hα₁ hκ hs₂ hζ
  have hcont : Continuous (evansModePosS2 α κ ζ) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_evansModePosS2 hκ hs₂ ζ z).continuousAt
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable.restrict]
  set c := (spatialEigMinus3 (speedS2 α κ) κ ζ).re
  have hint : IntegrableOn (fun z : ℝ ↦ M ^ 2 * Real.exp ((2 * c) * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : 2 * c < 0) 0).const_mul (M ^ 2)
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖evansModePosS2 α κ ζ z‖ ^ 2
      ≤ (M * Real.exp (c * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdecay z hz.le) 2
    _ = M ^ 2 * Real.exp ((2 * c) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Finite-horizon shooting convergence (`main.tex` lines 849–862): as $z_0 \to +\infty$, the
finite-horizon shooting determinant converges to `evansFunctionS2 α κ ζ`. -/
theorem tendsto_shootingDetS2_atTop {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    Tendsto (fun z₀ : ℝ ↦
      Matrix.det (Matrix.of ![jostApproxPos (evansGeneratorS2Pos α κ ζ)
        (spatialEigMinus3 (speedS2 α κ) κ ζ) (asymptoticEigvecS2 (speedS2 α κ) κ ζ) z₀ 0,
        evansVecXMinusS2 α (speedS2 α κ) κ, evansVecYMinusS2 (speedS2 α κ) κ ζ])ᵀ)
      atTop (𝓝 (evansFunctionS2 α κ ζ)) := by
  have hs_pos : 0 < speedS2 α κ := speedS2_pos hα₀ hα₁ hκ
  have hζ_neg : ζ ∈ evansDomain (-speedS2 α κ) κ := by rwa [← evansDomain_speedS1_eq]
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ ζ
  have hv : asymptoticMatrixMinus (speedS2 α κ) κ ζ *ᵥ asymptoticEigvecS2 (speedS2 α κ) κ ζ =
      spatialEigMinus3 (speedS2 α κ) κ ζ • asymptoticEigvecS2 (speedS2 α κ) κ ζ := by
    simpa only [asymptoticMatrixS2Plus_eq] using
      asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ hζ_neg
  have hshoot := tendsto_jostApproxPos_atTop (continuous_evansGeneratorS2Pos hκ hs₂ ζ)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' ζ) (mem_evansDomain_neg_iff.mp hζ_neg)
    hv hCR (div_pos hs_pos hκ) (fun z hz ↦ by
      simpa only [asymptoticMatrixS2Plus_eq, neg_mul] using
        htail ζ (Metric.mem_ball_self zero_lt_one) z hz) 0
  let s := speedS2 α κ
  let detMap : (Fin 3 → ℂ) → ℂ := fun v ↦
    v 0 * (evansVecXMinusS2 α s κ 1 * evansVecYMinusS2 s κ ζ 2 -
        evansVecXMinusS2 α s κ 2 * evansVecYMinusS2 s κ ζ 1) -
      evansVecXMinusS2 α s κ 0 * (v 1 * evansVecYMinusS2 s κ ζ 2 - v 2 * evansVecYMinusS2 s κ ζ 1) +
      evansVecYMinusS2 s κ ζ 0 * (v 1 * evansVecXMinusS2 α s κ 2 - v 2 * evansVecXMinusS2 α s κ 1)
  have hdet_eq : ∀ v : Fin 3 → ℂ,
      Matrix.det (Matrix.of ![v, evansVecXMinusS2 α s κ, evansVecYMinusS2 s κ ζ])ᵀ = detMap v := by
    intro v; rw [Matrix.det_transpose, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, detMap]; ring
  have hcont_det : Continuous detMap := by dsimp [detMap]; fun_prop
  rw [evansFunctionS2_def, evansVecXPlusS2_def, evansModePosS2_def, hdet_eq]
  exact ((hcont_det.tendsto _).comp hshoot).congr fun z₀ ↦ (hdet_eq _).symm

/-- Holomorphicity of `evansVecXPlusS2 α κ` on `evansDomain (speedS1 α κ) κ`. -/
theorem differentiableOn_evansVecXPlusS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    DifferentiableOn ℂ (evansVecXPlusS2 α κ) (evansDomain (speedS1 α κ) κ) := by
  set s := speedS2 α κ
  have hs_pos : 0 < s := speedS2_pos hα₀ hα₁ hκ
  rw [evansDomain_speedS1_eq]
  have hU : IsOpen (evansDomain (-s) κ) := isOpen_evansDomain (-s) κ
  have hM₀_cont : ContinuousOn (asymptoticMatrixS2Plus s κ) (evansDomain (-s) κ) := by
    refine (continuous_matrix_linfty fun i j ↦ ?_).continuousOn
    fin_cases i <;> fin_cases j <;>
      simp only [asymptoticMatrixS2Plus_eq, asymptoticMatrixMinus_def, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    all_goals try exact continuous_const
    · exact continuous_neg
    · exact (continuous_id.add continuous_const).div_const _
  have hμ₁_diff : DifferentiableOn ℂ (spatialEigMinus1 s) (evansDomain (-s) κ) := fun _ _ ↦ by
    rw [funext (spatialEigMinus1_def s)]
    exact ((differentiableAt_id.add (differentiableAt_const 1)).div_const _).differentiableWithinAt
  have hsqrt_at : ∀ ζ ∈ evansDomain (-s) κ,
      DifferentiableAt ℂ (fun w ↦ principalSqrt (spectralDisc s κ w)) ζ := fun ζ hζ ↦
    (differentiableAt_principalSqrt (by
      rw [← spectralDisc_neg_speed]
      exact spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ)).comp ζ
      (differentiableAt_spectralDisc s κ ζ)
  have hμ₂_diff : DifferentiableOn ℂ (spatialEigMinus2 s κ) (evansDomain (-s) κ) := fun ζ hζ ↦ by
    rw [funext (spatialEigMinus2_def s κ)]
    exact (((differentiableAt_const _).add (hsqrt_at ζ hζ)).div_const _).differentiableWithinAt
  have hμ₃_diff : DifferentiableOn ℂ (spatialEigMinus3 s κ) (evansDomain (-s) κ) := fun ζ hζ ↦ by
    rw [funext (spatialEigMinus3_def s κ)]
    exact (((differentiableAt_const _).sub (hsqrt_at ζ hζ)).div_const _).differentiableWithinAt
  have hv_diff : DifferentiableOn ℂ (asymptoticEigvecS2 s κ) (evansDomain (-s) κ) := fun ζ hζ ↦
    differentiableWithinAt_pi.mpr fun i ↦ differentiableOn_asymptoticEigvecS2 hs₂ hκ i ζ hζ
  have hloc : ∀ ζ₀ ∈ evansDomain (-s) κ, ∃ V ∈ 𝓝 ζ₀, V ⊆ evansDomain (-s) κ ∧
      ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧ ∀ ζ ∈ V, ∀ z ≥ 0,
        ‖evansGeneratorS2Pos α κ ζ z - asymptoticMatrixS2Plus s κ ζ‖ ≤
          C_R * Real.exp (-β * z) := fun ζ₀ hζ₀ ↦ by
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS2Pos hα₀ hα₁ hκ hs₂ ζ₀
    exact ⟨Metric.ball ζ₀ 1 ∩ evansDomain (-s) κ,
      Filter.inter_mem (Metric.ball_mem_nhds ζ₀ zero_lt_one) (hU.mem_nhds hζ₀),
      Set.inter_subset_right, C_R, s / κ, hCR, div_pos hs_pos hκ,
      fun ζ hζ z hz ↦ by simpa only [neg_mul] using htail ζ hζ.1 z hz⟩
  exact (differentiableOn_jostModePos hU
    (continuous_evansGeneratorS2Pos_uncurry hκ hs₂).continuousOn
    (fun ζ _ z ↦ differentiableAt_evansGeneratorS2Pos_zeta hκ hs₂ ζ z)
    (continuous_deriv_evansGeneratorS2Pos_zeta hκ hs₂).continuousOn
    hM₀_cont hμ₁_diff hμ₂_diff hμ₃_diff hv_diff
    (fun ζ _ ↦ by
      simpa only [← asymptoticMatrixS2Plus_eq] using
        cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs_pos.ne' ζ)
    (fun _ hζ ↦ mem_evansDomain_neg_iff.mp hζ)
    (fun _ hζ ↦ asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 hs₂ hκ hζ)
    hloc 0).congr fun _ _ ↦ rfl

/-- Holomorphicity of `evansFunctionS2 α κ` on `evansDomain (speedS1 α κ) κ`. -/
theorem differentiableOn_evansFunctionS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    DifferentiableOn ℂ (evansFunctionS2 α κ) (evansDomain (speedS1 α κ) κ) := by
  set s := speedS2 α κ
  have hX : ∀ i : Fin 3,
      DifferentiableOn ℂ (fun ζ ↦ evansVecXPlusS2 α κ ζ i) (evansDomain (speedS1 α κ) κ) :=
    fun i ζ hζ ↦ (differentiableWithinAt_pi.mp
      (differentiableOn_evansVecXPlusS2 hα₀ hα₁ hκ hs₂ ζ hζ)) i
  have hY : ∀ i : Fin 3,
      DifferentiableOn ℂ (fun ζ ↦ evansVecYMinusS2 s κ ζ i) (evansDomain (speedS1 α κ) κ) := by
    intro i; rw [evansDomain_speedS1_eq]; exact differentiableOn_evansVecYMinusS2 hκ i
  have hdet : evansFunctionS2 α κ = fun ζ ↦
      evansVecXPlusS2 α κ ζ 0 * (evansVecXMinusS2 α s κ 1 * evansVecYMinusS2 s κ ζ 2 -
          evansVecXMinusS2 α s κ 2 * evansVecYMinusS2 s κ ζ 1) -
        evansVecXMinusS2 α s κ 0 * (evansVecXPlusS2 α κ ζ 1 * evansVecYMinusS2 s κ ζ 2 -
          evansVecXPlusS2 α κ ζ 2 * evansVecYMinusS2 s κ ζ 1) +
        evansVecYMinusS2 s κ ζ 0 * (evansVecXPlusS2 α κ ζ 1 * evansVecXMinusS2 α s κ 2 -
          evansVecXPlusS2 α κ ζ 2 * evansVecXMinusS2 α s κ 1) := funext fun ζ ↦ by
    rw [evansFunctionS2_def, Matrix.det_transpose, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hdet]
  exact (((hX 0).mul (((differentiableOn_const _).mul (hY 2)).sub
      ((differentiableOn_const _).mul (hY 1)))).sub
    ((differentiableOn_const _).mul (((hX 1).mul (hY 2)).sub ((hX 2).mul (hY 1))))).add
    ((hY 0).mul (((hX 1).mul (differentiableOn_const _)).sub
      ((hX 2).mul (differentiableOn_const _))))

/-- Analyticity (`AnalyticOnNhd ℂ`) of `evansFunctionS2 α κ` on `evansDomain (speedS1 α κ) κ`. -/
theorem analyticOnNhd_evansFunctionS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    AnalyticOnNhd ℂ (evansFunctionS2 α κ) (evansDomain (speedS1 α κ) κ) :=
  (differentiableOn_evansFunctionS2 hα₀ hα₁ hκ hs₂).analyticOnNhd
    (isOpen_evansDomain (speedS1 α κ) κ)

end Papers.arxiv_2103_00756

end
