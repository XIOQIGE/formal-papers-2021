module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2111_01036.FredholmOperators
public import Papers.arxiv_2111_01036.Operators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Smoothness for Hausdorff Moment and Multiplication Compositions

This module formalizes the kernel representations and smoothness vs. non-smoothness analyses of
$A^* A$ for $A = B^{(H)} \circ J$ and $\widetilde{A}^* \widetilde{A}$ for
$\widetilde{A} = B^{(M)} \circ J$ from Section 4 (`\label{sec:kernel}`, lines 733–850) and
Appendix A (lines 1109–1134) of Hofmann and Mathé (`arXiv:2111.01036`).

## Main declarations

- `Papers.«arxiv-2111.01036».hausdorffVolterraKernel`,
  `Papers.«arxiv-2111.01036».continuousOn_hausdorffVolterraKernel`,
  `Papers.«arxiv-2111.01036».memLp_hausdorffVolterraKernel`,
  `Papers.«arxiv-2111.01036».adjoint_comp_hausdorffMomentOp_comp_integrationOp_eq_integral`:
  series kernel $k(s, t) = \sum_{j=1}^\infty \frac{(1 - s^j)(1 - t^j)}{j^2}$ (`\label{eq:kernel}`)
  of $(B^{(H)} \circ J)^* (B^{(H)} \circ J)$ (Proposition 1, `\label{pro:kernel}`, and Appendix A).
- `Papers.«arxiv-2111.01036».powerVolterraTriangularKernel`,
  `Papers.«arxiv-2111.01036».memLp_powerVolterraTriangularKernel`,
  `Papers.«arxiv-2111.01036».multiplicationOp_rpow_comp_integrationOp_eq_integral`,
  `Papers.«arxiv-2111.01036».powerVolterraKernel`,
  `Papers.«arxiv-2111.01036».integral_rpow_max_eq_powerVolterraKernel`,
  `Papers.«arxiv-2111.01036».adjoint_comp_multiplicationOp_comp_integrationOp_eq_integral`,
  `Papers.«arxiv-2111.01036».counterexample_pro_multip_formula`,
  `Papers.«arxiv-2111.01036».memLp_powerVolterraKernel`,
  `Papers.«arxiv-2111.01036».memLp_rpow_top_unit`,
  `Papers.«arxiv-2111.01036».lipschitzWith_powerVolterraKernel`,
  `Papers.«arxiv-2111.01036».not_differentiableAt_powerVolterraKernel_diag`: repaired kernel
  $\tilde{k}_\theta(s, t) = \frac{1 - \max(s, t)^{2\theta + 1}}{2\theta + 1}$
  (`\label{eq:kerneltilde}`) of $(B^{(M)} \circ J)^* (B^{(M)} \circ J)$ for $m(t) = t^\theta$
  (Proposition 2, `\label{pro:multip}`), its Lipschitz continuity, and diagonal
  non-differentiability.
- `Papers.«arxiv-2111.01036».hausdorffVolterraKernelDerivS`,
  `Papers.«arxiv-2111.01036».hausdorffVolterraKernelDerivSS`,
  `Papers.«arxiv-2111.01036».hasDerivAt_hausdorffVolterraKernel_fst`,
  `Papers.«arxiv-2111.01036».hasDerivAt_hausdorffVolterraKernelDerivS_fst`,
  `Papers.«arxiv-2111.01036».hausdorffVolterraKernelDerivS_eq_integral_add`,
  `Papers.«arxiv-2111.01036».not_lipschitz_hausdorffVolterraKernel`,
  `Papers.«arxiv-2111.01036».not_memLp_hausdorffVolterraKernelDerivSS`,
  `Papers.«arxiv-2111.01036».not_contDiff_hausdorffVolterraKernel`: partial derivatives $k_s$
  (`\label{eq:kernel1}`) and $k_{ss}$ (`\label{eq:kernel2}`), failure of Lipschitz continuity at
  $s = 1$, non-square-integrability $k_{ss} \notin L^2((0, 1)^2)$, and
  $k \notin C^\infty([0, 1]^2)$.

## Source correspondence

- `HM-arxiv.tex`, Section 4 (`\label{sec:kernel}`, lines 733–850)
  and Appendix A (lines 1109–1134): `\label{pro:kernel}`, `\label{eq:kernel}`, `\label{eq:tildeA}`,
  `\label{pro:multip}`, `\label{eq:kerneltilde}`, `\label{eq:kernel1}`, and `\label{eq:kernel2}`.

## Formalization Notes

- In Proposition 2 (`\label{pro:multip}`, `HM-arxiv.tex`, lines 787–792; Eq. (30),
  `\label{eq:kerneltilde}`, lines 789–791), the
  integral $\int_{\max(s,t)}^1 \tau^{2\theta}\,d\tau$ is written as
  $1 - \frac{\max(s,t)^{2\theta + 1}}{2\theta + 1}$, omitting the denominator $2\theta + 1$ under
  the leading $1$. At $\theta = 1$ and $(s, t) = (0, 0)$, the integral equals $1/3$ rather than $1$
  (`counterexample_pro_multip_formula`); the exact formula is
  $\tilde{k}_\theta(s, t) = \frac{1 - \max(s, t)^{2\theta + 1}}{2\theta + 1}$
  (`powerVolterraKernel`).
-/

namespace Papers.arxiv_2111_01036

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrable_uncurry_sq_of_memLp {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    Integrable (fun q : ℝ × ℝ ↦ (Function.uncurry k q) ^ 2) (unitMeasure.prod unitMeasure) :=
  (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).1 hk

section HausdorffVolterraKernel

/-- The Fredholm integral kernel $k(s, t) = \sum_{j=1}^\infty \frac{(1 - s^j)(1 - t^j)}{j^2}$
of $(B^{(H)} \circ J)^* (B^{(H)} \circ J)$ (`\label{eq:kernel}`, `HM-arxiv.tex`, line 750). -/
def hausdorffVolterraKernel (s t : ℝ) : ℝ :=
  ∑' j : ℕ, ((1 - s ^ (j + 1)) * (1 - t ^ (j + 1))) / ((j : ℝ) + 1) ^ 2

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 2)
  have hshift := (summable_nat_add_iff 1).2 h
  refine hshift.congr fun j ↦ ?_
  push_cast; norm_num

private lemma norm_hausdorffTerm_le {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (j : ℕ) :
    ‖((1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1))) / ((j : ℝ) + 1) ^ 2‖ ≤
      1 / ((j : ℝ) + 1) ^ 2 := by
  have hs0 : 0 ≤ 1 - q.1 ^ (j + 1) := sub_nonneg.2 (pow_le_one₀ hq.1.1 hq.1.2)
  have hs1 : 1 - q.1 ^ (j + 1) ≤ 1 := by linarith [pow_nonneg hq.1.1 (j + 1)]
  have ht0 : 0 ≤ 1 - q.2 ^ (j + 1) := sub_nonneg.2 (pow_le_one₀ hq.2.1 hq.2.2)
  have ht1 : 1 - q.2 ^ (j + 1) ≤ 1 := by linarith [pow_nonneg hq.2.1 (j + 1)]
  rw [Real.norm_of_nonneg (by positivity)]
  have hmul : (1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht1 hs0).trans (by rw [mul_one]; exact hs1)
  exact div_le_div_of_nonneg_right hmul (sq_nonneg _)

/-- Uniform convergence implies $k \in C([0, 1] \times [0, 1])$ (`HM-arxiv.tex`, line 806). -/
theorem continuousOn_hausdorffVolterraKernel :
    ContinuousOn (Function.uncurry hausdorffVolterraKernel)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hunif : TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun q : ℝ × ℝ ↦
        ∑ j ∈ s, ((1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1))) / ((j : ℝ) + 1) ^ 2)
      (Function.uncurry hausdorffVolterraKernel) atTop
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    tendstoUniformlyOn_tsum summable_one_div_nat_add_one_sq fun j q hq ↦ norm_hausdorffTerm_le hq j
  refine hunif.continuousOn (Filter.Eventually.of_forall fun s ↦ ?_).frequently
  refine (continuous_finsetSum s fun j _ ↦ ?_).continuousOn
  fun_prop

/-- Square-integrability of `hausdorffVolterraKernel` on $(0, 1)^2$. -/
theorem memLp_hausdorffVolterraKernel :
    MemLp (Function.uncurry hausdorffVolterraKernel) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    continuousOn_hausdorffVolterraKernel
  have hmeas : AEStronglyMeasurable (Function.uncurry hausdorffVolterraKernel)
      (unitMeasure.prod unitMeasure) := by
    rw [Measure.prod_restrict]
    exact (continuousOn_hausdorffVolterraKernel.mono
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have htop :
      MemLp (Function.uncurry hausdorffVolterraKernel) ⊤ (unitMeasure.prod unitMeasure) := by
    refine memLp_top_of_bound hmeas C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact hC q (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)
  exact htop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)

/-- **Proposition 1 (`\label{pro:kernel}`) & Appendix A (`HM-arxiv.tex`, lines 746–752,
1109–1134)**: for $A = B^{(H)} \circ J$, $(A^* A x)(s) = \int_0^1 k(s, t) x(t)\,dt$ in
$L^2(0, 1)$. -/
theorem adjoint_comp_hausdorffMomentOp_comp_integrationOp_eq_integral :
    ContinuousLinearMap.adjoint (hausdorffMomentOp.comp integrationOp) ∘L
      (hausdorffMomentOp.comp integrationOp) =
    fredholmIntegralOp hausdorffVolterraKernel memLp_hausdorffVolterraKernel := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_fredholmIntegralOp_eq_integral]
  let A := hausdorffMomentOp.comp integrationOp
  have hinner_seq : ⟪A x, A y⟫_ℝ = ∑' j : ℕ, A x j * A y j := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner_seq]
  have hyx_int : Integrable (fun q : ℝ × ℝ ↦ y q.1 * x q.2) (unitMeasure.prod unitMeasure) :=
    ((Lp.memLp y).integrable one_le_two).mul_prod ((Lp.memLp x).integrable one_le_two)
  let F : ℕ → ℝ × ℝ → ℝ := fun j q ↦
    (((1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1))) / ((j : ℝ) + 1) ^ 2) * (x q.2 * y q.1)
  have hF_int : ∀ j : ℕ, Integrable (F j) (unitMeasure.prod unitMeasure) := by
    intro j
    have hcont : Continuous fun q : ℝ × ℝ ↦
        ((1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1))) / ((j : ℝ) + 1) ^ 2 := by fun_prop
    have hxy : Integrable (fun q : ℝ × ℝ ↦ x q.2 * y q.1) (unitMeasure.prod unitMeasure) := by
      refine hyx_int.congr (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; ring
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hcont.continuousOn
    refine hxy.bdd_mul (c := C) hcont.aestronglyMeasurable ?_
    have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq
    filter_upwards [hae_box] with q hq
    exact hC q hq
  have hF_term : ∀ j : ℕ, ∫ q : ℝ × ℝ, F j q ∂(unitMeasure.prod unitMeasure) = A x j * A y j := by
    intro j
    dsimp only [A, F]
    rw [hausdorffMomentOp_comp_integrationOp_apply x j,
      hausdorffMomentOp_comp_integrationOp_apply y j,
      intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
    have hsep : (fun q : ℝ × ℝ ↦
        (((1 - q.1 ^ (j + 1)) * (1 - q.2 ^ (j + 1))) / ((j : ℝ) + 1) ^ 2) * (x q.2 * y q.1)) =
        fun q : ℝ × ℝ ↦ ((1 / ((j : ℝ) + 1)) * ((1 - q.1 ^ (j + 1)) * y q.1)) *
          ((1 / ((j : ℝ) + 1)) * ((1 - q.2 ^ (j + 1)) * x q.2)) := by
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      funext q
      field_simp [hne]
    rw [hsep,
      MeasureTheory.integral_prod_mul
        (fun s : ℝ ↦ (1 / ((j : ℝ) + 1)) * ((1 - s ^ (j + 1)) * y s))
        (fun t : ℝ ↦ (1 / ((j : ℝ) + 1)) * ((1 - t ^ (j + 1)) * x t)),
      integral_const_mul, integral_const_mul]
    ring
  have hF_sum : Summable fun j : ℕ ↦ ∫ q : ℝ × ℝ, ‖F j q‖ ∂(unitMeasure.prod unitMeasure) := by
    have hxy_norm :
        Integrable (fun q : ℝ × ℝ ↦ ‖x q.2 * y q.1‖) (unitMeasure.prod unitMeasure) := by
      refine hyx_int.norm.congr (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; rw [mul_comm]
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (summable_one_div_nat_add_one_sq.mul_right
        (∫ q : ℝ × ℝ, ‖x q.2 * y q.1‖ ∂(unitMeasure.prod unitMeasure)))
    have hpt : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        ‖F j q‖ ≤ (1 / ((j : ℝ) + 1) ^ 2) * ‖x q.2 * y q.1‖ := by
      have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
          q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
        exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq
      filter_upwards [hae_box] with q hq
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_hausdorffTerm_le hq j) (norm_nonneg _)
    exact (integral_mono_ae (hF_int j).norm (hxy_norm.const_mul _) hpt).trans_eq
      (integral_const_mul _ _)
  have hsum_eq := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hsum_lhs : (∑' j : ℕ, A x j * A y j) =
      ∫ q : ℝ × ℝ, ∑' j : ℕ, F j q ∂(unitMeasure.prod unitMeasure) := by
    rw [← hsum_eq.tsum_eq]
    exact tsum_congr fun j ↦ (hF_term j).symm
  rw [hsum_lhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [F, hausdorffVolterraKernel]
  rw [tsum_mul_right, mul_assoc]

end HausdorffVolterraKernel

section PowerVolterraKernel

/-- The repaired Fredholm kernel
$\tilde{k}_\theta(s, t) = \frac{1 - \max(s, t)^{2\theta + 1}}{2\theta + 1}$
of $(B^{(M)} \circ J)^* (B^{(M)} \circ J)$ for $m(t) = t^\theta$ (`\label{eq:kerneltilde}`,
`HM-arxiv.tex`, lines 789–791). -/
def powerVolterraKernel (θ s t : ℝ) : ℝ :=
  (1 - (max s t) ^ (2 * θ + 1)) / (2 * θ + 1)

/-- Exact evaluation of $\int_{\max(s,t)}^1 \tau^{2\theta}\,d\tau$ for $\theta > 0$ and
$s, t \in [0, 1]$. -/
theorem integral_rpow_max_eq_powerVolterraKernel {θ s t : ℝ} (hθ : 0 < θ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ τ in (max s t)..(1 : ℝ), τ ^ (2 * θ) = powerVolterraKernel θ s t := by
  have hm0 : 0 ≤ max s t := le_max_of_le_left hs.1
  have hexp : (-1 : ℝ) < 2 * θ := by linarith
  have hint := integral_rpow (a := max s t) (b := 1) (r := 2 * θ) (Or.inl hexp)
  rw [hint, Real.one_rpow, powerVolterraKernel]

/-- **Erratum counterexample for Proposition 2 (`\label{pro:multip}`, `\label{eq:kerneltilde}`,
`HM-arxiv.tex`, lines 789–791)**: at $\theta = 1$ and $(s, t) = (0, 0)$, the integral
$\int_{\max(0,0)}^1 \tau^{2 \cdot 1}\,d\tau = \frac{1}{3}$ differs from the printed expression
$1 - \frac{\max(0, 0)^{2 \cdot 1 + 1}}{2 \cdot 1 + 1} = 1$. -/
theorem counterexample_pro_multip_formula :
    ∫ τ in (max (0 : ℝ) 0)..(1 : ℝ), τ ^ (2 * (1 : ℝ)) ≠
      1 - (max (0 : ℝ) 0) ^ (2 * (1 : ℝ) + 1) / (2 * (1 : ℝ) + 1) := by
  rw [integral_rpow_max_eq_powerVolterraKernel zero_lt_one ⟨le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one⟩, powerVolterraKernel]
  norm_num

private lemma continuousOn_powerVolterraKernel {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (Function.uncurry (powerVolterraKernel θ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro q _hq
  have hexp : 0 < 2 * θ + 1 := by linarith
  have hmax : Continuous fun p : ℝ × ℝ ↦ max p.1 p.2 := continuous_fst.max continuous_snd
  have hrpow : ContinuousAt (fun p : ℝ × ℝ ↦ (max p.1 p.2) ^ (2 * θ + 1)) q :=
    (Real.continuous_rpow_const hexp.le).continuousAt.comp hmax.continuousAt
  exact ((continuousAt_const.sub hrpow).div_const (2 * θ + 1)).continuousWithinAt

/-- Square-integrability of `powerVolterraKernel θ` on $(0, 1)^2$ for $\theta > 0$. -/
theorem memLp_powerVolterraKernel {θ : ℝ} (hθ : 0 < θ) :
    MemLp (Function.uncurry (powerVolterraKernel θ)) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_powerVolterraKernel hθ)
  have hmeas : AEStronglyMeasurable (Function.uncurry (powerVolterraKernel θ))
      (unitMeasure.prod unitMeasure) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_powerVolterraKernel hθ).mono
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have htop :
      MemLp (Function.uncurry (powerVolterraKernel θ)) ⊤ (unitMeasure.prod unitMeasure) := by
    refine memLp_top_of_bound hmeas C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact hC q (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)
  exact htop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)

/-- Boundedness in $L^\infty(0, 1)$ of the power multiplier $m(t) = t^\theta$ for $\theta > 0$. -/
theorem memLp_rpow_top_unit {θ : ℝ} (hθ : 0 < θ) :
    MemLp (fun t : ℝ ↦ t ^ θ) ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc (0 : ℝ) 1) := by
    intro t _
    exact (Real.continuous_rpow_const hθ.le).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine memLp_top_of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Triangular Fredholm kernel $\kappa_\theta(s, t) = s^\theta \mathbf{1}_{t \le s}$ representing
$\widetilde{A} = B^{(M)} \circ J$ (`\label{eq:tildeA}`, `HM-arxiv.tex`, lines 756–762). -/
def powerVolterraTriangularKernel (θ s t : ℝ) : ℝ :=
  if t ≤ s then s ^ θ else 0

/-- Square-integrability of `powerVolterraTriangularKernel θ` on $(0, 1)^2$ for $\theta > 0$. -/
theorem memLp_powerVolterraTriangularKernel {θ : ℝ} (hθ : 0 < θ) :
    MemLp (Function.uncurry (powerVolterraTriangularKernel θ)) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hfun : Function.uncurry (powerVolterraTriangularKernel θ) =
      S.indicator fun q : ℝ × ℝ ↦ q.1 ^ θ := by
    ext q
    change (if q.2 ≤ q.1 then q.1 ^ θ else 0) = _
    by_cases hq : q.2 ≤ q.1 <;> simp [Set.indicator, S, hq]
  have hmeas : AEStronglyMeasurable (Function.uncurry (powerVolterraTriangularKernel θ))
      (unitMeasure.prod unitMeasure) := by
    rw [hfun]
    exact ((measurable_fst.pow_const θ).indicator hS).aestronglyMeasurable
  have htop : MemLp (Function.uncurry (powerVolterraTriangularKernel θ)) ⊤
      (unitMeasure.prod unitMeasure) := by
    refine memLp_top_of_bound hmeas 1 ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    dsimp only [Function.uncurry, powerVolterraTriangularKernel]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hq.1.1.le _)]
      exact Real.rpow_le_one hq.1.1.le hq.1.2.le hθ.le
    · simp
  exact htop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)

/-- **Fredholm kernel representation of $\widetilde{A} = B^{(M)} \circ J$ (`\label{eq:tildeA}`,
`HM-arxiv.tex`, lines 756–762)**: for $\theta > 0$,
$\widetilde{A} = G_{\kappa_\theta}$ in $\mathcal{B}(L^2(0, 1))$. -/
theorem multiplicationOp_rpow_comp_integrationOp_eq_integral {θ : ℝ} (hθ : 0 < θ) :
    (multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp integrationOp =
      fredholmIntegralOp (powerVolterraTriangularKernel θ)
        (memLp_powerVolterraTriangularKernel hθ) := by
  ext x : 1
  apply Lp.ext
  filter_upwards [multiplicationOp_coeFn_ae (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
      (integrationOp x),
    integrationOp_coeFn_ae x,
    fredholmIntegralOp_coeFn_ae (powerVolterraTriangularKernel θ)
      (memLp_powerVolterraTriangularKernel hθ) x,
    ae_restrict_mem measurableSet_Ioo] with s hm hi hf hs
  change (multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)) (integrationOp x) s = _
  rw [hm, hi, hf, intervalIntegral_eq_integral_unit]
  have hsec : (fun t : ℝ ↦ powerVolterraTriangularKernel θ s t * x t) =
      (Set.Iic s).indicator fun t : ℝ ↦ s ^ θ * x t := by
    ext t
    by_cases hts : t ≤ s <;> simp [powerVolterraTriangularKernel, hts]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic s = Set.Ioc (0 : ℝ) s := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hs.2⟩, h2⟩⟩
  rw [hsec, setIntegral_indicator measurableSet_Iic, hinter, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]

/-- **Repaired Proposition 2 (`\label{pro:multip}`, `HM-arxiv.tex`, lines 787–792)**: for
$\theta > 0$ and $\widetilde{A} = B^{(M)} \circ J$ with multiplier $m(t) = t^\theta$,
$(\widetilde{A}^* \widetilde{A} x)(s) = \int_0^1 \tilde{k}_\theta(s, t) x(t)\,dt$ in $L^2(0, 1)$. -/
theorem adjoint_comp_multiplicationOp_comp_integrationOp_eq_integral {θ : ℝ} (hθ : 0 < θ) :
    ContinuousLinearMap.adjoint
        ((multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp integrationOp) ∘L
      ((multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp integrationOp) =
    fredholmIntegralOp (powerVolterraKernel θ) (memLp_powerVolterraKernel hθ) := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_fredholmIntegralOp_eq_integral]
  let A := (multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp integrationOp
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae_lhs : (fun τ : ℝ ↦ A x τ * A y τ) =ᵐ[unitMeasure]
      fun τ : ℝ ↦ τ ^ (2 * θ) * ((∫ t in Set.Ioo (0 : ℝ) τ, x t) *
        (∫ s in Set.Ioo (0 : ℝ) τ, y s)) := by
    filter_upwards [multiplicationOp_coeFn_ae (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
        (integrationOp x),
      multiplicationOp_coeFn_ae (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
        (integrationOp y),
      integrationOp_coeFn_ae x, integrationOp_coeFn_ae y,
      ae_restrict_mem measurableSet_Ioo] with τ hmx hmy hix hiy hτ
    change multiplicationOp _ _ (integrationOp x) τ * multiplicationOp _ _ (integrationOp y) τ = _
    rw [hmx, hmy, hix, hiy]
    have hrpow : τ ^ θ * τ ^ θ = τ ^ (2 * θ) := by
      rw [← Real.rpow_add hτ.1]; congr 1; ring
    calc τ ^ θ * (∫ t in Set.Ioo (0 : ℝ) τ, x t) * (τ ^ θ * (∫ s in Set.Ioo (0 : ℝ) τ, y s))
        = (τ ^ θ * τ ^ θ) * ((∫ t in Set.Ioo (0 : ℝ) τ, x t) *
            (∫ s in Set.Ioo (0 : ℝ) τ, y s)) := by ring
      _ = τ ^ (2 * θ) * ((∫ t in Set.Ioo (0 : ℝ) τ, x t) *
            (∫ s in Set.Ioo (0 : ℝ) τ, y s)) := by rw [hrpow]
  rw [integral_congr_ae hae_lhs]
  let gx : ℝ → ℝ := (Lp.aestronglyMeasurable x).mk (x : ℝ → ℝ)
  let gy : ℝ → ℝ := (Lp.aestronglyMeasurable y).mk (y : ℝ → ℝ)
  have hgx_meas : Measurable gx := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
  have hgy_meas : Measurable gy := (Lp.aestronglyMeasurable y).stronglyMeasurable_mk.measurable
  have hgx_ae : (x : ℝ → ℝ) =ᵐ[unitMeasure] gx := (Lp.aestronglyMeasurable x).ae_eq_mk
  have hgy_ae : (y : ℝ → ℝ) =ᵐ[unitMeasure] gy := (Lp.aestronglyMeasurable y).ae_eq_mk
  have hgy_prod : (fun q : ℝ × ℝ ↦ y q.1) =ᵐ[unitMeasure.prod unitMeasure] fun q ↦ gy q.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hgy_ae
  have hgx_prod : (fun q : ℝ × ℝ ↦ x q.2) =ᵐ[unitMeasure.prod unitMeasure] fun q ↦ gx q.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hgx_ae
  let S : Set (ℝ × (ℝ × ℝ)) := {p : ℝ × (ℝ × ℝ) | p.2.1 < p.1 ∧ p.2.2 < p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_snd.fst measurable_fst).inter
      (measurableSet_lt measurable_snd.snd measurable_fst)
  let μ3 := unitMeasure.prod (unitMeasure.prod unitMeasure)
  let Φ : ℝ × (ℝ × ℝ) → ℝ := S.indicator fun p ↦ p.1 ^ (2 * θ) * (gx p.2.2 * gy p.2.1)
  have hΦ_int : Integrable Φ μ3 := by
    have hxy : Integrable (fun q : ℝ × ℝ ↦ ‖gx q.2 * gy q.1‖) (unitMeasure.prod unitMeasure) := by
      have hprod :=
        ((Lp.memLp y).integrable one_le_two).mul_prod ((Lp.memLp x).integrable one_le_two)
      refine hprod.norm.congr ?_
      filter_upwards [hgy_prod, hgx_prod] with q h1 h2
      rw [h1, h2, mul_comm]
    have hdom := (integrable_const (μ := unitMeasure) (1 : ℝ)).mul_prod hxy
    have hmeas : AEStronglyMeasurable Φ μ3 :=
      ((((measurable_fst.pow_const (2 * θ)).mul
        ((hgx_meas.comp measurable_snd.snd).mul
          (hgy_meas.comp measurable_snd.fst)))).indicator hS).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae_box : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ3,
        p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      dsimp only [μ3]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    filter_upwards [hae_box] with p ⟨hp1, _⟩
    by_cases hpS : p ∈ S
    · simp only [Φ, Set.indicator_of_mem hpS, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hp1.1.le _), one_mul]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one hp1.1.le hp1.2.le (by linarith))
    · simp only [Φ, Set.indicator_of_notMem hpS, norm_zero]
      positivity
  have houter : (fun τ : ℝ ↦ τ ^ (2 * θ) *
      ((∫ t in Set.Ioo (0 : ℝ) τ, x t) * (∫ s in Set.Ioo (0 : ℝ) τ, y s))) =ᵐ[unitMeasure]
      fun τ : ℝ ↦ ∫ q : ℝ × ℝ, Φ (τ, q) ∂(unitMeasure.prod unitMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Set.Ioo (0 : ℝ) τ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hu ↦ ⟨hu.1, hu.2.trans hτ.2⟩
    have hx_eq : ∫ t in Set.Ioo (0 : ℝ) τ, x t = ∫ t in Set.Ioo (0 : ℝ) τ, gx t :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hgx_ae)
    have hy_eq : ∫ s in Set.Ioo (0 : ℝ) τ, y s = ∫ s in Set.Ioo (0 : ℝ) τ, gy s :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hgy_ae)
    rw [hx_eq, hy_eq]
    have hsec : (fun q : ℝ × ℝ ↦ Φ (τ, q)) =
        (Set.Iio τ ×ˢ Set.Iio τ).indicator fun q : ℝ × ℝ ↦ τ ^ (2 * θ) * (gx q.2 * gy q.1) := by
      ext q
      by_cases hq : q ∈ Set.Iio τ ×ˢ Set.Iio τ
      · have hqS : (τ, q) ∈ S := hq
        simp [Φ, hq, hqS]
      · have hqS : (τ, q) ∉ S := hq
        simp [Φ, hq, hqS]
    have hinter : (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∩ (Set.Iio τ ×ˢ Set.Iio τ) =
        Set.Ioo (0 : ℝ) τ ×ˢ Set.Ioo (0 : ℝ) τ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_Iio]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨⟨h1, h2.trans hτ.2⟩, ⟨h3, h4.trans hτ.2⟩⟩, ⟨h2, h4⟩⟩
    have hswap : (fun q : ℝ × ℝ ↦ gx q.2 * gy q.1) = fun q : ℝ × ℝ ↦ gy q.1 * gx q.2 := by
      funext q; ring
    rw [hsec, Measure.prod_restrict,
      setIntegral_indicator (measurableSet_Iio.prod measurableSet_Iio),
      hinter, ← Measure.prod_restrict, integral_const_mul, hswap,
      MeasureTheory.integral_prod_mul (fun s ↦ gy s) (fun t ↦ gx t)]
    ring
  rw [integral_congr_ae houter, ← MeasureTheory.integral_prod Φ hΦ_int,
    MeasureTheory.integral_prod_symm Φ hΦ_int]
  refine integral_congr_ae ?_
  have hae_box2 : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
      q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hae_box2, hgy_prod, hgx_prod] with q ⟨hq1, hq2⟩ hyq hxq
  have hsec2 : (fun τ : ℝ ↦ Φ (τ, q)) =
      (Set.Ioi (max q.1 q.2)).indicator fun τ : ℝ ↦ τ ^ (2 * θ) * (gx q.2 * gy q.1) := by
    ext τ
    by_cases hτm : max q.1 q.2 < τ
    · have hτS : (τ, q) ∈ S := ⟨(le_max_left _ _).trans_lt hτm, (le_max_right _ _).trans_lt hτm⟩
      simp [Φ, hτm, hτS]
    · have hτS : (τ, q) ∉ S := fun h ↦ hτm (max_lt h.1 h.2)
      simp [Φ, hτm, hτS]
  have hinter2 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (max q.1 q.2) = Set.Ioo (max q.1 q.2) 1 := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(lt_max_of_lt_left hq1.1).trans h1, h2⟩, h1⟩
  have hm_le : max q.1 q.2 ≤ 1 := max_le hq1.2.le hq2.2.le
  rw [hsec2, setIntegral_indicator measurableSet_Ioi, hinter2, integral_mul_const,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hm_le,
    integral_rpow_max_eq_powerVolterraKernel hθ (Ioo_subset_Icc_self hq1) (Ioo_subset_Icc_self hq2),
    ← hyq, ← hxq]
  ring

private lemma abs_powerVolterra_oneD_sub_le {θ u v : ℝ} (hθ : 0 < θ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - u ^ (2 * θ + 1)) / (2 * θ + 1) - (1 - v ^ (2 * θ + 1)) / (2 * θ + 1)| ≤ |u - v| := by
  have hexp : 0 < 2 * θ + 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ (1 - r ^ (2 * θ + 1)) / (2 * θ + 1)) (-x ^ (2 * θ)) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hr := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := 2 * θ + 1)
        (Or.inr (by linarith : 1 ≤ 2 * θ + 1))
      have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hr).div_const (2 * θ + 1)
      refine hd.congr_deriv ?_
      simp only [zero_sub, Real.zero_rpow (by linarith : (2 * θ + 1) - 1 ≠ 0),
        Real.zero_rpow (by linarith : 2 * θ ≠ 0)]
      ring
    · have hr := Real.hasDerivAt_rpow_const (x := x) (p := 2 * θ + 1) (Or.inl hx_pos.ne')
      have hd := ((hasDerivAt_const x (1 : ℝ)).sub hr).div_const (2 * θ + 1)
      refine hd.congr_deriv ?_
      have heq : (2 * θ + 1) - 1 = 2 * θ := by ring
      rw [heq]
      field_simp [hexp.ne']
      ring
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖-x ^ (2 * θ)‖ ≤ 1 := by
    intro x hx
    rw [norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hbound (convex_Icc 0 1) hv hu
  simpa only [Real.norm_eq_abs, one_mul] using hmv

/-- **Lipschitz continuity of $\tilde{k}_\theta$ (`HM-arxiv.tex`, lines 786–787)**: for every
$\theta > 0$, $\tilde{k}_\theta \in \mathrm{Lip}_1([0, 1] \times [0, 1])$. -/
theorem lipschitzWith_powerVolterraKernel {θ : ℝ} (hθ : 0 < θ) :
    LipschitzOnWith 1 (Function.uncurry (powerVolterraKernel θ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hm_p : max p.1 p.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
  have hm_q : max q.1 q.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_of_le_left hq.1.1, max_le hq.1.2 hq.2.2⟩
  refine (abs_powerVolterra_oneD_sub_le hθ hm_p hm_q).trans ?_
  have hmax_le : |max p.1 p.2 - max q.1 q.2| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_le]
    constructor
    · have h1 : max q.1 q.2 ≤ max p.1 p.2 + max |p.1 - q.1| |p.2 - q.2| := by
        refine max_le ?_ ?_
        · linarith [le_max_left p.1 p.2, neg_abs_le (p.1 - q.1),
            le_max_left |p.1 - q.1| |p.2 - q.2|]
        · linarith [le_max_right p.1 p.2, neg_abs_le (p.2 - q.2),
            le_max_right |p.1 - q.1| |p.2 - q.2|]
      linarith
    · have h2 : max p.1 p.2 ≤ max q.1 q.2 + max |p.1 - q.1| |p.2 - q.2| := by
        refine max_le ?_ ?_
        · linarith [le_max_left q.1 q.2, le_abs_self (p.1 - q.1),
            le_max_left |p.1 - q.1| |p.2 - q.2|]
        · linarith [le_max_right q.1 q.2, le_abs_self (p.2 - q.2),
            le_max_right |p.1 - q.1| |p.2 - q.2|]
      linarith
  exact hmax_le

/-- **Diagonal non-differentiability of $\tilde{k}_\theta$ (`HM-arxiv.tex`, lines 794–795)**:
for every $\theta > 0$ and every interior diagonal point $(s, s)$ with $s \in (0, 1)$,
$\tilde{k}_\theta$ is not differentiable at $(s, s)$. -/
theorem not_differentiableAt_powerVolterraKernel_diag {θ s : ℝ} (hθ : 0 < θ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (Function.uncurry (powerVolterraKernel θ)) (s, s) := by
  intro hdiff
  let γ : ℝ → ℝ × ℝ := fun h ↦ (s + h, s)
  have hγ : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const s |>.add differentiableAt_id).prodMk (differentiableAt_const s)
  have hcomp : DifferentiableAt ℝ (fun h : ℝ ↦ powerVolterraKernel θ (s + h) s) 0 := by
    change DifferentiableAt ℝ (Function.uncurry (powerVolterraKernel θ) ∘ γ) 0
    have hγ0 : γ 0 = (s, s) := by simp [γ]
    exact (hγ0 ▸ hdiff).comp 0 hγ
  set d : ℝ := deriv (fun h : ℝ ↦ powerVolterraKernel θ (s + h) s) 0
  have hd : HasDerivAt (fun h : ℝ ↦ powerVolterraKernel θ (s + h) s) d 0 :=
    hcomp.hasDerivAt
  have hleft : HasDerivWithinAt (fun h : ℝ ↦ powerVolterraKernel θ (s + h) s) 0 (Set.Iic 0) 0 := by
    have hcongr : ∀ h ∈ Set.Iic (0 : ℝ),
        powerVolterraKernel θ (s + h) s = powerVolterraKernel θ s s := by
      intro h hh
      dsimp only [powerVolterraKernel]
      rw [max_eq_right (by linarith [Set.mem_Iic.1 hh]), max_self]
    exact (hasDerivWithinAt_const 0 (Set.Iic 0) (powerVolterraKernel θ s s)).congr hcongr
      (hcongr 0 le_rfl)
  have hright : HasDerivWithinAt (fun h : ℝ ↦ powerVolterraKernel θ (s + h) s)
      (-s ^ (2 * θ)) (Set.Ici 0) 0 := by
    have hcongr : ∀ h ∈ Set.Ici (0 : ℝ),
        powerVolterraKernel θ (s + h) s = (1 - (s + h) ^ (2 * θ + 1)) / (2 * θ + 1) := by
      intro h hh
      dsimp only [powerVolterraKernel]
      rw [max_eq_left (by linarith [Set.mem_Ici.1 hh])]
    have hexp : 0 < 2 * θ + 1 := by linarith
    have hr := Real.hasDerivAt_rpow_const (x := s + 0) (p := 2 * θ + 1)
      (Or.inl (by linarith [hs.1]))
    have hlin : HasDerivAt (fun h : ℝ ↦ s + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have hc := hr.comp (0 : ℝ) hlin
    have hq := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hc).div_const (2 * θ + 1)
    have hq' : HasDerivAt (fun h : ℝ ↦ (1 - (s + h) ^ (2 * θ + 1)) / (2 * θ + 1))
        (-s ^ (2 * θ)) 0 := by
      refine hq.congr_deriv ?_
      simp only [add_zero, mul_one, zero_sub]
      have heq : (2 * θ + 1) - 1 = 2 * θ := by ring
      rw [heq]
      field_simp [hexp.ne']
    exact hq'.hasDerivWithinAt.congr hcongr (hcongr 0 le_rfl)
  have hd0 : d = 0 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft
  have hd_pos : d = -s ^ (2 * θ) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hright
  have hpos : 0 < s ^ (2 * θ) := Real.rpow_pos_of_pos hs.1 _
  linarith

end PowerVolterraKernel

section HausdorffKernelNonSmoothness

/-- First partial derivative $k_s(s, t) = \sum_{j=1}^\infty \frac{-s^{j-1}(1 - t^j)}{j}$
(`HM-arxiv.tex`, line 809, `\label{eq:kernel1}`). -/
def hausdorffVolterraKernelDerivS (s t : ℝ) : ℝ :=
  ∑' j : ℕ, (-s ^ j * (1 - t ^ (j + 1))) / ((j : ℝ) + 1)

/-- Second partial derivative
$k_{ss}(s, t) = \sum_{j=2}^\infty \frac{-(j - 1) s^{j - 2} (1 - t^j)}{j}$
(`HM-arxiv.tex`, line 824, `\label{eq:kernel2}`). -/
def hausdorffVolterraKernelDerivSS (s t : ℝ) : ℝ :=
  ∑' j : ℕ, (-((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2)

/-- Termwise differentiation of $k(s, t)$ with respect to $s$ for $s \in (-1, 1)$ and
$t \in [0, 1]$ (`\label{eq:kernel1}`). -/
theorem hasDerivAt_hausdorffVolterraKernel_fst {s t : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ hausdorffVolterraKernel u t) (hausdorffVolterraKernelDerivS s t) s := by
  obtain ⟨r, hsr, hr1⟩ := exists_between (abs_lt.2 hs)
  have hr0 : 0 < r := (abs_nonneg s).trans_lt hsr
  have hu : Summable (fun j : ℕ ↦ r ^ j) := summable_geometric_of_lt_one hr0.le hr1
  have hderiv := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (u := fun j : ℕ ↦ r ^ j) (t := Set.Ioo (-r) r)
    (g := fun j : ℕ ↦ fun u : ℝ ↦ ((1 - u ^ (j + 1)) * (1 - t ^ (j + 1))) / ((j : ℝ) + 1) ^ 2)
    (g' := fun j : ℕ ↦ fun u : ℝ ↦ (-u ^ j * (1 - t ^ (j + 1))) / ((j : ℝ) + 1))
    hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun j u _ ↦ by
      have hp := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow (j + 1) u)).mul_const
        (1 - t ^ (j + 1))
      have hd := hp.div_const (((j : ℝ) + 1) ^ 2)
      refine hd.congr_deriv ?_
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      simp only [zero_sub, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hj])
    (fun j u hu_mem ↦ by
      have ht0 : 0 ≤ 1 - t ^ (j + 1) := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
      have ht1 : 1 - t ^ (j + 1) ≤ 1 := by linarith [pow_nonneg ht.1 (j + 1)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow,
        abs_of_nonneg ht0, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      calc |u| ^ j * (1 - t ^ (j + 1)) / ((j : ℝ) + 1)
          ≤ r ^ j * 1 / 1 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) (abs_lt.2 hu_mem).le j) ht1 ht0
                (pow_nonneg hr0.le j))
              zero_lt_one (by linarith)
        _ = r ^ j := by ring)
    (y₀ := 0) ⟨neg_lt_zero.2 hr0, hr0⟩
    (by
      refine summable_one_div_nat_add_one_sq.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      · have ht0 : 0 ≤ 1 - t ^ (j + 1) := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
        exact div_nonneg (mul_nonneg (by simp) ht0) (sq_nonneg _)
      · have ht1 : 1 - t ^ (j + 1) ≤ 1 := by linarith [pow_nonneg ht.1 (j + 1)]
        simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, one_mul]
        exact div_le_div_of_nonneg_right ht1 (sq_nonneg _))
    (abs_lt.1 hsr)
  exact hderiv

/-- Termwise differentiation of $k_s(s, t)$ with respect to $s$ for $s \in (-1, 1)$ and
$t \in [0, 1]$ (`\label{eq:kernel2}`). -/
theorem hasDerivAt_hausdorffVolterraKernelDerivS_fst {s t : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ hausdorffVolterraKernelDerivS u t)
      (hausdorffVolterraKernelDerivSS s t) s := by
  obtain ⟨r, hsr, hr1⟩ := exists_between (abs_lt.2 hs)
  have hr0 : 0 < r := (abs_nonneg s).trans_lt hsr
  have hu : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr0.le hr1
  let g : ℕ → ℝ → ℝ := fun m u ↦ (-u ^ (m + 1) * (1 - t ^ (m + 2))) / ((m : ℝ) + 2)
  let g' : ℕ → ℝ → ℝ := fun m u ↦ (-((m : ℝ) + 1) * u ^ m * (1 - t ^ (m + 2))) / ((m : ℝ) + 2)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (u := fun m : ℕ ↦ r ^ m) (t := Set.Ioo (-r) r)
    (g := g) (g' := g')
    hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun m u _ ↦ by
      dsimp only [g, g']
      have hp := ((hasDerivAt_pow (m + 1) u).neg.mul_const (1 - t ^ (m + 2))).div_const
        ((m : ℝ) + 2)
      refine hp.congr_deriv ?_
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hm])
    (fun m u hu_mem ↦ by
      dsimp only [g']
      have ht0 : 0 ≤ 1 - t ^ (m + 2) := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
      have ht1 : 1 - t ^ (m + 2) ≤ 1 := by linarith [pow_nonneg ht.1 (m + 2)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_neg, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
        abs_of_nonneg ht0, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      have hfrac : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ((m : ℝ) + 1) * |u| ^ m * (1 - t ^ (m + 2)) / ((m : ℝ) + 2)
          = (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (|u| ^ m * (1 - t ^ (m + 2))) := by ring
        _ ≤ 1 * (r ^ m * 1) :=
            mul_le_mul hfrac
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) (abs_lt.2 hu_mem).le m)
                ht1 ht0 (pow_nonneg hr0.le m))
              (by positivity) zero_le_one
        _ = r ^ m := by ring)
    (y₀ := 0) ⟨neg_lt_zero.2 hr0, hr0⟩
    (by
      have h0 : (fun m : ℕ ↦ g m 0) = fun _ : ℕ ↦ (0 : ℝ) := by
        ext m; simp [g]
      rw [h0]
      exact summable_zero)
    (abs_lt.1 hsr)
  have hadd : HasDerivAt (fun u : ℝ ↦ -(1 - t) + ∑' m : ℕ, g m u)
      (hausdorffVolterraKernelDerivSS s t) s := by
    have h1 := (hasDerivAt_const s (-(1 - t))).add hderiv
    rw [zero_add] at h1
    exact h1
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 hsr)] with u hu_mem
  have hsumm_u : Summable fun j : ℕ ↦ (-u ^ j * (1 - t ^ (j + 1))) / ((j : ℝ) + 1) := by
    refine Summable.of_norm_bounded hu fun j ↦ ?_
    have ht0 : 0 ≤ 1 - t ^ (j + 1) := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
    have ht1 : 1 - t ^ (j + 1) ≤ 1 := by linarith [pow_nonneg ht.1 (j + 1)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow,
      abs_of_nonneg ht0, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    calc |u| ^ j * (1 - t ^ (j + 1)) / ((j : ℝ) + 1)
        ≤ r ^ j * 1 / 1 :=
          div_le_div₀ (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) (abs_lt.2 hu_mem).le j) ht1 ht0
              (pow_nonneg hr0.le j))
            zero_lt_one (by linarith)
      _ = r ^ j := by ring
  dsimp only [hausdorffVolterraKernelDerivS]
  rw [hsumm_u.tsum_eq_zero_add]
  have hz : (-u ^ 0 * (1 - t ^ (0 + 1))) / (((0 : ℕ) : ℝ) + 1) = -(1 - t) := by simp
  rw [hz]
  congr 1
  refine tsum_congr fun m ↦ ?_
  dsimp only [g]
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast]

/-- Integral representation $k_s(s, t) = \int_0^s k_{ss}(\tau, t)\,d\tau + (t - 1)$
(`HM-arxiv.tex`, lines 831–833). -/
theorem hausdorffVolterraKernelDerivS_eq_integral_add {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    hausdorffVolterraKernelDerivS s t =
      (∫ τ in (0 : ℝ)..s, hausdorffVolterraKernelDerivSS τ t) + (t - 1) := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ ↦ hausdorffVolterraKernelDerivS u t)
        (hausdorffVolterraKernelDerivSS τ t) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hs.1] at hτ
    exact hasDerivAt_hausdorffVolterraKernelDerivS_fst ⟨by linarith [hτ.1], hτ.2.trans_lt hs.2⟩ ht
  have hcont : ContinuousOn (fun τ : ℝ ↦ hausdorffVolterraKernelDerivSS τ t)
      (Set.uIcc (0 : ℝ) s) := by
    rw [Set.uIcc_of_le hs.1]
    set r : ℝ := (1 + s) / 2
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith [hs.1]
    have hr1 : r < 1 := by dsimp only [r]; linarith [hs.2]
    have hsr : s ≤ r := by dsimp only [r]; linarith [hs.2]
    have hu : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j := by
      have h1 : Summable fun j : ℕ ↦ r ^ j := summable_geometric_of_lt_one hr0 hr1
      have h2 : Summable fun j : ℕ ↦ (j : ℝ) * r ^ j := by
        have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
        simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
      refine (h2.add h1).congr fun j ↦ by ring
    have hunif : TendstoUniformlyOn
        (fun S : Finset ℕ ↦ fun τ : ℝ ↦
          ∑ j ∈ S, (-((j : ℝ) + 1) * τ ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2))
        (fun τ : ℝ ↦ hausdorffVolterraKernelDerivSS τ t) atTop (Set.Icc (0 : ℝ) s) := by
      refine tendstoUniformlyOn_tsum hu fun j τ hτ ↦ ?_
      have ht0 : 0 ≤ 1 - t ^ (j + 2) := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
      have ht1 : 1 - t ^ (j + 2) ≤ 1 := by linarith [pow_nonneg ht.1 (j + 2)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_neg, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1),
        abs_of_nonneg ht0, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 2),
        abs_of_nonneg hτ.1]
      calc ((j : ℝ) + 1) * τ ^ j * (1 - t ^ (j + 2)) / ((j : ℝ) + 2)
          = ((j : ℝ) + 1) * (τ ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by ring
        _ ≤ ((j : ℝ) + 1) * (r ^ j * 1) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_pow_left₀ hτ.1 (hτ.2.trans hsr) j) ht1 ht0
                  (pow_nonneg hr0 j))
                (by positivity))
              zero_lt_one (by linarith)
        _ = ((j : ℝ) + 1) * r ^ j := by ring
    refine hunif.continuousOn (Filter.Eventually.of_forall fun S ↦ ?_).frequently
    exact (continuous_finsetSum S fun j _ ↦ by fun_prop).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h0 : hausdorffVolterraKernelDerivS 0 t = t - 1 := by
    dsimp only [hausdorffVolterraKernelDerivS]
    rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [hj]
  rw [h0]
  ring

/-- **Failure of Lipschitz continuity of $k$ (`HM-arxiv.tex`, line 820)**:
$k \notin \mathrm{Lip}_1([0, 1] \times [0, 1])$. -/
theorem not_lipschitz_hausdorffVolterraKernel :
    ¬ ∃ C : ℝ≥0, LipschitzOnWith C (Function.uncurry hausdorffVolterraKernel)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rintro ⟨C, hC⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hC
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hdiv (2 * (C : ℝ) + 2)
  set S : ℝ := ∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + 1)
  have hS_ge : 2 * (C : ℝ) + 2 ≤ S := hN (N + 1) (by omega)
  have hS_pos : 0 < S := by positivity
  set s : ℝ := 1 - 1 / ((2 * (N + 1) : ℕ) : ℝ)
  have hs0 : 0 < s := by
    dsimp only [s]; rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
  have hs1 : s < 1 := by
    dsimp only [s]; rw [sub_lt_self_iff]; positivity
  have hbern : (1 / 2 : ℝ) ≤ s ^ N := by
    have h1 := one_add_mul_le_pow (a := -(1 / ((2 * (N + 1) : ℕ) : ℝ))) (by
      have : 1 / ((2 * (N + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      linarith) N
    have hpow_eq : (1 + -(1 / ((2 * (N + 1) : ℕ) : ℝ))) ^ N = s ^ N := by
      dsimp only [s]; ring_nf
    rw [hpow_eq] at h1
    have hle : (N : ℝ) / ((2 * (N + 1) : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith
    have hlin : (1 / 2 : ℝ) ≤ 1 + (N : ℝ) * -(1 / ((2 * (N + 1) : ℕ) : ℝ)) := by
      have hmul : (N : ℝ) * -(1 / ((2 * (N + 1) : ℕ) : ℝ)) =
          -((N : ℝ) / ((2 * (N + 1) : ℕ) : ℝ)) := by ring
      linarith
    exact hlin.trans h1
  have hk10 : hausdorffVolterraKernel 1 0 = 0 := by
    simp [hausdorffVolterraKernel]
  have hcont_seg : ContinuousOn (fun u : ℝ ↦ hausdorffVolterraKernel u 0) (Set.Icc s 1) := by
    intro u hu
    have hsub : Set.Icc s 1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨hs0.le.trans hx.1, hx.2⟩
    have h1 := continuousOn_hausdorffVolterraKernel.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx ↦ ⟨hsub hx, ⟨le_rfl, zero_le_one⟩⟩)
    exact h1 u hu
  have hdiff_seg : ∀ u ∈ Set.Ioo s 1,
      HasDerivAt (fun r : ℝ ↦ hausdorffVolterraKernel r 0) (hausdorffVolterraKernelDerivS u 0) u :=
    fun u hu ↦ hasDerivAt_hausdorffVolterraKernel_fst
      ⟨by linarith [hu.1], hu.2⟩ ⟨le_rfl, zero_le_one⟩
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ hausdorffVolterraKernel u 0)
    (fun u : ℝ ↦ hausdorffVolterraKernelDerivS u 0) hs1 hcont_seg hdiff_seg
  have hderiv_bound : (C : ℝ) + 1 ≤ -hausdorffVolterraKernelDerivS ξ 0 := by
    dsimp only [hausdorffVolterraKernelDerivS]
    have hsum_neg : -(∑' j : ℕ, (-ξ ^ j * (1 - (0 : ℝ) ^ (j + 1))) / ((j : ℝ) + 1)) =
        ∑' j : ℕ, ξ ^ j / ((j : ℝ) + 1) := by
      rw [← tsum_neg]
      refine tsum_congr fun j ↦ ?_
      simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, mul_one]
      ring
    rw [hsum_neg]
    have hsumm : Summable (fun j : ℕ ↦ ξ ^ j / ((j : ℝ) + 1)) := by
      refine (summable_geometric_of_lt_one (hs0.le.trans hξ.1.le) hξ.2).of_nonneg_of_le
        (fun j ↦ div_nonneg (pow_nonneg (hs0.le.trans hξ.1.le) j) (by positivity))
        (fun j ↦ div_le_self (pow_nonneg (hs0.le.trans hξ.1.le) j) (by linarith))
    have hpart := hsumm.sum_le_tsum (Finset.range (N + 1))
      (fun j _ ↦ div_nonneg (pow_nonneg (hs0.le.trans hξ.1.le) j) (by positivity))
    have hterm_ge : (1 / 2 : ℝ) * S ≤ ∑ j ∈ Finset.range (N + 1), ξ ^ j / ((j : ℝ) + 1) := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hξ_ge : (1 / 2 : ℝ) ≤ ξ ^ j := by
        refine hbern.trans ?_
        calc s ^ N ≤ s ^ j := pow_le_pow_of_le_one hs0.le hs1.le hjN
          _ ≤ ξ ^ j := pow_le_pow_left₀ hs0.le hξ.1.le j
      calc (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1))
          = (1 / 2 : ℝ) / ((j : ℝ) + 1) := by ring
        _ ≤ ξ ^ j / ((j : ℝ) + 1) := div_le_div_of_nonneg_right hξ_ge (by positivity)
    linarith
  have hlip := hC (x := (1, 0)) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    (y := (s, 0)) ⟨⟨hs0.le, hs1.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hdiff_eq : hausdorffVolterraKernel 1 0 - hausdorffVolterraKernel s 0 =
      hausdorffVolterraKernelDerivS ξ 0 * (1 - s) :=
    (div_eq_iff (sub_pos.2 hs1).ne').1 hmv.symm
  have hneg_d : hausdorffVolterraKernelDerivS ξ 0 < 0 := by linarith [C.coe_nonneg]
  dsimp only [Function.uncurry] at hlip
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    max_eq_left (abs_nonneg _), abs_of_pos (sub_pos.2 hs1), hdiff_eq, abs_mul,
    abs_of_neg hneg_d, abs_of_pos (sub_pos.2 hs1)] at hlip
  nlinarith [sub_pos.2 hs1]

/-- **Non-square-integrability of $k_{ss}$ (`HM-arxiv.tex`, line 833)**:
$g = k_{ss} \notin L^2((0, 1)^2)$, preventing application of Lemma 3 (`\label{lem:Allen}`). -/
theorem not_memLp_hausdorffVolterraKernelDerivSS :
    ¬ MemLp (Function.uncurry hausdorffVolterraKernelDerivSS) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  intro hmem
  have hsq := integrable_uncurry_sq_of_memLp hmem
  set I : ℝ := ∫ q : ℝ × ℝ, (Function.uncurry hausdorffVolterraKernelDerivSS q) ^ 2 ∂
    (unitMeasure.prod unitMeasure)
  let N : ℕ := Nat.ceil (1024 * I) + 2
  have hN_pos : 0 < N := by dsimp only [N]; omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ≤ N := by dsimp only [N]; omega
    exact_mod_cast this
  set a : ℝ := 1 - 1 / ((2 * N : ℕ) : ℝ)
  have ha0 : 0 < a := by
    dsimp only [a]; rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
  have ha1 : a < 1 := by
    dsimp only [a]; rw [sub_lt_self_iff]; positivity
  let B : Set (ℝ × ℝ) := Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact ⟨⟨ha0.trans hs.1, hs.2⟩, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩
  have hbern : (1 / 2 : ℝ) ≤ a ^ N := by
    have h1 := one_add_mul_le_pow (a := -(1 / ((2 * N : ℕ) : ℝ))) (by
      have : 1 / ((2 * N : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      linarith) N
    have hpow_eq : (1 + -(1 / ((2 * N : ℕ) : ℝ))) ^ N = a ^ N := by
      dsimp only [a]; ring_nf
    rw [hpow_eq] at h1
    have hlin : 1 + (N : ℝ) * -(1 / ((2 * N : ℕ) : ℝ)) = 1 / 2 := by
      push_cast; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring
    linarith
  have hpt : ∀ q ∈ B, ((3 / 16 : ℝ) * (N : ℝ)) ^ 2 ≤
      (Function.uncurry hausdorffVolterraKernelDerivSS q) ^ 2 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs0 : 0 ≤ s := (ha0.trans hs.1).le
    dsimp only [Function.uncurry, hausdorffVolterraKernelDerivSS]
    have hneg_eq : -(∑' j : ℕ, (-((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2)) =
        ∑' j : ℕ, (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by
      rw [← tsum_neg]
      refine tsum_congr fun j ↦ by ring
    have hsumm : Summable fun j : ℕ ↦
        (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by
      refine (summable_geometric_of_lt_one hs0 hs.2).of_nonneg_of_le
        (fun j ↦ by
          have ht0 : 0 ≤ 1 - t ^ (j + 2) := sub_nonneg.2 (pow_le_one₀ ht.1.le (by linarith [ht.2]))
          positivity)
        (fun j ↦ by
          have ht0 : 0 ≤ 1 - t ^ (j + 2) := sub_nonneg.2 (pow_le_one₀ ht.1.le (by linarith [ht.2]))
          have ht1 : 1 - t ^ (j + 2) ≤ 1 := by linarith [pow_nonneg ht.1.le (j + 2)]
          have hfrac : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          calc (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2)
              = (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (s ^ j * (1 - t ^ (j + 2))) := by ring
            _ ≤ 1 * (s ^ j * 1) :=
                mul_le_mul hfrac (mul_le_mul_of_nonneg_left ht1 (pow_nonneg hs0 j))
                  (by positivity) zero_le_one
            _ = s ^ j := by ring)
    have hpart := hsumm.sum_le_tsum (Finset.range N) (fun j _ ↦ by
      have ht0 : 0 ≤ 1 - t ^ (j + 2) := sub_nonneg.2 (pow_le_one₀ ht.1.le (by linarith [ht.2]))
      positivity)
    have hsum_ge : (3 / 16 : ℝ) * (N : ℝ) ≤
        ∑ j ∈ Finset.range N, (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by
      calc (3 / 16 : ℝ) * (N : ℝ)
          = ∑ _j ∈ Finset.range N, (3 / 16 : ℝ) := by simp; ring
        _ ≤ ∑ j ∈ Finset.range N,
              (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j ≤ N := (Finset.mem_range.1 hj).le
            have hfrac : (1 / 2 : ℝ) ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
            have hsj : (1 / 2 : ℝ) ≤ s ^ j := by
              refine hbern.trans ?_
              calc a ^ N ≤ a ^ j := pow_le_pow_of_le_one ha0.le ha1.le hjN
                _ ≤ s ^ j := pow_le_pow_left₀ ha0.le hs.1.le j
            have ht_ge : (3 / 4 : ℝ) ≤ 1 - t ^ (j + 2) := by
              have htp : t ^ (j + 2) ≤ t ^ 2 :=
                pow_le_pow_of_le_one ht.1.le (by linarith [ht.2]) (by omega)
              nlinarith [ht.1, ht.2]
            calc (3 / 16 : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (3 / 4 : ℝ)) := by norm_num
              _ ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (s ^ j * (1 - t ^ (j + 2))) :=
                  mul_le_mul hfrac (mul_le_mul hsj ht_ge (by norm_num) (pow_nonneg hs0 j))
                    (by norm_num) (by positivity)
              _ = (((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2) := by ring
    have hneg_ge : (3 / 16 : ℝ) * (N : ℝ) ≤
        -(∑' j : ℕ, (-((j : ℝ) + 1) * s ^ j * (1 - t ^ (j + 2))) / ((j : ℝ) + 2)) := by
      rw [hneg_eq]; exact hsum_ge.trans hpart
    nlinarith [show (0 : ℝ) ≤ (3 / 16 : ℝ) * (N : ℝ) by positivity]
  have hB_eq : (unitMeasure.prod unitMeasure) B =
      (MeasureTheory.volume.prod MeasureTheory.volume) B := by
    rw [Measure.prod_restrict, Measure.restrict_apply hB_meas, Set.inter_eq_left.2 hB_sub]
  have hB_vol : ((unitMeasure.prod unitMeasure) B).toReal = 1 / (4 * (N : ℝ)) := by
    rw [hB_eq]
    dsimp only [B]
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ha1.le),
      ENNReal.toReal_ofReal (by norm_num)]
    dsimp only [a]
    push_cast
    field_simp [show (N : ℝ) ≠ 0 by positivity]
    ring
  have hB_lt_top : (unitMeasure.prod unitMeasure) B ≠ ⊤ := by
    rw [hB_eq]
    dsimp only [B]
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hset_le : ∫ q in B, ((3 / 16 : ℝ) * (N : ℝ)) ^ 2 ∂(unitMeasure.prod unitMeasure) ≤ I := by
    calc ∫ q in B, ((3 / 16 : ℝ) * (N : ℝ)) ^ 2 ∂(unitMeasure.prod unitMeasure)
        ≤ ∫ q in B, (Function.uncurry hausdorffVolterraKernelDerivSS q) ^ 2 ∂
            (unitMeasure.prod unitMeasure) :=
          setIntegral_mono_on (integrableOn_const hB_lt_top)
            hsq.integrableOn hB_meas hpt
      _ ≤ I := setIntegral_le_integral hsq
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [setIntegral_const, Measure.real, hB_vol, smul_eq_mul] at hset_le
  have hbound_N : (9 / 1024 : ℝ) * (N : ℝ) ≤ I := by
    refine le_trans ?_ hset_le
    field_simp [show (N : ℝ) ≠ 0 by positivity]
    nlinarith
  have hN_gt : 1024 * I < (N : ℝ) := by
    have hceil := Nat.le_ceil (1024 * I)
    have hlt : Nat.ceil (1024 * I) < N := by dsimp only [N]; omega
    exact lt_of_le_of_lt hceil (by exact_mod_cast hlt)
  linarith

/-- **Non-smoothness of $k$ (`HM-arxiv.tex`, line 845)**:
$k \notin C^\infty([0, 1] \times [0, 1])$. -/
theorem not_contDiff_hausdorffVolterraKernel :
    ¬ ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry hausdorffVolterraKernel)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro hsmooth
  have hc1 : ContDiffOn ℝ 1 (Function.uncurry hausdorffVolterraKernel)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hsmooth.of_le (by simp)
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have hcont : ContinuousOn
      (fderivWithin ℝ (Function.uncurry hausdorffVolterraKernel)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hc1.continuousOn_fderivWithin huniq (by simp)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  set C : ℝ≥0 := ⟨max K 0, le_max_right K 0⟩
  have hlip : LipschitzOnWith C (Function.uncurry hausdorffVolterraKernel)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ (hc1.differentiableOn (by simp) x hx).hasFDerivWithinAt)
      (fun x hx ↦ ?_)
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
    have hnorm := hK x hx
    exact_mod_cast hnorm.trans (le_max_left K 0)
  exact not_lipschitz_hausdorffVolterraKernel ⟨C, hlip⟩

end HausdorffKernelNonSmoothness

end

end

end Papers.arxiv_2111_01036
