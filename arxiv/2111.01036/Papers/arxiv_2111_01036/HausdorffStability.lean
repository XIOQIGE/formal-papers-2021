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

public import PaperLib.Analysis.Approximation.LegendreBasis
public import PaperLib.Analysis.Sobolev.IntervalHilbert
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01036.GeneralOperators
public import Papers.arxiv_2111_01036.HausdorffLemmaPAQ
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Conditional Stability and Singular Values for Hausdorff Moment Compositions

This module formalizes Section 3 (`\label{sec:HMP}`, lines 524–686) of Hofmann and Mathé
(`arXiv:2111.01036`), establishing Legendre approximation bounds, logarithmic conditional stability
estimates, and two-sided asymptotic singular-value bounds for compositions of the Hausdorff moment
operator $B^{(H)}$ with the Sobolev embeddings $\mathcal{E}^{(k)}$ and the Volterra integration
operator $J$ (reusing Lemma 1 from `Papers.«arxiv-2111.01036».HausdorffLemmaPAQ`).

## Main declarations

- `Papers.«arxiv-2111.01036».norm_sobolevEmbeddingOp_sub_legendreProjL_le`,
  `Papers.«arxiv-2111.01036».norm_w1p_sub_legendreProjL_le_div_two_mul`,
  `Papers.«arxiv-2111.01036».norm_integrationOp_sub_legendreProjL_le_div_two_mul`: Lemma 2
  (`\label{lem:AP-Legendre}`, `\label{eq:rN}`) on $L^2(0, 1)$ approximation by shifted Legendre
  polynomials in $H^k(0, 1)$ and $H^1(0, 1)$.
- `Papers.«arxiv-2111.01036».conditionalStability_hausdorff_comp_sobolevEmbeddingOp`,
  `Papers.«arxiv-2111.01036».modulusOfContinuity_hausdorff_comp_sobolevEmbeddingOp_le`,
  `Papers.«arxiv-2111.01036».conditionalStability_hausdorff_comp_integrationOp`,
  `Papers.«arxiv-2111.01036».modulusOfContinuity_hausdorff_comp_integrationOp_le`: Theorem 2
  (`\label{thm:Hausdorff}`, `\label{eq:supH}`, `\label{eq:supJ}`).
- `Papers.«arxiv-2111.01036».eventually_singularValue_hausdorff_comp_sobolevEmbeddingOp_bounds`,
  `Papers.«arxiv-2111.01036».eventually_singularValue_hausdorff_comp_integrationOp_bounds`:
  Corollaries 1 and 2 (`\label{cor:Hausdorff}`, `\label{cor:HausdorffJ}`).

## Source correspondence

- `HM-arxiv.tex`, Section 3 (`\label{sec:HMP}`, lines 524–686):
  `\label{lem:AP-Legendre}` (`\label{eq:rN}`), `\label{thm:Hausdorff}` (`\label{it:stability-E}`,
  `\label{eq:supH}`, `\label{it:stability-J}`, `\label{eq:supJ}`), `\label{cor:Hausdorff}`, and
  `\label{cor:HausdorffJ}` (`\label{eq:rough1}`). (Lemma 1 `\label{lem:PAQ}` is in
  `Papers.«arxiv-2111.01036».HausdorffLemmaPAQ`.)

## Formalization Notes

None. (See `Papers.«arxiv-2111.01036».HausdorffLemmaPAQ` for the Lemma 1 (IV) exponent erratum.)
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real TauCeti.Wkp.OneDHilbert

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

section Lemma2LegendreApprox

/-- **Lemma 2 (`\label{lem:AP-Legendre}`, `\label{eq:rN}`, lines 525–529)**:
For every $k \in \mathbb{N}$, $x \in H^k(0, 1)$, and $1 \le n$,
$\|\mathcal{E}^{(k)} x - Q_n(\mathcal{E}^{(k)} x)\|_{L^2(0, 1)} \le
\frac{k^k}{n^k} \|x\|_{H^k(0, 1)}$. -/
theorem norm_sobolevEmbeddingOp_sub_legendreProjL_le (k : ℕ) (x : SobolevUnit k)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖sobolevEmbeddingOp k x - Polynomial.legendreProjL n (sobolevEmbeddingOp k x)‖ ≤
      (k : ℝ) ^ k / (n : ℝ) ^ k * ‖x‖ := by
  have hwkp := Polynomial.norm_sub_legendreProjL_le_of_wkp k x hn
  rw [sobolevEmbeddingOp_apply]
  refine hwkp.trans_eq ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **Lemma 2 (`\label{lem:AP-Legendre}`, sharp $k = 1$ bound, lines 530–535)**:
For every $u \in W^{1, 2}(0, 1)$ and $1 \le n$,
$\|u - Q_n u\|_{L^2(0, 1)} \le \frac{\|u'\|_{L^2(0, 1)}}{2n}$. -/
theorem norm_w1p_sub_legendreProjL_le_div_two_mul
    (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖TauCeti.W1p.value u - Polynomial.legendreProjL n (TauCeti.W1p.value u)‖ ≤
      ‖TauCeti.W1p.gradient u‖ / (2 * (n : ℝ)) :=
  Polynomial.norm_sub_legendreProjL_le_div_two_mul u hn

private lemma integrationOp_hasWeakFDerivOn (x : L2Unit) :
    TauCeti.HasWeakFDerivOn MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (integrationOp x : ℝ → ℝ) (fun t : ℝ ↦ innerSL ℝ (x t)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hx_loc : LocallyIntegrableOn (x : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    MeasureTheory.Lp.locallyIntegrableOn x one_le_two
  have hJx_loc : LocallyIntegrableOn (integrationOp x : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
    MeasureTheory.Lp.locallyIntegrableOn (integrationOp x) one_le_two
  refine ⟨inferInstance, hJx_loc, ?_, fun φ ↦ ?_⟩
  · have hlin : (fun t : ℝ ↦ (innerSL ℝ (x t)) v) = fun t : ℝ ↦ v * x t := by
      ext t
      simp [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [hlin]
    exact hx_loc.continuousOn_smul_of_isOpen isOpen_Ioo
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ v) _)
  · have hsupp : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := φ.tsupport_subset
    have hφ_zero_outside : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → (φ : ℝ → ℝ) t = 0 := fun t ht ↦
      (notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ ht (hsupp hmem)).eq_of_nhds
    have hφ0 : (φ : ℝ → ℝ) 0 = 0 := hφ_zero_outside 0 (by simp)
    have hφ1 : (φ : ℝ → ℝ) 1 = 0 := hφ_zero_outside 1 (by simp)
    have hφ_diff : Differentiable ℝ (φ : ℝ → ℝ) :=
      φ.contDiff.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
    have hline : ∀ s : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) s v = deriv (φ : ℝ → ℝ) s * v := by
      intro s
      rw [(hφ_diff s).lineDeriv_eq_fderiv, (hφ_diff s).hasDerivAt.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hlhs_Ioo : ∫ s : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) s v • (integrationOp x : ℝ → ℝ) s =
        ∫ s in Set.Ioo (0 : ℝ) 1, (deriv (φ : ℝ → ℝ) s * v) * (integrationOp x : ℝ → ℝ) s := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · simp [hs, hline s, smul_eq_mul]
      · have hd0 : deriv (φ : ℝ → ℝ) s = 0 := by
          have hnot : s ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ hs (hsupp hmem)
          have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          simpa using hev.deriv_eq
        simp [hs, hline s, hd0]
    have hrhs_Ioo : ∫ t : ℝ, (φ : ℝ → ℝ) t • (innerSL ℝ (x t)) v =
        ∫ t in Set.Ioo (0 : ℝ) 1, (φ : ℝ → ℝ) t * (v * x t) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [ht, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
      · simp [ht, hφ_zero_outside t ht]
    rw [hlhs_Ioo, hrhs_Ioo]
    change ∫ s, (deriv (φ : ℝ → ℝ) s * v) * (integrationOp x : ℝ → ℝ) s ∂unitMeasure =
      -∫ t, (φ : ℝ → ℝ) t * (v * x t) ∂unitMeasure
    have hae : (fun s : ℝ ↦ (deriv (φ : ℝ → ℝ) s * v) * (integrationOp x : ℝ → ℝ) s) =ᵐ[unitMeasure]
        fun s : ℝ ↦ (deriv (φ : ℝ → ℝ) s * v) * ∫ t in Set.Ioo (0 : ℝ) s, x t := by
      filter_upwards [integrationOp_coeFn_ae x] with s hs
      rw [hs]
    rw [integral_congr_ae hae]
    let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable x).mk (x : ℝ → ℝ)
    have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
    have hg₀_ae : (x : ℝ → ℝ) =ᵐ[unitMeasure] g₀ := (Lp.aestronglyMeasurable x).ae_eq_mk
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    let F : ℝ × ℝ → ℝ := S.indicator fun q ↦ (deriv (φ : ℝ → ℝ) q.1 * v) * g₀ q.2
    have hprod_eq : unitMeasure.prod unitMeasure =
        (MeasureTheory.volume.prod MeasureTheory.volume).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      Measure.prod_restrict _ _
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((φ.contDiff.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).mul
        continuous_const).continuousOn
    have hF_int : Integrable F (unitMeasure.prod unitMeasure) := by
      have hdom := (integrable_const (μ := unitMeasure) (|M| + 1)).mul_prod
        (((Lp.memLp x).integrable one_le_two).norm.congr (hg₀_ae.fun_comp norm))
      have hmeas : AEStronglyMeasurable F (unitMeasure.prod unitMeasure) :=
        ((((φ.contDiff.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).measurable.mul
          measurable_const).comp measurable_fst |>.mul
          (hg₀_meas.comp measurable_snd)).indicator hS).aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
          q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
        rw [hprod_eq]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae_box] with q ⟨hq1, _⟩
      by_cases hqS : q ∈ S
      · simp only [F, Set.indicator_of_mem hqS, norm_mul, Real.norm_eq_abs]
        have hbd : |deriv (φ : ℝ → ℝ) q.1| * |v| ≤ |M| + 1 := by
          rw [← abs_mul]
          have hqM : |deriv (φ : ℝ → ℝ) q.1 * v| ≤ M := by
            simpa only [Pi.mul_apply, Real.norm_eq_abs] using hM q.1 (Ioo_subset_Icc_self hq1)
          exact hqM.trans ((le_abs_self M).trans (by linarith))
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      · simp only [F, Set.indicator_of_notMem hqS, norm_zero]
        exact mul_nonneg (by linarith [abs_nonneg M]) (abs_nonneg _)
    have houter :
        (fun s : ℝ ↦ (deriv (φ : ℝ → ℝ) s * v) * ∫ t in Set.Ioo (0 : ℝ) s, x t) =ᵐ[unitMeasure]
        fun s : ℝ ↦ ∫ t, F (s, t) ∂unitMeasure := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
      have hx_eq : ∫ t in Set.Ioo (0 : ℝ) s, x t = ∫ t in Set.Ioo (0 : ℝ) s, g₀ t :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg₀_ae)
      rw [hx_eq, ← integral_const_mul]
      have hsec : (fun t : ℝ ↦ F (s, t)) =
          (Set.Iio s).indicator fun t : ℝ ↦ (deriv (φ : ℝ → ℝ) s * v) * g₀ t := by
        ext t; by_cases hts : t < s <;> simp [F, S, Set.indicator, hts]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio s = Set.Ioo (0 : ℝ) s := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; constructor
        · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs.2⟩, h2⟩
      rw [hsec, setIntegral_indicator measurableSet_Iio, hinter]
    rw [integral_congr_ae houter, ← MeasureTheory.integral_prod F hF_int,
      MeasureTheory.integral_prod_symm F hF_int, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg₀_ae] with t ht hxt
    have hsec : (fun s : ℝ ↦ F (s, t)) =
        (Set.Ioi t).indicator fun s : ℝ ↦ (deriv (φ : ℝ → ℝ) s * v) * g₀ t := by
      ext s; by_cases hts : t < s <;> simp [F, S, Set.indicator, hts]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi t = Set.Ioo t 1 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]; constructor
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨ht.1.trans h1, h2⟩, h1⟩
    rw [hsec, setIntegral_indicator measurableSet_Ioi, hinter, integral_mul_const,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hφ_diff s)
        ((φ.contDiff.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable t 1),
      hφ1, zero_sub, hxt]
    ring

/-- **Lemma 2 specialization to $J x$ (`\label{lem:AP-Legendre}`, line 602)**:
For every $x \in L^2(0, 1)$ and $1 \le n$,
$\|J x - Q_n(J x)\|_{L^2(0, 1)} \le \frac{\|x\|_{L^2(0, 1)}}{2n}$. -/
theorem norm_integrationOp_sub_legendreProjL_le_div_two_mul (x : L2Unit) {n : ℕ} (hn : 1 ≤ n) :
    ‖integrationOp x - Polynomial.legendreProjL n (integrationOp x)‖ ≤
      ‖x‖ / (2 * (n : ℝ)) := by
  let u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (integrationOp x) x (integrationOp_hasWeakFDerivOn x)
  have h := norm_w1p_sub_legendreProjL_le_div_two_mul u hn
  rwa [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk] at h

end Lemma2LegendreApprox

section Theorem2ConditionalStability

private lemma log_inv_ge_four_of_mem_Ioc {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (Real.exp (-4))) :
    4 ≤ Real.log (1 / δ) := by
  have hδ_pos : 0 < δ := hδ.1
  have hinv_ge : Real.exp 4 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]
    calc Real.exp 4 * δ ≤ Real.exp 4 * Real.exp (-4) :=
          mul_le_mul_of_nonneg_left hδ.2 (Real.exp_pos 4).le
      _ = Real.exp (4 + -4) := (Real.exp_add 4 (-4)).symm
      _ = 1 := by simp
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 4) hinv_ge

private lemma exp_two_mul_trunc_mul_le_div_log_pow (k : ℕ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (Real.exp (-4))) :
    let N : ℕ := Nat.floor ((1 / 4 : ℝ) * Real.log (1 / δ)) + 1
    Real.exp (2 * (N : ℝ)) * δ ≤
      (Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) / (Real.log (1 / δ)) ^ k := by
  intro N
  have hlog_ge : 4 ≤ Real.log (1 / δ) := log_inv_ge_four_of_mem_Ioc hδ
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hN_le : (N : ℝ) ≤ (1 / 4 : ℝ) * Real.log (1 / δ) + 1 := by
    have hf : (Nat.floor ((1 / 4 : ℝ) * Real.log (1 / δ)) : ℝ) ≤
        (1 / 4 : ℝ) * Real.log (1 / δ) :=
      Nat.floor_le (by positivity)
    push_cast [N]
    linarith
  have hδ_eq : δ = (Real.exp (Real.log (1 / δ)))⁻¹ := by
    rw [Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv]
  have hexp_le : Real.exp (2 * (N : ℝ)) * δ ≤
      Real.exp 2 * (Real.exp (Real.log (1 / δ) / 2))⁻¹ := by
    have h2N : 2 * (N : ℝ) ≤ Real.log (1 / δ) / 2 + 2 := by linarith
    calc Real.exp (2 * (N : ℝ)) * δ
        ≤ Real.exp (Real.log (1 / δ) / 2 + 2) * (Real.exp (Real.log (1 / δ)))⁻¹ := by
          rw [← hδ_eq]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2N) hδ.1.le
      _ = Real.exp (Real.log (1 / δ) / 2) * Real.exp 2 *
            (Real.exp (Real.log (1 / δ) / 2 + Real.log (1 / δ) / 2))⁻¹ := by
          rw [Real.exp_add]
          congr 2
          ring
      _ = Real.exp 2 * (Real.exp (Real.log (1 / δ) / 2))⁻¹ := by
          rw [Real.exp_add, mul_inv]
          have hne : Real.exp (Real.log (1 / δ) / 2) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hne]
  have hfact : (Real.log (1 / δ)) ^ k ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (Real.log (1 / δ) / 2) := by
    have hpow := Real.pow_div_factorial_le_exp (Real.log (1 / δ) / 2) (by positivity) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpow
    calc (Real.log (1 / δ)) ^ k
        ≤ Real.exp (Real.log (1 / δ) / 2) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) := hpow
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (Real.log (1 / δ) / 2) := by ring
  refine hexp_le.trans ?_
  rw [le_div_iff₀ (pow_pos hlog_pos k)]
  calc Real.exp 2 * (Real.exp (Real.log (1 / δ) / 2))⁻¹ * (Real.log (1 / δ)) ^ k
      ≤ Real.exp 2 * (Real.exp (Real.log (1 / δ) / 2))⁻¹ *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (Real.log (1 / δ) / 2)) :=
        mul_le_mul_of_nonneg_left hfact (by positivity)
    _ = Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) := by
        have hne : Real.exp (Real.log (1 / δ) / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne]

/-- **Theorem 2 (a) (`\label{thm:Hausdorff}`, `\label{it:stability-E}`, `\label{eq:supH}`)**:
For every $k \in \mathbb{N}$, there exist $C_k > 0$ and $\delta_0 > 0$ such that for all
$\delta \in (0, \delta_0]$ and all $x \in H^k(0, 1)$ with $\|x\|_{H^k(0, 1)} \le 1$ and
$\|B^{(H)}(\mathcal{E}^{(k)} x)\|_{\ell^2} \le \delta$,
$\|\mathcal{E}^{(k)} x\|_{L^2(0, 1)} \le \frac{C_k}{(\ln(1/\delta))^k}$. -/
theorem conditionalStability_hausdorff_comp_sobolevEmbeddingOp (k : ℕ) :
    ∃ (C_k δ₀ : ℝ), 0 < C_k ∧ 0 < δ₀ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ x : SobolevUnit k,
        ‖x‖ ≤ 1 → ‖hausdorffMomentOp (sobolevEmbeddingOp k x)‖ ≤ δ →
        ‖sobolevEmbeddingOp k x‖ ≤ C_k / (Real.log (1 / δ)) ^ k := by
  let C_k : ℝ := Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) + (4 * (k : ℝ)) ^ k
  refine ⟨C_k, Real.exp (-4), by positivity, Real.exp_pos (-4), fun δ hδ x hx_norm hBx ↦ ?_⟩
  have hlog_ge : 4 ≤ Real.log (1 / δ) := log_inv_ge_four_of_mem_Ioc hδ
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  let N : ℕ := Nat.floor ((1 / 4 : ℝ) * Real.log (1 / δ)) + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : (1 / 4 : ℝ) * Real.log (1 / δ) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.log (1 / δ))
  have hterm1 : ‖Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖ ≤
      (Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) / (Real.log (1 / δ)) ^ k := by
    calc ‖Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖
        ≤ Real.exp (2 * (N : ℝ)) * ‖hausdorffMomentOp (sobolevEmbeddingOp k x)‖ :=
          norm_legendreProjL_le_exp_two_mul hN_ge1 _
      _ ≤ Real.exp (2 * (N : ℝ)) * δ :=
          mul_le_mul_of_nonneg_left hBx (Real.exp_pos _).le
      _ ≤ (Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) / (Real.log (1 / δ)) ^ k :=
          exp_two_mul_trunc_mul_le_div_log_pow k hδ
  have hterm2 : ‖sobolevEmbeddingOp k x - Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖ ≤
      (4 * (k : ℝ)) ^ k / (Real.log (1 / δ)) ^ k := by
    have hrem := norm_sobolevEmbeddingOp_sub_legendreProjL_le k x hN_ge1
    have hpow_le : ((1 / 4 : ℝ) * Real.log (1 / δ)) ^ k ≤ (N : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hN_gt.le k
    calc ‖sobolevEmbeddingOp k x - Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖
        ≤ (k : ℝ) ^ k / (N : ℝ) ^ k * ‖x‖ := hrem
      _ ≤ (k : ℝ) ^ k / (N : ℝ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hx_norm (by positivity)
      _ = (k : ℝ) ^ k / (N : ℝ) ^ k := mul_one _
      _ ≤ (k : ℝ) ^ k / ((1 / 4 : ℝ) * Real.log (1 / δ)) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = (4 * (k : ℝ)) ^ k / (Real.log (1 / δ)) ^ k := by
          rw [mul_pow, div_eq_div_iff (by positivity) (by positivity), mul_pow]
          have h14 : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by
            rw [← mul_pow]
            norm_num
          calc (k : ℝ) ^ k * (Real.log (1 / δ)) ^ k
              = 1 * (k : ℝ) ^ k * (Real.log (1 / δ)) ^ k := by ring
            _ = ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) * (k : ℝ) ^ k * (Real.log (1 / δ)) ^ k := by
                rw [h14]
            _ = (4 : ℝ) ^ k * (k : ℝ) ^ k * ((1 / 4 : ℝ) ^ k * (Real.log (1 / δ)) ^ k) := by ring
  calc ‖sobolevEmbeddingOp k x‖
      = ‖Polynomial.legendreProjL N (sobolevEmbeddingOp k x) +
          (sobolevEmbeddingOp k x - Polynomial.legendreProjL N (sobolevEmbeddingOp k x))‖ := by
        congr 1
        abel
    _ ≤ ‖Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖ +
          ‖sobolevEmbeddingOp k x - Polynomial.legendreProjL N (sobolevEmbeddingOp k x)‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp 2 * (2 : ℝ) ^ k * (k.factorial : ℝ)) / (Real.log (1 / δ)) ^ k +
          (4 * (k : ℝ)) ^ k / (Real.log (1 / δ)) ^ k :=
        add_le_add hterm1 hterm2
    _ = C_k / (Real.log (1 / δ)) ^ k := by
        dsimp only [C_k]
        rw [add_div]

/-- **Theorem 2 (a) (`\label{thm:Hausdorff}`, `\label{eq:supH}`, modulus-of-continuity form)**:
For every $k \in \mathbb{N}$, there exist $C_k > 0$ and $\delta_0 > 0$ such that for all
$\delta \in (0, \delta_0]$,
$\omega_{\overline{B}_{H^k}(0, 1)}(\delta) \le \frac{C_k}{(\ln(1/\delta))^k}$. -/
theorem modulusOfContinuity_hausdorff_comp_sobolevEmbeddingOp_le (k : ℕ) :
    ∃ (C_k δ₀ : ℝ), 0 < C_k ∧ 0 < δ₀ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
        modulusOfContinuity (sobolevEmbeddingOp k)
          (hausdorffMomentOp.comp (sobolevEmbeddingOp k))
          (Metric.closedBall (0 : SobolevUnit k) 1) δ ≤
          C_k / (Real.log (1 / δ)) ^ k := by
  obtain ⟨C_k, δ₀, hC_pos, hδ₀_pos, hstab⟩ :=
    conditionalStability_hausdorff_comp_sobolevEmbeddingOp k
  refine ⟨C_k, δ₀, hC_pos, hδ₀_pos, fun δ hδ ↦ ?_⟩
  rw [modulusOfContinuity_def]
  refine csSup_le ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one,
    by simpa only [ContinuousLinearMap.comp_apply, map_zero, norm_zero] using hδ.1.le,
    by simp only [map_zero, norm_zero]⟩⟩ ?_
  rintro r ⟨x, hx, hxA, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hstab δ hδ x hx hxA

/-- **Theorem 2 (b) (`\label{thm:Hausdorff}`, `\label{it:stability-J}`, `\label{eq:supJ}`)**:
There exist $C_0 > 0$ and $\delta_0 > 0$ such that for all $\delta \in (0, \delta_0]$ and all
$x \in L^2(0, 1)$ with $\|x\|_{L^2(0, 1)} \le 1$ and $\|B^{(H)}(J x)\|_{\ell^2} \le \delta$,
$\|J x\|_{L^2(0, 1)} \le \frac{C_0}{\ln(1/\delta)}$. -/
theorem conditionalStability_hausdorff_comp_integrationOp :
    ∃ (C₀ δ₀ : ℝ), 0 < C₀ ∧ 0 < δ₀ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ x : L2Unit,
        ‖x‖ ≤ 1 → ‖hausdorffMomentOp (integrationOp x)‖ ≤ δ →
        ‖integrationOp x‖ ≤ C₀ / Real.log (1 / δ) := by
  let C₀ : ℝ := Real.exp 2 * 2 + 2
  refine ⟨C₀, Real.exp (-4), by positivity, Real.exp_pos (-4), fun δ hδ x hx_norm hBx ↦ ?_⟩
  have hlog_ge : 4 ≤ Real.log (1 / δ) := log_inv_ge_four_of_mem_Ioc hδ
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  let N : ℕ := Nat.floor ((1 / 4 : ℝ) * Real.log (1 / δ)) + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : (1 / 4 : ℝ) * Real.log (1 / δ) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.log (1 / δ))
  have hterm1 : ‖Polynomial.legendreProjL N (integrationOp x)‖ ≤
      (Real.exp 2 * 2) / Real.log (1 / δ) := by
    have h1 := exp_two_mul_trunc_mul_le_div_log_pow 1 hδ
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1
    calc ‖Polynomial.legendreProjL N (integrationOp x)‖
        ≤ Real.exp (2 * (N : ℝ)) * ‖hausdorffMomentOp (integrationOp x)‖ :=
          norm_legendreProjL_le_exp_two_mul hN_ge1 _
      _ ≤ Real.exp (2 * (N : ℝ)) * δ :=
          mul_le_mul_of_nonneg_left hBx (Real.exp_pos _).le
      _ ≤ (Real.exp 2 * 2) / Real.log (1 / δ) := h1
  have hterm2 : ‖integrationOp x - Polynomial.legendreProjL N (integrationOp x)‖ ≤
      2 / Real.log (1 / δ) := by
    have hrem := norm_integrationOp_sub_legendreProjL_le_div_two_mul x hN_ge1
    have h2N_gt : (1 / 2 : ℝ) * Real.log (1 / δ) < 2 * (N : ℝ) := by linarith
    calc ‖integrationOp x - Polynomial.legendreProjL N (integrationOp x)‖
        ≤ ‖x‖ / (2 * (N : ℝ)) := hrem
      _ ≤ 1 / (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_right hx_norm (by positivity)
      _ ≤ 1 / ((1 / 2 : ℝ) * Real.log (1 / δ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) h2N_gt.le
      _ = 2 / Real.log (1 / δ) := by ring
  calc ‖integrationOp x‖
      = ‖Polynomial.legendreProjL N (integrationOp x) +
          (integrationOp x - Polynomial.legendreProjL N (integrationOp x))‖ := by
        congr 1
        abel
    _ ≤ ‖Polynomial.legendreProjL N (integrationOp x)‖ +
          ‖integrationOp x - Polynomial.legendreProjL N (integrationOp x)‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp 2 * 2) / Real.log (1 / δ) + 2 / Real.log (1 / δ) :=
        add_le_add hterm1 hterm2
    _ = C₀ / Real.log (1 / δ) := by
        dsimp only [C₀]
        rw [add_div]

/-- **Theorem 2 (b) (`\label{thm:Hausdorff}`, `\label{eq:supJ}`, modulus-of-continuity form)**:
There exist $C_0 > 0$ and $\delta_0 > 0$ such that for all $\delta \in (0, \delta_0]$,
$\omega_{\overline{B}_{L^2}(0, 1)}(\delta) \le \frac{C_0}{\ln(1/\delta)}$. -/
theorem modulusOfContinuity_hausdorff_comp_integrationOp_le :
    ∃ (C₀ δ₀ : ℝ), 0 < C₀ ∧ 0 < δ₀ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
        modulusOfContinuity integrationOp (hausdorffMomentOp.comp integrationOp)
          (Metric.closedBall (0 : L2Unit) 1) δ ≤
          C₀ / Real.log (1 / δ) := by
  obtain ⟨C₀, δ₀, hC_pos, hδ₀_pos, hstab⟩ :=
    conditionalStability_hausdorff_comp_integrationOp
  refine ⟨C₀, δ₀, hC_pos, hδ₀_pos, fun δ hδ ↦ ?_⟩
  rw [modulusOfContinuity_def]
  refine csSup_le ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one,
    by simpa only [ContinuousLinearMap.comp_apply, map_zero, norm_zero] using hδ.1.le,
    by simp only [map_zero, norm_zero]⟩⟩ ?_
  rintro r ⟨x, hx, hxA, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hstab δ hδ x hx hxA

end Theorem2ConditionalStability

section CorollariesSingularValues

private noncomputable def logStabilityModulus (C : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ Real.exp (-4) then C / (Real.log (1 / t)) ^ k
  else C / (4 : ℝ) ^ k + (t - Real.exp (-4))

private noncomputable def logStabilityInv (C : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ C / (4 : ℝ) ^ k then Real.exp (-((C / s) ^ ((1 : ℝ) / (k : ℝ))))
  else Real.exp (-4) + (s - C / (4 : ℝ) ^ k)

private lemma continuousOn_logStabilityModulus {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (logStabilityModulus C k) (Set.Ici (0 : ℝ)) := by
  have hsplit : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (Real.exp (-4)) ∪ Set.Ici (Real.exp (-4)) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun ht ↦ if h : t ≤ Real.exp (-4) then Or.inl ⟨ht, h⟩ else Or.inr (le_of_not_ge h),
      fun h ↦ h.elim And.left ((Real.exp_pos (-4)).le.trans)⟩
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else C / (Real.log (1 / t)) ^ k
    have heq : Set.EqOn (logStabilityModulus C k) f (Set.Icc (0 : ℝ) (Real.exp (-4))) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [logStabilityModulus, f]
      · simp [logStabilityModulus, f, not_le.mpr ht_pos, ht_pos.ne', ht.2]
    refine ContinuousOn.congr ?_ heq
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨t, ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Metric.continuousAt_iff]
      intro ε hε
      let B : ℝ := max (C / ε + 1) 4
      have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      refine ⟨Real.exp (-B), Real.exp_pos (-B), fun ⟨s, hs0, hs1⟩ hdist ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs0] at hdist
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simpa only [Set.domRestrict_apply, f, ite_true, dist_self] using hε
      · have hs_ne : s ≠ 0 := hs_pos.ne'
        have hlog_gt : B < Real.log (1 / s) := by
          have hexp_lt : Real.exp B < 1 / s := by
            rw [lt_div_iff₀ hs_pos]
            calc Real.exp B * s < Real.exp B * Real.exp (-B) :=
                  mul_lt_mul_of_pos_left hdist (Real.exp_pos B)
              _ = 1 := by rw [← Real.exp_add]; simp
          calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
            _ < Real.log (1 / s) := Real.log_lt_log (Real.exp_pos B) hexp_lt
        have hlog_ge1 : 1 ≤ Real.log (1 / s) := by linarith [le_max_right (C / ε + 1) (4 : ℝ)]
        have hpow_ge : Real.log (1 / s) ≤ (Real.log (1 / s)) ^ k :=
          le_self_pow₀ hlog_ge1 (by omega)
        have hgt_div : C / ε < (Real.log (1 / s)) ^ k := by
          have := le_max_left (C / ε + 1) (4 : ℝ)
          dsimp only [B] at hlog_gt
          linarith
        have hval_nonneg : 0 ≤ f s := by
          simp only [f, hs_ne, ↓reduceIte]
          exact div_nonneg hC.le (pow_nonneg (zero_le_one.trans hlog_ge1) k)
        have hval_lt : f s < ε := by
          simp only [f, hs_ne, ↓reduceIte]
          rw [div_lt_iff₀ (by positivity)]
          have hmul : C < ε * (Real.log (1 / s)) ^ k := by
            have h1 := (div_lt_iff₀ hε).mp hgt_div
            linarith
          linarith
        have hfs : f s = C / (Real.log (1 / s)) ^ k := by simp only [f, hs_ne, ↓reduceIte]
        have hf0 : f 0 = 0 := by simp only [f, ↓reduceIte]
        rw [Real.dist_eq, Set.domRestrict_apply, Set.domRestrict_apply, hfs, hf0, sub_zero,
          abs_of_nonneg (by simpa only [hfs] using hval_nonneg)]
        simpa only [hfs] using hval_lt
    · have ht_ne : t ≠ 0 := ht_pos.ne'
      have hlog_ge : 4 ≤ Real.log (1 / t) := log_inv_ge_four_of_mem_Ioc ⟨ht_pos, ht1⟩
      have hcont_at : ContinuousAt (fun s : ℝ ↦ C / (Real.log (1 / s)) ^ k) t := by
        refine ContinuousAt.div continuousAt_const
          ((Real.continuousAt_log (one_div_ne_zero ht_ne)).comp
            (continuousAt_const.div continuousAt_id ht_ne) |>.pow k) ?_
        exact pow_ne_zero k (by linarith)
      have hev : (Set.Icc (0 : ℝ) (Real.exp (-4))).domRestrict f =ᶠ[𝓝 ⟨t, ht0, ht1⟩]
          (fun s : ℝ ↦ C / (Real.log (1 / s)) ^ k) ∘ Subtype.val := by
        filter_upwards [(isOpen_ne.preimage continuous_subtype_val).mem_nhds ht_ne] with y hy
        have hy' : (y : ℝ) ≠ 0 := hy
        simp only [Function.comp_apply, Set.domRestrict_apply, f, hy', ↓reduceIte]
      exact (hcont_at.comp continuousAt_subtype_val).congr_of_eventuallyEq hev
  · have heq : Set.EqOn (logStabilityModulus C k)
        (fun t ↦ C / (4 : ℝ) ^ k + (t - Real.exp (-4))) (Set.Ici (Real.exp (-4))) := by
      intro t (ht : Real.exp (-4) ≤ t)
      have ht_pos : 0 < t := (Real.exp_pos (-4)).trans_le ht
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · have hlog4 : Real.log (1 / Real.exp (-4)) = 4 := by
          rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
        have h0 : ¬ Real.exp (-4) ≤ 0 := not_le.mpr ht_pos
        have h1 : Real.exp (-4) ≤ Real.exp (-4) := le_rfl
        simp only [logStabilityModulus, h0, h1, ↓reduceIte, hlog4]
        ring
      · simp [logStabilityModulus, not_le.mpr ht_pos, not_le.mpr ht_gt]
    exact ContinuousOn.congr (by fun_prop) heq

private lemma monotoneOn_logStabilityInv {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (logStabilityInv C k) (Set.Ici (0 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmid : ∀ s : ℝ, 0 < s → s ≤ C / (4 : ℝ) ^ k →
      0 ≤ Real.exp (-((C / s) ^ ((1 : ℝ) / (k : ℝ)))) ∧
        Real.exp (-((C / s) ^ ((1 : ℝ) / (k : ℝ)))) ≤ Real.exp (-4) := by
    intro s hs hs_le
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    rw [neg_le_neg_iff]
    have hge : (4 : ℝ) ^ k ≤ C / s := by
      rw [le_div_iff₀ hs]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)).mp hs_le
      linarith
    have hrpow : ((4 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) ≤ (C / s) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hge (by positivity)
    have hfour : ((4 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    linarith
  intro s₁ hs₁ s₂ hs₂ h12
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
  · rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
    · exact le_rfl
    · simp only [logStabilityInv, le_rfl, ↓reduceIte, not_le.mpr hs₂_pos]
      split_ifs with h2
      · exact (hmid s₂ hs₂_pos h2).1
      · push Not at h2
        linarith [(Real.exp_pos (-4)).le]
  · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le h12
    simp only [logStabilityInv, not_le.mpr hs₁_pos, not_le.mpr hs₂_pos, ↓reduceIte]
    split_ifs with h1 h2 h2
    · apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hC.le hs₁_pos h12) (by positivity)
    · push Not at h2
      exact (hmid s₁ hs₁_pos h1).2.trans (by linarith)
    · push Not at h1
      linarith
    · linarith

private lemma logStabilityInv_left_inv {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) :
    ∀ t : ℝ, 0 ≤ t → logStabilityInv C k (logStabilityModulus C k t) = t := by
  intro t ht
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [logStabilityModulus, logStabilityInv]
  · by_cases ht_le : t ≤ Real.exp (-4)
    · have hlog_ge : 4 ≤ Real.log (1 / t) := log_inv_ge_four_of_mem_Ioc ⟨ht_pos, ht_le⟩
      have hlog_pos : 0 < Real.log (1 / t) := by linarith
      have hmod : logStabilityModulus C k t = C / (Real.log (1 / t)) ^ k := by
        simp [logStabilityModulus, not_le.mpr ht_pos, ht_le]
      have hmod_pos : 0 < C / (Real.log (1 / t)) ^ k := by positivity
      have hmod_le : C / (Real.log (1 / t)) ^ k ≤ C / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ (by norm_num) hlog_ge k)
      rw [hmod]
      simp only [logStabilityInv, not_le.mpr hmod_pos, hmod_le, ↓reduceIte]
      have hdiv : C / (C / (Real.log (1 / t)) ^ k) = (Real.log (1 / t)) ^ k := by
        field_simp [hC.ne', (pow_pos hlog_pos k).ne']
      rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one,
        Real.exp_neg, Real.exp_log (one_div_pos.mpr ht_pos), one_div, inv_inv]
    · have hmod : logStabilityModulus C k t = C / (4 : ℝ) ^ k + (t - Real.exp (-4)) := by
        simp [logStabilityModulus, not_le.mpr ht_pos, ht_le]
      push Not at ht_le
      have hmod_gt : C / (4 : ℝ) ^ k < C / (4 : ℝ) ^ k + (t - Real.exp (-4)) := by linarith
      have hmod_pos : 0 < C / (4 : ℝ) ^ k + (t - Real.exp (-4)) := by
        have hbase : 0 < C / (4 : ℝ) ^ k := by positivity
        linarith
      have hn1 : ¬ C / (4 : ℝ) ^ k + (t - Real.exp (-4)) ≤ 0 := not_le.mpr hmod_pos
      have hn2 : ¬ C / (4 : ℝ) ^ k + (t - Real.exp (-4)) ≤ C / (4 : ℝ) ^ k := not_le.mpr hmod_gt
      rw [hmod]
      simp only [logStabilityInv, hn1, hn2, ↓reduceIte]
      ring

private lemma not_isClosed_range_hausdorff_comp_sobolevEmbeddingOp {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsClosed (Set.range (hausdorffMomentOp.comp (sobolevEmbeddingOp k))) := by
  intro hclosed
  let A : SobolevUnit k →L[ℝ] SeqL2 := hausdorffMomentOp.comp (sobolevEmbeddingOp k)
  let R : Submodule ℝ SeqL2 := LinearMap.range (A : SobolevUnit k →ₗ[ℝ] SeqL2)
  have hR_closed : IsClosed (R : Set SeqL2) := hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let T : SobolevUnit k →L[ℝ] R := A.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hT_inj : LinearMap.ker (T : SobolevUnit k →ₗ[ℝ] R) = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y hxy ↦
      TauCeti.Wkp.injective_valueL k (injective_hausdorffMomentOp (congrArg Subtype.val hxy))
  have hT_surj : LinearMap.range (T : SobolevUnit k →ₗ[ℝ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective T hT_inj hT_surj
  have hcomp : IsCompactOperator A :=
    (TauCeti.Wkp.isCompactOperator_valueL_interval (p := 2) (by norm_num) zero_lt_one hk).clm_comp
      hausdorffMomentOp
  have hcomp_T : IsCompactOperator T :=
    (isCompactOperator_iff_image_ball_subset_compact (T : SobolevUnit k →ₗ[ℝ] R)
      zero_lt_one).2 <| by
      obtain ⟨K, hK, hsub⟩ :=
        (isCompactOperator_iff_image_ball_subset_compact (A : SobolevUnit k →ₗ[ℝ] SeqL2)
          zero_lt_one).1 hcomp
      refine ⟨Subtype.val ⁻¹' K, hR_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact hsub ⟨u, hu, rfl⟩
  have hid : IsCompactOperator (_root_.id : SobolevUnit k → SobolevUnit k) := by
    have hfun : (_root_.id : SobolevUnit k → SobolevUnit k) = fun x ↦ e.symm (T x) :=
      funext fun x ↦ (ContinuousLinearEquiv.ofBijective_symm_apply_apply T hT_inj hT_surj x).symm
    rw [hfun]
    exact hcomp_T.clm_comp e.symm.toContinuousLinearMap
  have : FiniteDimensional ℝ (SobolevUnit k) := FiniteDimensional.of_isCompactOperator_id hid
  exact TauCeti.Wkp.not_finiteDimensional_interval zero_lt_one k this

/-- **Corollary 1 (`\label{cor:Hausdorff}`, lines 619–634)**:
For every $1 \le k$, there exist $C_k > 0$, $\underline{C} > 0$, and $\overline{C} > 0$ such that
for all sufficiently large $n \in \mathbb{N}$,
$$e^{-\underline{C}(n+1)} \le
  \exp\!\left(-\left(\frac{C_k}{\sigma_n(\mathcal{E}^{(k)})}\right)^{1/k}\right)
\le \sigma_n(B^{(H)} \circ \mathcal{E}^{(k)}) \le \sqrt{\pi}\,\sigma_n(\mathcal{E}^{(k)})
\le \frac{\overline{C}}{(n+1)^k}.$$ -/
theorem eventually_singularValue_hausdorff_comp_sobolevEmbeddingOp_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C_k underlineC overlineC : ℝ), 0 < C_k ∧ 0 < underlineC ∧ 0 < overlineC ∧
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-underlineC * ((n : ℝ) + 1)) ≤
          Real.exp (-((C_k / ((sobolevEmbeddingOp k).singularValue n : ℝ)) ^
            ((1 : ℝ) / (k : ℝ)))) ∧
        Real.exp (-((C_k / ((sobolevEmbeddingOp k).singularValue n : ℝ)) ^
            ((1 : ℝ) / (k : ℝ)))) ≤
          ((hausdorffMomentOp.comp (sobolevEmbeddingOp k)).singularValue n : ℝ) ∧
        ((hausdorffMomentOp.comp (sobolevEmbeddingOp k)).singularValue n : ℝ) ≤
          Real.sqrt Real.pi * ((sobolevEmbeddingOp k).singularValue n : ℝ) ∧
        Real.sqrt Real.pi * ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤
          overlineC / ((n : ℝ) + 1) ^ k := by
  obtain ⟨C_k, δ₀, hC_pos, hδ₀_pos, hstab⟩ :=
    conditionalStability_hausdorff_comp_sobolevEmbeddingOp k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₀ : ℝ := (Real.sqrt ((k : ℝ) + 1))⁻¹ * Real.pi ^ (-(k : ℤ))
  have hc₀_pos : 0 < c₀ := by positivity
  let underlineC : ℝ := (C_k / c₀) ^ ((1 : ℝ) / (k : ℝ))
  let overlineC : ℝ := Real.sqrt Real.pi * (2 * (k : ℝ)) ^ k
  have h_und_pos : 0 < underlineC := Real.rpow_pos_of_pos (div_pos hC_pos hc₀_pos) _
  have h_ovr_pos : 0 < overlineC := by positivity
  let A : SobolevUnit k →L[ℝ] SeqL2 := hausdorffMomentOp.comp (sobolevEmbeddingOp k)
  have hAc : IsCompactOperator A :=
    (TauCeti.Wkp.isCompactOperator_valueL_interval (p := 2) (by norm_num) zero_lt_one hk).clm_comp
      hausdorffMomentOp
  have hclosed : ¬ IsClosed (Set.range A) :=
    not_isClosed_range_hausdorff_comp_sobolevEmbeddingOp hk
  have hstab' : ∀ δ ∈ Set.Ioc (0 : ℝ) (min δ₀ (Real.exp (-4))), ∀ x : SobolevUnit k,
      ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖sobolevEmbeddingOp k x‖ ≤ logStabilityModulus C_k k δ := by
    intro δ hδ x hx_norm hAx
    have hδ_le4 : δ ≤ Real.exp (-4) := hδ.2.trans (min_le_right _ _)
    have hδ_le0 : δ ≤ δ₀ := hδ.2.trans (min_le_left _ _)
    simp only [logStabilityModulus, not_le.mpr hδ.1, hδ_le4, ↓reduceIte]
    exact hstab δ ⟨hδ.1, hδ_le0⟩ x hx_norm hAx
  have hev_inv : ∀ᶠ n : ℕ in atTop,
      logStabilityInv C_k k ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤
        (A.singularValue n : ℝ) := by
    rcases k with _ | _ | k
    · omega
    · exact eventually_inv_singularValue_le_of_conditionalStability
        (D := sobolevEmbeddingOp 1) (A := A) hAc hclosed
        (continuousOn_logStabilityModulus hC_pos hk) (monotoneOn_logStabilityInv hC_pos hk)
        (lt_min hδ₀_pos (Real.exp_pos (-4))) hstab' (logStabilityInv_left_inv hC_pos hk)
    · exact eventually_inv_singularValue_le_of_conditionalStability
        (D := sobolevEmbeddingOp (k + 2)) (A := A) hAc hclosed
        (continuousOn_logStabilityModulus hC_pos hk) (monotoneOn_logStabilityInv hC_pos hk)
        (lt_min hδ₀_pos (Real.exp_pos (-4))) hstab' (logStabilityInv_left_inv hC_pos hk)
  refine ⟨C_k, underlineC, overlineC, hC_pos, h_und_pos, h_ovr_pos, ?_⟩
  let N₀ : ℕ := Nat.ceil (4 * (k : ℝ) / C_k ^ ((1 : ℝ) / (k : ℝ))) + max 1 k + 1
  filter_upwards [hev_inv, eventually_ge_atTop N₀] with n hinv hn
  have hn1 : 1 ≤ n := by dsimp only [N₀] at hn; omega
  have hnk : k ≤ n := by dsimp only [N₀] at hn; omega
  have hEn_pos : 0 < ((sobolevEmbeddingOp k).singularValue n : ℝ) := by
    have h := TauCeti.Wkp.singularValue_valueL_interval_pos zero_lt_one k n
    exact_mod_cast h
  have hEn_le : ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤ (k : ℝ) ^ k / (n : ℝ) ^ k :=
    singularValue_sobolevEmbeddingOp_le hk hn1
  have hEn_small : ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤ C_k / (4 : ℝ) ^ k := by
    have hCk_rpow_pos : 0 < C_k ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hC_pos _
    have hn_ge_ceil : 4 * (k : ℝ) / C_k ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil (4 * (k : ℝ) / C_k ^ ((1 : ℝ) / (k : ℝ)))
      have hle : Nat.ceil (4 * (k : ℝ) / C_k ^ ((1 : ℝ) / (k : ℝ))) ≤ n := by
        dsimp only [N₀] at hn; omega
      exact hceil.trans (by exact_mod_cast hle)
    have h4k_le : 4 * (k : ℝ) ≤ (n : ℝ) * C_k ^ ((1 : ℝ) / (k : ℝ)) :=
      (div_le_iff₀ hCk_rpow_pos).mp hn_ge_ceil
    have hpow_le : (4 * (k : ℝ)) ^ k ≤ ((n : ℝ) * C_k ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h4k_le k
    have hrpow_k : (C_k ^ ((1 : ℝ) / (k : ℝ))) ^ k = C_k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]
    have hmul_le : (4 : ℝ) ^ k * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * C_k := by
      calc (4 : ℝ) ^ k * (k : ℝ) ^ k = (4 * (k : ℝ)) ^ k := (mul_pow 4 (k : ℝ) k).symm
        _ ≤ ((n : ℝ) * C_k ^ ((1 : ℝ) / (k : ℝ))) ^ k := hpow_le
        _ = (n : ℝ) ^ k * (C_k ^ ((1 : ℝ) / (k : ℝ))) ^ k := mul_pow _ _ k
        _ = (n : ℝ) ^ k * C_k := by rw [hrpow_k]
    have hkn_le : (k : ℝ) ^ k / (n : ℝ) ^ k ≤ C_k / (4 : ℝ) ^ k := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hEn_le.trans hkn_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    have hlow := le_singularValue_sobolevEmbeddingOp k n
    have hpow_eq : ((n : ℝ) + 1) ^ (-(k : ℤ)) = (((n : ℝ) + 1) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hpow_eq] at hlow
    have hlow' : c₀ * (((n : ℝ) + 1) ^ k)⁻¹ ≤
        ((sobolevEmbeddingOp k).singularValue n : ℝ) := hlow
    have hdiv_le : C_k / ((sobolevEmbeddingOp k).singularValue n : ℝ) ≤
        (C_k / c₀) * ((n : ℝ) + 1) ^ k := by
      rw [div_le_iff₀ hEn_pos]
      calc C_k = (C_k / c₀) * ((n : ℝ) + 1) ^ k * (c₀ * (((n : ℝ) + 1) ^ k)⁻¹) := by
            have hne : ((n : ℝ) + 1) ^ k ≠ 0 := by positivity
            field_simp [hc₀_pos.ne', hne]
        _ ≤ (C_k / c₀) * ((n : ℝ) + 1) ^ k * ((sobolevEmbeddingOp k).singularValue n : ℝ) :=
            mul_le_mul_of_nonneg_left hlow' (by positivity)
    have hrpow_le : (C_k / ((sobolevEmbeddingOp k).singularValue n : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        underlineC * ((n : ℝ) + 1) := by
      calc (C_k / ((sobolevEmbeddingOp k).singularValue n : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
          ≤ ((C_k / c₀) * ((n : ℝ) + 1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = underlineC * (((n : ℝ) + 1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = underlineC * ((n : ℝ) + 1) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    linarith
  · simp only [logStabilityInv, not_le.mpr hEn_pos, hEn_small, ↓reduceIte] at hinv
    exact hinv
  · exact (show ((hausdorffMomentOp.comp (sobolevEmbeddingOp k)).singularValue n : ℝ) ≤
        ‖hausdorffMomentOp‖ * ((sobolevEmbeddingOp k).singularValue n : ℝ) by
      exact_mod_cast hausdorffMomentOp.singularValue_comp_le_left (sobolevEmbeddingOp k) n).trans
      (mul_le_mul_of_nonneg_right norm_hausdorffMomentOp_le_sqrt_pi hEn_pos.le)
  · have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hpow_le : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
      calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k :=
            pow_le_pow_left₀ (by positivity) hn_le k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
    calc Real.sqrt Real.pi * ((sobolevEmbeddingOp k).singularValue n : ℝ)
        ≤ Real.sqrt Real.pi * ((k : ℝ) ^ k / (n : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hEn_le (Real.sqrt_nonneg _)
      _ ≤ overlineC / ((n : ℝ) + 1) ^ k := by
          dsimp only [overlineC]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
          calc Real.sqrt Real.pi * (k : ℝ) ^ k * ((n : ℝ) + 1) ^ k
              ≤ Real.sqrt Real.pi * (k : ℝ) ^ k * ((2 : ℝ) ^ k * (n : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = Real.sqrt Real.pi * ((2 : ℝ) ^ k * (k : ℝ) ^ k) * (n : ℝ) ^ k := by ring

private lemma injective_hausdorff_comp_integrationOp :
    Function.Injective (hausdorffMomentOp.comp integrationOp) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hm_eq : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, (1 - t ^ (m + 1)) * x t = 0 := by
    intro m
    have h0 : (hausdorffMomentOp.comp integrationOp) x m = 0 := by
      rw [hx]
      rfl
    rw [hausdorffMomentOp_comp_integrationOp_apply] at h0
    have hne : (1 / ((m : ℝ) + 1)) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h0).resolve_left hne
  have hm_lin : MemLp (fun t : ℝ ↦ 1 - t) ⊤ unitMeasure :=
    (memLp_const (1 : ℝ)).sub
      (memLp_top_of_bound (continuous_id.aestronglyMeasurable :
          AEStronglyMeasurable (fun t : ℝ ↦ t) unitMeasure) 1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_eq_abs, abs_of_pos ht.1]
            exact ht.2.le))
  let y : L2Unit := multiplicationOp (fun t : ℝ ↦ 1 - t) hm_lin x
  have hy_zero : hausdorffMomentOp y = 0 := by
    ext m
    simp only [lp.coeFn_zero, Pi.zero_apply, hausdorffMomentOp_apply]
    have hae : (fun t : ℝ ↦ t ^ m * y t) =ᵐ[unitMeasure]
        fun t : ℝ ↦ t ^ m * ((1 - t) * x t) := by
      filter_upwards [multiplicationOp_coeFn_ae (fun t : ℝ ↦ 1 - t) hm_lin x] with t ht
      rw [ht]
    rw [intervalIntegral_eq_integral_unit, integral_congr_ae hae,
      ← intervalIntegral_eq_integral_unit]
    cases m with
    | zero =>
      simpa using hm_eq 0
    | succ r =>
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ (r + 2)) * x t)
          MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t ^ (r + 2)) (Set.Icc 0 1) :=
          (continuous_const.sub (continuous_pow (r + 2))).continuousOn
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        exact ((Lp.memLp x).integrable one_le_two).bdd_mul (c := C)
          ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hC t (Ioo_subset_Icc_self ht))
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ (r + 1)) * x t)
          MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t ^ (r + 1)) (Set.Icc 0 1) :=
          (continuous_const.sub (continuous_pow (r + 1))).continuousOn
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        exact ((Lp.memLp x).integrable one_le_two).bdd_mul (c := C)
          ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact hC t (Ioo_subset_Icc_self ht))
      have hsub_fn : (fun t : ℝ ↦ t ^ (r + 1) * ((1 - t) * x t)) =
          fun t : ℝ ↦ (1 - t ^ (r + 2)) * x t - (1 - t ^ (r + 1)) * x t := by
        ext t
        rw [pow_succ]
        ring
      rw [hsub_fn, intervalIntegral.integral_sub hint1 hint2, hm_eq (r + 1), hm_eq r, sub_zero]
  have hy_eq0 : y = 0 := injective_hausdorffMomentOp (by simpa only [map_zero] using hy_zero)
  apply Lp.ext
  filter_upwards [multiplicationOp_coeFn_ae (fun t : ℝ ↦ 1 - t) hm_lin x,
    ae_restrict_mem measurableSet_Ioo, Lp.coeFn_zero ℝ 2 unitMeasure] with t ht htI h0
  rw [h0]
  have hy_t : y t = 0 := by rw [hy_eq0]; exact h0
  rw [ht] at hy_t
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt htI.2)
  exact (mul_eq_zero.1 hy_t).resolve_left h1t

private lemma isCompactOperator_integrationOp : IsCompactOperator integrationOp := by
  refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
  rw [← NNReal.tendsto_coe]
  have htend : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1 / 2) * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 / 2) * Real.pi)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          Real.pi_pos)
    simpa [one_div] using h1
  exact htend.congr fun n ↦ (singularValue_integrationOp n).symm

private lemma not_isClosed_range_hausdorff_comp_integrationOp :
    ¬ IsClosed (Set.range (hausdorffMomentOp.comp integrationOp)) := by
  intro hclosed
  let A : L2Unit →L[ℝ] SeqL2 := hausdorffMomentOp.comp integrationOp
  let R : Submodule ℝ SeqL2 := LinearMap.range (A : L2Unit →ₗ[ℝ] SeqL2)
  have hR_closed : IsClosed (R : Set SeqL2) := hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let T : L2Unit →L[ℝ] R := A.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hT_inj : LinearMap.ker (T : L2Unit →ₗ[ℝ] R) = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y hxy ↦
      injective_hausdorff_comp_integrationOp (congrArg Subtype.val hxy)
  have hT_surj : LinearMap.range (T : L2Unit →ₗ[ℝ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective T hT_inj hT_surj
  have hcomp : IsCompactOperator A := isCompactOperator_integrationOp.clm_comp hausdorffMomentOp
  have hcomp_T : IsCompactOperator T :=
    isCompactOperator_iff_image_ball_subset_compact (T : L2Unit →ₗ[ℝ] R) zero_lt_one |>.2 <| by
      obtain ⟨K, hK, hsub⟩ :=
        (isCompactOperator_iff_image_ball_subset_compact (A : L2Unit →ₗ[ℝ] SeqL2)
          zero_lt_one).1 hcomp
      refine ⟨Subtype.val ⁻¹' K, hR_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact hsub ⟨u, hu, rfl⟩
  have hid : IsCompactOperator (_root_.id : L2Unit → L2Unit) := by
    have hfun : (_root_.id : L2Unit → L2Unit) = fun x ↦ e.symm (T x) :=
      funext fun x ↦ (ContinuousLinearEquiv.ofBijective_symm_apply_apply T hT_inj hT_surj x).symm
    rw [hfun]
    exact hcomp_T.clm_comp e.symm.toContinuousLinearMap
  have : FiniteDimensional ℝ L2Unit := FiniteDimensional.of_isCompactOperator_id hid
  exact TauCeti.Wkp.not_finiteDimensional_interval zero_lt_one 0 this

/-- **Corollary 2 (`\label{cor:HausdorffJ}`, `\label{eq:rough1}`, lines 673–679)**:
There exist $\underline{C} > 0$ and $\overline{C} > 0$ such that for all sufficiently large
$n \in \mathbb{N}$,
$$e^{-\underline{C}(n+1)} \le \sigma_n(B^{(H)} \circ J) \le \frac{\overline{C}}{n+1}.$$ -/
theorem eventually_singularValue_hausdorff_comp_integrationOp_bounds :
    ∃ (underlineC overlineC : ℝ), 0 < underlineC ∧ 0 < overlineC ∧
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-underlineC * ((n : ℝ) + 1)) ≤
          ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) ∧
        ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ) ≤
          overlineC / ((n : ℝ) + 1) := by
  obtain ⟨C₀, δ₀, hC_pos, hδ₀_pos, hstab⟩ :=
    conditionalStability_hausdorff_comp_integrationOp
  let underlineC : ℝ := C₀ * Real.pi
  let overlineC : ℝ := 2 * Real.sqrt Real.pi / Real.pi
  have h_und_pos : 0 < underlineC := by positivity
  have h_ovr_pos : 0 < overlineC := by positivity
  let A : L2Unit →L[ℝ] SeqL2 := hausdorffMomentOp.comp integrationOp
  have hAc : IsCompactOperator A := isCompactOperator_integrationOp.clm_comp hausdorffMomentOp
  have hclosed : ¬ IsClosed (Set.range A) :=
    not_isClosed_range_hausdorff_comp_integrationOp
  have hstab' : ∀ δ ∈ Set.Ioc (0 : ℝ) (min δ₀ (Real.exp (-4))), ∀ x : L2Unit,
      ‖x‖ ≤ 1 → ‖A x‖ ≤ δ → ‖integrationOp x‖ ≤ logStabilityModulus C₀ 1 δ := by
    intro δ hδ x hx_norm hAx
    have hδ_le4 : δ ≤ Real.exp (-4) := hδ.2.trans (min_le_right _ _)
    have hδ_le0 : δ ≤ δ₀ := hδ.2.trans (min_le_left _ _)
    simp only [logStabilityModulus, not_le.mpr hδ.1, hδ_le4, ↓reduceIte, pow_one]
    exact hstab δ ⟨hδ.1, hδ_le0⟩ x hx_norm hAx
  have hev_inv := eventually_inv_singularValue_le_of_conditionalStability
    (D := integrationOp) (A := A) hAc hclosed
    (continuousOn_logStabilityModulus hC_pos le_rfl) (monotoneOn_logStabilityInv hC_pos le_rfl)
    (lt_min hδ₀_pos (Real.exp_pos (-4))) hstab' (logStabilityInv_left_inv hC_pos le_rfl)
  refine ⟨underlineC, overlineC, h_und_pos, h_ovr_pos, ?_⟩
  let N₀ : ℕ := Nat.ceil (8 / (C₀ * Real.pi)) + 1
  filter_upwards [hev_inv, eventually_ge_atTop N₀] with n hinv hn
  have hJn_pos : 0 < (integrationOp.singularValue n : ℝ) := by
    rw [singularValue_integrationOp]
    positivity
  have hJn_le : (integrationOp.singularValue n : ℝ) ≤ C₀ / (4 : ℝ) ^ (1 : ℕ) := by
    rw [singularValue_integrationOp, pow_one]
    have hN_gt : 8 / (C₀ * Real.pi) < (n : ℝ) := by
      have hceil := Nat.le_ceil (8 / (C₀ * Real.pi))
      have hlt : Nat.ceil (8 / (C₀ * Real.pi)) < n := by dsimp only [N₀] at hn; omega
      exact lt_of_le_of_lt hceil (by exact_mod_cast hlt)
    have hmul : 8 < C₀ * (Real.pi * (n : ℝ)) := by
      have := (div_lt_iff₀ (by positivity : 0 < C₀ * Real.pi)).mp hN_gt
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · simp only [logStabilityInv, not_le.mpr hJn_pos, hJn_le, ↓reduceIte, Nat.cast_one,
      div_one, Real.rpow_one] at hinv
    have hlow := one_div_pi_mul_le_singularValue_integrationOp n
    have hdiv_le : C₀ / (integrationOp.singularValue n : ℝ) ≤ underlineC * ((n : ℝ) + 1) := by
      rw [div_le_iff₀ hJn_pos]
      calc C₀ = underlineC * ((n : ℝ) + 1) * (1 / (Real.pi * ((n : ℝ) + 1))) := by
            dsimp only [underlineC]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpi, hn1]
        _ ≤ underlineC * ((n : ℝ) + 1) * (integrationOp.singularValue n : ℝ) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    have hexp_le : Real.exp (-underlineC * ((n : ℝ) + 1)) ≤
        Real.exp (-(C₀ / (integrationOp.singularValue n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hexp_le.trans hinv
  · calc ((hausdorffMomentOp.comp integrationOp).singularValue n : ℝ)
        ≤ Real.sqrt Real.pi * (integrationOp.singularValue n : ℝ) :=
          singularValue_hausdorff_comp_integrationOp_le_sqrt_pi n
      _ ≤ Real.sqrt Real.pi * (2 / (Real.pi * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (singularValue_integrationOp_le_two_div n) (Real.sqrt_nonneg _)
      _ = overlineC / ((n : ℝ) + 1) := by
          dsimp only [overlineC]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hn1]

end CorollariesSingularValues

end Papers.arxiv_2111_01036
