module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
public import Papers.arxiv_2101_05227.Defs

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Disc Hausdorff Operators on Weighted Bergman Spaces

This module formalizes Section 2.2 (Theorem 2) of A. R. Mirotin, *Hausdorff Operators on Some
Spaces of Holomorphic Functions on the Unit Disc* (`arXiv:2101.05227`), proving boundedness
and the sharp operator-norm upper bound for disc Hausdorff operators on the weighted Bergman
spaces $L^p_a(dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$). For Theorem 4 (identity
approximation on full $L^p(dA_\alpha)$ with the normalized probability measure $dA_\alpha$), see
`Papers/arxiv-2101.05227/BergmanApprox.lean`.

## Main declarations

* `Papers.«arxiv-2101.05227».compOpWeightedBergman` and
  `Papers.«arxiv-2101.05227».norm_compOpWeightedBergman_le`:
  composition operators $C_{\varphi_w}(f) = f \circ \varphi_w$ ($w \in \mathbb{D}$) on
  $L^p_a(dA_\alpha)$ with operator norm at most $((1 + |w|) / (1 - |w|))^{(2 + \alpha)/p}$.
* `Papers.«arxiv-2101.05227».hausdorffOpWeightedBergman`,
  `Papers.«arxiv-2101.05227».hausdorffOpWeightedBergman_apply_of_mem`, and
  `Papers.«arxiv-2101.05227».norm_hausdorffOpWeightedBergman_le`:
  boundedness of $\mathcal{H}_{K, A}$ on $L^p_a(dA_\alpha)$ when
  $K(w) / (1 - |w|)^{(2 + \alpha)/p} \in L^1(\mathbb{D}, dA)$, with operator norm bounded by
  $\int_{\mathbb{D}} |K(w)| ((1 + |w|) / (1 - |w|))^{(2 + \alpha)/p}\, dA(w)$ (Theorem 2).

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Composition norm estimate (`main.tex:226-238`, eq. (2)):
    `compOpWeightedBergman`, `norm_compOpWeightedBergman_le`.
  - Theorem 2 (`main.tex:220-280`, eq. (3)):
    `hausdorffOpWeightedBergman`, `hausdorffOpWeightedBergman_apply_of_mem`,
    `norm_hausdorffOpWeightedBergman_le`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Auxiliary radial-dilation point bound -/

private lemma tendsto_norm_zero_of_rpow {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {l : Filter ι} {u : ι → E} {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun i ↦ ‖u i‖ ^ p) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i ↦ ‖u i‖) l (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun i ↦ (‖u i‖ ^ p) ^ (1 / p)) l (𝓝 ((0 : ℝ) ^ (1 / p))) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp h
  rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at h1
  refine h1.congr fun i ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma exists_radDil_bound {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : Complex.DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := Complex.DiskWeightedBergmanSpace.exists_norm_eval_le_on_compact
    (p := p) (α := α) (isCompact_closedBall 0 r) (closedBall_subset_ball hr1)
  refine ⟨C * ‖f‖, mul_nonneg hC0 (norm_nonneg f), fun z hz ↦ ?_⟩
  rw [Complex.DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f hz]
  refine hC f ((r : ℂ) * z) ?_
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

/-! ### Composition operators with $\varphi_w$ on $L^p_a(dA_\alpha)$ -/

/-- Composition operator $C_{\varphi_w}(f) = f \circ \varphi_w$ on the weighted Bergman space
$L^p_a(dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$) for $w \in \mathbb{D}$. -/
noncomputable def compOpWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.DiskWeightedBergmanSpace p α →L[ℂ] Complex.DiskWeightedBergmanSpace p α :=
  Complex.DiskWeightedBergmanSpace.compOp p α
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw)

/-- Definitional unfolding of `compOpWeightedBergman`. -/
theorem compOpWeightedBergman_def (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    compOpWeightedBergman p α hw =
      Complex.DiskWeightedBergmanSpace.compOp p α
        (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) := by
  unfold compOpWeightedBergman
  rfl

/-- Pointwise evaluation of `compOpWeightedBergman` inside $\mathbb{D}$. -/
@[simp]
theorem compOpWeightedBergman_apply_of_mem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOpWeightedBergman p α hw f z = f (diskInvolutiveMobius w z) :=
  Complex.DiskWeightedBergmanSpace.compOp_apply_of_mem p α
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) f hz

/-- Outside $\mathbb{D}$, `compOpWeightedBergman` vanishes. -/
theorem compOpWeightedBergman_apply_of_notMem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOpWeightedBergman p α hw f z = 0 :=
  Complex.DiskWeightedBergmanSpace.compOp_apply_of_notMem p α
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) f hz

/-- Operator-norm upper bound
$\|C_{\varphi_w}\|_{L^p_a \to L^p_a} \le ((1 + |w|) / (1 - |w|))^{(2 + \alpha)/p}$
(`main.tex:236-238`, eq. (2)). -/
theorem norm_compOpWeightedBergman_le (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖compOpWeightedBergman p α hw‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) := by
  have h := Complex.DiskWeightedBergmanSpace.norm_compOp_le p α
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw)
  rw [diskInvolutiveMobius_apply_zero, add_comm α 2] at h
  exact h

private noncomputable def compOpWeightedBergmanExt (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : Complex.DiskWeightedBergmanSpace p α) (w : ℂ) :
    Complex.DiskWeightedBergmanSpace p α := by
  classical
  exact if hw : w ∈ ball (0 : ℂ) 1 then compOpWeightedBergman p α hw f else 0

private lemma compOpWeightedBergmanExt_of_mem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : Complex.DiskWeightedBergmanSpace p α) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    compOpWeightedBergmanExt p α f w = compOpWeightedBergman p α hw f := by
  unfold compOpWeightedBergmanExt
  split_ifs
  rfl

private lemma compOpWeightedBergmanExt_of_notMem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : Complex.DiskWeightedBergmanSpace p α) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    compOpWeightedBergmanExt p α f w = 0 := by
  unfold compOpWeightedBergmanExt
  split_ifs
  rfl

private lemma continuousOn_compOpWeightedBergman_of_bdd (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (g : Complex.DiskWeightedBergmanSpace p α) {M : ℝ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ContinuousOn (compOpWeightedBergmanExt p α g) (ball (0 : ℂ) 1) := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  intro w₀ hw₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hw₀), Metric.tendsto_nhds]
  intro η hη
  have hpow_lim :
      Tendsto (fun w : ℂ ↦
        ‖compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀‖ ^ p)
        (𝓝 w₀) (𝓝 (∫ _z : ℂ, (0 : ℝ) ∂Complex.weightedDiskAreaMeasure α)) := by
    have hcongr :
        (fun w : ℂ ↦
          ‖compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀‖ ^ p) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ ∫ z : ℂ,
          ‖compOpWeightedBergmanExt p α g w z - compOpWeightedBergmanExt p α g w₀ z‖ ^ p
            ∂Complex.weightedDiskAreaMeasure α := by
      filter_upwards [isOpen_ball.mem_nhds hw₀] with w _
      exact (compOpWeightedBergmanExt p α g w -
        compOpWeightedBergmanExt p α g w₀).norm_rpow_eq_integral
    refine Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * M) ^ p)
      (Eventually.of_forall fun w ↦
        (compOpWeightedBergmanExt p α g w -
          compOpWeightedBergmanExt p α g w₀).integrable_norm_rpow.aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
      filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure α] with z hz
      rw [compOpWeightedBergmanExt_of_mem p α g hw, compOpWeightedBergmanExt_of_mem p α g hw₀,
        compOpWeightedBergman_apply_of_mem p α hw g hz,
        compOpWeightedBergman_apply_of_mem p α hw₀ g hz,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc
        ‖g (diskInvolutiveMobius w z) - g (diskInvolutiveMobius w₀ z)‖
          ≤ ‖g (diskInvolutiveMobius w z)‖ + ‖g (diskInvolutiveMobius w₀ z)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hg _ (mapsTo_diskInvolutiveMobius hw hz))
            (hg _ (mapsTo_diskInvolutiveMobius hw₀ hz))
        _ = 2 * M := by ring
    · filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure α] with z hz
      have hden0 : 1 - starRingEnd ℂ w₀ * z ≠ 0 :=
        one_sub_star_mul_ne_zero hw₀ (ball_subset_closedBall hz)
      have hmob_cont : ContinuousAt (fun w : ℂ ↦ diskInvolutiveMobius w z) w₀ := by
        simp_rw [diskInvolutiveMobius_apply]
        exact (continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.sub ((Complex.continuous_conj.continuousAt).mul continuousAt_const))
          hden0
      have hg_cont : ContinuousAt (fun u : ℂ ↦ ‖g u - g (diskInvolutiveMobius w₀ z)‖ ^ p)
          (diskInvolutiveMobius w₀ z) :=
        (((g.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mapsTo_diskInvolutiveMobius hw₀ hz))).sub
          continuousAt_const).norm).rpow_const (Or.inr hp0.le)
      have h0 : ‖g (diskInvolutiveMobius w₀ z) - g (diskInvolutiveMobius w₀ z)‖ ^ p = 0 := by
        simp [Real.zero_rpow hp0.ne']
      have hlim0 :
          Tendsto (fun w : ℂ ↦ ‖g (diskInvolutiveMobius w z) - g (diskInvolutiveMobius w₀ z)‖ ^ p)
            (𝓝 w₀) (𝓝 0) := by
        have hc := hg_cont.tendsto.comp hmob_cont.tendsto
        rw [Function.comp_def, h0] at hc
        exact hc
      refine hlim0.congr' ?_
      filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
      rw [compOpWeightedBergmanExt_of_mem p α g hw, compOpWeightedBergmanExt_of_mem p α g hw₀,
        compOpWeightedBergman_apply_of_mem p α hw g hz,
        compOpWeightedBergman_apply_of_mem p α hw₀ g hz]
  rw [integral_zero] at hpow_lim
  have hnorm_lim := tendsto_norm_zero_of_rpow hp0 hpow_lim
  filter_upwards [Metric.tendsto_nhds.mp hnorm_lim η hη] with w hw
  simpa [dist_eq_norm] using hw

private lemma continuousOn_compOpWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : Complex.DiskWeightedBergmanSpace p α) :
    ContinuousOn (compOpWeightedBergmanExt p α f) (ball (0 : ℂ) 1) := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα : -1 < α := Fact.out
  have hα2 : 0 < 2 + α := by linarith
  intro w₀ hw₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hw₀), Metric.tendsto_nhds]
  intro η hη
  let r₀ : ℝ := (‖w₀‖ + 1) / 2
  have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  have hw₀_r₀ : ‖w₀‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have h1r₀_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  let B : ℝ := ((1 + r₀) / (1 - r₀)) ^ ((2 + α) / p)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (div_pos (by positivity) h1r₀_pos) _
  have hrad := Metric.tendsto_nhds.mp
    (Complex.DiskWeightedBergmanSpace.tendsto_radDil f) (η / (4 * B)) (by positivity)
  obtain ⟨r, hr_dist, hr0, hr1⟩ := (hrad.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr_cond : 0 ≤ r ∧ r ≤ 1 := ⟨hr0.le, hr1.le⟩
  let g : Complex.DiskWeightedBergmanSpace p α :=
    Complex.DiskWeightedBergmanSpace.radDil p α r hr0.le hr1.le f
  have hgf_lt : ‖g - f‖ < η / (4 * B) := by
    simpa [g, hr_cond, dist_eq_norm] using hr_dist
  obtain ⟨M, _, hgM⟩ := exists_radDil_bound f hr0.le hr1
  have hg_cont : ContinuousAt (compOpWeightedBergmanExt p α g) w₀ :=
    (continuousOn_compOpWeightedBergman_of_bdd p α g hgM w₀ hw₀).continuousAt
      (isOpen_ball.mem_nhds hw₀)
  have hC_bound : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) r₀ →
      ‖compOpWeightedBergmanExt p α (f - g) w‖ ≤ B * ‖f - g‖ := by
    intro w hw
    have hw_lt : ‖w‖ < r₀ := mem_ball_zero_iff.mp hw
    have hwB : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_lt.le hw
    rw [compOpWeightedBergmanExt_of_mem p α (f - g) hwB]
    calc
      ‖compOpWeightedBergman p α hwB (f - g)‖
        ≤ ‖compOpWeightedBergman p α hwB‖ * ‖f - g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f - g‖ :=
          mul_le_mul_of_nonneg_right (norm_compOpWeightedBergman_le p α hwB) (norm_nonneg _)
      _ ≤ B * ‖f - g‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith [norm_nonneg w])) ?_
            (div_nonneg hα2.le hp0.le)
          exact div_le_div₀ (by positivity) (by linarith) h1r₀_pos (by linarith)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw₀_r₀),
    Metric.tendsto_nhds.mp hg_cont.tendsto (η / 2) (half_pos hη)] with w hw_r₀ hwg
  have hwB : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀_lt.le hw_r₀
  have hw₀_r₀_mem : w₀ ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr hw₀_r₀
  rw [dist_eq_norm] at hwg ⊢
  have hlin :
      compOpWeightedBergmanExt p α f w - compOpWeightedBergmanExt p α f w₀ =
        compOpWeightedBergmanExt p α (f - g) w +
          (compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀) -
          compOpWeightedBergmanExt p α (f - g) w₀ := by
    rw [compOpWeightedBergmanExt_of_mem p α f hwB, compOpWeightedBergmanExt_of_mem p α f hw₀,
      compOpWeightedBergmanExt_of_mem p α (f - g) hwB,
      compOpWeightedBergmanExt_of_mem p α (f - g) hw₀,
      compOpWeightedBergmanExt_of_mem p α g hwB, compOpWeightedBergmanExt_of_mem p α g hw₀]
    simp only [map_sub]
    abel
  rw [hlin]
  calc
    ‖compOpWeightedBergmanExt p α (f - g) w +
        (compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀) -
        compOpWeightedBergmanExt p α (f - g) w₀‖
      ≤ ‖compOpWeightedBergmanExt p α (f - g) w +
          (compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀)‖ +
          ‖compOpWeightedBergmanExt p α (f - g) w₀‖ := norm_sub_le _ _
    _ ≤ ‖compOpWeightedBergmanExt p α (f - g) w‖ +
          ‖compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀‖ +
          ‖compOpWeightedBergmanExt p α (f - g) w₀‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ B * ‖f - g‖ +
          ‖compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀‖ +
          B * ‖f - g‖ := by
        gcongr
        · exact hC_bound hw_r₀
        · exact hC_bound hw₀_r₀_mem
    _ = 2 * B * ‖g - f‖ +
          ‖compOpWeightedBergmanExt p α g w - compOpWeightedBergmanExt p α g w₀‖ := by
        rw [norm_sub_rev]
        ring
    _ < 2 * B * (η / (4 * B)) + η / 2 := by
        have h1 : 2 * B * ‖g - f‖ < 2 * B * (η / (4 * B)) :=
          mul_lt_mul_of_pos_left hgf_lt (by positivity)
        linarith
    _ = η := by field_simp [hB_pos.ne']; ring

/-! ### Theorem 2: Boundedness and operator-norm bound on $L^p_a(dA_\alpha)$ -/

private lemma integrableOn_kernel_weight (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {K : ℂ → ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure) :
    IntegrableOn (fun w ↦ ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα : -1 < α := Fact.out
  have hα2 : 0 < 2 + α := by linarith
  have hexp_nn : 0 ≤ (2 + α) / p := div_nonneg hα2.le hp0.le
  let C : ℝ := (2 : ℝ) ^ ((2 + α) / p)
  have hmeas_den : Measurable (fun w : ℂ ↦ (1 - ‖w‖) ^ ((2 + α) / p)) :=
    (continuous_const.sub continuous_norm).measurable.pow_const _
  have hmeas_normK :
      AEStronglyMeasurable (fun w : ℂ ↦ ‖K w‖)
        (Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1)) := by
    refine (hK_int.norm.aestronglyMeasurable.mul hmeas_den.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have hpow_pos : 0 < (1 - ‖w‖) ^ ((2 + α) / p) := Real.rpow_pos_of_pos h1w _
    dsimp only [Pi.mul_apply]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow_pos,
      div_mul_cancel₀ _ hpow_pos.ne']
  have hmeas_weight : Measurable (fun w : ℂ ↦ ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p)) :=
    ((continuous_const.add continuous_norm).measurable.div
      (continuous_const.sub continuous_norm).measurable).pow_const _
  refine (hK_int.norm.const_mul C).mono'
    (hmeas_normK.mul hmeas_weight.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have hpow_pos : 0 < (1 - ‖w‖) ^ ((2 + α) / p) := Real.rpow_pos_of_pos h1w _
  have hweight_nn : 0 ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) :=
    Real.rpow_nonneg (div_nonneg (by positivity) h1w.le) _
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hweight_nn), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpow_pos]
  calc
    ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p)
      = ‖K w‖ * ((1 + ‖w‖) ^ ((2 + α) / p) / (1 - ‖w‖) ^ ((2 + α) / p)) := by
          rw [Real.div_rpow (by positivity) h1w.le]
    _ ≤ ‖K w‖ * (C / (1 - ‖w‖) ^ ((2 + α) / p)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (by linarith) hexp_nn) hpow_pos.le)
            (norm_nonneg _)
    _ = C * (‖K w‖ / (1 - ‖w‖) ^ ((2 + α) / p)) := by ring

private lemma aestronglyMeasurable_kernel_of_integrableOn_weightedBergman {p α : ℝ}
    (hp0 : 0 < p) (h2α : 0 ≤ 2 + α) {K : ℂ → ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure) :
    AEStronglyMeasurable K (Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1)) := by
  have hm_rpow : Continuous (fun w : ℂ ↦ (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_norm).rpow_const fun _ ↦
        Or.inr (div_nonneg h2α hp0.le))
  refine (hK_int.aestronglyMeasurable.mul hm_rpow.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw_pos : 0 < (1 - ‖w‖) ^ ((2 + α) / p) :=
    Real.rpow_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw)) _
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')

private noncomputable def weightedBergmanIntegrand (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ) (f : Complex.DiskWeightedBergmanSpace p α) (w : ℂ) :
    Complex.DiskWeightedBergmanSpace p α :=
  K w • compOpWeightedBergmanExt p α f w

private lemma weightedBergmanIntegrand_of_mem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ) (f : Complex.DiskWeightedBergmanSpace p α) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    weightedBergmanIntegrand p α K f w = K w • compOpWeightedBergman p α hw f := by
  rw [weightedBergmanIntegrand, compOpWeightedBergmanExt_of_mem p α f hw]

private lemma weightedBergmanIntegrand_of_notMem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ) (f : Complex.DiskWeightedBergmanSpace p α) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    weightedBergmanIntegrand p α K f w = 0 := by
  rw [weightedBergmanIntegrand, compOpWeightedBergmanExt_of_notMem p α f hw, smul_zero]

private lemma integrableOn_weightedBergmanIntegrand (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    {K : ℂ → ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure)
    (f : Complex.DiskWeightedBergmanSpace p α) :
    IntegrableOn (weightedBergmanIntegrand p α K f) (ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have h2α : 0 ≤ 2 + α := by linarith [Fact.out (p := -1 < α)]
  have hK_meas := aestronglyMeasurable_kernel_of_integrableOn_weightedBergman hp0 h2α hK_int
  have hmeas :
      AEStronglyMeasurable (weightedBergmanIntegrand p α K f)
        (Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1)) :=
    hK_meas.smul
      ((continuousOn_compOpWeightedBergman p α f).aestronglyMeasurable measurableSet_ball)
  refine ((integrableOn_kernel_weight p α hK_int).mul_const ‖f‖).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [weightedBergmanIntegrand_of_mem p α K f hw, norm_smul]
  calc
    ‖K w‖ * ‖compOpWeightedBergman p α hw f‖
      ≤ ‖K w‖ * (‖compOpWeightedBergman p α hw‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖K w‖ * (((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_compOpWeightedBergman_le p α hw) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f‖ := by ring

private lemma integral_weightedBergmanIntegrand_apply_of_mem (p α : ℝ)
    [Fact (1 ≤ p)] [Fact (-1 < α)] {K : ℂ → ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure)
    (f : Complex.DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ w in ball (0 : ℂ) 1, weightedBergmanIntegrand p α K f w ∂Complex.diskAreaMeasure) z =
      hausdorffOpVal K Complex.diskAreaMeasure f z := by
  have hev := bochner_integral_eval_of_continuous_eval
    (Complex.DiskWeightedBergmanSpace.evalCLM p α z hz)
    (integrableOn_weightedBergmanIntegrand p α hK_int f)
  rw [Complex.DiskWeightedBergmanSpace.evalCLM_apply] at hev
  rw [hev, hausdorffOpVal_apply]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [Complex.DiskWeightedBergmanSpace.evalCLM_apply,
    weightedBergmanIntegrand_of_mem p α K f hw,
    Complex.DiskWeightedBergmanSpace.smul_apply,
    compOpWeightedBergman_apply_of_mem p α hw f hz]

/-- The bounded disc Hausdorff operator $\mathcal{H}_{K, A}$ on the weighted Bergman space
$L^p_a(dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$) when
$K(w) / (1 - |w|)^{(2 + \alpha)/p} \in L^1(\mathbb{D}, dA)$ (`main.tex:220-224`, Theorem 2). -/
noncomputable def hausdorffOpWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ)
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure) :
    Complex.DiskWeightedBergmanSpace p α →L[ℂ] Complex.DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∫ w in ball (0 : ℂ) 1, weightedBergmanIntegrand p α K f w ∂Complex.diskAreaMeasure
      map_add' := fun f g ↦ by
        have hrew : weightedBergmanIntegrand p α K (f + g) =
            fun w ↦ weightedBergmanIntegrand p α K f w + weightedBergmanIntegrand p α K g w := by
          ext w
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · simp [weightedBergmanIntegrand_of_mem p α K _ hw]
          · simp [weightedBergmanIntegrand_of_notMem p α K _ hw]
        rw [hrew]
        exact integral_add
          (integrableOn_weightedBergmanIntegrand p α hK_int f)
          (integrableOn_weightedBergmanIntegrand p α hK_int g)
      map_smul' := fun c f ↦ by
        have hrew : weightedBergmanIntegrand p α K (c • f) =
            fun w ↦ c • weightedBergmanIntegrand p α K f w := by
          ext w
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · simp [weightedBergmanIntegrand_of_mem p α K _ hw, smul_comm (K w) c]
          · simp [weightedBergmanIntegrand_of_notMem p α K _ hw]
        rw [hrew, RingHom.id_apply]
        exact integral_smul c _ }
    (∫ w in ball (0 : ℂ) 1,
      ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) ∂Complex.diskAreaMeasure)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖∫ w in ball (0 : ℂ) 1, weightedBergmanIntegrand p α K f w ∂Complex.diskAreaMeasure‖
          ≤ ∫ w in ball (0 : ℂ) 1,
              ‖weightedBergmanIntegrand p α K f w‖ ∂Complex.diskAreaMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w in ball (0 : ℂ) 1,
              ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f‖
              ∂Complex.diskAreaMeasure := by
            refine setIntegral_mono_on
              (integrableOn_weightedBergmanIntegrand p α hK_int f).norm
              ((integrableOn_kernel_weight p α hK_int).mul_const ‖f‖)
              measurableSet_ball fun w hw ↦ ?_
            rw [weightedBergmanIntegrand_of_mem p α K f hw, norm_smul]
            calc
              ‖K w‖ * ‖compOpWeightedBergman p α hw f‖
                ≤ ‖K w‖ * (‖compOpWeightedBergman p α hw‖ * ‖f‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ ‖K w‖ * (((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (norm_compOpWeightedBergman_le p α hw) (norm_nonneg _))
                    (norm_nonneg _)
              _ = ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) * ‖f‖ := by ring
        _ = (∫ w in ball (0 : ℂ) 1,
              ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) ∂Complex.diskAreaMeasure) * ‖f‖ :=
            integral_mul_const _ _)

/-- Pointwise evaluation of `hausdorffOpWeightedBergman` on $\mathbb{D}$ reproduces
`hausdorffOpVal K Complex.diskAreaMeasure f z` (`main.tex:244`, eq. (3)). -/
@[simp]
theorem hausdorffOpWeightedBergman_apply_of_mem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ)
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure)
    (f : Complex.DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hausdorffOpWeightedBergman p α K hK_int f z =
      hausdorffOpVal K Complex.diskAreaMeasure f z :=
  integral_weightedBergmanIntegrand_apply_of_mem p α hK_int f hz

/-- **Theorem 2** (`main.tex:220-224`): operator-norm upper bound for $\mathcal{H}_{K, A}$ on
$L^p_a(dA_\alpha)$. -/
theorem norm_hausdorffOpWeightedBergman_le (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (K : ℂ → ℂ)
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ ((2 + α) / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure) :
    ‖hausdorffOpWeightedBergman p α K hK_int‖ ≤
      ∫ w in ball (0 : ℂ) 1,
        ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ ((2 + α) / p) ∂Complex.diskAreaMeasure := by
  refine LinearMap.mkContinuous_norm_le _
    (setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_) _
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  exact mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (by positivity) h1w.le) _)

end Papers.arxiv_2101_05227
