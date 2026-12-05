module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2104_10837.Concentration
public import Papers.arxiv_2104_10837.Convergence
public import Papers.arxiv_2104_10837.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Main Certification Theorems, Classifier Robustness, Counterexamples, and Witness

Main high-probability adversarial robustness and large-data accuracy guarantees for geometric
graph Laplace regression and binary classification in Matthew Thorpe and Bao Wang, *Robust
Certification for Laplace Learning on Geometric Graphs* (`arXiv:2104.10837v1`, Section 2.2 and
Appendix A), together with a probabilistic counterexample at the boundary $\beta = \varepsilon^2$
without the $+1$ logarithm shift and a joint non-degenerate intended-domain witness on
$B(0, 1) \subset \mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2104_10837.theorem_Setting_Robust_RobRadCorDat`: high-probability
  $\delta$-robustness certification for Graph Laplacian regression over interior domains
  $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$ with tolerance
  $\delta = (C \varepsilon / \sqrt{\beta})(1 + \log(\sqrt{\beta}/\varepsilon))$.
* `Papers.arxiv_2104_10837.theorem_MainRes_LargeDataLimit`: high-probability uniform accuracy
  bound $|u(\hat{x}_i; \hat{D}_N) - \ell(x_i)| \le \delta$ for perturbed datasets over
  $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$.
* `Papers.arxiv_2104_10837.corollary_MainRes_LapClass`: high-probability $0$-robustness of the
  binary GL classifier $v = \mathbf{1}_{u \ge 1/2}$ on an explicit subset $\Omega_\delta \subseteq
  \Omega$ of complement mass $\mu(\Omega \setminus \Omega_\delta) \le C \delta$.
* `Papers.arxiv_2104_10837.exists_counterexample_RobRadCorDat_at_eps_sq`: probabilistic
  counterexample showing that replacing $1 + \log(\sqrt{\beta}/\varepsilon)$ by
  $\log(\sqrt{\beta}/\varepsilon)$ causes both the robustness-radius bound and the large-data
  perturbed error bound to fail at $\beta = \varepsilon^2$.
* `Papers.arxiv_2104_10837.exists_joint_intended_domain_witness`: non-degenerate witness on
  $B(0, 1) \subset \mathbb{R}^3$ satisfying all standing hypotheses of the main theorems jointly
  and instantiating all three headline results.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`):
* Section 2.2 (`\label{thm:Setting:Robust:RobRadCorDat}`, `\eqref{eq:MainRes:delta}`):
  `theorem_Setting_Robust_RobRadCorDat`.
* Section 2.2 (`\label{cor:MainRes:LapClass}`, `\eqref{eq:MainRes:ExAss}`):
  `corollary_MainRes_LapClass`.
* Section 2.2 (`\label{thm:MainRes:LargeDataLimit}`): `theorem_MainRes_LargeDataLimit`.

## Formalization notes

1. At $\beta = \varepsilon^2$, $\log(\sqrt{\beta}/\varepsilon) = 0$, so the literal tolerance
   $\delta = (C\varepsilon/\sqrt{\beta})\log(\sqrt{\beta}/\varepsilon)$ and boundary margin
   $\tau$ vanish; we replace $\log(\sqrt{\beta}/\varepsilon)$ by
   $1 + \log(\sqrt{\beta}/\varepsilon)$ in all three main results and witness the failure at
   $\beta = \varepsilon^2$ in `exists_counterexample_RobRadCorDat_at_eps_sq`.
2. In `\label{thm:Setting:Robust:RobRadCorDat}` and `\label{cor:MainRes:LapClass}`, we use the
   domain-restricted `robustnessRadius` (evaluating perturbations on $\Omega_N \cap \Omega'$
   rather than all of $\Omega_N$); in `\label{cor:MainRes:LapClass}`, $\Omega_\delta$ excludes
   both the margin strip around $\ell = 1/2$ and the boundary collar $\partial_\tau \Omega$
   (whose measure is $O(\delta)$); and in `\label{thm:MainRes:LargeDataLimit}`, the error bound
   is stated over $\Omega_N \cap \Omega'$ where the interior convergence estimate applies.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Core Joint High-Probability Error Bound and Headline Theorems -/

section MainTheorems

private theorem main_high_prob_error_bounds {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)]
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ Ω) :
    ∃ C₀ > 0, ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, c < C ∧
      ∀ (N : ℕ) {ε β r : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀),
        β ∈ Set.Icc (ε ^ 2) 1 → r ∈ Set.Ioo (0 : ℝ) (c * Real.sqrt β * ε) →
          let τ := (C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
          let δ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
          (sampleMeasure (densityMeasure Ω ρ) β N).real
            {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
              ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
                (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
                ∀ i : Fin N, samplePoints ω i ∈ interiorRegion Ω τ →
                  let y := fun j ↦ ℓ (samplePoints ω j)
                  let u := laplaceRegression hη hε.1 (samplePoints ω) (sampleLabels ω) y
                  let uHat := laplaceRegression hη hε.1 xHat (sampleLabels ω) y
                  |u i - ℓ (samplePoints ω i)| ≤ δ / 2 ∧
                    |uHat i - ℓ (samplePoints ω i)| ≤ δ / 2 ∧
                    |u i - uHat i| ≤ δ} ≥
            1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  let ℓ_ext : EuclideanSpace ℝ (Fin d) → ℝ := mcShaneExtend hΩ.nonempty hℓ
  have hℓ_ext_lip : LipschitzWith L ℓ_ext := lipschitzWith_mcShaneExtend hΩ.nonempty hℓ
  have hℓ_ext_eq : ∀ x ∈ Ω, ℓ_ext x = ℓ x := fun x hx ↦ mcShaneExtend_eq_of_mem hΩ.nonempty hℓ hx
  obtain ⟨ε₀_adv, hε₀_adv, C_adv, hC_adv, c_adv, hc_adv, _, hadv⟩ := lemma_app_AdvAss hΩ hρ hη
  obtain ⟨C₀_conv, hC₀_conv, C_bar, hC_bar, hconv⟩ :=
    theorem_app_Conv_of_neighborhood hΩ hρ hη hℓ_ext_lip hc_adv hC_adv
  let ε₀ : ℝ := min ε₀_adv 1
  have hε₀_pos : 0 < ε₀ := lt_min hε₀_adv zero_lt_one
  let C₀_hat : ℝ := max C₀_conv 2
  have hC₀_hat_pos : 0 < C₀_hat := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let C₀ : ℝ := C₀_hat + c_adv + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let C_half : ℝ := C_bar + 2 * (L : ℝ) * c_adv
  have hC_half_pos : 0 < C_half := by positivity
  let C : ℝ := max (c_adv + 1) (max C_adv (2 * C_half))
  have hC_pos : 0 < C := by positivity
  have hc_lt_C : c_adv < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, ε₀, hε₀_pos, C, hC_pos, c_adv, hc_adv, hc_lt_C, ?_⟩
  intro N ε β r hε hβ hr
  have hε_pos : 0 < ε := hε.1
  have hε_adv : ε ∈ Set.Ioo (0 : ℝ) ε₀_adv := ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩
  have hε_unit : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε.2.trans_le (min_le_right _ _)⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, hβ.2⟩
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ.2
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)
  have hlog_nn : 0 ≤ Real.log (Real.sqrt β / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr hε_le_sqrtβ)
  have h1log : 1 ≤ 1 + Real.log (Real.sqrt β / ε) := by linarith
  have hunit_pos : 0 < (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by positivity
  have hε_le_unit : ε ≤ (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
    nlinarith [le_div_self hε_pos.le hsqrtβ_pos hsqrtβ_le, h1log, div_pos hε_pos hsqrtβ_pos]
  have hsqrtβ_mul_le : Real.sqrt β * ε ≤ (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
    have h1 : Real.sqrt β * ε ≤ ε / Real.sqrt β := by
      rw [le_div_iff₀ hsqrtβ_pos]
      have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      nlinarith [hβ.2]
    exact h1.trans (le_mul_of_one_le_right (div_nonneg hε_pos.le hsqrtβ_pos.le) h1log)
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  let τ : ℝ := (C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let δ : ℝ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let τ_hat : ℝ := (C₀_hat * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let τ_conv : ℝ := (C₀_conv * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let E_adv := {ω : SampleSpace d N | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
    (∀ i, xHat i ∈ Metric.thickening 1 Ω) ∧
    (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
      |nodeDegree η ε xHat i - etaMassConst (d := d) η * N * ρ (xHat i)| ≤
        C_adv * N * Real.sqrt β) ∧
    (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) → c_adv * N ≤ nodeDegree η ε xHat i) ∧
    (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
      c_adv * N * β ≤ labeledDegree η ε xHat (sampleLabels ω) i) ∧
    (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
        |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
          continuumLaplacian η ρ φ (xHat i)| ≤
          C_adv * c3Norm Ω φ * (Real.sqrt β / ε))}
  have hE_adv_prob : (sampleMeasure μ β N).real E_adv ≥
      1 - C_adv * N * Real.exp (-c_adv * N * β * ε ^ d) :=
    hadv N hε_adv hβ ⟨hr.1, hr.2.le⟩
  have hprob_le : 1 - C * N * Real.exp (-c_adv * N * β * ε ^ d) ≤
      (sampleMeasure μ β N).real E_adv := by
    have hC_ge : C_adv ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hmul : C_adv * N * Real.exp (-c_adv * N * β * ε ^ d) ≤
        C * N * Real.exp (-c_adv * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg N))
        (Real.exp_pos _).le
    linarith
  have hinter : (sampleMeasure μ β N).real
      ({ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_adv) =
      (sampleMeasure μ β N).real E_adv := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_samplePoints_mem hΩ ρ hβ_Icc] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  have hsub : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_adv ⊆
      {ω | (∀ i, samplePoints ω i ∈ Ω) ∧
        ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
          ∀ i : Fin N, samplePoints ω i ∈ interiorRegion Ω τ →
            let y := fun j ↦ ℓ (samplePoints ω j)
            let u := laplaceRegression hη hε.1 (samplePoints ω) (sampleLabels ω) y
            let uHat := laplaceRegression hη hε.1 xHat (sampleLabels ω) y
            |u i - ℓ (samplePoints ω i)| ≤ δ / 2 ∧
              |uHat i - ℓ (samplePoints ω i)| ≤ δ / 2 ∧
              |u i - uHat i| ≤ δ} := by
    intro ω ⟨hmem, hω_adv⟩
    refine ⟨hmem, fun xHat hdist i hi_τ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · exact i.elim0
    dsimp only
    let x := samplePoints ω
    let Z := sampleLabels ω
    let y : Fin N → ℝ := fun j ↦ ℓ (x j)
    let y_ext : Fin N → ℝ := fun j ↦ ℓ_ext (x j)
    have hy_eq : ∀ j, y j = y_ext j := fun j ↦ (hℓ_ext_eq (x j) (hmem j)).symm
    let u := laplaceRegression hη hε.1 x Z y
    let uHat := laplaceRegression hη hε.1 xHat Z y
    let wHat := laplaceRegression hη hε.1 xHat Z (fun j ↦ ℓ_ext (xHat j))
    have hself := hω_adv x (fun j ↦ by rw [dist_self]; exact hr.1.le)
    have hpert := hω_adv xHat hdist
    have hτconv_le_τhat : τ_conv ≤ τ_hat := by
      have hle : C₀_conv ≤ C₀_hat := le_max_left _ _
      dsimp only [τ_conv, τ_hat]
      rw [show C₀_conv * ε / Real.sqrt β = C₀_conv * (ε / Real.sqrt β) by ring,
        show C₀_hat * ε / Real.sqrt β = C₀_hat * (ε / Real.sqrt β) by ring, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hunit_pos.le
    have h2ε_le_τhat : 2 * ε ≤ τ_hat := by
      have hle : (2 : ℝ) ≤ C₀_hat := le_max_right _ _
      calc 2 * ε ≤ 2 * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
            by linarith [hε_le_unit]
        _ ≤ C₀_hat * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
            mul_le_mul_of_nonneg_right hle hunit_pos.le
        _ = τ_hat := by dsimp only [τ_hat]; ring
    have hτhat_le_τ : τ_hat ≤ τ := by
      have hle : C₀_hat ≤ C₀ := by dsimp only [C₀]; linarith
      dsimp only [τ_hat, τ]
      rw [show C₀_hat * ε / Real.sqrt β = C₀_hat * (ε / Real.sqrt β) by ring,
        show C₀ * ε / Real.sqrt β = C₀ * (ε / Real.sqrt β) by ring, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hunit_pos.le
    have hu_lap : IsLaplaceRegression η ε x Z y_ext u :=
      (isLaplaceRegression_laplaceRegression hη hε.1 x Z y).congr_boundary (fun j _ ↦ hy_eq j)
    have hu_err_base : |u i - ℓ_ext (x i)| ≤
        (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) :=
      hconv N hε_unit hβ x Z u hself.1 hself.2.1 hself.2.2.2.1 hself.2.2.2.2 hu_lap i
        (interiorRegion_anti Ω (hτconv_le_τhat.trans hτhat_le_τ) hi_τ)
    have hr_lt_margin : r < (c_adv + 1) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
      calc r < c_adv * Real.sqrt β * ε := hr.2
        _ = c_adv * (Real.sqrt β * ε) := by ring
        _ ≤ c_adv * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
            mul_le_mul_of_nonneg_left hsqrtβ_mul_le hc_adv.le
        _ < (c_adv + 1) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by nlinarith
    have hτ_eq_sum :
        (c_adv + 1) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) + τ_hat = τ := by
      dsimp only [τ, τ_hat, C₀]; ring
    have hiHat_τhat : xHat i ∈ interiorRegion Ω τ_hat :=
      mem_interiorRegion_of_dist_le hΩ (by positivity)
        (hτ_eq_sum ▸ hi_τ) ((hdist i).trans_lt hr_lt_margin)
    have hiHat_2ε : xHat i ∈ interiorRegion Ω (2 * ε) :=
      interiorRegion_anti Ω h2ε_le_τhat hiHat_τhat
    have hwHat_err : |wHat i - ℓ_ext (xHat i)| ≤
        (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) :=
      hconv N hε_unit hβ xHat Z wHat hpert.1 hpert.2.1 hpert.2.2.2.1 hpert.2.2.2.2
        (isLaplaceRegression_laplaceRegression hη hε.1 xHat Z _) i
        (interiorRegion_anti Ω hτconv_le_τhat hiHat_τhat)
    have hlab_pos : 0 < labeledDegree η ε xHat Z i := by
      have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      exact lt_of_lt_of_le (by positivity) (hpert.2.2.2.1 i hiHat_2ε)
    have hreach : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε xHat)
        (isGraphWeight_adjWeight hη hε.1 xHat)).Reachable i z :=
      exists_reachable_of_labeledDegree_pos hη hε.1 hlab_pos
    have huHat_lap : IsLaplaceRegression η ε xHat Z y_ext uHat :=
      (isLaplaceRegression_laplaceRegression hη hε.1 xHat Z y).congr_boundary (fun j _ ↦ hy_eq j)
    have hstab : |uHat i - wHat i| ≤ (L : ℝ) * r :=
      laplaceRegression_sub_le_of_reachable hη hε.1 hℓ_ext_lip (fun z _ ↦ hdist z)
        huHat_lap (isLaplaceRegression_laplaceRegression hη hε.1 xHat Z _) hreach
    have hlip_i : |ℓ_ext (xHat i) - ℓ_ext (x i)| ≤ (L : ℝ) * r := by
      have h1 : |ℓ_ext (xHat i) - ℓ_ext (x i)| ≤ (L : ℝ) * dist (xHat i) (x i) := by
        simpa only [Real.dist_eq] using hℓ_ext_lip.dist_le_mul (xHat i) (x i)
      rw [dist_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hdist i) L.coe_nonneg)
    have h2Lr : 2 * ((L : ℝ) * r) ≤
        (2 * (L : ℝ) * c_adv) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
      calc 2 * ((L : ℝ) * r)
          ≤ 2 * ((L : ℝ) * (c_adv * Real.sqrt β * ε)) := by gcongr; exact hr.2.le
        _ = (2 * (L : ℝ) * c_adv) * (Real.sqrt β * ε) := by ring
        _ ≤ (2 * (L : ℝ) * c_adv) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
            mul_le_mul_of_nonneg_left hsqrtβ_mul_le (by positivity)
    have hC_half_le : C_half * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) ≤ δ / 2 := by
      have h2Ch : 2 * C_half ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have hδ_eq : δ / 2 = (C / 2) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
        dsimp only [δ]; ring
      rw [hδ_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) hunit_pos.le
    have hu_err : |u i - ℓ (x i)| ≤ δ / 2 := by
      rw [← hℓ_ext_eq (x i) (hmem i)]
      have hbar_le : (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) ≤
          C_half * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
        rw [show (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) =
            C_bar * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) by ring]
        have hle : C_bar ≤ C_half := by
          have hnn : 0 ≤ 2 * (L : ℝ) * c_adv := by positivity
          dsimp only [C_half]; linarith
        exact mul_le_mul_of_nonneg_right hle hunit_pos.le
      exact hu_err_base.trans (hbar_le.trans hC_half_le)
    have huHat_err : |uHat i - ℓ (x i)| ≤ δ / 2 := by
      rw [← hℓ_ext_eq (x i) (hmem i)]
      have htri : |uHat i - ℓ_ext (x i)| ≤
          |uHat i - wHat i| + |wHat i - ℓ_ext (xHat i)| + |ℓ_ext (xHat i) - ℓ_ext (x i)| := by
        calc |uHat i - ℓ_ext (x i)|
            ≤ |uHat i - wHat i| + |wHat i - ℓ_ext (x i)| := abs_sub_le _ _ _
          _ ≤ |uHat i - wHat i| + (|wHat i - ℓ_ext (xHat i)| + |ℓ_ext (xHat i) - ℓ_ext (x i)|) :=
              add_le_add le_rfl (abs_sub_le _ _ _)
          _ = _ := by ring
      have hsum_le : |uHat i - ℓ_ext (x i)| ≤
          C_half * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
        have hbar_eq : (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) =
            C_bar * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by ring
        have hsum_eq : C_bar * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) +
            (2 * (L : ℝ) * c_adv) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) =
            C_half * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
          dsimp only [C_half]; ring
        linarith [htri, hstab, hwHat_err, hlip_i, h2Lr]
      exact hsum_le.trans hC_half_le
    have hdiff_le : |u i - uHat i| ≤ δ := by
      have htri : |u i - uHat i| ≤ |u i - ℓ (x i)| + |ℓ (x i) - uHat i| := abs_sub_le _ _ _
      rw [abs_sub_comm (ℓ (x i)) (uHat i)] at htri
      linarith
    exact ⟨hu_err, huHat_err, hdiff_le⟩
  exact hprob_le.trans (by rw [← hinter]; exact measureReal_mono hsub (measure_ne_top _ _))

/-- High-probability $\delta$-robustness certification for Graph Laplacian regression over interior
subsets $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$, with the shifted factor
$1 + \log(\sqrt{\beta}/\varepsilon)$ covering $\beta = \varepsilon^2$. -/
theorem theorem_Setting_Robust_RobRadCorDat {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)]
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ Ω) :
    ∃ C₀ > 0, ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, c < C ∧
      ∀ (N : ℕ) {ε β r : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀),
        β ∈ Set.Icc (ε ^ 2) 1 → r ∈ Set.Ioo (0 : ℝ) (c * Real.sqrt β * ε) →
        ∀ Ω' : Set (EuclideanSpace ℝ (Fin d)),
          Ω' ⊆ interiorRegion Ω
            ((C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) →
          let δ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
          (sampleMeasure (densityMeasure Ω ρ) β N).real
            {ω | ENNReal.ofReal r ≤ robustnessRadius Ω'
              (fun x' Z' y' ↦ laplaceRegression hη hε.1 x' Z' y')
              (samplePoints ω) (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) δ} ≥
            1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  obtain ⟨C₀, hC₀, ε₀, hε₀, C, hC, c, hc, hcC, hmain⟩ :=
    main_high_prob_error_bounds hΩ hρ hη hℓ
  refine ⟨C₀, hC₀, ε₀, hε₀, C, hC, c, hc, hcC, fun N {ε β r} hε hβ hr Ω' hΩ' ↦ ?_⟩
  let μ := densityMeasure Ω ρ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨(sq_nonneg ε).trans hβ.1, hβ.2⟩
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have hprob := hmain N hε hβ hr
  refine hprob.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  exact le_robustnessRadius_of_ball_bound fun xHat hdist j hj ↦
    (hω.2 xHat (fun k ↦ (hdist k).le) j (hΩ' hj)).2.2

/-- High-probability uniform accuracy of perturbed Graph Laplacian regression against the true
labeling function $\ell$ over interior subsets $\Omega' \subseteq \Omega \setminus
\partial_\tau \Omega$, uniformly over all $r$-bounded adversarial perturbations $\hat{x}$. -/
theorem theorem_MainRes_LargeDataLimit {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)]
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ Ω) :
    ∃ C₀ > 0, ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, c < C ∧
      ∀ (N : ℕ) {ε β r : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀),
        β ∈ Set.Icc (ε ^ 2) 1 → r ∈ Set.Ioo (0 : ℝ) (c * Real.sqrt β * ε) →
        ∀ Ω' : Set (EuclideanSpace ℝ (Fin d)),
          Ω' ⊆ interiorRegion Ω
            ((C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) →
          let δ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
          (sampleMeasure (densityMeasure Ω ρ) β N).real
            {ω | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
              (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
              ∀ i : Fin N, samplePoints ω i ∈ Ω' →
                |laplaceRegression hη hε.1 xHat (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) i -
                  ℓ (samplePoints ω i)| ≤ δ} ≥
            1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  obtain ⟨C₀, hC₀, ε₀, hε₀, C, hC, c, hc, hcC, hmain⟩ :=
    main_high_prob_error_bounds hΩ hρ hη hℓ
  refine ⟨C₀, hC₀, ε₀, hε₀, C, hC, c, hc, hcC, fun N {ε β r} hε hβ hr Ω' hΩ' ↦ ?_⟩
  let μ := densityMeasure Ω ρ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨(sq_nonneg ε).trans hβ.1, hβ.2⟩
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have hε_pos : 0 < ε := hε.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hlog_nn : 0 ≤ Real.log (Real.sqrt β / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr
      ((Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)))
  have hδ_nn : 0 ≤ (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by positivity
  have hprob := hmain N hε hβ hr
  refine hprob.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω xHat hdist i hi
  exact (hω.2 xHat hdist i (hΩ' hi)).2.1.trans (half_le_self hδ_nn)

/-- High-probability $0$-robustness of the binary Graph Laplacian classifier
$v(x_i) = \mathbf{1}_{u(x_i) \ge 1/2}$ on an explicit region $\Omega_\delta \subseteq \Omega$
with complement measure $\mu(\Omega \setminus \Omega_\delta) \le C \delta$. -/
theorem corollary_MainRes_LapClass {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)]
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ Ω)
    {A : ℝ} (hA : 0 < A)
    (hstrip : ∀ ξ > 0, (1 / ξ) * MeasureTheory.volume.real
      {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ} ≤ A) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, c < C ∧
      ∀ (N : ℕ) {ε β r : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀),
        β ∈ Set.Icc (ε ^ 2) 1 → r ∈ Set.Ioo (0 : ℝ) (c * Real.sqrt β * ε) →
          let δ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
          ∃ Ω_δ : Set (EuclideanSpace ℝ (Fin d)), Ω_δ ⊆ Ω ∧
            (densityMeasure Ω ρ).real (Ω \ Ω_δ) ≤ C * δ ∧
            (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ENNReal.ofReal r ≤ robustnessRadius Ω_δ
                (fun x' Z' y' ↦ glClassifier (laplaceRegression hη hε.1 x' Z' y'))
                (samplePoints ω) (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) 0} ≥
              1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  obtain ⟨C₀, hC₀, ε₀, hε₀, C_m, hC_m, c, hc, _, hmain⟩ :=
    main_high_prob_error_bounds hΩ hρ hη hℓ
  obtain ⟨C_col, hC_col, hcol⟩ := hΩ.isBoundedLipschitzDomain.exists_collar_volumeReal_le
  obtain ⟨M_raw, hbd_raw, _⟩ := hρ.exists_upperBound
  let M_ρ : ℝ := max M_raw 1
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one (le_max_right M_raw 1)
  have hρ_le : ∀ x ∈ Ω, ρ x ≤ M_ρ := fun x hx ↦
    (le_abs_self (ρ x)).trans ((hbd_raw x hx).1.trans (le_max_left M_raw 1))
  let C_meas : ℝ := M_ρ * (C_col * (C₀ / C_m) + 2 * A)
  have hC_meas_pos : 0 < C_meas := by positivity
  let C : ℝ := max (c + 1) (max C_m C_meas)
  have hC_pos : 0 < C := by positivity
  have hcC : c < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hCm_le_C : C_m ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCmeas_le_C : C_meas ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε₀, hε₀, C, hC_pos, c, hc, hcC, fun N {ε β r} hε hβ hr ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, hβ.2⟩
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hlog_nn : 0 ≤ Real.log (Real.sqrt β / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr
      ((Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)))
  have hunit_pos : 0 < (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by positivity
  let τ : ℝ := (C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let δ_m : ℝ := (C_m * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let δ : ℝ := (C * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδm_le_δ : δ_m ≤ δ := by
    dsimp only [δ_m, δ]
    rw [show C_m * ε / Real.sqrt β = C_m * (ε / Real.sqrt β) by ring,
      show C * ε / Real.sqrt β = C * (ε / Real.sqrt β) by ring, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCm_le_C hunit_pos.le
  let Ω_δ : Set (EuclideanSpace ℝ (Fin d)) :=
    interiorRegion Ω τ ∩ {x ∈ Ω | ℓ x < 1 / 2 - 2 * δ ∨ 1 / 2 + 2 * δ ≤ ℓ x}
  refine ⟨Ω_δ, Set.inter_subset_left.trans (interiorRegion_subset Ω τ), ?_, ?_⟩
  · have hdiff_sub : Ω \ Ω_δ ⊆
        thickenedBoundary Ω τ ∪ {x ∈ Ω | 1 / 2 - 2 * δ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + 2 * δ} := by
      intro x ⟨hxΩ, hxnot⟩
      by_cases hdist : Metric.infDist x (frontier Ω) < τ
      · exact Or.inl ⟨hxΩ, hdist⟩
      · refine Or.inr ⟨hxΩ, ?_⟩
        have hnot2 : ¬ (ℓ x < 1 / 2 - 2 * δ ∨ 1 / 2 + 2 * δ ≤ ℓ x) := fun h ↦
          hxnot ⟨⟨hxΩ, not_lt.mp hdist⟩, hxΩ, h⟩
        push Not at hnot2
        exact ⟨hnot2.1, hnot2.2.le⟩
    have hvol_le : MeasureTheory.volume.real (Ω \ Ω_δ) ≤
        MeasureTheory.volume.real (thickenedBoundary Ω τ) +
        MeasureTheory.volume.real {x ∈ Ω | 1 / 2 - 2 * δ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + 2 * δ} := by
      have hfin1 : MeasureTheory.volume (thickenedBoundary Ω τ) ≠ ⊤ :=
        measure_ne_top_of_subset (thickenedBoundary_subset Ω τ) hΩ.volume_lt_top.ne
      have hfin2 : MeasureTheory.volume {x ∈ Ω | 1 / 2 - 2 * δ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + 2 * δ} ≠ ⊤ :=
        measure_ne_top_of_subset (fun _ hx ↦ hx.1) hΩ.volume_lt_top.ne
      exact (measureReal_mono hdiff_sub (measure_union_lt_top hfin1.lt_top hfin2.lt_top).ne).trans
        (measureReal_union_le _ _)
    have hvol_col : MeasureTheory.volume.real (thickenedBoundary Ω τ) ≤
        C_col * (C₀ / C_m) * δ := by
      have h1 : MeasureTheory.volume.real (thickenedBoundary Ω τ) ≤ C_col * τ :=
        hcol τ hτ_pos.le
      have hτ_le : τ ≤ (C₀ / C_m) * δ := by
        have heq1 : τ = (C₀ / C) * δ := by
          dsimp only [τ, δ]; field_simp [hC_pos.ne', hsqrtβ_pos.ne']
        rw [heq1]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC₀.le hC_m hCm_le_C) hδ_pos.le
      exact h1.trans ((mul_le_mul_of_nonneg_left hτ_le hC_col.le).trans_eq (by ring))
    have hvol_strip : MeasureTheory.volume.real
        {x ∈ Ω | 1 / 2 - 2 * δ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + 2 * δ} ≤ 2 * A * δ := by
      have h2δ : 0 < 2 * δ := by positivity
      have hs := hstrip (2 * δ) h2δ
      rw [one_div, inv_mul_le_iff₀ h2δ] at hs
      linarith
    have hmu_le : (densityMeasure Ω ρ).real (Ω \ Ω_δ) ≤
        M_ρ * MeasureTheory.volume.real (Ω \ Ω_δ) := by
      rw [measureReal_densityMeasure_eq_integral hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
        (hρ.integrableOn hΩ), Set.inter_eq_left.mpr Set.sdiff_subset]
      have hfin_diff : MeasureTheory.volume (Ω \ Ω_δ) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) hΩ.volume_lt_top
      exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hfin_diff
        (fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact (hbd_raw x hx.1).1.trans (le_max_left M_raw 1)))
    calc (densityMeasure Ω ρ).real (Ω \ Ω_δ)
        ≤ M_ρ * MeasureTheory.volume.real (Ω \ Ω_δ) := hmu_le
      _ ≤ M_ρ * (C_col * (C₀ / C_m) * δ + 2 * A * δ) :=
          mul_le_mul_of_nonneg_left (hvol_le.trans (add_le_add hvol_col hvol_strip)) hM_ρ_pos.le
      _ = C_meas * δ := by dsimp only [C_meas]; ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right hCmeas_le_C hδ_pos.le
  · let μ := densityMeasure Ω ρ
    have : IsProbabilityMeasure (sampleMeasure μ β N) :=
      isProbabilityMeasure_sampleMeasure μ hβ_Icc N
    have hprob := hmain N hε hβ hr
    have hprob_C : 1 - C * N * Real.exp (-c * N * β * ε ^ d) ≤
        1 - C_m * N * Real.exp (-c * N * β * ε ^ d) := by
      have hmul : C_m * N * Real.exp (-c * N * β * ε ^ d) ≤
          C * N * Real.exp (-c * N * β * ε ^ d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le_C (Nat.cast_nonneg N))
          (Real.exp_pos _).le
      linarith
    refine (hprob_C.trans hprob).trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro ω hω
    refine le_robustnessRadius_of_ball_bound fun xHat hdist j hj ↦ ?_
    have hj_int : samplePoints ω j ∈ interiorRegion Ω τ := hj.1
    have hj_strip : ℓ (samplePoints ω j) < 1 / 2 - 2 * δ ∨ 1 / 2 + 2 * δ ≤ ℓ (samplePoints ω j) :=
      hj.2.2
    have herr := hω.2 xHat (fun k ↦ (hdist k).le) j hj_int
    have hu_bd : |laplaceRegression hη hε.1 (samplePoints ω) (sampleLabels ω)
        (fun k ↦ ℓ (samplePoints ω k)) j - ℓ (samplePoints ω j)| ≤ 2 * δ := by
      linarith [herr.1, hδm_le_δ, hδ_pos]
    have huHat_bd : |laplaceRegression hη hε.1 xHat (sampleLabels ω)
        (fun k ↦ ℓ (samplePoints ω k)) j - ℓ (samplePoints ω j)| ≤ 2 * δ := by
      linarith [herr.2.1, hδm_le_δ, hδ_pos]
    have heq : glClassifier (laplaceRegression hη hε.1 (samplePoints ω) (sampleLabels ω)
        (fun k ↦ ℓ (samplePoints ω k))) j =
      glClassifier (laplaceRegression hη hε.1 xHat (sampleLabels ω)
        (fun k ↦ ℓ (samplePoints ω k))) j :=
      glClassifier_eq_of_abs_sub_le hu_bd huHat_bd hj_strip
    rw [heq, sub_self, abs_zero]

end MainTheorems

/-! ### 2. Probabilistic Counterexample at $\beta = \varepsilon^2$ -/

section BoundaryCounterexample

private lemma exists_nat_mul_exp_lt {C a p : ℝ} (hC : 0 < C) (ha : 0 < a) (hp : 0 < p) :
    ∃ N : ℕ, 3 ≤ N ∧ C * (N : ℝ) * Real.exp (-a * (N : ℝ)) < p := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / (a ^ 2 * p))
  let N : ℕ := max N₀ 3
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₀ 3)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr (le_max_right _ _))
  have haN : 0 ≤ a * (N : ℝ) := by positivity
  have hexp_ge : (a * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (N : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg haN 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp_neg_le : Real.exp (-a * (N : ℝ)) ≤ 2 / (a * (N : ℝ)) ^ 2 := by
    rw [show -a * (N : ℝ) = -(a * (N : ℝ)) by ring, Real.exp_neg,
      show 2 / (a * (N : ℝ)) ^ 2 = ((a * (N : ℝ)) ^ 2 / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hexp_ge
  have hbound : C * (N : ℝ) * Real.exp (-a * (N : ℝ)) ≤ 2 * C / (a ^ 2 * (N : ℝ)) := by
    calc C * (N : ℝ) * Real.exp (-a * (N : ℝ))
        ≤ C * (N : ℝ) * (2 / (a * (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_neg_le (by positivity)
      _ = 2 * C / (a ^ 2 * (N : ℝ)) := by field_simp [ha.ne', hN_pos.ne']
  have hlt : 2 * C / (a ^ 2 * (N : ℝ)) < p := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 * C < (N₀ : ℝ) * (a ^ 2 * p) :=
      (div_lt_iff₀ (show 0 < a ^ 2 * p by positivity)).mp hN₀
    have h2 : (N₀ : ℝ) * (a ^ 2 * p) ≤ (N : ℝ) * (a ^ 2 * p) :=
      mul_le_mul_of_nonneg_right hN_ge (by positivity)
    have heq : (N : ℝ) * (a ^ 2 * p) = p * (a ^ 2 * (N : ℝ)) := by ring
    linarith
  exact ⟨N, le_max_right N₀ 3, hbound.trans_lt hlt⟩

private lemma tent_laplacian_eq_of_update_fixed {N : ℕ} [NeZero N]
    {ε r : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hr : 0 < r) (hr8 : r ≤ ε / 8)
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {Z : Finset (Fin N)}
    (h0nZ : (0 : Fin N) ∉ Z) (hx0 : x 0 ∈ Metric.ball 0 (ε / 4))
    {k : Fin N} (hkZ : k ∈ Z) (hxk_ne : x k ≠ x 0) (hxk_dist : dist (x 0) (x k) < ε)
    {u : Fin N → ℝ} (hu : IsLaplaceRegression
      (fun t ↦ if t < 0 then 0 else max 0 (2 - t)) ε x Z (fun j ↦ x j 0) u)
    (hfixed : ∀ xHat : Fin N → EuclideanSpace ℝ (Fin 3),
      (∀ j, dist (x j) (xHat j) < r) →
      ∀ j : Fin N, x j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        u j = laplaceRegression isAdmissibleKernel_tent hε xHat Z (fun m ↦ x m 0) j) :
    u 0 = x k 0 := by
  let η : ℝ → ℝ := fun t ↦ if t < 0 then 0 else max 0 (2 - t)
  have hη : IsAdmissibleKernel η := isAdmissibleKernel_tent
  have hnorm_pos : 0 < ‖x k - x 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxk_ne)
  let s : ℝ := r / 2
  have hs_pos : 0 < s := half_pos hr
  have hs_lt_r : s < r := half_lt_self hr
  let y_k : EuclideanSpace ℝ (Fin 3) := x k + (s / ‖x k - x 0‖) • (x k - x 0)
  let xHat : Fin N → EuclideanSpace ℝ (Fin 3) := Function.update x k y_k
  have hdist_k : dist (x k) y_k = s := by
    rw [dist_eq_norm, show x k - y_k = -((s / ‖x k - x 0‖) • (x k - x 0)) by dsimp [y_k]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos.le hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']
  have hdist_all : ∀ j, dist (x j) (xHat j) < r := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [xHat, hdist_k, hs_lt_r]
    · simp [xHat, Function.update_of_ne hjk, hr]
  let uHat := laplaceRegression hη hε xHat Z (fun j ↦ x j 0)
  have huHat := isLaplaceRegression_laplaceRegression hη hε xHat Z (fun j ↦ x j 0)
  have heq_on_B1 : ∀ j, x j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → u j = uHat j :=
    hfixed xHat hdist_all
  have h0_mem : x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Metric.ball_subset_ball (by linarith) hx0
  have hu0_eq : u 0 = uHat 0 := heq_on_B1 0 h0_mem
  have h0k : (0 : Fin N) ≠ k := fun h ↦ h0nZ (h ▸ hkZ)
  have hxHat0 : xHat 0 = x 0 := Function.update_of_ne h0k y_k x
  have hlap1 : ∑ j : Fin N, rawWeight η ε x 0 j * (u 0 - u j) = 0 := by
    rw [← graphLaplacian_eq_sum_rawWeight]
    exact ((isLaplaceRegression_iff η ε x Z _ u).mp hu).2 0 h0nZ
  have hlap2 : ∑ j : Fin N, rawWeight η ε xHat 0 j * (uHat 0 - uHat j) = 0 := by
    rw [← graphLaplacian_eq_sum_rawWeight]
    exact ((isLaplaceRegression_iff η ε xHat Z _ uHat).mp huHat).2 0 h0nZ
  have hterm_eq : ∀ j : Fin N, j ≠ k →
      rawWeight η ε x 0 j * (u 0 - u j) = rawWeight η ε xHat 0 j * (uHat 0 - uHat j) := by
    intro j hjk
    have hxHatj : xHat j = x j := Function.update_of_ne hjk y_k x
    have hw_eq : rawWeight η ε xHat 0 j = rawWeight η ε x 0 j := by
      simp [rawWeight_apply, hxHat0, hxHatj]
    rw [hw_eq, hu0_eq]
    by_cases hdist2 : dist (x 0) (x j) < 2 * ε
    · have hj_mem : x j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [Metric.mem_ball] at hx0 ⊢
        calc dist (x j) 0 ≤ dist (x j) (x 0) + dist (x 0) 0 := dist_triangle _ _ _
          _ < 2 * ε + ε / 4 := by rw [dist_comm (x j) (x 0)]; linarith
          _ < 1 := by linarith
      rw [heq_on_B1 j hj_mem]
    · have hw0 : rawWeight η ε x 0 j = 0 :=
        rawWeight_eq_zero_of_ge_two_mul hη hε x (not_lt.mp hdist2)
      rw [hw0, zero_mul, zero_mul]
  have hdiff_sum :
      ∑ j : Fin N, (rawWeight η ε x 0 j * (u 0 - u j) -
        rawWeight η ε xHat 0 j * (uHat 0 - uHat j)) = 0 := by
    rw [Finset.sum_sub_distrib, hlap1, hlap2, sub_self]
  have hsingle :
      rawWeight η ε x 0 k * (u 0 - u k) - rawWeight η ε xHat 0 k * (uHat 0 - uHat k) = 0 := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hterm_eq j hjk, sub_self])
      (fun h ↦ (h (Finset.mem_univ k)).elim)] at hdiff_sum
    exact hdiff_sum
  have huk : u k = x k 0 := ((isLaplaceRegression_iff η ε x Z _ u).mp hu).1 k hkZ
  have huHatk : uHat k = x k 0 := ((isLaplaceRegression_iff η ε xHat Z _ uHat).mp huHat).1 k hkZ
  have hfactor : (rawWeight η ε x 0 k - rawWeight η ε xHat 0 k) * (u 0 - x k 0) = 0 := by
    rw [hu0_eq, huk, huHatk] at hsingle
    rw [hu0_eq]
    linarith
  have hdist_y : ‖x 0 - y_k‖ = ‖x k - x 0‖ + s := by
    have hvec : y_k - x 0 = (1 + s / ‖x k - x 0‖) • (x k - x 0) := by
      dsimp only [y_k]; rw [add_smul, one_smul]; abel
    rw [norm_sub_rev, hvec, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + s / ‖x k - x 0‖),
      add_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne']
  have hdk_lt : ‖x 0 - x k‖ < ε := by simpa [dist_eq_norm] using hxk_dist
  have hdy_lt : ‖x 0 - y_k‖ < 2 * ε := by
    rw [hdist_y, norm_sub_rev]; linarith
  have hw_strict : rawWeight η ε xHat 0 k < rawWeight η ε x 0 k := by
    rw [rawWeight_apply, rawWeight_apply, hxHat0,
      show xHat k = y_k from Function.update_self k y_k x]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (pow_pos hε 3))
    have h1 : 0 ≤ ‖x 0 - x k‖ / ε := div_nonneg (norm_nonneg _) hε.le
    have h2 : 0 ≤ ‖x 0 - y_k‖ / ε := div_nonneg (norm_nonneg _) hε.le
    have h3 : ‖x 0 - x k‖ / ε < 2 := (div_lt_iff₀ hε).mpr (by linarith)
    have h4 : ‖x 0 - y_k‖ / ε < 2 := (div_lt_iff₀ hε).mpr hdy_lt
    have h5 : ‖x 0 - x k‖ / ε < ‖x 0 - y_k‖ / ε := by
      rw [div_lt_div_iff_of_pos_right hε, hdist_y, norm_sub_rev]; linarith
    dsimp only [η]
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr h1 hlt).elim),
      ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr h2 hlt).elim),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  have hdiff_ne : rawWeight η ε x 0 k - rawWeight η ε xHat 0 k ≠ 0 := sub_ne_zero.mpr hw_strict.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hdiff_ne)

/-- Probabilistic counterexample at the boundary $\beta = \varepsilon^2$ when the $+1$ shift in
$1 + \log(\sqrt{\beta}/\varepsilon)$ is omitted: on $B(0, 2) \subset \mathbb{R}^3$ with uniform
probability density, tent kernel, and $\ell(x) = x_0$, for any positive constants
$C_0, \varepsilon_0, C, c > 0$, there exist $N$, $\varepsilon \in (0, \varepsilon_0)$,
$\beta = \varepsilon^2$, $r \in (0, c\sqrt{\beta}\varepsilon)$, and $\Omega' = B(0, 1)$
satisfying $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$ (where $\tau = 0$) such
that both the literal $\delta$-robustness radius event ($\delta = 0$) and the literal large-data
perturbed accuracy event fail with probability strictly exceeding
$C N e^{-c N \beta \varepsilon^3}$. -/
theorem exists_counterexample_RobRadCorDat_at_eps_sq :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (η : ℝ → ℝ) (hη : IsAdmissibleKernel η) (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) (L : ℝ≥0),
      IsAdmissibleDomain Ω ∧ IsAdmissibleDensity Ω ρ ∧
        MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) ∧
        LipschitzOnWith L ℓ Ω ∧
        ∀ C₀ > 0, ∀ ε₀ > 0, ∀ C > 0, ∀ c > 0, c < C →
          ∃ (N : ℕ) (ε β r : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀)
            (Ω' : Set (EuclideanSpace ℝ (Fin 3))),
            β ∈ Set.Icc (ε ^ 2) 1 ∧ r ∈ Set.Ioo (0 : ℝ) (c * Real.sqrt β * ε) ∧
            Ω' ⊆ interiorRegion Ω ((C₀ * ε / Real.sqrt β) * Real.log (Real.sqrt β / ε)) ∧
            let δ := (C * ε / Real.sqrt β) * Real.log (Real.sqrt β / ε)
            (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ENNReal.ofReal r ≤ robustnessRadius Ω'
                (fun x' Z' y' ↦ laplaceRegression hη hε.1 x' Z' y')
                (samplePoints ω) (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) δ} <
              1 - C * N * Real.exp (-c * N * β * ε ^ 3) ∧
            (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin 3),
                (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
                ∀ i : Fin N, samplePoints ω i ∈ Ω' →
                  |laplaceRegression hη hε.1 xHat (sampleLabels ω)
                      (fun j ↦ ℓ (samplePoints ω j)) i - ℓ (samplePoints ω i)| ≤ δ} <
              1 - C * N * Real.exp (-c * N * β * ε ^ 3) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
  have hΩ : IsAdmissibleDomain Ω := isAdmissibleDomain_ball3 0 (by norm_num)
  have hvol_pos : 0 < MeasureTheory.volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty).ne'
      hΩ.volume_lt_top.ne
  let c_vol : ℝ := (MeasureTheory.volume.real Ω)⁻¹
  have hc_vol_pos : 0 < c_vol := inv_pos.mpr hvol_pos
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ c_vol
  have hρ : IsAdmissibleDensity Ω ρ := by
    refine ⟨contDiffOn_const, ⟨c_vol, hc_vol_pos, fun _ _ ↦ le_rfl⟩,
      ⟨c_vol, fun _ _ ↦ ⟨by simp [ρ, abs_of_pos hc_vol_pos], by simp [ρ, hc_vol_pos.le],
        by simp [ρ, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), hc_vol_pos.le]⟩,
        fun _ _ _ _ ↦ by simp [ρ, mul_nonneg hc_vol_pos.le (norm_nonneg _)]⟩⟩
  have hprob : MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) :=
    isProbabilityMeasure_densityMeasure hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
      (hρ.integrableOn hΩ) (by
        simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hvol_pos.ne')
  let η : ℝ → ℝ := fun t ↦ if t < 0 then 0 else max 0 (2 - t)
  have hη : IsAdmissibleKernel η := isAdmissibleKernel_tent
  let ℓ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hℓ : LipschitzOnWith (1 : ℝ≥0) ℓ Ω :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [ℓ, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] using
        PiLp.norm_apply_le (x - y) 0).lipschitzOnWith
  refine ⟨Ω, ρ, η, hη, ℓ, 1, hΩ, hρ, hprob, hℓ, ?_⟩
  intro C₀ _ ε₀ hε₀ C hC c hc _
  let ε : ℝ := min (ε₀ / 2) (1 / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le_8 : ε ≤ 1 / 8 := min_le_right _ _
  let β : ℝ := ε ^ 2
  have hβ_pos : 0 < β := sq_pos_of_pos hε_pos
  have hβ_le_half : β ≤ 1 / 2 := by dsimp [β]; nlinarith
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, by linarith⟩
  have hsqrtβ : Real.sqrt β = ε := Real.sqrt_sq hε_pos.le
  have hrat : Real.sqrt β / ε = 1 := by rw [hsqrtβ, div_self hε_pos.ne']
  let r : ℝ := min ((c / 2) * Real.sqrt β * ε) (ε / 8)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_max : r < c * Real.sqrt β * ε :=
    (min_le_left _ _).trans_lt (by rw [hsqrtβ]; nlinarith [sq_pos_of_pos hε_pos])
  have hr_le_8 : r ≤ ε / 8 := min_le_right _ _
  let Ω' : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let μ := densityMeasure Ω ρ
  let B₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (ε / 4)
  let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (ε / 2)
  let p₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-ε / 2)
  let B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball p₁ (ε / 4)
  let B₂ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball p₂ (ε / 4)
  have hB₀_sub : B₀ ⊆ Ω := Metric.ball_subset_ball (by linarith)
  have hB₁_sub : B₁ ⊆ Ω := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    have hp1 : dist p₁ 0 = ε / 2 := by
      rw [dist_zero_right, show p₁ = EuclideanSpace.single 0 (ε / 2) from rfl,
        PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    exact (dist_triangle y p₁ 0).trans_lt (by linarith)
  have hB₂_sub : B₂ ⊆ Ω := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    have hp2 : dist p₂ 0 = ε / 2 := by
      rw [dist_zero_right, show p₂ = EuclideanSpace.single 0 (-ε / 2) from rfl,
        PiLp.norm_single, Real.norm_eq_abs,
        show -ε / 2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    exact (dist_triangle y p₂ 0).trans_lt (by linarith)
  have hμ_ball : ∀ x₀ : EuclideanSpace ℝ (Fin 3), Metric.ball x₀ (ε / 4) ⊆ Ω →
      0 < μ.real (Metric.ball x₀ (ε / 4)) := fun x₀ hsub ↦ by
    rw [measureReal_densityMeasure_eq_integral hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
      (hρ.integrableOn hΩ), Set.inter_eq_left.mpr hsub]
    simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
    have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        (Metric.ball x₀ (ε / 4)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by positivity)).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    exact mul_pos hball_pos hc_vol_pos
  have hp_box_pos : 0 <
      μ.real B₀ * (1 - β) * (μ.real B₁ * β) * (μ.real B₂ * β) := by
    have h0 := hμ_ball 0 hB₀_sub
    have h1 := hμ_ball p₁ hB₁_sub
    have h2 := hμ_ball p₂ hB₂_sub
    have h1β : 0 < 1 - β := by linarith
    positivity
  obtain ⟨N, hN3, hN_small⟩ := exists_nat_mul_exp_lt hC (show 0 < c * β * ε ^ 3 by positivity)
    hp_box_pos
  have : NeZero N := ⟨by omega⟩
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have : IsProbabilityMeasure (bernoulliMeasure β) := isProbabilityMeasure_bernoulliMeasure hβ_Icc
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
  have hi02 : i₀ ≠ i₂ := by intro h; simp [i₀, i₂] at h
  have hi12 : i₁ ≠ i₂ := by intro h; simp [i₁, i₂] at h
  let S : Fin N → Set (EuclideanSpace ℝ (Fin 3) × Bool) := fun i ↦
    if i = i₀ then B₀ ×ˢ {false}
    else if i = i₁ then B₁ ×ˢ {true}
    else if i = i₂ then B₂ ×ˢ {true}
    else Set.univ
  let E_box : Set (SampleSpace 3 N) := Set.univ.pi S
  have hE_box_meas : MeasurableSet E_box := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    dsimp only [S]
    split_ifs
    · exact measurableSet_ball.prod MeasurableSet.of_discrete
    · exact measurableSet_ball.prod MeasurableSet.of_discrete
    · exact measurableSet_ball.prod MeasurableSet.of_discrete
    · exact MeasurableSet.univ
  have hE_box_val : (sampleMeasure μ β N).real E_box =
      μ.real B₀ * (1 - β) * (μ.real B₁ * β) * (μ.real B₂ * β) := by
    rw [measureReal_def, sampleMeasure_def, Measure.pi_pi]
    have hprod_eq :
        ∏ i : Fin N, (μ.prod (bernoulliMeasure β)) (S i) =
          (μ.prod (bernoulliMeasure β)) (S i₀) *
          ((μ.prod (bernoulliMeasure β)) (S i₁) *
           (μ.prod (bernoulliMeasure β)) (S i₂)) := by
      have hsub3 : ({i₀, i₁, i₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub3 (fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [S, hj.1, hj.2.1, hj.2.2])]
      rw [Finset.prod_insert (by simp [hi01, hi02]), Finset.prod_insert (by simp [hi12]),
        Finset.prod_singleton]
    rw [hprod_eq]
    have hS0 : (μ.prod (bernoulliMeasure β)) (S i₀) = μ B₀ * ENNReal.ofReal (1 - β) := by
      simp [S, Measure.prod_prod]
    have hS1 : (μ.prod (bernoulliMeasure β)) (S i₁) = μ B₁ * ENNReal.ofReal β := by
      simp [S, hi01.symm, Measure.prod_prod]
    have hS2 : (μ.prod (bernoulliMeasure β)) (S i₂) = μ B₂ * ENNReal.ofReal β := by
      simp [S, hi02.symm, hi12.symm, Measure.prod_prod]
    rw [hS0, hS1, hS2]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ_Icc.2),
      ENNReal.toReal_ofReal hβ_Icc.1, measureReal_def]
    ring
  have hbox_facts : ∀ ω ∈ E_box,
      (0 : Fin N) ∉ sampleLabels ω ∧ samplePoints ω 0 ∈ B₀ ∧
      i₁ ∈ sampleLabels ω ∧ samplePoints ω i₁ ∈ B₁ ∧
      i₂ ∈ sampleLabels ω ∧ samplePoints ω i₂ ∈ B₂ ∧
      samplePoints ω i₁ ≠ samplePoints ω 0 ∧ samplePoints ω i₂ ≠ samplePoints ω 0 ∧
      dist (samplePoints ω 0) (samplePoints ω i₁) < ε ∧
      dist (samplePoints ω 0) (samplePoints ω i₂) < ε ∧
      samplePoints ω i₁ 0 ≠ samplePoints ω i₂ 0 := by
    intro ω hω
    have h0 := hω i₀ (Set.mem_univ i₀); simp only [S, ↓reduceIte, Set.mem_prod,
      Set.mem_singleton_iff] at h0
    have h1 := hω i₁ (Set.mem_univ i₁); simp only [S, hi01.symm, ↓reduceIte, Set.mem_prod,
      Set.mem_singleton_iff] at h1
    have h2 := hω i₂ (Set.mem_univ i₂); simp only [S, hi02.symm, hi12.symm, ↓reduceIte,
      Set.mem_prod, Set.mem_singleton_iff] at h2
    have hx0_coord : |samplePoints ω 0 0| < ε / 4 := by
      have hle := PiLp.norm_apply_le (samplePoints ω 0) 0
      have hlt : ‖samplePoints ω 0‖ < ε / 4 := by
        simpa [B₀, Metric.mem_ball, dist_zero_right, samplePoints_apply, i₀] using h0.1
      exact hle.trans_lt hlt
    have hx1_coord : ε / 4 < samplePoints ω i₁ 0 := by
      have hlt : ‖samplePoints ω i₁ - p₁‖ < ε / 4 := by
        simpa [B₁, Metric.mem_ball, dist_eq_norm, samplePoints_apply] using h1.1
      have hle := PiLp.norm_apply_le (samplePoints ω i₁ - p₁) 0
      have hp10 : p₁ 0 = ε / 2 := by simp [p₁]
      have habs : |samplePoints ω i₁ 0 - ε / 2| < ε / 4 := by
        simpa [PiLp.sub_apply, hp10] using hle.trans_lt hlt
      linarith [(abs_lt.mp habs).1]
    have hx2_coord : samplePoints ω i₂ 0 < -(ε / 4) := by
      have hlt : ‖samplePoints ω i₂ - p₂‖ < ε / 4 := by
        simpa [B₂, Metric.mem_ball, dist_eq_norm, samplePoints_apply] using h2.1
      have hle := PiLp.norm_apply_le (samplePoints ω i₂ - p₂) 0
      have hp20 : p₂ 0 = -(ε / 2) := by simp [p₂]; ring
      have habs : |samplePoints ω i₂ 0 - (-(ε / 2))| < ε / 4 := by
        simpa [PiLp.sub_apply, hp20] using hle.trans_lt hlt
      linarith [(abs_lt.mp habs).2]
    have hdist01 : dist (samplePoints ω 0) (samplePoints ω i₁) < ε := by
      have h0d : dist (samplePoints ω 0) 0 < ε / 4 := by
        simpa [B₀, Metric.mem_ball, samplePoints_apply, i₀] using h0.1
      have hp1d : dist 0 p₁ = ε / 2 := by
        rw [dist_zero_left, show p₁ = EuclideanSpace.single 0 (ε / 2) from rfl,
          PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      have h1d : dist p₁ (samplePoints ω i₁) < ε / 4 := by
        rw [dist_comm]; simpa [B₁, Metric.mem_ball, samplePoints_apply] using h1.1
      calc dist (samplePoints ω 0) (samplePoints ω i₁)
          ≤ dist (samplePoints ω 0) 0 + dist 0 (samplePoints ω i₁) := dist_triangle _ _ _
        _ ≤ dist (samplePoints ω 0) 0 + (dist 0 p₁ + dist p₁ (samplePoints ω i₁)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ < ε / 4 + (ε / 2 + ε / 4) := by linarith
        _ = ε := by ring
    have hdist02 : dist (samplePoints ω 0) (samplePoints ω i₂) < ε := by
      have h0d : dist (samplePoints ω 0) 0 < ε / 4 := by
        simpa [B₀, Metric.mem_ball, samplePoints_apply, i₀] using h0.1
      have hp2d : dist 0 p₂ = ε / 2 := by
        rw [dist_zero_left, show p₂ = EuclideanSpace.single 0 (-ε / 2) from rfl,
          PiLp.norm_single, Real.norm_eq_abs,
          show -ε / 2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      have h2d : dist p₂ (samplePoints ω i₂) < ε / 4 := by
        rw [dist_comm]; simpa [B₂, Metric.mem_ball, samplePoints_apply] using h2.1
      calc dist (samplePoints ω 0) (samplePoints ω i₂)
          ≤ dist (samplePoints ω 0) 0 + dist 0 (samplePoints ω i₂) := dist_triangle _ _ _
        _ ≤ dist (samplePoints ω 0) 0 + (dist 0 p₂ + dist p₂ (samplePoints ω i₂)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ < ε / 4 + (ε / 2 + ε / 4) := by linarith
        _ = ε := by ring
    refine ⟨by simp [mem_sampleLabels, show (0 : Fin N) = i₀ from rfl, h0.2], h0.1,
      by simp [mem_sampleLabels, h1.2], h1.1, by simp [mem_sampleLabels, h2.2], h2.1,
      fun heq ↦ by
        have h0e := congrFun (congrArg WithLp.ofLp heq) 0; linarith [(abs_lt.mp hx0_coord).2],
      fun heq ↦ by
        have h0e := congrFun (congrArg WithLp.ofLp heq) 0; linarith [(abs_lt.mp hx0_coord).1],
      hdist01, hdist02, by linarith⟩
  have hdisj_prob : ∀ E : Set (SampleSpace 3 N), Disjoint E E_box →
      (sampleMeasure μ β N).real E < 1 - C * N * Real.exp (-c * N * β * ε ^ 3) := by
    intro E hdisj
    have hle_compl : (sampleMeasure μ β N).real E ≤ (sampleMeasure μ β N).real E_boxᶜ :=
      measureReal_mono hdisj.subset_compl_right (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub hE_box_meas, hE_box_val] at hle_compl
    have hexp_eq : -c * (N : ℝ) * β * ε ^ 3 = -(c * β * ε ^ 3) * (N : ℝ) := by ring
    rw [hexp_eq]; linarith [hN_small]
  refine ⟨N, ε, β, r, ⟨hε_pos, hε_lt_ε₀⟩, Ω', ⟨le_rfl, by linarith⟩, ⟨hr_pos, hr_lt_max⟩, ?_, ?_,
    ?_⟩
  · intro x hx
    rw [hrat, Real.log_one, mul_zero]
    exact ⟨Metric.ball_subset_ball (by norm_num) hx, Metric.infDist_nonneg⟩
  · refine hdisj_prob _ (Set.disjoint_left.mpr fun ω hωE hωBox ↦ ?_)
    rw [hrat, Real.log_one, mul_zero] at hωE
    obtain ⟨h0nZ, hx0, h1Z, _, h2Z, _, h1ne, h2ne, h01, h02, h12ne⟩ := hbox_facts ω hωBox
    have hfixed : ∀ xHat : Fin N → EuclideanSpace ℝ (Fin 3),
        (∀ j, dist (samplePoints ω j) (xHat j) < r) →
        ∀ j : Fin N, samplePoints ω j ∈ Ω' →
          laplaceRegression hη hε_pos (samplePoints ω) (sampleLabels ω)
            (fun m ↦ samplePoints ω m 0) j =
          laplaceRegression hη hε_pos xHat (sampleLabels ω) (fun m ↦ samplePoints ω m 0) j := by
      intro xHat hdist j hj
      let m : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun k ↦ dist (samplePoints ω k) (xHat k))
      have hm_lt : m < r := (Finset.sup'_lt_iff _).mpr fun k _ ↦ hdist k
      have hm_nn : 0 ≤ m := dist_nonneg.trans
        (Finset.le_sup' (fun k ↦ dist (samplePoints ω k) (xHat k)) (Finset.mem_univ 0))
      let r' : ℝ≥0∞ := ENNReal.ofReal ((m + r) / 2)
      have hr'0 : 0 < r' := ENNReal.ofReal_pos.mpr (by linarith)
      have hr'lt : r' < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
      have hdist' : ∀ k, ENNReal.ofReal (dist (samplePoints ω k) (xHat k)) < r' := fun k ↦ by
        have hk_le : dist (samplePoints ω k) (xHat k) ≤ m :=
          Finset.le_sup' (fun k ↦ dist (samplePoints ω k) (xHat k)) (Finset.mem_univ k)
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (by linarith)
      have hzero := le_robustnessRadius_iff.mp hωE r' hr'0 hr'lt xHat hdist' j hj
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
    have hu := isLaplaceRegression_laplaceRegression hη hε_pos (samplePoints ω) (sampleLabels ω)
      (fun m ↦ samplePoints ω m 0)
    have h1 := tent_laplacian_eq_of_update_fixed hε_pos hε_le_8 hr_pos hr_le_8 h0nZ hx0 h1Z h1ne h01
      hu hfixed
    have h2 := tent_laplacian_eq_of_update_fixed hε_pos hε_le_8 hr_pos hr_le_8 h0nZ hx0 h2Z h2ne h02
      hu hfixed
    exact h12ne (h1.symm.trans h2)
  · refine hdisj_prob _ (Set.disjoint_left.mpr fun ω hωE hωBox ↦ ?_)
    rw [hrat, Real.log_one, mul_zero] at hωE
    obtain ⟨h0nZ, hx0, h1Z, _, h2Z, _, h1ne, h2ne, h01, h02, h12ne⟩ := hbox_facts ω hωBox
    have hfixed : ∀ xHat : Fin N → EuclideanSpace ℝ (Fin 3),
        (∀ j, dist (samplePoints ω j) (xHat j) < r) →
        ∀ j : Fin N, samplePoints ω j ∈ Ω' →
          laplaceRegression hη hε_pos (samplePoints ω) (sampleLabels ω)
            (fun m ↦ samplePoints ω m 0) j =
          laplaceRegression hη hε_pos xHat (sampleLabels ω) (fun m ↦ samplePoints ω m 0) j := by
      intro xHat hdist j hj
      have hself : laplaceRegression hη hε_pos (samplePoints ω) (sampleLabels ω)
          (fun m ↦ samplePoints ω m 0) j = samplePoints ω j 0 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp
          (hωE (samplePoints ω) (fun k ↦ by rw [dist_self]; exact hr_pos.le) j hj))
      have hpert : laplaceRegression hη hε_pos xHat (sampleLabels ω)
          (fun m ↦ samplePoints ω m 0) j = samplePoints ω j 0 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (hωE xHat (fun k ↦ (hdist k).le) j hj))
      exact hself.trans hpert.symm
    have hu := isLaplaceRegression_laplaceRegression hη hε_pos (samplePoints ω) (sampleLabels ω)
      (fun m ↦ samplePoints ω m 0)
    have h1 := tent_laplacian_eq_of_update_fixed hε_pos hε_le_8 hr_pos hr_le_8 h0nZ hx0 h1Z h1ne h01
      hu hfixed
    have h2 := tent_laplacian_eq_of_update_fixed hε_pos hε_le_8 hr_pos hr_le_8 h0nZ hx0 h2Z h2ne h02
      hu hfixed
    exact h12ne (h1.symm.trans h2)

end BoundaryCounterexample

/-! ### 3. Joint Non-Degenerate Intended-Domain Witness -/

section IntendedDomainWitness

private lemma ball_half_subset_interiorRegion_unitBall {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆
      interiorRegion (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) τ := by
  intro x hx
  refine ⟨Metric.ball_subset_ball (by norm_num) hx, ?_⟩
  have hne : (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, PiLp.norm_single, norm_one]
  refine hτ.trans ((Metric.le_infDist hne).mpr fun y hy ↦ ?_)
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, Metric.mem_sphere] at hy
  rw [Metric.mem_ball] at hx
  have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
  rw [dist_comm y x] at htri
  linarith

private lemma mul_one_add_log_inv_le_three_sqrt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (1 + Real.log (1 / ε)) ≤ 3 * Real.sqrt ε := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hlog : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
    have hsq : 1 / ε = (1 / Real.sqrt ε) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hε0.le]
    rw [hsq, Real.log_pow, Nat.cast_ofNat]
    have hle := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)
    have h2 : 2 * (1 / Real.sqrt ε) = 2 / Real.sqrt ε := by ring
    linarith
  have hmul : ε * (1 + Real.log (1 / ε)) ≤ ε + 2 * Real.sqrt ε := by
    have h1 : ε * (1 + Real.log (1 / ε)) ≤ ε * (1 + 2 / Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    have h2 : ε * (1 + 2 / Real.sqrt ε) = ε + 2 * Real.sqrt ε := by
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      field_simp [hsqrt_pos.ne']
      nlinarith
    linarith
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
    have hsqrt_le : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
    nlinarith
  linarith

/-- Joint non-degenerate intended-domain witness on the unit ball $B(0, 1) \subset \mathbb{R}^3$
with uniform probability density $\rho$, Lipschitz tent kernel $\eta$, linear label function
$\ell(x) = x_0$, and margin constant $A = 8$: all hypotheses of
`theorem_Setting_Robust_RobRadCorDat`, `theorem_MainRes_LargeDataLimit`, and
`corollary_MainRes_LapClass` hold simultaneously, and there exist concrete semi-supervised
parameters $(N, \varepsilon, \beta, r)$ with $\beta \in (\varepsilon^2, 1)$ (specifically
$\beta = 1/2$) and nonempty interior set $\Omega' = B(0, 1/2)$ with certified robustness,
large-data accuracy, and binary classifier robustness each holding with probability strictly
greater than $1/2$ on a nonempty region $\Omega_\delta$ of probability mass $> 1/2$. -/
theorem exists_joint_intended_domain_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (η : ℝ → ℝ) (hη : IsAdmissibleKernel η) (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (L : ℝ≥0) (A : ℝ),
      IsAdmissibleDomain Ω ∧ IsAdmissibleDensity Ω ρ ∧
        MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) ∧
        LipschitzOnWith L ℓ Ω ∧ 0 < A ∧
        (∀ ξ > 0, (1 / ξ) * MeasureTheory.volume.real
          {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ} ≤ A) ∧
        ∃ (N : ℕ) (ε β r : ℝ) (hε : 0 < ε) (Ω' Ω_δ : Set (EuclideanSpace ℝ (Fin 3)))
          (δ_r δ_a : ℝ),
          0 < N ∧ β ∈ Set.Icc (ε ^ 2) 1 ∧ 0 < β ∧ β < 1 ∧ 0 < r ∧ 0 < δ_r ∧ 0 < δ_a ∧
            Ω'.Nonempty ∧ Ω' ⊆ Ω ∧ Ω_δ.Nonempty ∧ Ω_δ ⊆ Ω ∧
            (densityMeasure Ω ρ).real (Ω \ Ω_δ) < 1 / 2 ∧
            1 / 2 < (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ENNReal.ofReal r ≤ robustnessRadius Ω'
                (fun x' Z' y' ↦ laplaceRegression hη hε x' Z' y')
                (samplePoints ω) (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) δ_r} ∧
            1 / 2 < (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin 3),
                (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
                ∀ i : Fin N, samplePoints ω i ∈ Ω' →
                  |laplaceRegression hη hε xHat (sampleLabels ω)
                      (fun j ↦ ℓ (samplePoints ω j)) i - ℓ (samplePoints ω i)| ≤ δ_a} ∧
            1 / 2 < (sampleMeasure (densityMeasure Ω ρ) β N).real
              {ω | ENNReal.ofReal r ≤ robustnessRadius Ω_δ
                (fun x' Z' y' ↦ glClassifier (laplaceRegression hη hε x' Z' y'))
                (samplePoints ω) (sampleLabels ω) (fun j ↦ ℓ (samplePoints ω j)) 0} := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hΩ : IsAdmissibleDomain Ω := isAdmissibleDomain_ball3 0 zero_lt_one
  have hvol_pos : 0 < MeasureTheory.volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty).ne'
      hΩ.volume_lt_top.ne
  let c_vol : ℝ := (MeasureTheory.volume.real Ω)⁻¹
  have hc_vol_pos : 0 < c_vol := inv_pos.mpr hvol_pos
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ c_vol
  have hρ : IsAdmissibleDensity Ω ρ := by
    refine ⟨contDiffOn_const, ⟨c_vol, hc_vol_pos, fun _ _ ↦ le_rfl⟩,
      ⟨c_vol, fun _ _ ↦ ⟨by simp [ρ, abs_of_pos hc_vol_pos], by simp [ρ, hc_vol_pos.le],
        by simp [ρ, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), hc_vol_pos.le]⟩,
        fun _ _ _ _ ↦ by simp [ρ, mul_nonneg hc_vol_pos.le (norm_nonneg _)]⟩⟩
  have hprob : MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) :=
    isProbabilityMeasure_densityMeasure hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
      (hρ.integrableOn hΩ) (by
        simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hvol_pos.ne')
  let η : ℝ → ℝ := fun t ↦ if t < 0 then 0 else max 0 (2 - t)
  have hη : IsAdmissibleKernel η := isAdmissibleKernel_tent
  let ℓ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hℓ : LipschitzOnWith (1 : ℝ≥0) ℓ Ω :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [ℓ, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] using
        PiLp.norm_apply_le (x - y) 0).lipschitzOnWith
  have hstrip : ∀ ξ > 0, (1 / ξ) * MeasureTheory.volume.real
      {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ} ≤ (8 : ℝ) := by
    intro ξ hξ
    let I : Fin 3 → Set ℝ := ![Set.Icc (1 / 2 - ξ) (1 / 2 + ξ), Set.Icc (-1) 1, Set.Icc (-1) 1]
    let box : Set (Fin 3 → ℝ) := Set.univ.pi I
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun k ↦ by
      fin_cases k <;> exact measurableSet_Icc
    have hsub : {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ} ⊆
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' box := by
      intro x ⟨hxΩ, hx1, hx2⟩ k _
      have hcoord : |x k| < 1 :=
        (PiLp.norm_apply_le x k).trans_lt (by simpa [Ω, Metric.mem_ball, dist_zero_right] using hxΩ)
      have habs := abs_lt.mp hcoord
      fin_cases k
      · exact ⟨hx1, hx2⟩
      · exact ⟨habs.1.le, habs.2.le⟩
      · exact ⟨habs.1.le, habs.2.le⟩
    have hvol_box : MeasureTheory.volume box = ENNReal.ofReal (8 * ξ) := by
      change MeasureTheory.volume (Set.univ.pi I) = ENNReal.ofReal (8 * ξ)
      rw [volume_pi_pi, Fin.prod_univ_three]
      simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.volume_Icc]
      rw [show (1 / 2 + ξ) - (1 / 2 - ξ) = 2 * ξ by ring, show (1 : ℝ) - (-1) = 2 by ring,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hvol_pre : MeasureTheory.volume
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' box) =
          ENNReal.ofReal (8 * ξ) := by
      rw [(PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage hbox_meas.nullMeasurableSet,
        hvol_box]
    have hvol_le : MeasureTheory.volume.real {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ} ≤
        8 * ξ := by
      have hle := measureReal_mono hsub (by rw [hvol_pre]; exact ENNReal.ofReal_ne_top)
      refine hle.trans_eq ?_
      rw [measureReal_def, hvol_pre, ENNReal.toReal_ofReal (by positivity)]
    calc (1 / ξ) * MeasureTheory.volume.real {x ∈ Ω | 1 / 2 - ξ ≤ ℓ x ∧ ℓ x ≤ 1 / 2 + ξ}
        ≤ (1 / ξ) * (8 * ξ) := mul_le_mul_of_nonneg_left hvol_le (by positivity)
      _ = 8 := by field_simp [hξ.ne']
  obtain ⟨C₀₁, hC₀₁, ε₀₁, hε₀₁, C₁, hC₁, c₁, hc₁, _, hrob⟩ :=
    theorem_Setting_Robust_RobRadCorDat hΩ hρ hη hℓ
  obtain ⟨C₀₂, hC₀₂, ε₀₂, hε₀₂, C₂, hC₂, c₂, hc₂, _, hacc⟩ :=
    theorem_MainRes_LargeDataLimit hΩ hρ hη hℓ
  obtain ⟨ε₀₃, hε₀₃, C₃, hC₃, c₃, hc₃, _, hcls⟩ :=
    corollary_MainRes_LapClass hΩ hρ hη hℓ (by norm_num : (0 : ℝ) < 8) hstrip
  let M : ℝ := max (max C₀₁ C₀₂) (max (C₃ ^ 2) 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  let ε_lim : ℝ := min ε₀₁ (min ε₀₂ ε₀₃)
  have hε_lim_pos : 0 < ε_lim := lt_min hε₀₁ (lt_min hε₀₂ hε₀₃)
  let ε : ℝ := min (ε_lim / 2) (min (1 / 2) ((1 / (24 * M)) ^ 2))
  have hε_pos : 0 < ε := lt_min (half_pos hε_lim_pos) (lt_min (by norm_num) (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := hε_le_half.trans (by norm_num)
  have hε_lt_lim : ε < ε_lim := (min_le_left _ _).trans_lt (half_lt_self hε_lim_pos)
  have hε₁ : ε ∈ Set.Ioo (0 : ℝ) ε₀₁ := ⟨hε_pos, hε_lt_lim.trans_le (min_le_left _ _)⟩
  have hε₂ : ε ∈ Set.Ioo (0 : ℝ) ε₀₂ :=
    ⟨hε_pos, hε_lt_lim.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε₃ : ε ∈ Set.Ioo (0 : ℝ) ε₀₃ :=
    ⟨hε_pos, hε_lt_lim.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsqrtε_le : Real.sqrt ε ≤ 1 / (24 * M) := by
    have hle : ε ≤ (1 / (24 * M)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc Real.sqrt ε ≤ Real.sqrt ((1 / (24 * M)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 / (24 * M) := Real.sqrt_sq (by positivity)
  let β : ℝ := 1 / 2
  have hβ_pos : 0 < β := by norm_num
  have hβ_lt_one : β < 1 := by norm_num
  have hβ : β ∈ Set.Icc (ε ^ 2) 1 := ⟨by dsimp [β]; nlinarith, by norm_num⟩
  have hsqrtβ_lo : (1 / 2 : ℝ) ≤ Real.sqrt β := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by dsimp [β]; norm_num)
  have hsqrtβ_hi : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr (by dsimp [β]; norm_num)
  have hsqrtβ_pos : 0 < Real.sqrt β := by linarith
  let u_scale : ℝ := (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  have hlog_nn : 0 ≤ Real.log (Real.sqrt β / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr (hε_le_half.trans hsqrtβ_lo))
  have hu_scale_pos : 0 < u_scale := by dsimp only [u_scale]; positivity
  have hu_scale_le : M * u_scale ≤ 1 / 4 := by
    have hε_div_le : ε / Real.sqrt β ≤ 2 * ε := by rw [div_le_iff₀ hsqrtβ_pos]; nlinarith
    have hlog_le : Real.log (Real.sqrt β / ε) ≤ Real.log (1 / ε) :=
      Real.log_le_log (div_pos hsqrtβ_pos hε_pos)
        (div_le_div_of_nonneg_right hsqrtβ_hi hε_pos.le)
    have h1 := mul_one_add_log_inv_le_three_sqrt hε_pos hε_le_one
    have hu_le : u_scale ≤ 6 * Real.sqrt ε := by
      calc u_scale ≤ (2 * ε) * (1 + Real.log (1 / ε)) :=
            mul_le_mul hε_div_le (by linarith) (by linarith) (by positivity)
        _ = 2 * (ε * (1 + Real.log (1 / ε))) := by ring
        _ ≤ 2 * (3 * Real.sqrt ε) := by linarith
        _ = 6 * Real.sqrt ε := by ring
    have h2 : M * u_scale ≤ M * (6 * (1 / (24 * M))) :=
      mul_le_mul_of_nonneg_left (hu_le.trans (by linarith)) hM_pos.le
    have h3 : M * (6 * (1 / (24 * M))) = 1 / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  let c_min : ℝ := min c₁ (min c₂ c₃)
  have hc_min_pos : 0 < c_min := lt_min hc₁ (lt_min hc₂ hc₃)
  let r : ℝ := (c_min / 4) * ε
  have hr_pos : 0 < r := by positivity
  have hr_of_le : ∀ ck : ℝ, c_min ≤ ck → r ∈ Set.Ioo (0 : ℝ) (ck * Real.sqrt β * ε) := by
    intro ck hck
    refine ⟨hr_pos, ?_⟩
    have hcb : c_min / 4 < ck * Real.sqrt β := by nlinarith
    exact mul_lt_mul_of_pos_right hcb hε_pos
  have hr₁ : r ∈ Set.Ioo (0 : ℝ) (c₁ * Real.sqrt β * ε) := hr_of_le c₁ (min_le_left _ _)
  have hr₂ : r ∈ Set.Ioo (0 : ℝ) (c₂ * Real.sqrt β * ε) :=
    hr_of_le c₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hr₃ : r ∈ Set.Ioo (0 : ℝ) (c₃ * Real.sqrt β * ε) :=
    hr_of_le c₃ ((min_le_right _ _).trans (min_le_right _ _))
  let C_max : ℝ := max C₁ (max C₂ C₃)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  obtain ⟨N, hN3, hN_small⟩ := exists_nat_mul_exp_lt hC_max_pos
    (show 0 < c_min * β * ε ^ 3 by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  have htail_lt : ∀ Ck ck : ℝ, Ck ≤ C_max → c_min ≤ ck →
      Ck * (N : ℝ) * Real.exp (-ck * (N : ℝ) * β * ε ^ 3) < 1 / 2 := by
    intro Ck ck hCk hck
    have hexp_le : Real.exp (-ck * (N : ℝ) * β * ε ^ 3) ≤
        Real.exp (-(c_min * β * ε ^ 3) * (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ (N : ℝ) * β * ε ^ 3 := by positivity
      nlinarith
    calc Ck * (N : ℝ) * Real.exp (-ck * (N : ℝ) * β * ε ^ 3)
        ≤ C_max * (N : ℝ) * Real.exp (-(c_min * β * ε ^ 3) * (N : ℝ)) := by
          have h1 : Ck * (N : ℝ) ≤ C_max * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hCk (Nat.cast_nonneg N)
          exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ < 1 / 2 := hN_small
  let Ω' : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 2)
  have hτ₁_le : (C₀₁ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) ≤ 1 / 2 := by
    rw [show (C₀₁ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) = C₀₁ * u_scale by
      dsimp only [u_scale]; ring]
    have hle : C₀₁ ≤ M := (le_max_left C₀₁ C₀₂).trans (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hle hu_scale_pos.le]
  have hτ₂_le : (C₀₂ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) ≤ 1 / 2 := by
    rw [show (C₀₂ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) = C₀₂ * u_scale by
      dsimp only [u_scale]; ring]
    have hle : C₀₂ ≤ M := (le_max_right C₀₁ C₀₂).trans (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hle hu_scale_pos.le]
  have hprob_rob := hrob N hε₁ hβ hr₁ Ω' (ball_half_subset_interiorRegion_unitBall hτ₁_le)
  have hprob_acc := hacc N hε₂ hβ hr₂ Ω' (ball_half_subset_interiorRegion_unitBall hτ₂_le)
  obtain ⟨Ω_δ, hΩ_δ_sub, hΩ_δ_mass, hprob_cls⟩ := hcls N hε₃ hβ hr₃
  have hmass_lt : (densityMeasure Ω ρ).real (Ω \ Ω_δ) < 1 / 2 := by
    have hδ₃_eq : C₃ * ((C₃ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) =
        C₃ ^ 2 * u_scale := by dsimp only [u_scale]; ring
    have hC3_le : C₃ ^ 2 ≤ M := (le_max_left (C₃ ^ 2) 1).trans (le_max_right _ _)
    have hle : C₃ ^ 2 * u_scale ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hC3_le hu_scale_pos.le).trans hu_scale_le
    rw [hδ₃_eq] at hΩ_δ_mass
    linarith
  have hΩ_δ_ne : Ω_δ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.sdiff_empty] at hmass_lt
    have hfull : (densityMeasure Ω ρ).real Ω = 1 := by
      rw [measureReal_densityMeasure_eq_integral hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
        (hρ.integrableOn hΩ), Set.inter_self]
      simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
      exact mul_inv_cancel₀ hvol_pos.ne'
    linarith
  let δ_r := (C₁ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let δ_a := (C₂ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  have hδr_pos : 0 < δ_r := by
    rw [show δ_r = C₁ * u_scale by dsimp only [δ_r, u_scale]; ring]; positivity
  have hδa_pos : 0 < δ_a := by
    rw [show δ_a = C₂ * u_scale by dsimp only [δ_a, u_scale]; ring]; positivity
  refine ⟨Ω, ρ, η, hη, ℓ, 1, 8, hΩ, hρ, hprob, hℓ, by norm_num, hstrip,
    N, ε, β, r, hε_pos, Ω', Ω_δ, δ_r, δ_a, by omega, hβ, hβ_pos, hβ_lt_one, hr_pos,
    hδr_pos, hδa_pos, ⟨0, Metric.mem_ball_self (by norm_num)⟩,
    Metric.ball_subset_ball (by norm_num), hΩ_δ_ne, hΩ_δ_sub, hmass_lt, ?_, ?_, ?_⟩
  · have ht := htail_lt C₁ c₁ (le_max_left _ _) (min_le_left _ _)
    linarith
  · have ht := htail_lt C₂ c₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have ht := htail_lt C₃ c₃ ((le_max_right _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith

end IntendedDomainWitness

end Papers.arxiv_2104_10837
