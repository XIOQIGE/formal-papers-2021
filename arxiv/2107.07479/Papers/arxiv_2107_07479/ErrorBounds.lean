module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.MultiplierProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Primal-Dual Neighborhood Error Bounds for `E_1` and `E_0`

Local primal-dual linear error bounds for the nonlinear programming error estimators $E_1$ and
$E_0$ of Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under standard Lean axioms.

## Main declarations

- **Local primal-dual error bound for `E_1`** (`NLProblem.exists_error1_bound_nhds`): around any
  $C^2$ KKT point `(xStar, lamStar, μStar)` satisfying `P.HasSOSC xStar lamStar μStar`, there exist
  a primal-dual neighborhood `N ∈ 𝓝 (xStar, lamStar, μStar)` and a constant `c > 0` such that
  `‖x - xStar‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * P.error1 x λ μ` for all `(x, λ, μ) ∈ N`, where
  `(λ̂, μ̂)` is the Euclidean projection onto `P.kktMultipliers xStar`.
- **Local primal-dual error bound for `E_0` on `domainD0`** (`NLProblem.exists_error0_bound_nhds`):
  under the same hypotheses, on the restriction of `N` to `P.domainD0`,
  `‖x - xStar‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * P.error0 x λ μ`.

## Source correspondence

- `\label{thm:E1-error-bound}`: `NLProblem.exists_error1_bound_nhds`.
- `\label{cor:E0-error-bound}`: `NLProblem.exists_error0_bound_nhds`.

## Mathematical clarifications

- In `\label{thm:E1-error-bound}` and `\label{cor:E0-error-bound}`, the neighborhood $\mathcal{N}$
  is formulated as a primal-dual neighborhood in $\mathcal{N}(x^*, \lambda^*, \mu^*)$ rather than
  a purely primal neighborhood of $x^*$ with unrestricted dual multipliers (whose failure for
  unbounded multipliers is witnessed in `MultiplierProjection.lean`).
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

section PrimalDualErrorBounds

variable {n ℓ m : ℕ}

private lemma NLProblem.primal_error1_bound_nhds (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hkkt : P.IsKKT xStar lamStar μStar) (hsosc : P.HasSOSC xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∃ C₂ > 0,
      ∀ p ∈ N, ‖p.1 - xStar‖ ≤ C₂ * P.error1 p.1 p.2.1 p.2.2 := by
  classical
  have hfd : DifferentiableAt ℝ P.f xStar := hf.differentiableAt (by norm_num)
  have hhd : DifferentiableAt ℝ P.h xStar := hh.differentiableAt (by norm_num)
  have hkkt_parts := (P.isKKT_iff xStar lamStar μStar).1 hkkt
  have hfeas_h : P.h xStar = 0 := hkkt_parts.2.1
  have hfeas_r : ∀ j, P.r xStar j ≤ 0 := (P.mem_omega_iff).1 hkkt_parts.2.2.1
  have hfeas_cs : ∀ j, P.r xStar j * μStar j = 0 := hkkt_parts.2.2.2.2
  have hr_sub (z : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
      P.r z j - P.r xStar j = ⟪P.row j, z - xStar⟫_ℝ := by
    rw [P.r_apply_eq_inner, P.r_apply_eq_inner, inner_sub_right]
    ring
  obtain ⟨N₀, hN₀, C₁, hC₁_pos, hC₁⟩ := P.hoffman_kktMultipliers_bound hf hh hkkt
  by_contra hnot
  push Not at hnot
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
    N₀ ∩ {p | DifferentiableAt ℝ P.f p.1 ∧ DifferentiableAt ℝ P.h p.1}
  have hK_nhd : K ∈ 𝓝 (xStar, lamStar, μStar) := by
    have hfst : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
          EuclideanSpace ℝ (Fin m) ↦ p.1) (xStar, lamStar, μStar) := continuousAt_fst
    refine Filter.inter_mem hN₀ (Filter.Eventually.and ?_ ?_)
    · exact hfst.eventually
        ((hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
    · exact hfst.eventually
        ((hh.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  have hseq : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m),
      dist p (xStar, lamStar, μStar) < 1 / (k + 1 : ℝ) ∧ p ∈ K ∧
      ((k : ℝ) + 1) * P.error1 p.1 p.2.1 p.2.2 < ‖p.1 - xStar‖ := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    have hr_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.2 hk_pos
    have hex := hnot (Metric.ball (xStar, lamStar, μStar) (1 / ((k : ℝ) + 1)) ∩ K)
      (Filter.inter_mem (Metric.ball_mem_nhds _ hr_pos) hK_nhd) ((k : ℝ) + 1) hk_pos
    obtain ⟨p, ⟨hpball, hpK⟩, hlt⟩ := hex
    exact ⟨p, Metric.mem_ball.1 hpball, hpK, hlt⟩
  choose p hp_dist hpK hp_lt using hseq
  let x := fun k ↦ (p k).1
  let lam := fun k ↦ (p k).2.1
  let μ := fun k ↦ (p k).2.2
  have hx_ne : ∀ k : ℕ, x k ≠ xStar := fun k h0 ↦ by
    have hlt := hp_lt k
    have hk_nn : 0 ≤ ((k : ℝ) + 1) * P.error1 (x k) (lam k) (μ k) :=
      mul_nonneg (Nat.cast_add_one_pos k).le (P.error1_nonneg _ _ _)
    change ((k : ℝ) + 1) * P.error1 (x k) (lam k) (μ k) < ‖x k - xStar‖ at hlt
    rw [h0] at hlt hk_nn
    rw [sub_self, norm_zero] at hlt
    linarith only [hlt, hk_nn]
  have ht_pos : ∀ k : ℕ, 0 < ‖x k - xStar‖ := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hx_ne k))
  have hp_tend : Tendsto p atTop (𝓝 (xStar, lamStar, μStar)) :=
    tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hp_dist k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_tend : Tendsto x atTop (𝓝 xStar) := continuous_fst.continuousAt.tendsto.comp hp_tend
  have hlam_tend : Tendsto lam atTop (𝓝 lamStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_tend
  have hμ_tend : Tendsto μ atTop (𝓝 μStar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp_tend
  have herr_o : Tendsto (fun k ↦ P.error1 (x k) (lam k) (μ k) / ‖x k - xStar‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (P.error1_nonneg _ _ _) (ht_pos k).le) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
    rw [div_le_div_iff₀ (ht_pos k) hk_pos, one_mul, mul_comm]
    exact (hp_lt k).le
  let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x k - xStar‖⁻¹ • (x k - xStar)
  obtain ⟨w, hw_mem, φ, hφ_mono, hw_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq (x := wSeq) fun k ↦ by
      simp [wSeq, norm_smul, inv_mul_cancel₀ (ht_pos k).ne']
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hw_mem; norm_num at hw_mem
  have hx'_tend : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) :=
    hx_tend.comp hφ_mono.tendsto_atTop
  have hlam'_tend : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 lamStar) :=
    hlam_tend.comp hφ_mono.tendsto_atTop
  have hμ'_tend : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μStar) :=
    hμ_tend.comp hφ_mono.tendsto_atTop
  have herr'_o : Tendsto (fun k ↦ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) /
      ‖x (φ k) - xStar‖) atTop (𝓝 0) :=
    herr_o.comp hφ_mono.tendsto_atTop
  have hne_kkt : (P.kktMultipliers xStar).Nonempty :=
    ⟨(lamStar, μStar), (P.mem_kktMultipliers_iff).2 hkkt⟩
  let proj := fun k ↦ P.projKKTMultipliers hfd hhd hne_kkt (lam k) (μ k)
  let lamHat := fun k ↦ (proj k).1
  let μHat := fun k ↦ (proj k).2
  have hproj_mem : ∀ k, P.IsKKT xStar (lamHat k) (μHat k) := fun k ↦
    (P.mem_kktMultipliers_iff).1 (P.projKKTMultipliers_mem hfd hhd hne_kkt (lam k) (μ k))
  have hhoff_k : ∀ k, ‖lam k - lamHat k‖ + ‖μ k - μHat k‖ ≤
      C₁ * (P.error1 (x k) (lam k) (μ k) + ‖x k - xStar‖) := fun k ↦
    hC₁ (p k) (hpK k).1
  have hgrad_le_e1 : ∀ k, ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ≤
      P.error1 (x k) (lam k) (μ k) := fun k ↦ by
    rw [NLProblem.error1_def]
    have hle : ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 ≤
        ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 + ‖P.h (x k)‖ ^ 2 +
          ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 := by
      have h1 : 0 ≤ ‖P.h (x k)‖ ^ 2 + ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 := by positivity
      linarith
    calc ‖P.lagrangianGradX (x k) (lam k) (μ k)‖
        = Real.sqrt (‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hle
  have hh_le_e1 : ∀ k, ‖P.h (x k)‖ ≤ P.error1 (x k) (lam k) (μ k) := fun k ↦ by
    rw [NLProblem.error1_def]
    have hle : ‖P.h (x k)‖ ^ 2 ≤
        ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 + ‖P.h (x k)‖ ^ 2 +
          ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 := by
      have h1 : 0 ≤ ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 := by positivity
      have h2 : 0 ≤ ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 := by positivity
      linarith
    calc ‖P.h (x k)‖ = Real.sqrt (‖P.h (x k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hle
  have hcm_le_e1 : ∀ k, ‖compMin (-P.r (x k)) (μ k)‖ ≤ P.error1 (x k) (lam k) (μ k) := fun k ↦ by
    rw [NLProblem.error1_def]
    have hle : ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 ≤
        ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 + ‖P.h (x k)‖ ^ 2 +
          ‖compMin (-P.r (x k)) (μ k)‖ ^ 2 := by
      have h1 : 0 ≤ ‖P.lagrangianGradX (x k) (lam k) (μ k)‖ ^ 2 + ‖P.h (x k)‖ ^ 2 := by positivity
      linarith
    calc ‖compMin (-P.r (x k)) (μ k)‖ = Real.sqrt (‖compMin (-P.r (x k)) (μ k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hle
  -- Show `w ∈ P.criticalCone xStar μStar`
  have hw_crit : w ∈ P.criticalCone xStar μStar := by
    rw [NLProblem.mem_criticalCone_iff]
    refine ⟨fun i ↦ ?_, fun j hj hμpos ↦ ?_, fun j hj _ ↦ ?_⟩
    · have hslope : Tendsto (fun k ↦ (P.hComp i (x (φ k)) - P.hComp i xStar) /
          ‖x (φ k) - xStar‖) atTop (𝓝 (fderiv ℝ (P.hComp i) xStar w)) := by
        have h1 : Tendsto (fun k ↦ (P.hComp i (x (φ k)) - P.hComp i xStar -
            fderiv ℝ (P.hComp i) xStar (x (φ k) - xStar)) / ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          have hd := (P.contDiffAt_h_iff.1 hh i).differentiableAt (by norm_num)
          obtain ⟨N, hN⟩ := eventually_atTop.1
            (hx'_tend.eventually (Asymptotics.isLittleO_iff.1 hd.hasFDerivAt.isLittleO
              (half_pos hε)))
          refine ⟨N, fun k hk ↦ ?_⟩
          have ht := ht_pos (φ k)
          rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
          have := hN k hk; rw [Real.norm_eq_abs] at this
          linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
        simpa only [zero_add] using
          (h1.add (((fderiv ℝ (P.hComp i) xStar).continuous.tendsto w).comp hw_tend)).congr
            fun k ↦ by
              have ht := (ht_pos (φ k)).ne'
              dsimp only [Function.comp_apply, wSeq]; rw [map_smul, smul_eq_mul]
              field_simp [ht]; ring
      have h0 : Tendsto (fun k ↦ (P.hComp i (x (φ k)) - P.hComp i xStar) /
          ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr'_o
        have hx0 : P.hComp i xStar = 0 := by rw [P.hComp_apply, hfeas_h]; rfl
        rw [hx0, sub_zero, norm_div, Real.norm_eq_abs (‖x (φ k) - xStar‖),
          abs_of_pos (ht_pos (φ k))]
        refine div_le_div_of_nonneg_right ?_ (ht_pos (φ k)).le
        have hcomp_le : ‖P.hComp i (x (φ k))‖ ≤ ‖P.h (x (φ k))‖ := by
          rw [P.hComp_apply]
          exact PiLp.norm_apply_le (P.h (x (φ k))) i
        exact hcomp_le.trans (hh_le_e1 (φ k))
      have hfdw : fderiv ℝ (P.hComp i) xStar w = 0 := tendsto_nhds_unique hslope h0
      rw [← hfdw]
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (P.hComp i) xStar) w = _
      simp [gradient]
    · have hrj : P.r xStar j = 0 := (P.mem_activeSet_iff).1 hj
      have hmin_tend : Tendsto (fun k ↦ min (-P.r (x (φ k)) j) (μ (φ k) j) /
          ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr'_o
        rw [norm_div, Real.norm_eq_abs (‖x (φ k) - xStar‖), abs_of_pos (ht_pos (φ k))]
        refine div_le_div_of_nonneg_right ?_ (ht_pos (φ k)).le
        have hcm := (PiLp.norm_apply_le (compMin (-P.r (x (φ k))) (μ (φ k))) j).trans
          (hcm_le_e1 (φ k))
        simpa [compMin_apply, PiLp.neg_apply] using hcm
      have hr_tend : Tendsto (fun k ↦ (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
        have hev_eq : ∀ᶠ k in atTop,
            min (-P.r (x (φ k)) j) (μ (φ k) j) / ‖x (φ k) - xStar‖ =
              (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖ := by
          have hr_zero : Tendsto (fun k ↦ -P.r (x (φ k)) j) atTop (𝓝 0) := by
            have hc : ContinuousAt (fun z ↦ -P.r z j) xStar :=
              (P.contDiff_r_comp j (k := 0)).continuous.neg.continuousAt
            have ht := hc.tendsto.comp hx'_tend
            rwa [hrj, neg_zero] at ht
          have hμj : Tendsto (fun k ↦ μ (φ k) j) atTop (𝓝 (μStar j)) :=
            (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hμ'_tend
          filter_upwards [(hr_zero.eventually (Iio_mem_nhds (half_pos hμpos))),
            (hμj.eventually (Ioi_mem_nhds (half_lt_self hμpos)))] with k hk1 hk2
          rw [min_eq_left (hk1.le.trans hk2.le)]
        exact hmin_tend.congr' hev_eq
      have hinner_eq : Tendsto (fun k ↦ (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖) atTop
          (𝓝 (-⟪P.row j, w⟫_ℝ)) := by
        have hrew : (fun k ↦ (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖) =
            fun k ↦ -⟪P.row j, wSeq (φ k)⟫_ℝ := by
          ext k
          have hsub := hr_sub (x (φ k)) j
          rw [hrj, sub_zero] at hsub
          dsimp only [wSeq]
          rw [hsub, inner_smul_right]
          field_simp [(ht_pos (φ k)).ne']
        rw [hrew]
        exact ((innerSL ℝ (P.row j)).continuous.neg.tendsto w).comp hw_tend
      have := tendsto_nhds_unique hinner_eq hr_tend
      linarith
    · have hrj : P.r xStar j = 0 := (P.mem_activeSet_iff).1 hj
      have hmin_tend : Tendsto (fun k ↦ min (-P.r (x (φ k)) j) (μ (φ k) j) /
          ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr'_o
        rw [norm_div, Real.norm_eq_abs (‖x (φ k) - xStar‖), abs_of_pos (ht_pos (φ k))]
        refine div_le_div_of_nonneg_right ?_ (ht_pos (φ k)).le
        have hcm := (PiLp.norm_apply_le (compMin (-P.r (x (φ k))) (μ (φ k))) j).trans
          (hcm_le_e1 (φ k))
        simpa [compMin_apply, PiLp.neg_apply] using hcm
      have hinner_eq : Tendsto (fun k ↦ (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖) atTop
          (𝓝 (-⟪P.row j, w⟫_ℝ)) := by
        have hrew : (fun k ↦ (-P.r (x (φ k)) j) / ‖x (φ k) - xStar‖) =
            fun k ↦ -⟪P.row j, wSeq (φ k)⟫_ℝ := by
          ext k
          have hsub := hr_sub (x (φ k)) j
          rw [hrj, sub_zero] at hsub
          dsimp only [wSeq]
          rw [hsub, inner_smul_right]
          field_simp [(ht_pos (φ k)).ne']
        rw [hrew]
        exact ((innerSL ℝ (P.row j)).continuous.neg.tendsto w).comp hw_tend
      have hle : 0 ≤ -⟪P.row j, w⟫_ℝ :=
        le_of_tendsto_of_tendsto hmin_tend hinner_eq (Eventually.of_forall fun k ↦
          div_le_div_of_nonneg_right (min_le_left _ _) (ht_pos (φ k)).le)
      linarith
  -- Second-order contradiction with `hsosc`
  let H_f := fderiv ℝ (fderiv ℝ P.f) xStar
  let H_h (i : Fin ℓ) := fderiv ℝ (fderiv ℝ (P.hComp i)) xStar
  let α : ℝ := fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y lamStar μStar)) xStar w w
  have hα : 0 < α := (P.hasSOSC_iff xStar lamStar μStar).1 hsosc w hw_crit hw_ne
  have hf_fderiv_ev : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ P.f y :=
    (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hh_fderiv_ev : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ P.h y :=
    (hh.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hL_fderiv : ∀ y, DifferentiableAt ℝ P.f y → DifferentiableAt ℝ P.h y →
      fderiv ℝ (fun z ↦ P.lagrangian z lamStar μStar) y =
        fderiv ℝ P.f y + (∑ i : Fin ℓ, lamStar i • fderiv ℝ (P.hComp i) y) +
          (∑ j : Fin m, μStar j • innerSL ℝ (P.row j)) := by
    intro y hyf hyh
    have heq_fn : (fun z ↦ P.lagrangian z lamStar μStar) =
        fun z ↦ P.f z + (∑ i : Fin ℓ, lamStar i * P.hComp i z) +
          ((∑ j : Fin m, μStar j * ⟪P.row j, z⟫_ℝ) - ⟪μStar, P.b⟫_ℝ) := by
      ext z
      rw [P.lagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      have hdot_h : ∑ i : Fin ℓ, P.h z i * lamStar i = ∑ i : Fin ℓ, lamStar i * P.hComp i z :=
        Finset.sum_congr rfl fun i _ ↦ by rw [P.hComp_apply, mul_comm]
      have hdot_r : ∑ j : Fin m, P.r z j * μStar j =
          (∑ j : Fin m, μStar j * ⟪P.row j, z⟫_ℝ) - ∑ j : Fin m, P.b j * μStar j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [P.r_apply_eq_inner]
        ring
      rw [hdot_h, hdot_r]
    rw [heq_fn]
    have hd1 : HasFDerivAt (fun z ↦ P.f z + ∑ i : Fin ℓ, lamStar i * P.hComp i z)
        (fderiv ℝ P.f y + ∑ i : Fin ℓ, lamStar i • fderiv ℝ (P.hComp i) y) y :=
      hyf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦
        ((P.differentiableAt_h_iff.1 hyh i).hasFDerivAt).const_mul (lamStar i))
    have hd2 : HasFDerivAt
        (fun z ↦ (∑ j : Fin m, μStar j * ⟪P.row j, z⟫_ℝ) - ⟪μStar, P.b⟫_ℝ)
        (∑ j : Fin m, μStar j • innerSL ℝ (P.row j)) y :=
      (HasFDerivAt.fun_sum fun j _ ↦
        ((innerSL ℝ (P.row j)).hasFDerivAt).const_mul (μStar j)).sub_const _
    exact (hd1.add hd2).fderiv
  have hL_decomp : α = H_f w w + ∑ i : Fin ℓ, lamStar i * H_h i w w := by
    have hev_f : (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z lamStar μStar) y) =ᶠ[𝓝 xStar]
        fun y ↦ fderiv ℝ P.f y + (∑ i : Fin ℓ, lamStar i • fderiv ℝ (P.hComp i) y) +
          (∑ j : Fin m, μStar j • innerSL ℝ (P.row j)) := by
      filter_upwards [hf_fderiv_ev, hh_fderiv_ev] with y hyf hyh
      exact hL_fderiv y hyf hyh
    have hf2 : HasFDerivAt (fderiv ℝ P.f) H_f xStar :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hh2 : ∀ i : Fin ℓ, HasFDerivAt (fderiv ℝ (P.hComp i)) (H_h i) xStar := fun i ↦
      (((P.contDiffAt_h_iff.1 hh i).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hsum : HasFDerivAt
        (fun y ↦ fderiv ℝ P.f y + (∑ i : Fin ℓ, lamStar i • fderiv ℝ (P.hComp i) y) +
          (∑ j : Fin m, μStar j • innerSL ℝ (P.row j)))
        (H_f + ∑ i : Fin ℓ, lamStar i • H_h i) xStar := by
      have h1 := hf2.fun_add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hh2 i).const_smul (lamStar i))
      exact h1.add_const (∑ j : Fin m, μStar j • innerSL ℝ (P.row j))
    have heq2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z lamStar μStar) y) xStar =
        H_f + ∑ i : Fin ℓ, lamStar i • H_h i := by
      rw [hev_f.fderiv_eq, hsum.fderiv]
    dsimp only [α]
    rw [heq2]
    simp [smul_eq_mul]
  have htend_grad (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiffAt ℝ 2 g xStar) :
      Tendsto (fun k ↦ ⟪∇ g (x (φ k)) - ∇ g xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ g) xStar w w)) := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ g) xStar :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : Tendsto (fun k ↦
        (fderiv ℝ g (x (φ k)) - fderiv ℝ g xStar -
          fderiv ℝ (fderiv ℝ g) xStar (x (φ k) - xStar)) (wSeq (φ k)) / ‖x (φ k) - xStar‖)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hx'_tend.eventually (Asymptotics.isLittleO_iff.1 hdiff_fd.hasFDerivAt.isLittleO
          (half_pos hε)))
      refine ⟨N, fun k hk ↦ ?_⟩
      have ht := ht_pos (φ k)
      have hw1 : ‖wSeq (φ k)‖ = 1 := by
        simp [wSeq, norm_smul, inv_mul_cancel₀ ht.ne']
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
      calc ‖(fderiv ℝ g (x (φ k)) - fderiv ℝ g xStar -
            fderiv ℝ (fderiv ℝ g) xStar (x (φ k) - xStar)) (wSeq (φ k))‖
          ≤ ‖fderiv ℝ g (x (φ k)) - fderiv ℝ g xStar -
              fderiv ℝ (fderiv ℝ g) xStar (x (φ k) - xStar)‖ * ‖wSeq (φ k)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g (x (φ k)) - fderiv ℝ g xStar -
              fderiv ℝ (fderiv ℝ g) xStar (x (φ k) - xStar)‖ := by rw [hw1, mul_one]
        _ ≤ (ε / 2) * ‖x (φ k) - xStar‖ := hN k hk
        _ < ε * ‖x (φ k) - xStar‖ := mul_lt_mul_of_pos_right (half_lt_self hε) ht
    have h2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ g) xStar (wSeq (φ k)) (wSeq (φ k))) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ g) xStar w w)) := by
      have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ (fderiv ℝ g) xStar v v :=
        (fderiv ℝ (fderiv ℝ g) xStar).isBoundedBilinearMap.continuous.comp
          (continuous_id.prodMk continuous_id)
      exact (hcont.tendsto w).comp hw_tend
    have hsum := h1.add h2
    rw [zero_add] at hsum
    refine hsum.congr fun k ↦ ?_
    have ht := (ht_pos (φ k)).ne'
    have hgrad_inner (z : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
        ⟪∇ g z, v⟫_ℝ = fderiv ℝ g z v := by
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g z) v = _
      simp [gradient]
    rw [inner_sub_left, hgrad_inner, hgrad_inner]
    have hsm : fderiv ℝ (fderiv ℝ g) xStar (x (φ k) - xStar) =
        ‖x (φ k) - xStar‖ • fderiv ℝ (fderiv ℝ g) xStar (wSeq (φ k)) := by
      rw [← map_smul]; congr 1; simp [wSeq, smul_smul, mul_inv_cancel₀ ht]
    rw [sub_apply, sub_apply, hsm, smul_apply, smul_eq_mul]
    field_simp [ht]; ring
  have hL_grad_tend : Tendsto (fun k ↦
      ⟪P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)), wSeq (φ k)⟫_ℝ /
        ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr'_o
    rw [norm_div, Real.norm_eq_abs (‖x (φ k) - xStar‖), abs_of_pos (ht_pos (φ k))]
    refine div_le_div_of_nonneg_right ?_ (ht_pos (φ k)).le
    have hw1 : ‖wSeq (φ k)‖ = 1 := by
      simp [wSeq, norm_smul, inv_mul_cancel₀ (ht_pos (φ k)).ne']
    calc |⟪P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)), wSeq (φ k)⟫_ℝ|
        ≤ ‖P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k))‖ * ‖wSeq (φ k)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k))‖ := by rw [hw1, mul_one]
      _ ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := hgrad_le_e1 (φ k)
  have heq_cross : ∀ i : Fin ℓ, Tendsto (fun k ↦
      (lam (φ k) i - lamHat (φ k) i) * ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ /
        ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
    intro i
    have hh_i_o : Tendsto (fun k ↦ ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ) atTop
          (𝓝 ⟪∇ (P.hComp i) xStar, w⟫_ℝ) :=
        ((innerSL ℝ (∇ (P.hComp i) xStar)).continuous.tendsto w).comp hw_tend
      have hc1 := ((P.mem_criticalCone_iff).1 hw_crit).1 i
      rwa [hc1] at h1
    have hlam_ratio_bd : ∀ᶠ k in atTop,
        |(lam (φ k) i - lamHat (φ k) i) / ‖x (φ k) - xStar‖| ≤ C₁ * (1 + 1) := by
      filter_upwards [herr'_o.eventually (Iio_mem_nhds zero_lt_one)] with k hk
      rw [abs_div, abs_of_pos (ht_pos (φ k)), div_le_iff₀ (ht_pos (φ k))]
      have hpi : |lam (φ k) i - lamHat (φ k) i| ≤ ‖lam (φ k) - lamHat (φ k)‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (lam (φ k) - lamHat (φ k)) i
      have h1 : ‖lam (φ k) - lamHat (φ k)‖ ≤
          C₁ * (P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) + ‖x (φ k) - xStar‖) := by
        linarith [hhoff_k (φ k), norm_nonneg (μ (φ k) - μHat (φ k))]
      have h2 : P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) ≤ ‖x (φ k) - xStar‖ :=
        (div_lt_one (ht_pos (φ k))).1 hk |>.le
      nlinarith
    have hmul : Tendsto (fun k ↦
        ((lam (φ k) i - lamHat (φ k) i) / ‖x (φ k) - xStar‖) *
          ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have hbound_ev : ∀ᶠ k in atTop,
          ‖((lam (φ k) i - lamHat (φ k) i) / ‖x (φ k) - xStar‖) *
            ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ‖ ≤
          (C₁ * 2) * |⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ| := by
        filter_upwards [hlam_ratio_bd] with k hk
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev
        (by simpa using tendsto_const_nhds.mul hh_i_o.abs)
    refine hmul.congr fun k ↦ by ring
  have hineq_lb : ∀ j : Fin m, ∃ εj : ℕ → ℝ, Tendsto εj atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, εj k ≤
        (μ (φ k) j - μHat (φ k) j) * ⟪P.row j, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ := by
    intro j
    rcases (hfeas_r j).lt_or_eq with hrj_lt | hrj0
    · have hμHat0 : ∀ k, μHat k j = 0 := fun k ↦ by
        have hcs := ((P.isKKT_iff _ _ _).1 (hproj_mem k)).2.2.2.2 j
        exact (mul_eq_zero.1 hcs).resolve_left hrj_lt.ne
      have hμ_le_e1 : ∀ᶠ k in atTop, |μ (φ k) j| ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
        have hrx_lim : Tendsto (fun k ↦ μ (φ k) j + P.r (x (φ k)) j) atTop
            (𝓝 (μStar j + P.r xStar j)) :=
          ((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hμ'_tend).add
            ((P.contDiff_r_comp j (k := 0)).continuous.continuousAt.tendsto.comp hx'_tend)
        have hval : μStar j + P.r xStar j < 0 := by
          have hμs0 : μStar j = 0 := (mul_eq_zero.1 (hfeas_cs j)).resolve_left hrj_lt.ne
          linarith
        filter_upwards [hrx_lim.eventually (Iio_mem_nhds hval)] with k hk
        have hcm := PiLp.norm_apply_le (compMin (-P.r (x (φ k))) (μ (φ k))) j
        have hcm_le : ‖compMin (-P.r (x (φ k))) (μ (φ k)) j‖ ≤
            P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := hcm.trans (hcm_le_e1 (φ k))
        rw [compMin_apply, PiLp.neg_apply,
          min_eq_right (by linarith : μ (φ k) j ≤ -P.r (x (φ k)) j)] at hcm_le
        simpa [Real.norm_eq_abs] using hcm_le
      refine ⟨fun k ↦ -((P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) / ‖x (φ k) - xStar‖) *
          ‖P.row j‖), ?_, ?_⟩
      · simpa using (herr'_o.mul tendsto_const_nhds).neg
      · filter_upwards [hμ_le_e1] with k hk
        rw [hμHat0 (φ k), sub_zero]
        have hw1 : ‖wSeq (φ k)‖ = 1 := by
          simp [wSeq, norm_smul, inv_mul_cancel₀ (ht_pos (φ k)).ne']
        have hcs : |μ (φ k) j * ⟪P.row j, wSeq (φ k)⟫_ℝ| ≤
            P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) * ‖P.row j‖ := by
          rw [abs_mul]
          exact mul_le_mul hk ((abs_real_inner_le_norm _ _).trans (by rw [hw1, mul_one]))
            (abs_nonneg _) (P.error1_nonneg _ _ _)
        have hneg := (abs_le.1 hcs).1
        exact div_le_div_of_nonneg_right hneg (ht_pos (φ k)).le |>.trans_eq' (by ring)
    · have hterm_lb : ∀ k, -(‖μ (φ k) - μHat (φ k)‖ + ‖P.row j‖ * ‖x (φ k) - xStar‖) *
          P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) ≤
          (μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j := by
        intro k
        set e_j : ℝ := min (-P.r (x (φ k)) j) (μ (φ k) j)
        have he_bd : |e_j| ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
          have hcm := (PiLp.norm_apply_le (compMin (-P.r (x (φ k))) (μ (φ k))) j).trans
            (hcm_le_e1 (φ k))
          simpa [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, e_j] using hcm
        have hμ_diff : |μ (φ k) j - μHat (φ k) j| ≤ ‖μ (φ k) - μHat (φ k)‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (μ (φ k) - μHat (φ k)) j
        have hr_bd : |P.r (x (φ k)) j| ≤ ‖P.row j‖ * ‖x (φ k) - xStar‖ := by
          have hsub := hr_sub (x (φ k)) j
          rw [hrj0, sub_zero] at hsub
          rw [hsub]
          exact abs_real_inner_le_norm _ _
        have hμHat_nn : 0 ≤ μHat (φ k) j :=
          ((P.isKKT_iff _ _ _).1 (hproj_mem (φ k))).2.2.2.1 j
        have hmain : -(|μ (φ k) j - μHat (φ k) j| + |P.r (x (φ k)) j|) *
            P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) ≤
            (μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j := by
          by_cases h_le : -P.r (x (φ k)) j ≤ μ (φ k) j
          · have hr_le_e1 : |P.r (x (φ k)) j| ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
              have heq_e : e_j = -P.r (x (φ k)) j := min_eq_left h_le
              rw [heq_e, abs_neg] at he_bd
              exact he_bd
            have hprod : |(μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j| ≤
                |μ (φ k) j - μHat (φ k) j| * P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hr_le_e1 (abs_nonneg _)
            have h1 := (abs_le.1 hprod).1
            nlinarith [abs_nonneg (P.r (x (φ k)) j),
              P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k))]
          · push Not at h_le
            have he_eq : e_j = μ (φ k) j := min_eq_right h_le.le
            have hμ_le_e1 : |μ (φ k) j| ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
              rwa [he_eq] at he_bd
            rcases lt_or_ge (P.r (x (φ k)) j) 0 with hrneg | hrnn
            · have hm1 : -P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) * |P.r (x (φ k)) j| ≤
                  μ (φ k) j * P.r (x (φ k)) j := by
                rcases le_total (μ (φ k) j) 0 with hμn | hμp
                · have : 0 ≤ μ (φ k) j * P.r (x (φ k)) j :=
                    mul_nonneg_of_nonpos_of_nonpos hμn hrneg.le
                  nlinarith [P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k)),
                    abs_nonneg (P.r (x (φ k)) j)]
                · rw [abs_of_neg hrneg]
                  have hμ_le : μ (φ k) j ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
                    rwa [abs_of_nonneg hμp] at hμ_le_e1
                  nlinarith
              have hm2 : 0 ≤ -(μHat (φ k) j * P.r (x (φ k)) j) := by
                nlinarith [mul_nonpos_of_nonneg_of_nonpos hμHat_nn hrneg.le]
              nlinarith [P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k)),
                abs_nonneg (μ (φ k) j - μHat (φ k) j)]
            · have hr_le_e1 : |P.r (x (φ k)) j| ≤ P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
                rw [abs_of_nonneg hrnn]
                have h1 : P.r (x (φ k)) j ≤ -μ (φ k) j := by linarith
                have h2 : -μ (φ k) j ≤ |μ (φ k) j| := neg_le_abs _
                exact h1.trans (h2.trans hμ_le_e1)
              have hprod : |(μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j| ≤
                  |μ (φ k) j - μHat (φ k) j| * P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) := by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left hr_le_e1 (abs_nonneg _)
              have h1 := (abs_le.1 hprod).1
              nlinarith [abs_nonneg (P.r (x (φ k)) j),
                P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k))]
        nlinarith [P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k))]
      refine ⟨fun k ↦
          -(((C₁ * (P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) / ‖x (φ k) - xStar‖ + 1) +
            ‖P.row j‖) * (P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) / ‖x (φ k) - xStar‖))),
        ?_, ?_⟩
      · simpa using (((tendsto_const_nhds.mul (herr'_o.add tendsto_const_nhds)).add
          tendsto_const_nhds).mul herr'_o).neg
      · refine Eventually.of_forall fun k ↦ ?_
        have hrx : P.r (x (φ k)) j = ⟪P.row j, x (φ k) - xStar⟫_ℝ := by
          have hsub0 := hr_sub (x (φ k)) j
          rwa [hrj0, sub_zero] at hsub0
        have hrew : (μ (φ k) j - μHat (φ k) j) * ⟪P.row j, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ =
            ((μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j) / ‖x (φ k) - xStar‖ ^ 2 := by
          dsimp only [wSeq]
          rw [hrx, inner_smul_right]
          field_simp [(ht_pos (φ k)).ne']
        rw [hrew]
        have hbd1 : ‖μ (φ k) - μHat (φ k)‖ ≤
            C₁ * (P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) + ‖x (φ k) - xStar‖) := by
          linarith [hhoff_k (φ k), norm_nonneg (lam (φ k) - lamHat (φ k))]
        have h1 := hterm_lb k
        have h2 : -((C₁ * (P.error1 (x (φ k)) (lam (φ k)) (μ (φ k)) + ‖x (φ k) - xStar‖) +
            ‖P.row j‖ * ‖x (φ k) - xStar‖) * P.error1 (x (φ k)) (lam (φ k)) (μ (φ k))) ≤
            (μ (φ k) j - μHat (φ k) j) * P.r (x (φ k)) j := by
          nlinarith [P.error1_nonneg (x (φ k)) (lam (φ k)) (μ (φ k))]
        have ht2 : 0 < ‖x (φ k) - xStar‖ ^ 2 := sq_pos_of_pos (ht_pos (φ k))
        have h3 := div_le_div_of_nonneg_right h2 ht2.le
        refine le_trans ?_ h3
        field_simp [(ht_pos (φ k)).ne']
        ring_nf; rfl
  choose εj hεj_tend hεj_le using hineq_lb
  have hdecomp : ∀ k,
      ⟪P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)), wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ =
        ⟪∇ P.f (x (φ k)) - ∇ P.f xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ +
        (∑ i : Fin ℓ, lam (φ k) i *
          (⟪∇ (P.hComp i) (x (φ k)) - ∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖)) +
        (∑ i : Fin ℓ, (lam (φ k) i - lamHat (φ k) i) *
          ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) +
        (∑ j : Fin m, (μ (φ k) j - μHat (φ k) j) *
          ⟪P.row j, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) := by
    intro k
    have hgrad_k : P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)) =
        ∇ P.f (x (φ k)) + P.jacobianHTranspose (x (φ k)) (lam (φ k)) +
          WithLp.toLp 2 (P.Aᵀ *ᵥ (μ (φ k)).ofLp) :=
      P.lagrangianGradX_eq (lam (φ k)) (μ (φ k)) (hpK (φ k)).2.1 (hpK (φ k)).2.2
    have hgrad_hat := P.lagrangianGradX_eq (lamHat (φ k)) (μHat (φ k)) hfd hhd
    have hhat0 : P.lagrangianGradX xStar (lamHat (φ k)) (μHat (φ k)) = 0 :=
      ((P.isKKT_iff _ _ _).1 (hproj_mem (φ k))).1
    rw [hhat0] at hgrad_hat
    have hsub_v : P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)) =
        (∇ P.f (x (φ k)) - ∇ P.f xStar) +
        (∑ i : Fin ℓ, lam (φ k) i • (∇ (P.hComp i) (x (φ k)) - ∇ (P.hComp i) xStar)) +
        (∑ i : Fin ℓ, (lam (φ k) i - lamHat (φ k) i) • ∇ (P.hComp i) xStar) +
        (∑ j : Fin m, (μ (φ k) j - μHat (φ k) j) • P.row j) := by
      have h0 : P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)) -
          (∇ P.f xStar + P.jacobianHTranspose xStar (lamHat (φ k)) +
            WithLp.toLp 2 (P.Aᵀ *ᵥ (μHat (φ k)).ofLp)) =
          P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)) := by
        rw [← hgrad_hat, sub_zero]
      rw [← h0, hgrad_k, P.toLp_transpose_mulVec, P.toLp_transpose_mulVec]
      simp only [NLProblem.jacobianHTranspose_def, smul_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hsub_v, inner_add_left, inner_add_left, inner_add_left,
      sum_inner, sum_inner, sum_inner]
    simp only [real_inner_smul_left, add_div, Finset.sum_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_ <;>
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlim_rhs : Tendsto (fun k ↦
      ⟪∇ P.f (x (φ k)) - ∇ P.f xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ +
      (∑ i : Fin ℓ, lam (φ k) i *
        (⟪∇ (P.hComp i) (x (φ k)) - ∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖)) +
      (∑ i : Fin ℓ, (lam (φ k) i - lamHat (φ k) i) *
        ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) +
      (∑ j : Fin m, εj j k)) atTop (𝓝 α) := by
    have h1 := htend_grad P.f hf
    have h2 : Tendsto (fun k ↦ ∑ i : Fin ℓ, lam (φ k) i *
        (⟪∇ (P.hComp i) (x (φ k)) - ∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖))
        atTop (𝓝 (∑ i : Fin ℓ, lamStar i * H_h i w w)) :=
      tendsto_finsetSum _ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hlam'_tend).mul
          (htend_grad (P.hComp i) (P.contDiffAt_h_iff.1 hh i))
    have h3 : Tendsto (fun k ↦ ∑ i : Fin ℓ, (lam (φ k) i - lamHat (φ k) i) *
        ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum _ fun i _ ↦ heq_cross i
    have h4 : Tendsto (fun k ↦ ∑ j : Fin m, εj j k) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum _ fun j _ ↦ hεj_tend j
    have htot := ((h1.add h2).add h3).add h4
    rwa [add_zero, add_zero, ← hL_decomp] at htot
  have hle_ev : ∀ᶠ k in atTop,
      ⟪∇ P.f (x (φ k)) - ∇ P.f xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖ +
      (∑ i : Fin ℓ, lam (φ k) i *
        (⟪∇ (P.hComp i) (x (φ k)) - ∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖)) +
      (∑ i : Fin ℓ, (lam (φ k) i - lamHat (φ k) i) *
        ⟪∇ (P.hComp i) xStar, wSeq (φ k)⟫_ℝ / ‖x (φ k) - xStar‖) +
      (∑ j : Fin m, εj j k) ≤
      ⟪P.lagrangianGradX (x (φ k)) (lam (φ k)) (μ (φ k)), wSeq (φ k)⟫_ℝ /
        ‖x (φ k) - xStar‖ := by
    filter_upwards [Filter.eventually_all.2 hεj_le] with k hk
    rw [hdecomp k]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hk j]
  have hα_le : α ≤ 0 := le_of_tendsto_of_tendsto hlim_rhs hL_grad_tend hle_ev
  linarith

/-- **Local linear error bound for `E_1` on a primal-dual neighborhood**: if `xStar` is a $C^2$ KKT
point with multipliers `(lamStar, μStar)` satisfying `P.HasSOSC xStar lamStar μStar`, then there
exist a primal-dual neighborhood `N ∈ 𝓝 (xStar, lamStar, μStar)` and a constant `c > 0` such that
for all `p = (x, λ, μ) ∈ N`,
`‖x - xStar‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * P.error1 x λ μ`,
where `(λ̂, μ̂)` is the Euclidean projection of `(λ, μ)` onto `P.kktMultipliers xStar`. -/
theorem NLProblem.exists_error1_bound_nhds (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hkkt : P.IsKKT xStar lamStar μStar) (hsosc : P.HasSOSC xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∃ c > 0,
      ∀ p ∈ N,
        ‖p.1 - xStar‖ +
          ‖p.2.1 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
            (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).1‖ +
          ‖p.2.2 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
            (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).2‖ ≤
          c * P.error1 p.1 p.2.1 p.2.2 := by
  obtain ⟨N₁, hN₁, C₁, hC₁_pos, hC₁⟩ := P.hoffman_kktMultipliers_bound hf hh hkkt
  obtain ⟨N₂, hN₂, C₂, hC₂_pos, hC₂⟩ := P.primal_error1_bound_nhds hf hh hkkt hsosc
  refine ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, C₂ + C₁ * (1 + C₂), by positivity, fun p hp ↦ ?_⟩
  have h1 := hC₁ p hp.1
  have h2 := hC₂ p hp.2
  nlinarith

/-- **Local linear error bound for `E_0` on a primal-dual neighborhood in `domainD0`**: under the
same hypotheses as `NLProblem.exists_error1_bound_nhds`, there exist a primal-dual neighborhood
`N ∈ 𝓝 (xStar, lamStar, μStar)` and a constant `c > 0` such that for all `p = (x, λ, μ) ∈ N` with
`p ∈ P.domainD0`,
`‖x - xStar‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * P.error0 x λ μ`. -/
theorem NLProblem.exists_error0_bound_nhds (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hkkt : P.IsKKT xStar lamStar μStar) (hsosc : P.HasSOSC xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∃ c > 0,
      ∀ p ∈ N, p ∈ P.domainD0 →
        ‖p.1 - xStar‖ +
          ‖p.2.1 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
            (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).1‖ +
          ‖p.2.2 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
            (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).2‖ ≤
          c * P.error0 p.1 p.2.1 p.2.2 := by
  obtain ⟨N, hN, c, hc_pos, hc⟩ := P.exists_error1_bound_nhds hf hh hkkt hsosc
  refine ⟨N, hN, c, hc_pos, fun p hp hD ↦ ?_⟩
  have hD' : (p.1, p.2.1, p.2.2) ∈ P.domainD0 := hD
  exact (hc p hp).trans (mul_le_mul_of_nonneg_left (P.error1_le_error0 hD') hc_pos.le)

end PrimalDualErrorBounds

end Papers.arxiv_2107_07479
end
