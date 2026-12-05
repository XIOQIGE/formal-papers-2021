module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "A convex dual
   formulation for a large class of non-convex models in variational optimization",
   arXiv:2110.00994 (v2), https://arxiv.org/abs/2110.00994. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00994.PolarDuality
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Smooth Cutoff Lifting and Local Plateau Bumps on $B(0, 1)$ (`v2`)

This module lifts smooth compactly supported functions on $B(0, 1) \subset \mathbb{R}^3$
(`ballDomain 0 1`) into $W_0^{1,2}(B(0, 1))$ with exact weak-Laplacian integration by parts,
and constructs off-center, fixed, and locally supported smooth plateau bumps:

- `Papers.arxiv_2110_00994.lift_cutoff_ballDomain`: lifts any smooth `ψ` with
  `tsupport ψ ⊆ ballDomain 0 1` into `W_0^{1,2}(B(0, 1))` with `-Δ ψ ∈ L^2(B(0, 1))` and weak
  integration by parts against all `φ ∈ W_0^{1,2}(B(0, 1))`.
- `Papers.arxiv_2110_00994.exists_offcenter_cutoff_ballDomain`: smooth nonzero plateau bump equal
  to `1` on `closedBall x0 r` and supported in `closedBall x0 R ⊆ ballDomain 0 1`.
- `Papers.arxiv_2110_00994.exists_fixed_radialBump_ballDomain`: specialization at `x0 = 0`,
  `r = 1 / 4`, `R = 1 / 2`.
- `Papers.arxiv_2110_00994.exists_local_bump_in_open_ballDomain`: local smooth nonzero bump
  supported inside any open subset `U ⊆ ballDomain 0 1` around a given point `x0 ∈ U`.
- `Papers.arxiv_2110_00994.exists_four_disjoint_congruent_bumps_ballDomain`: four
  pairwise-disjoint congruent smooth plateau bumps in `ballDomain 0 1` sharing identical
  Dirichlet, $L^2$, and $L^4$ energies.
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient InnerProductSpace Laplacian Topology

private theorem testFunction_ibp_ballDomain {ψ : Euclidean3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (χ : 𝓓(ballDomain 0 1, ℝ)) :
    ∫ x, ⟪∇ ψ x, ∇ (χ : Euclidean3 → ℝ) x⟫_ℝ ∂(domainMeasure (ballDomain 0 1)) =
      -∫ x, (χ : Euclidean3 → ℝ) x * Δ ψ x ∂(domainMeasure (ballDomain 0 1)) := by
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := (volume : Measure Euclidean3)) (hψ.of_le (by simp)) (χ.contDiff.of_le (by simp))
    χ.hasCompactSupport
  have hset1 : ∫ x in (ballDomain 0 1 : Set Euclidean3),
      ⟪∇ ψ x, ∇ (χ : Euclidean3 → ℝ) x⟫_ℝ ∂(volume : Measure Euclidean3) =
      ∫ x, ⟪∇ ψ x, ∇ (χ : Euclidean3 → ℝ) x⟫_ℝ ∂(volume : Measure Euclidean3) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Function.support (fun y ↦ ∇ (χ : Euclidean3 → ℝ) y) :=
      fun hm ↦ hx (TauCeti.support_gradient_testFunction_subset χ hm)
    rw [Function.notMem_support.mp hnot, inner_zero_right]
  have hset2 : ∫ x in (ballDomain 0 1 : Set Euclidean3),
      (χ : Euclidean3 → ℝ) x * Δ ψ x ∂(volume : Measure Euclidean3) =
      ∫ x, (χ : Euclidean3 → ℝ) x * Δ ψ x ∂(volume : Measure Euclidean3) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [χ.zero_on_compl hx]
  rw [domainMeasure_def, hset1, hibp, ← hset2]

private theorem inner_negLap_ofTestFunction_eq {u : PrimalSpace (ballDomain 0 1)}
    {negLap : DualSpace (ballDomain 0 1)} {ψ : Euclidean3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hgrad_ae : primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ)
    (hlap_ae : negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x)
    (χ : 𝓓(ballDomain 0 1, ℝ)) :
    inner ℝ (primalGradient u)
        (W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ)) =
      inner ℝ negLap
        (W1p.value (W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ)) := by
  have hχ_val : W1p.value (W1p.ofTestFunctionₗ (volume : Measure Euclidean3)
      (ballDomain 0 1) 2 χ) =ᵐ[domainMeasure (ballDomain 0 1)] (χ : Euclidean3 → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae χ
  have hχ_grad : W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure Euclidean3)
      (ballDomain 0 1) 2 χ) =ᵐ[domainMeasure (ballDomain 0 1)]
      ∇ (χ : Euclidean3 → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 χ
  have heq_l : inner ℝ (primalGradient u) (W1p.gradient (W1p.ofTestFunctionₗ
        (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ)) =
      ∫ x, ⟪∇ ψ x, ∇ (χ : Euclidean3 → ℝ) x⟫_ℝ ∂(domainMeasure (ballDomain 0 1)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae, hχ_grad] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm]
  have heq_r : inner ℝ negLap (W1p.value (W1p.ofTestFunctionₗ
        (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ)) =
      -∫ x, (χ : Euclidean3 → ℝ) x * Δ ψ x ∂(domainMeasure (ballDomain 0 1)) := by
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hlap_ae, hχ_val] with x hx1 hx2
    change inner ℝ (negLap x) _ = -((χ : Euclidean3 → ℝ) x * Δ ψ x)
    rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  rw [heq_l, heq_r]
  exact testFunction_ibp_ballDomain hψ χ

private theorem inner_gradient_eq_inner_negLap_of_ae {u : PrimalSpace (ballDomain 0 1)}
    {negLap : DualSpace (ballDomain 0 1)} {ψ : Euclidean3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hgrad_ae : primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ)
    (hlap_ae : negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x)
    (φ : PrimalSpace (ballDomain 0 1)) :
    inner ℝ (primalGradient u) (primalGradient φ) = inner ℝ negLap (primalValue φ) := by
  let s : Set (W1p (volume : Measure Euclidean3) (ballDomain 0 1) 2) :=
    {w | inner ℝ (primalGradient u) (W1p.gradientL w) = inner ℝ negLap (W1p.valueL w)}
  have hs_closed : IsClosed s :=
    isClosed_eq (continuous_const.inner W1p.gradientL.continuous)
      (continuous_const.inner W1p.valueL.continuous)
  have hs_dense : ∀ χ : 𝓓(ballDomain 0 1, ℝ),
      W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ ∈ s := by
    intro χ
    change inner ℝ (primalGradient u) (W1p.gradientL
          (W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ)) =
        inner ℝ negLap (W1p.valueL
          (W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 χ))
    rw [W1p.gradientL_apply, W1p.valueL_apply]
    exact inner_negLap_ofTestFunction_eq hψ hgrad_ae hlap_ae χ
  have hφ := TauCeti.w1p0Submodule_subset_of_isClosed hs_closed hs_dense φ.2
  simpa only [s, Set.mem_ofPred_eq, W1p.gradientL_apply, W1p.valueL_apply,
    ← primalGradient_def, ← primalValue_def] using hφ

/-- Lift any smooth function `ψ : Euclidean3 → ℝ` with topological support in $B(0, 1)$
into $W_0^{1,2}(B(0, 1))$ together with `negLap = -Δ ψ ∈ L^2(B(0, 1))`, exact a.e.
value/gradient/Laplacian identities, compact support, and weak integration by parts against every
test function `φ ∈ W_0^{1,2}(B(0, 1))`. -/
theorem lift_cutoff_ballDomain {ψ : Euclidean3 → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_tsupp : tsupport ψ ⊆ (ballDomain 0 1 : Set Euclidean3)) :
    ∃ (u : PrimalSpace (ballDomain 0 1)) (negLap : DualSpace (ballDomain 0 1)),
      primalValue u =ᵐ[domainMeasure (ballDomain 0 1)] ψ ∧
      primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ ∧
      (negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x) ∧
      (∀ φ : PrimalSpace (ballDomain 0 1),
        inner ℝ (primalGradient u) (primalGradient φ) = inner ℝ negLap (primalValue φ)) ∧
      HasCompactSupport ψ := by
  have hbd : Bornology.IsBounded (ballDomain 0 1 : Set Euclidean3) :=
    coe_ballDomain 0 1 ▸ Metric.isBounded_ball
  have hsupp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hbd.isCompact_closure
      (subset_closure.trans (hψ_tsupp.trans subset_closure))
  let φ : 𝓓(ballDomain 0 1, ℝ) := ⟨ψ, hψ_diff, hsupp, hψ_tsupp⟩
  let u : PrimalSpace (ballDomain 0 1) :=
    ⟨W1p.ofTestFunctionₗ (volume : Measure Euclidean3) (ballDomain 0 1) 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hlap_diff : ContDiff ℝ ∞ (fun x ↦ -Δ ψ x) :=
    (hψ_diff.laplacian (m := ∞) (by simp)).neg
  have hlap_supp : HasCompactSupport (fun x ↦ -Δ ψ x) :=
    (HasCompactSupport.laplacian hsupp).neg
  have hlap_tsupp : tsupport (fun x ↦ -Δ ψ x) ⊆ (ballDomain 0 1 : Set Euclidean3) := by
    refine Set.Subset.trans (closure_minimal (fun x hx ↦ ?_) isClosed_closure) hψ_tsupp
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf1 : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq, fderiv_zero]
    have hz : Δ ψ x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]
      simp
    exact Function.mem_support.mp hx (by simp [hz])
  let lapTest : 𝓓(ballDomain 0 1, ℝ) := ⟨fun x ↦ -Δ ψ x, hlap_diff, hlap_supp, hlap_tsupp⟩
  let negLap : DualSpace (ballDomain 0 1) :=
    TauCeti.testFunctionLp (mu := (volume : Measure Euclidean3)) 2 lapTest
  have hval_ae : primalValue u =ᵐ[domainMeasure (ballDomain 0 1)] ψ := by
    rw [primalValue_def]
    exact W1p.value_ofTestFunctionₗ_ae φ
  have hgrad_ae : primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ := by
    rw [primalGradient_def, W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
  have hlap_ae : negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x :=
    TauCeti.testFunctionLp_apply_ae 2 lapTest
  have hibp : ∀ w : PrimalSpace (ballDomain 0 1),
      inner ℝ (primalGradient u) (primalGradient w) = inner ℝ negLap (primalValue w) :=
    inner_gradient_eq_inner_negLap_of_ae hψ_diff hgrad_ae hlap_ae
  exact ⟨u, negLap, hval_ae, hgrad_ae, hlap_ae, hibp, hsupp⟩

/-- Smooth off-center plateau bump on $\overline{B}(x_0, r) \subset \overline{B}(x_0, R) \subseteq
B(0, 1)$, lifted to a nonzero element `u ∈ W_0^{1,2}(B(0, 1))` together with its weak negative
Laplacian `negLap ∈ L^2(B(0, 1))`. -/
theorem exists_offcenter_cutoff_ballDomain (x0 : Euclidean3) {r R : ℝ} (hr0 : 0 < r)
    (hrR : r < R) (hsub : Metric.closedBall x0 R ⊆ (ballDomain 0 1 : Set Euclidean3)) :
    ∃ (u : PrimalSpace (ballDomain 0 1)) (negLap : DualSpace (ballDomain 0 1))
        (ψ : Euclidean3 → ℝ),
      ContDiff ℝ ∞ ψ ∧
      Set.range ψ ⊆ Set.Icc 0 1 ∧
      Set.EqOn ψ 1 (Metric.closedBall x0 r) ∧
      tsupport ψ ⊆ Metric.closedBall x0 R ∧
      primalValue u =ᵐ[domainMeasure (ballDomain 0 1)] ψ ∧
      primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ ∧
      (negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x) ∧
      (∀ φ : PrimalSpace (ballDomain 0 1),
        inner ℝ (primalGradient u) (primalGradient φ) = inner ℝ negLap (primalValue φ)) ∧
      u ≠ 0 := by
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euclidean3)
  obtain ⟨ψ, hψ_diff, hψ_range, hψ_eq, hψ_tsupp, _, _⟩ := hcut x0 hr0.le hrR
  obtain ⟨u, negLap, hval_ae, hgrad_ae, hlap_ae, hibp, _⟩ :=
    lift_cutoff_ballDomain hψ_diff (hψ_tsupp.trans hsub)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hball_sub : Metric.ball x0 r ⊆ (ballDomain 0 1 : Set Euclidean3) :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hrR.le).trans hsub)
    have hball_pos : 0 < (domainMeasure (ballDomain 0 1)) (Metric.ball x0 r) := by
      rw [domainMeasure_def, Measure.restrict_apply measurableSet_ball,
        Set.inter_eq_left.mpr hball_sub]
      exact Metric.measure_ball_pos volume x0 hr0
    have hae_zero : ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
        x ∈ Metric.ball x0 r → (1 : ℝ) = 0 := by
      filter_upwards [hval_ae, Lp.coeFn_zero ℝ 2 (domainMeasure (ballDomain 0 1))]
        with x hx h0 hmem
      have hψ1 : ψ x = 1 := hψ_eq (Metric.ball_subset_closedBall hmem)
      have hz : primalValue u x = 0 := by
        rw [hu0, primalValue_zero, h0, Pi.zero_apply]
      linarith
    have hnull : (domainMeasure (ballDomain 0 1)) (Metric.ball x0 r) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_zero)
      intro himp
      exact one_ne_zero (himp hx)
    exact hball_pos.ne' hnull
  exact ⟨u, negLap, ψ, hψ_diff, hψ_range, hψ_eq, hψ_tsupp,
    hval_ae, hgrad_ae, hlap_ae, hibp, hu_ne⟩

/-- Fixed smooth nonzero plateau bump on $B(0, 1) \subset \mathbb{R}^3$ equal to $1$ on
$B(0, 1/4)$ with zero Laplacian on $B(0, 1/4)$. -/
theorem exists_fixed_radialBump_ballDomain :
    ∃ (u : PrimalSpace (ballDomain 0 1)) (negLap : DualSpace (ballDomain 0 1)),
      (∀ᵐ x ∂(domainMeasure (ballDomain 0 1)), 0 ≤ primalValue u x ∧ primalValue u x ≤ 1) ∧
      (∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
        x ∈ Metric.ball (0 : Euclidean3) (1 / 4) → primalValue u x = 1 ∧ negLap x = 0) ∧
      (∀ φ : PrimalSpace (ballDomain 0 1),
        inner ℝ (primalGradient u) (primalGradient φ) = inner ℝ negLap (primalValue φ)) ∧
      u ≠ 0 := by
  have hsub : Metric.closedBall (0 : Euclidean3) (1 / 2) ⊆ (ballDomain 0 1 : Set Euclidean3) := by
    intro x hx
    rw [coe_ballDomain, Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by norm_num)
  obtain ⟨u, negLap, ψ, _, hψ_range, hψ_eq, _, hval_ae, _, hlap_ae, hibp, hu_ne⟩ :=
    exists_offcenter_cutoff_ballDomain (0 : Euclidean3) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hsub
  have hrange_ae :
      ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)), 0 ≤ primalValue u x ∧ primalValue u x ≤ 1 := by
    filter_upwards [hval_ae] with x hx
    rw [hx]
    exact hψ_range (Set.mem_range_self x)
  have hball_ae : ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
      x ∈ Metric.ball (0 : Euclidean3) (1 / 4) → primalValue u x = 1 ∧ negLap x = 0 := by
    filter_upwards [hval_ae, hlap_ae] with x hvx hlx hmem
    have hval1 : primalValue u x = 1 := hvx.trans (hψ_eq (Metric.ball_subset_closedBall hmem))
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      exact hψ_eq (Metric.ball_subset_closedBall hy)
    have hf1 : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      exact ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hy).fderiv
    have hlap0 : Δ ψ x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]
      simp
    exact ⟨hval1, hlx.trans (by rw [hlap0, neg_zero])⟩
  exact ⟨u, negLap, hrange_ae, hball_ae, hibp, hu_ne⟩

/-- Given any open subset $U \subseteq B(0, 1)$ and point $x_0 \in U$, constructs radii
$0 < r < R$ with $\overline{B}(x_0, R) \subseteq U$ and a smooth nonzero plateau bump supported in
$\overline{B}(x_0, R)$, lifted to $W_0^{1,2}(B(0, 1))$. -/
theorem exists_local_bump_in_open_ballDomain {U : Set Euclidean3} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (ballDomain 0 1 : Set Euclidean3)) {x0 : Euclidean3} (hx0 : x0 ∈ U) :
    ∃ (r R : ℝ) (u : PrimalSpace (ballDomain 0 1)) (negLap : DualSpace (ballDomain 0 1))
        (ψ : Euclidean3 → ℝ),
      0 < r ∧
      r < R ∧
      Metric.closedBall x0 R ⊆ U ∧
      ContDiff ℝ ∞ ψ ∧
      Set.range ψ ⊆ Set.Icc 0 1 ∧
      Set.EqOn ψ 1 (Metric.closedBall x0 r) ∧
      tsupport ψ ⊆ Metric.closedBall x0 R ∧
      primalValue u =ᵐ[domainMeasure (ballDomain 0 1)] ψ ∧
      primalGradient u =ᵐ[domainMeasure (ballDomain 0 1)] ∇ ψ ∧
      (negLap =ᵐ[domainMeasure (ballDomain 0 1)] fun x ↦ -Δ ψ x) ∧
      (∀ φ : PrimalSpace (ballDomain 0 1),
        inner ℝ (primalGradient u) (primalGradient φ) = inner ℝ negLap (primalValue φ)) ∧
      u ≠ 0 := by
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU_open x0 hx0
  have hr0 : 0 < ε / 4 := by positivity
  have hrR : ε / 4 < ε / 2 := by linarith
  have hclosed_sub : Metric.closedBall x0 (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball_sub
  obtain ⟨u, negLap, ψ, hψ_diff, hψ_range, hψ_eq, hψ_tsupp,
      hval_ae, hgrad_ae, hlap_ae, hibp, hu_ne⟩ :=
    exists_offcenter_cutoff_ballDomain x0 hr0 hrR (hclosed_sub.trans hU_sub)
  exact ⟨ε / 4, ε / 2, u, negLap, ψ, hr0, hrR, hclosed_sub,
    hψ_diff, hψ_range, hψ_eq, hψ_tsupp, hval_ae, hgrad_ae, hlap_ae, hibp, hu_ne⟩

private noncomputable def fourBumpCenter : Fin 4 → Euclidean3
  | 0 => (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  | 1 => (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  | 2 => 0
  | 3 => (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private theorem norm_fourBumpCenter_le (i : Fin 4) : ‖fourBumpCenter i‖ ≤ 1 / 2 := by
  fin_cases i
  · simp [fourBumpCenter, norm_smul, EuclideanSpace.single, PiLp.norm_single]
  · simp [fourBumpCenter, norm_smul, EuclideanSpace.single, PiLp.norm_single]
  · simp [fourBumpCenter]
  · simp [fourBumpCenter, norm_smul, EuclideanSpace.single, PiLp.norm_single]

private theorem dist_fourBumpCenter_ge {i j : Fin 4} (hij : i ≠ j) :
    (1 / 2 : ℝ) ≤ dist (fourBumpCenter i) (fourBumpCenter j) := by
  rw [← sq_le_sq₀ (by norm_num) dist_nonneg, PiLp.dist_sq_eq_of_L2]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp [fourBumpCenter, Fin.sum_univ_three, Real.dist_eq, EuclideanSpace.single,
        PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply]; norm_num)
    | simp [fourBumpCenter, Fin.sum_univ_three, Real.dist_eq, EuclideanSpace.single,
        PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply]

private theorem closedBall_fourBumpCenter_subset (i : Fin 4) :
    Metric.closedBall (fourBumpCenter i) (1 / 8) ⊆ (ballDomain 0 1 : Set Euclidean3) := by
  intro x hx
  rw [coe_ballDomain, Metric.mem_ball, dist_zero_right]
  calc
    ‖x‖ = ‖(x - fourBumpCenter i) + fourBumpCenter i‖ := by abel_nf
    _ ≤ ‖x - fourBumpCenter i‖ + ‖fourBumpCenter i‖ := norm_add_le _ _
    _ = dist x (fourBumpCenter i) + ‖fourBumpCenter i‖ := by rw [dist_eq_norm]
    _ ≤ 1 / 8 + 1 / 2 := add_le_add (Metric.mem_closedBall.mp hx) (norm_fourBumpCenter_le i)
    _ < 1 := by norm_num

private theorem disjoint_closedBall_fourBumpCenter {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Metric.closedBall (fourBumpCenter i) (1 / 8))
      (Metric.closedBall (fourBumpCenter j) (1 / 8)) := by
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have h1 : dist (fourBumpCenter i) (fourBumpCenter j) ≤ 1 / 4 := by
    calc
      dist (fourBumpCenter i) (fourBumpCenter j) ≤
          dist (fourBumpCenter i) x + dist x (fourBumpCenter j) := dist_triangle _ _ _
      _ = dist x (fourBumpCenter i) + dist x (fourBumpCenter j) := by rw [dist_comm]
      _ ≤ 1 / 8 + 1 / 8 := add_le_add (Metric.mem_closedBall.mp hxi) (Metric.mem_closedBall.mp hxj)
      _ = 1 / 4 := by norm_num
  linarith [dist_fourBumpCenter_ge hij]

private theorem gradient_comp_sub (f : Euclidean3 → ℝ) (c x : Euclidean3) :
    ∇ (fun y ↦ f (y - c)) x = ∇ f (x - c) := by
  rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, fderiv_comp_sub,
    TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply]

private theorem tsupport_comp_sub_subset {f : Euclidean3 → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall (0 : Euclidean3) R) (c : Euclidean3) :
    tsupport (fun y ↦ f (y - c)) ⊆ Metric.closedBall c R := by
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  have hmem : y - c ∈ Metric.closedBall (0 : Euclidean3) R := hf (subset_closure hy)
  simpa [Metric.mem_closedBall, dist_eq_norm] using hmem

private theorem gradient_eq_zero_of_notMem_tsupport {f : Euclidean3 → ℝ} {x : Euclidean3}
    (hx : x ∉ tsupport f) : ∇ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [TauCeti.gradient_eq_zero_iff, hev.fderiv_eq]

private theorem integral_domainMeasure_comp_sub {g : Euclidean3 → ℝ} {c : Euclidean3}
    (hg_supp : ∀ x, x ∉ (ballDomain 0 1 : Set Euclidean3) → g (x - c) = 0) :
    ∫ x, g (x - c) ∂(domainMeasure (ballDomain 0 1)) =
      ∫ x, g x ∂(volume : Measure Euclidean3) := by
  rw [domainMeasure_def, setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp,
    integral_sub_right_eq_self]

/-- Four pairwise-disjoint congruent smooth plateau bumps on $B(0, 1) \subset \mathbb{R}^3$
lifted into $W_0^{1,2}(B(0, 1))$, sharing identical Dirichlet, $L^2$, and $L^4$ energies
$a, b, c_4 > 0$ and exact weak-Laplacian integration by parts. -/
theorem exists_four_disjoint_congruent_bumps_ballDomain :
    ∃ (u : Fin 4 → PrimalSpace (ballDomain 0 1)) (negLap : Fin 4 → DualSpace (ballDomain 0 1))
        (a b c4 : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c4 ∧
      (∀ i, ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)), 0 ≤ primalValue (u i) x) ∧
      (∀ i, ∫ x, ‖primalGradient (u i) x‖ ^ 2 ∂(domainMeasure (ballDomain 0 1)) = a) ∧
      (∀ i, ∫ x, (primalValue (u i) x) ^ 2 ∂(domainMeasure (ballDomain 0 1)) = b) ∧
      (∀ i, ∫ x, (primalValue (u i) x) ^ 4 ∂(domainMeasure (ballDomain 0 1)) = c4) ∧
      (∀ i j, i ≠ j →
        ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
          primalValue (u i) x = 0 ∨ primalValue (u j) x = 0) ∧
      (∀ i j, i ≠ j →
        ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
          primalGradient (u i) x = 0 ∨ primalGradient (u j) x = 0) ∧
      (∀ i j, i ≠ j → inner ℝ (primalValue (u i)) (primalValue (u j)) = 0) ∧
      (∀ i j, i ≠ j → inner ℝ (primalGradient (u i)) (primalGradient (u j)) = 0) ∧
      (∀ i (φ : PrimalSpace (ballDomain 0 1)),
        inner ℝ (primalGradient (u i)) (primalGradient φ) =
          inner ℝ (negLap i) (primalValue φ)) ∧
      (∀ i, u i ≠ 0) ∧
      (∀ i, primalValue (u i) ≠ 0) := by
  obtain ⟨_, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euclidean3)
  obtain ⟨ψ₀, hψ₀_diff, hψ₀_range, hψ₀_eq, hψ₀_tsupp, _, _⟩ :=
    hcut (0 : Euclidean3) (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1 / 8)
  let ψ : Fin 4 → Euclidean3 → ℝ := fun i x ↦ ψ₀ (x - fourBumpCenter i)
  have hψ_diff (i : Fin 4) : ContDiff ℝ ∞ (ψ i) :=
    hψ₀_diff.comp (contDiff_id.sub contDiff_const)
  have hψ_tsupp (i : Fin 4) : tsupport (ψ i) ⊆ Metric.closedBall (fourBumpCenter i) (1 / 8) :=
    tsupport_comp_sub_subset hψ₀_tsupp (fourBumpCenter i)
  have h_lift (i : Fin 4) :=
    lift_cutoff_ballDomain (hψ_diff i) ((hψ_tsupp i).trans (closedBall_fourBumpCenter_subset i))
  choose u negLap hval_ae hgrad_ae _ hibp _ using h_lift
  let a : ℝ := ∫ x, ‖∇ ψ₀ x‖ ^ 2 ∂(volume : Measure Euclidean3)
  let b : ℝ := ∫ x, (ψ₀ x) ^ 2 ∂(volume : Measure Euclidean3)
  let c4 : ℝ := ∫ x, (ψ₀ x) ^ 4 ∂(volume : Measure Euclidean3)
  have hψ₀_at0 : ψ₀ 0 = 1 := hψ₀_eq (Metric.mem_closedBall_self (by norm_num))
  have hgrad_cont : Continuous (∇ ψ₀) := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
    exact (InnerProductSpace.toDual ℝ Euclidean3).symm.continuous.comp
      (hψ₀_diff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (fun x ↦ ‖∇ ψ₀ x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 8))
      fun x hx ↦ ?_
    by_contra hnot
    have hz : ∇ ψ₀ x = 0 := gradient_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (hψ₀_tsupp hm))
    exact hx (by simp [hz])
  have ha_pos : 0 < a := by
    have hex : ∃ x : Euclidean3, ‖∇ ψ₀ x‖ ^ 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hf0 : ∀ x : Euclidean3, fderiv ℝ ψ₀ x = 0 := fun x ↦ by
        rw [← TauCeti.gradient_eq_zero_iff]
        simpa using hall x
      have hconst := is_const_of_fderiv_eq_zero (hψ₀_diff.differentiable (by simp)) hf0 0
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      have h1 : ψ₀ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
        refine Function.notMem_support.mp (fun hm ↦ ?_)
        have hle : dist (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ≤ 1 / 8 :=
          Metric.mem_closedBall.mp (hψ₀_tsupp (subset_closure hm))
        rw [dist_zero_right, EuclideanSpace.single, PiLp.norm_single, norm_one] at hle
        norm_num at hle
      linarith
    obtain ⟨x_pos, hx_pos⟩ := hex
    exact (hgrad_cont.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hgrad_supp (fun x ↦ sq_nonneg ‖∇ ψ₀ x‖) hx_pos
  have hψ₀_pow_supp (n : ℕ) (hn : n ≠ 0) : HasCompactSupport (fun x ↦ (ψ₀ x) ^ n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 8))
      fun x hx ↦ hψ₀_tsupp (subset_closure fun hz ↦ hx (by simp [hz, hn]))
  have hb_pos : 0 < b :=
    (hψ₀_diff.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hψ₀_pow_supp 2 (by norm_num)) (fun x ↦ sq_nonneg (ψ₀ x))
      (by simp [hψ₀_at0] : (ψ₀ 0) ^ 2 ≠ 0)
  have hc4_pos : 0 < c4 :=
    (hψ₀_diff.continuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hψ₀_pow_supp 4 (by norm_num))
      (fun x ↦ pow_nonneg (hψ₀_range (Set.mem_range_self x)).1 4)
      (by simp [hψ₀_at0] : (ψ₀ 0) ^ 4 ≠ 0)
  have hnonneg (i : Fin 4) :
      ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)), 0 ≤ primalValue (u i) x := by
    filter_upwards [hval_ae i] with x hx
    rw [hx]
    exact (hψ₀_range (Set.mem_range_self _)).1
  have hnot_tsupp_compl (i : Fin 4) {x : Euclidean3}
      (hx : x ∉ (ballDomain 0 1 : Set Euclidean3)) :
      x - fourBumpCenter i ∉ tsupport ψ₀ := fun hm ↦ by
    have hsub : x ∈ Metric.closedBall (fourBumpCenter i) (1 / 8) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hψ₀_tsupp hm
    exact hx (closedBall_fourBumpCenter_subset i hsub)
  have ha_eq (i : Fin 4) :
      ∫ x, ‖primalGradient (u i) x‖ ^ 2 ∂(domainMeasure (ballDomain 0 1)) = a := by
    have hcongr : (fun x ↦ ‖primalGradient (u i) x‖ ^ 2) =ᵐ[domainMeasure (ballDomain 0 1)]
        fun x ↦ ‖∇ ψ₀ (x - fourBumpCenter i)‖ ^ 2 := by
      filter_upwards [hgrad_ae i] with x hx
      rw [hx, gradient_comp_sub]
    rw [integral_congr_ae hcongr]
    refine integral_domainMeasure_comp_sub (g := fun y ↦ ‖∇ ψ₀ y‖ ^ 2)
      (c := fourBumpCenter i) fun x hx ↦ ?_
    rw [gradient_eq_zero_of_notMem_tsupport (hnot_tsupp_compl i hx), norm_zero, sq, mul_zero]
  have hb_eq (i : Fin 4) :
      ∫ x, (primalValue (u i) x) ^ 2 ∂(domainMeasure (ballDomain 0 1)) = b := by
    have hcongr : (fun x ↦ (primalValue (u i) x) ^ 2) =ᵐ[domainMeasure (ballDomain 0 1)]
        fun x ↦ (ψ₀ (x - fourBumpCenter i)) ^ 2 := by
      filter_upwards [hval_ae i] with x hx
      rw [hx]
    rw [integral_congr_ae hcongr]
    refine integral_domainMeasure_comp_sub (g := fun y ↦ (ψ₀ y) ^ 2)
      (c := fourBumpCenter i) fun x hx ↦ ?_
    have hz : ψ₀ (x - fourBumpCenter i) = 0 :=
      Function.notMem_support.mp (fun hm ↦ hnot_tsupp_compl i hx (subset_closure hm))
    rw [hz, sq, mul_zero]
  have hc4_eq (i : Fin 4) :
      ∫ x, (primalValue (u i) x) ^ 4 ∂(domainMeasure (ballDomain 0 1)) = c4 := by
    have hcongr : (fun x ↦ (primalValue (u i) x) ^ 4) =ᵐ[domainMeasure (ballDomain 0 1)]
        fun x ↦ (ψ₀ (x - fourBumpCenter i)) ^ 4 := by
      filter_upwards [hval_ae i] with x hx
      rw [hx]
    rw [integral_congr_ae hcongr]
    refine integral_domainMeasure_comp_sub (g := fun y ↦ (ψ₀ y) ^ 4)
      (c := fourBumpCenter i) fun x hx ↦ ?_
    have hz : ψ₀ (x - fourBumpCenter i) = 0 :=
      Function.notMem_support.mp (fun hm ↦ hnot_tsupp_compl i hx (subset_closure hm))
    rw [hz, zero_pow (by norm_num)]
  have hdisj_val (i j : Fin 4) (hij : i ≠ j) :
      ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
        primalValue (u i) x = 0 ∨ primalValue (u j) x = 0 := by
    filter_upwards [hval_ae i, hval_ae j] with x hxi hxj
    rw [hxi, hxj]
    by_cases hmem : x ∈ Metric.closedBall (fourBumpCenter i) (1 / 8)
    · right
      have hnotj : x ∉ Metric.closedBall (fourBumpCenter j) (1 / 8) :=
        Set.disjoint_left.mp (disjoint_closedBall_fourBumpCenter hij) hmem
      have hnot_tsupp : x ∉ tsupport (ψ j) := fun hm ↦ hnotj (hψ_tsupp j hm)
      exact Function.notMem_support.mp (fun hm ↦ hnot_tsupp (subset_closure hm))
    · left
      have hnot_tsupp : x ∉ tsupport (ψ i) := fun hm ↦ hmem (hψ_tsupp i hm)
      exact Function.notMem_support.mp (fun hm ↦ hnot_tsupp (subset_closure hm))
  have hdisj_grad (i j : Fin 4) (hij : i ≠ j) :
      ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
        primalGradient (u i) x = 0 ∨ primalGradient (u j) x = 0 := by
    filter_upwards [hgrad_ae i, hgrad_ae j] with x hxi hxj
    rw [hxi, hxj]
    by_cases hmem : x ∈ Metric.closedBall (fourBumpCenter i) (1 / 8)
    · right
      have hnotj : x ∉ Metric.closedBall (fourBumpCenter j) (1 / 8) :=
        Set.disjoint_left.mp (disjoint_closedBall_fourBumpCenter hij) hmem
      exact gradient_eq_zero_of_notMem_tsupport (fun hm ↦ hnotj (hψ_tsupp j hm))
    · left
      exact gradient_eq_zero_of_notMem_tsupport (fun hm ↦ hmem (hψ_tsupp i hm))
  have hinner_val (i j : Fin 4) (hij : i ≠ j) :
      inner ℝ (primalValue (u i)) (primalValue (u j)) = 0 := by
    rw [inner_dualSpace_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hdisj_val i j hij] with x hx
    rcases hx with h0 | h0 <;> simp [h0]
  have hinner_grad (i j : Fin 4) (hij : i ≠ j) :
      inner ℝ (primalGradient (u i)) (primalGradient (u j)) = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hdisj_grad i j hij] with x hx
    rcases hx with h0 | h0 <;> simp [h0]
  have hval_ne (i : Fin 4) : primalValue (u i) ≠ 0 := by
    intro h0
    have hb0 : b = 0 := by
      rw [← hb_eq i, integral_primalValue_sq, h0, norm_zero, sq, mul_zero]
    exact hb_pos.ne' hb0
  have hu_ne (i : Fin 4) : u i ≠ 0 := by
    intro h0
    apply hval_ne i
    rw [h0, primalValue_zero]
  exact ⟨u, negLap, a, b, c4, ha_pos, hb_pos, hc4_pos, hnonneg, ha_eq, hb_eq, hc4_eq,
    hdisj_val, hdisj_grad, hinner_val, hinner_grad, hibp, hu_ne, hval_ne⟩

end Papers.arxiv_2110_00994
