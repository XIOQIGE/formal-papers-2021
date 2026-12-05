/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import «Papers».arxiv_2104_05870.DomainAndViscosity

import PaperLib.Analysis.Viscosity.Semijet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Section 2 Counterexamples and Standing-Hypothesis Non-Vacuity Witness

This module formalizes the Section 2 counterexamples and non-vacuity verification for
`arXiv:2104.05870` on the carriers defined in `DomainAndViscosity`:

1. `theorem2_1_noncoercive_counterexample`: Assumption 2.1 (`VanishingViscosityAssumptions`)
   does not enforce genuine coercivity of $F(\mathbf{x}, s, \mathbf{p})$ in $\mathbf{p}$;
   $F(x, s, p) = s - |p|^2 - 1$ on $(-1, 1)$ with $f = 0$ has unique viscosity solution
   $u \equiv 1$, bounded away from $0$ in $L^\infty$ for every continuous boundary-matching
   $u^\epsilon$.
2. `theorem2_1_corner_counterexample`: on $\Omega = (-R, R)^d$ with $d \ge 2$, even the
   coercive strictly monotone Hamiltonian $F(\mathbf{x}, s, \mathbf{p}) = s + |\mathbf{p}|^2 - 1$
   with $f = 0$ admits no classical $C^2(\overline{\Omega})$ solution to the viscous Dirichlet
   problem \eqref{2.1} at the cube corners.
3. `remark2_1_counterexample`: for $d = 1$, $R = 1$, $F(x, s, p) = s - 1$, $f = 0$, Assumption 2.1
   holds, the unique viscosity solution is $u \equiv 1$, the unique $C^\infty([-1, 1])$ viscous
   solution is $u^\epsilon(x) = 1 - \cosh(x/\sqrt{\epsilon})/\cosh(1/\sqrt{\epsilon})$, and
   both $u^\epsilon$ and any continuous boundary-matching family violate both $L^\infty$
   convergence and the $O(\epsilon^{1/2})$ rate of Remark 2.1.
4. `vanishingViscosityAssumptions_nonvacuous`: standing-hypothesis non-vacuity witness for
   $F(\mathbf{x}, s, \mathbf{p}) = s + |\mathbf{p}|^2$, $f = 0$ in all dimensions $d \ge 1$.

## Main declarations

* `Papers.«arxiv-2104.05870».theorem2_1_noncoercive_counterexample`
* `Papers.«arxiv-2104.05870».theorem2_1_corner_counterexample`
* `Papers.«arxiv-2104.05870».remark2_1_counterexample`
* `Papers.«arxiv-2104.05870».vanishingViscosityAssumptions_nonvacuous`

## Source correspondence

Corresponds to Section 2 of `paper-revision-no_color.tex`
(`arXiv:2104.05870`): Assumption 2.1 (`\label{assumption 2}`, lines 370--384), Theorem 2.1
(`\label{Theorem vis}`, lines 386--406), and Remark 2.1 (lines 414--420).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ENNReal Gradient

namespace Papers.arxiv_2104_05870

section ViscosityCounterexamples

private lemma eLpNorm_sub_one_ge_one_of_zero_bdry {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hcont : ContinuousOn g (cubeClosed 1 1))
    (hfr : ∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), g x = 0) :
    (1 : ℝ≥0∞) ≤ eLpNorm (fun x ↦ g x - 1) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      eLpNorm (fun x ↦ g x - 1) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ≠ ⊤ := by
  let μ := volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))
  have hsub_cont : ContinuousOn (fun x ↦ g x - 1) (cubeClosed 1 1) := hcont.sub continuousOn_const
  obtain ⟨B, hB⟩ := (isCompact_cubeClosed 1 1).exists_bound_of_continuousOn hsub_cont
  have hae_B : ∀ᵐ x ∂μ, ‖g x - 1‖ ≤ B := by
    rw [ae_restrict_iff' (cubeOpen 1 1).isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ hB x (cubeOpen_subset_cubeClosed 1 1 hx)
  have hm_sub : AEStronglyMeasurable (fun x ↦ g x - 1) μ :=
    ContinuousOn.aestronglyMeasurable (hsub_cont.mono (cubeOpen_subset_cubeClosed 1 1))
      (cubeOpen 1 1).isOpen.measurableSet
  have hlt_top : eLpNorm (fun x ↦ g x - 1) ⊤ μ ≠ ⊤ := by
    rw [eLpNorm_exponent_top hm_sub]
    exact ne_of_lt ((eLpNormEssSup_le_of_ae_bound hae_B).trans_lt ENNReal.ofReal_lt_top)
  have hge_one : (1 : ℝ≥0∞) ≤ eLpNorm (fun x ↦ g x - 1) ⊤ μ := by
    have hsub_ofReal : ∀ η : ℝ, 0 < η → η < 1 →
        ENNReal.ofReal η ≤ eLpNorm (fun x ↦ g x - 1) ⊤ μ := by
      intro η hη0 hη1
      let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hx₀0 : x₀ 0 = 1 := by simp [x₀]
      have hx₀_cl : x₀ ∈ cubeClosed 1 1 := fun i ↦ by fin_cases i; simp [x₀]
      have hx₀_fr : x₀ ∈ frontier (cubeOpen 1 1 : Set _) := by
        rw [frontier_cubeOpen_eq 1 one_pos]
        refine ⟨hx₀_cl, fun ho ↦ ?_⟩
        have h0 := ho 0
        rw [hx₀0, mem_Ioo] at h0
        linarith [h0.2]
      have hux₀ : g x₀ = 0 := hfr x₀ hx₀_fr
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.1 (hcont x₀ hx₀_cl) (1 - η) (sub_pos.2 hη1)
      let U : Set (EuclideanSpace ℝ (Fin 1)) :=
        (cubeOpen 1 1 : Set _) ∩ Metric.ball x₀ δ
      have hU_open : IsOpen U := (cubeOpen 1 1).isOpen.inter Metric.isOpen_ball
      have hU_ne : U.Nonempty := by
        let t : ℝ := min (1 / 2) (δ / 2)
        have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
        have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
        refine ⟨(1 - t) • x₀, fun i ↦ ?_, ?_⟩
        · fin_cases i
          change (1 - t) * x₀ 0 ∈ Ioo (-1 : ℝ) 1
          rw [hx₀0, mul_one, mem_Ioo]
          exact ⟨by linarith, by linarith⟩
        · rw [Metric.mem_ball, dist_eq_norm,
            show (1 - t) • x₀ - x₀ = (-t) • x₀ by module, norm_smul,
            Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0.le]
          have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
          rw [hx₀_norm, mul_one]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
      have hμU_pos : 0 < μ U := by
        rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.2 inter_subset_left]
        exact hU_open.measure_pos volume hU_ne
      have hae_le := ae_le_eLpNormEssSup (f := fun x ↦ g x - 1) (μ := μ)
      have hnot : ¬ ∀ᵐ y ∂μ, y ∉ U := by rw [ae_iff]; simpa using hμU_pos.ne'
      rw [Filter.not_eventually] at hnot
      obtain ⟨y, hy_mem⟩ := (hae_le.and_frequently hnot).exists
      have hy_U : y ∈ U := by simpa using hy_mem.2
      have hy_dist : |g y - 0| < 1 - η := by
        simpa [Real.dist_eq, hux₀] using hδ (cubeOpen_subset_cubeClosed 1 1 hy_U.1) hy_U.2
      have hy_abs : η < |g y - 1| := by
        linarith [(abs_lt.1 hy_dist).2, le_abs_self (1 - g y), neg_le_abs (g y - 1)]
      have hy_enorm : ENNReal.ofReal η ≤ ‖g y - 1‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hy_abs.le
      exact hy_enorm.trans (hy_mem.1.trans eLpNormEssSup_le_eLpNorm_top)
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop
        (𝓝 (ENNReal.ofReal 1)) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1) using 1
          ext n; simp [Function.comp_apply, Nat.cast_add]; ring
        simpa using tendsto_const_nhds.sub h0
      exact (ENNReal.continuous_ofReal.tendsto 1).comp hreal
    rw [ENNReal.ofReal_one] at htend
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦
      hsub_ofReal (1 - 1 / ((n : ℝ) + 2)) (by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [one_div_le_one_div_of_le (by norm_num) hn]) (sub_lt_self 1 (by positivity)))
  exact ⟨hge_one, hlt_top⟩

private lemma coercive_of_unit_deriv {d : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hds : ∀ x s p, deriv (fun t ↦ F x t p) s = 1)
    (hgx : ∀ x s p, gradWithin d R (fun y ↦ F y s p) x = 0) (M : ℝ) :
    ∃ P : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)),
      x ∈ cubeClosed d R → P ≤ ‖p‖ →
      M ≤ F x s p ^ 2 + deriv (fun t ↦ F x t p) s * ‖p‖ ^ 2 +
        ⟪gradWithin d R (fun y ↦ F y s p) x, p⟫_ℝ := by
  refine ⟨√(max M 0), fun x s p _ hp ↦ ?_⟩
  have hp2 : max M 0 ≤ ‖p‖ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    rwa [Real.sq_sqrt (le_max_right M 0)] at this
  rw [hds x s p, hgx x s p, inner_zero_left, add_zero, one_mul]
  nlinarith [sq_nonneg (F x s p), le_max_left M 0, hp2]

private lemma sub_one_vva_and_vis_sol {c : ℝ} (hc : 0 ≤ c) :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ s p ↦ s - c * ‖p‖ ^ 2 - 1
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      F q.1 q.2.1 q.2.2) ∧
    VanishingViscosityAssumptions 1 1 F 0 ∧
    IsViscositySolution 1 1 F 0 (fun _ ↦ 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsViscositySolution 1 1 F 0 u → ∀ x ∈ cubeClosed 1 1, u x = 1) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ s p ↦ s - c * ‖p‖ ^ 2 - 1
  have hF_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      F q.1 q.2.1 q.2.2) :=
    ((contDiff_fst.comp contDiff_snd).sub
      (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).norm_sq ℝ))).sub contDiff_const
  have hds : ∀ (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ) (p : EuclideanSpace ℝ (Fin 1)),
      deriv (fun t ↦ F x t p) s = 1 := fun _ s p ↦ by simp [F]
  have hVVA : VanishingViscosityAssumptions 1 1 F 0 :=
    { exists_alpha := ⟨1, one_pos, fun x _ s p ↦ by simp [hds x s p]⟩
      coercive := coercive_of_unit_deriv hds (fun x s p ↦ by simp [F, gradWithin_def])
      exists_strict_subsolution := ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ by
        simp [F]⟩ }
  have hzero_gradWithin : ∀ (c₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)), x₀ ∈ cubeClosed 1 1 →
      gradWithin 1 1 (fun y ↦ c₀ + ‖y - x₀‖ ^ 2) x₀ = 0 := by
    intro c₀ x₀ hx₀
    have hmin : IsLocalMin (fun y : EuclideanSpace ℝ (Fin 1) ↦ c₀ + ‖y - x₀‖ ^ 2) x₀ :=
      Eventually.of_forall fun y ↦ by simp
    have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ c₀ + ‖y - x₀‖ ^ 2) x₀ :=
      (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).differentiable
        one_ne_zero x₀
    rw [gradWithin_def,
      hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_cubeClosed 1 one_pos x₀ hx₀),
      hmin.fderiv_eq_zero, map_zero]
  have hsol1 : IsViscositySolution 1 1 F 0 (fun _ ↦ 1) := by
    refine ⟨⟨continuousOn_const, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩,
        ⟨continuousOn_const, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun _ ↦ ?_⟩⟩⟩
    · obtain ⟨_, _, hev⟩ := strictTouchesFromAboveOn_iff.1 htouch
      have hnhds : cubeClosed 1 1 ∈ 𝓝 x₀ :=
        Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hx₀) (cubeOpen_subset_cubeClosed 1 1)
      have hmax : IsLocalMax ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) - φ) x₀ := by
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev, hnhds] with y hy hycl
        dsimp only [Pi.sub_apply]
        by_cases hyx : y = x₀
        · subst hyx; rfl
        · linarith [hy hycl hyx, strictTouchesFromAboveOn_iff.1 htouch |>.2.1]
      have hφ_at : DifferentiableAt ℝ φ x₀ :=
        (hφ.differentiableOn one_ne_zero).differentiableAt hnhds
      have hfd0 : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) - fderiv ℝ φ x₀ = 0 :=
        hmax.hasFDerivAt_eq_zero ((hasFDerivAt_const (1 : ℝ) x₀).sub hφ_at.hasFDerivAt)
      have hφ0 : fderiv ℝ φ x₀ = 0 := by simpa using hfd0
      have hg0 : gradWithin 1 1 φ x₀ = 0 := by
        rw [gradWithin_eq_gradient_of_mem_cubeOpen 1 1 hx₀, gradient, hφ0, map_zero]
      simp [F, hg0]
    · exact min_le_of_left_le (by simp [F, mul_nonneg hc (sq_nonneg _)])
    · obtain ⟨_, _, hev⟩ := strictTouchesFromBelowOn_iff.1 htouch
      have hnhds : cubeClosed 1 1 ∈ 𝓝 x₀ :=
        Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hx₀) (cubeOpen_subset_cubeClosed 1 1)
      have hmin : IsLocalMin ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) - φ) x₀ := by
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev, hnhds] with y hy hycl
        dsimp only [Pi.sub_apply]
        by_cases hyx : y = x₀
        · subst hyx; rfl
        · linarith [hy hycl hyx, strictTouchesFromBelowOn_iff.1 htouch |>.2.1]
      have hφ_at : DifferentiableAt ℝ φ x₀ :=
        (hφ.differentiableOn one_ne_zero).differentiableAt hnhds
      have hfd0 : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) - fderiv ℝ φ x₀ = 0 :=
        hmin.hasFDerivAt_eq_zero ((hasFDerivAt_const (1 : ℝ) x₀).sub hφ_at.hasFDerivAt)
      have hφ0 : fderiv ℝ φ x₀ = 0 := by simpa using hfd0
      have hg0 : gradWithin 1 1 φ x₀ = 0 := by
        rw [gradWithin_eq_gradient_of_mem_cubeOpen 1 1 hx₀, gradient, hφ0, map_zero]
      simp [F, hg0]
    · exact le_max_of_le_right (by simp)
  have huniq : ∀ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsViscositySolution 1 1 F 0 u → ∀ x ∈ cubeClosed 1 1, u x = 1 := by
    intro u ⟨hsub, hsup⟩
    have hne_cl : (cubeClosed 1 1).Nonempty :=
      ⟨0, cubeOpen_subset_cubeClosed 1 1 (zero_mem_cubeOpen 1 one_pos)⟩
    have hle1 : ∀ x ∈ cubeClosed 1 1, u x ≤ 1 := by
      obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := (isCompact_cubeClosed 1 1).exists_isMaxOn hne_cl hsub.1
      let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ u x₀ + ‖y - x₀‖ ^ 2
      have hφ_cd : ContDiffOn ℝ 1 φ (cubeClosed 1 1) :=
        (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
      have htouch : StrictTouchesFromAboveOn (cubeClosed 1 1) u φ x₀ := by
        rw [strictTouchesFromAboveOn_iff]
        refine ⟨hx₀_cl, by simp [φ], eventually_nhdsWithin_of_forall fun y hy hyne ↦ ?_⟩
        have hle : u y ≤ u x₀ := hx₀_max hy
        have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyne))
        dsimp only [φ]; linarith
      have hg0 := hzero_gradWithin (u x₀) x₀ hx₀_cl
      have hu_x₀ : u x₀ ≤ 1 := by
        by_cases hx₀_open : x₀ ∈ (cubeOpen 1 1 : Set _)
        · have h1 := (hsub.2 φ hφ_cd x₀ htouch).1 hx₀_open
          dsimp only [F, φ] at h1
          rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h1
          linarith
        · have hx₀_fr : x₀ ∈ frontier (cubeOpen 1 1 : Set _) := by
            rw [frontier_cubeOpen_eq 1 one_pos]; exact ⟨hx₀_cl, hx₀_open⟩
          have h2 := (hsub.2 φ hφ_cd x₀ htouch).2 hx₀_fr
          dsimp only [F, φ] at h2
          rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h2
          simp only [Pi.zero_apply, sub_zero, min_def] at h2
          split_ifs at h2 <;> linarith
      exact fun x hx ↦ (hx₀_max hx).trans hu_x₀
    have hge1 : ∀ x ∈ cubeClosed 1 1, 1 ≤ u x := by
      by_contra! hlt
      obtain ⟨x₁, hx₁_cl, hx₁_lt⟩ := hlt
      have hx₁_clos : x₁ ∈ closure (cubeOpen 1 1 : Set _) := by
        rwa [closure_cubeOpen_eq 1 one_pos]
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousWithinAt_iff.1 (hsup.1 x₁ hx₁_cl) (1 - u x₁) (sub_pos.2 hx₁_lt)
      obtain ⟨y₀, hy₀_open, hy₀_dist⟩ := Metric.mem_closure_iff.1 hx₁_clos δ₁ hδ₁_pos
      have hy₀_lt : u y₀ < 1 := by
        have h1 := hδ₁ (cubeOpen_subset_cubeClosed 1 1 hy₀_open) (dist_comm y₀ x₁ ▸ hy₀_dist)
        rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).2]
      have hcont_y₀ : ContinuousAt u y₀ :=
        hsup.1.continuousAt (Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hy₀_open)
          (cubeOpen_subset_cubeClosed 1 1))
      obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.1 (cubeOpen 1 1).isOpen y₀ hy₀_open
      obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ :=
        Metric.continuousAt_iff.1 hcont_y₀ (1 - u y₀) (sub_pos.2 hy₀_lt)
      let r : ℝ := min r₁ r₂
      have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
      obtain ⟨x_min, _, hx_min⟩ := (isCompact_cubeClosed 1 1).exists_isMinOn hne_cl hsup.1
      let M : ℝ := (u y₀ - u x_min + 1) / r ^ 2
      have hM_pos : 0 < M := by
        have hmin_le : u x_min ≤ u y₀ := hx_min (cubeOpen_subset_cubeClosed 1 1 hy₀_open)
        exact div_pos (by linarith) (sq_pos_of_pos hr_pos)
      let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ u y + M * ‖y - y₀‖ ^ 2
      have hg_cont : ContinuousOn g (cubeClosed 1 1) :=
        hsup.1.add (continuousOn_const.mul
          (((continuous_id.sub continuous_const).norm.pow 2).continuousOn))
      obtain ⟨z, hz_cl, hz_min⟩ := (isCompact_cubeClosed 1 1).exists_isMinOn hne_cl hg_cont
      have hz_ball : z ∈ Metric.ball y₀ r := by
        by_contra hnb
        rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnb
        have hsq : r ^ 2 ≤ ‖z - y₀‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hnb 2
        have hgz_ge : u y₀ + 1 ≤ g z := by
          have h1 : M * r ^ 2 ≤ M * ‖z - y₀‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hM_pos.le
          have h2 : M * r ^ 2 = u y₀ - u x_min + 1 := by dsimp [M]; field_simp [hr_pos.ne']
          have h3 : u x_min ≤ u z := hx_min hz_cl
          dsimp [g]; linarith
        have hgz_le : g z ≤ g y₀ := hz_min (cubeOpen_subset_cubeClosed 1 1 hy₀_open)
        have hgy₀ : g y₀ = u y₀ := by simp [g]
        linarith
      have hz_open : z ∈ (cubeOpen 1 1 : Set _) :=
        hr₁_ball (Metric.ball_subset_ball (min_le_left _ _) hz_ball)
      have huz_lt : u z < 1 := by
        have h1 := hr₂_lt (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
        rw [Real.dist_eq] at h1; linarith [(abs_lt.1 h1).2]
      let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ g z - M * ‖y - y₀‖ ^ 2 - ‖y - z‖ ^ 2
      have hφ_cd : ContDiffOn ℝ 1 φ (cubeClosed 1 1) :=
        ((contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sub
          ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
      have htouch : StrictTouchesFromBelowOn (cubeClosed 1 1) u φ z := by
        rw [strictTouchesFromBelowOn_iff]
        refine ⟨hz_cl, by simp [φ, g], eventually_nhdsWithin_of_forall fun y hy hyne ↦ ?_⟩
        have hle : g z ≤ g y := hz_min hy
        have hpos : 0 < ‖y - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyne))
        dsimp only [φ, g] at hle ⊢; linarith
      have hsup_z := (hsup.2 φ hφ_cd z htouch).1 hz_open
      dsimp only [F] at hsup_z
      linarith [mul_nonneg hc (sq_nonneg ‖gradWithin 1 1 φ z‖)]
    exact fun x hx ↦ le_antisymm (hle1 x hx) (hge1 x hx)
  exact ⟨hF_cd, hVVA, hsol1, huniq⟩

/-- **Counterexample 1 to Theorem 2.1 (`\label{Theorem vis}`)**:
Assumption 2.1 (`VanishingViscosityAssumptions`) as stated in `\eqref{assumption 2}` (using
$F^2 + \partial_s F |\mathbf{p}|^2 + \nabla_{\mathbf{x}} F \cdot \mathbf{p} \to +\infty$
rather than $F \to +\infty$) admits the $C^\infty$ Hamiltonian
$F(x, s, p) = s - \|p\|^2 - 1$ on $\Omega = (-1, 1) \subset \mathbb{R}^1$ with $f = 0$.
It satisfies `VanishingViscosityAssumptions 1 1 F 0`, has unique viscosity solution $u \equiv 1$ on
$[-1, 1]$ (which violates classical Dirichlet boundary values $u(\pm 1) = 0$), and every
continuous family $u^\epsilon \in C([-1, 1])$ with $u^\epsilon(\pm 1) = 0$ satisfies
$\|u^\epsilon - u\|_{L^\infty(\Omega)} \ge 1$ and hence cannot converge to $u$ in $L^\infty$. -/
theorem theorem2_1_noncoercive_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ s p ↦ s - ‖p‖ ^ 2 - 1
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      F q.1 q.2.1 q.2.2) ∧
    VanishingViscosityAssumptions 1 1 F 0 ∧
    IsViscositySolution 1 1 F 0 (fun _ ↦ 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsViscositySolution 1 1 F 0 u → ∀ x ∈ cubeClosed 1 1, u x = 1) ∧
    (∀ uEps : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ eps > 0, ContinuousOn (uEps eps) (cubeClosed 1 1) ∧
        ∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), uEps eps x = 0) →
      (∀ eps > 0, (1 : ℝ≥0∞) ≤ eLpNorm (fun x ↦ uEps eps x - 1) ⊤
          (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ∧
        eLpNorm (fun x ↦ uEps eps x - 1) ⊤
          (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ≠ ⊤) ∧
      ¬ Tendsto (fun eps ↦ (eLpNorm (fun x ↦ uEps eps x - 1) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))))).toReal)
        (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨hF_cd, hVVA, hsol1, huniq⟩ := sub_one_vva_and_vis_sol zero_le_one
  refine ⟨by simpa only [one_mul] using hF_cd, by simpa only [one_mul] using hVVA,
    by simpa only [one_mul] using hsol1, by simpa only [one_mul] using huniq,
    fun uEps huEps ↦ ?_⟩
  have hbd : ∀ eps > 0, (1 : ℝ≥0∞) ≤ eLpNorm (fun x ↦ uEps eps x - 1) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      eLpNorm (fun x ↦ uEps eps x - 1) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1)))) ≠ ⊤ :=
    fun eps heps ↦ eLpNorm_sub_one_ge_one_of_zero_bdry (huEps eps heps).1 (huEps eps heps).2
  refine ⟨hbd, fun htend ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun eps heps ↦ ?_)
    obtain ⟨hge, hne⟩ := hbd eps heps
    simpa using ENNReal.toReal_mono hne hge
  linarith

/-- **Counterexample 2 to Theorem 2.1 (`\label{Theorem vis}`)**:
In dimension $d \ge 2$, even for a $C^\infty$ strictly monotone and strongly coercive Hamiltonian
satisfying both `VanishingViscosityAssumptions d R F 0` and
$\lim_{\|\mathbf{p}\| \to \infty} F(\mathbf{x}, s, \mathbf{p}) = +\infty$ (specifically
$F(\mathbf{x}, s, \mathbf{p}) = s + \|\mathbf{p}\|^2 - 1$ with boundary datum $f = 0$), the
viscous Dirichlet problem \eqref{2.1} has no solution $u^\epsilon \in C^2(\overline{\Omega})$ for
any $\epsilon \in \mathbb{R}$, because vanishing on $\partial\Omega$ forces $u^\epsilon$,
$\nabla u^\epsilon$, and $\Delta u^\epsilon$ to vanish along the edges meeting at the corner
$(R, \dots, R) \in \partial\Omega$, giving the incompatible corner limit $-1 = 0$. -/
theorem theorem2_1_corner_counterexample {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ s p ↦ s + ‖p‖ ^ 2 - 1
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) ∧
    VanishingViscosityAssumptions d R F 0 ∧
    (∀ (M : ℝ), ∃ P : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
      (p : EuclideanSpace ℝ (Fin d)), -1 ≤ s → P ≤ ‖p‖ → M ≤ F x s p) ∧
    ∀ (eps : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ 2 u (cubeClosed d R) →
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u x = 0) →
      ¬ (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          -eps * Δ u x + F x (u x) (gradient u x) = 0) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ s p ↦ s + ‖p‖ ^ 2 - 1
  have hF_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) :=
    ((contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).norm_sq ℝ)).sub
      contDiff_const
  have hds : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)),
      deriv (fun t ↦ F x t p) s = 1 := fun _ s p ↦ by simp [F]
  have hVVA : VanishingViscosityAssumptions d R F 0 :=
    { exists_alpha := ⟨1, one_pos, fun x _ s p ↦ by simp [hds x s p]⟩
      coercive := coercive_of_unit_deriv hds (fun x s p ↦ by simp [F, gradWithin_def])
      exists_strict_subsolution := ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ by
        simp [F]⟩ }
  have hcoer : ∀ (M : ℝ), ∃ P : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
      (p : EuclideanSpace ℝ (Fin d)), -1 ≤ s → P ≤ ‖p‖ → M ≤ F x s p := fun M ↦
    ⟨√(max (M + 2) 0), fun _ s p hs hp ↦ by
      have hp2 : max (M + 2) 0 ≤ ‖p‖ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
        rwa [Real.sq_sqrt (le_max_right _ _)] at this
      dsimp only [F]
      linarith [le_max_left (M + 2) 0, hp2]⟩
  refine ⟨hF_cd, hVVA, hcoer, fun eps u hu_cd hu_fr hu_pde ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ R)
  have hc_cl : c ∈ cubeClosed d R := fun _ ↦ right_mem_Icc.2 (by linarith)
  have hc_fr : c ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [frontier_cubeOpen_eq d hR]
    refine ⟨hc_cl, fun ho ↦ ?_⟩
    have h0 := ho ⟨0, by omega⟩
    simp only [c, mem_Ioo] at h0
    linarith [h0.2]
  have huc : u c = 0 := hu_fr c hc_fr
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i z ↦
    fderivWithin ℝ u (cubeClosed d R) z (EuclideanSpace.single i 1)
  have hu_fd : ContDiffOn ℝ 1 (fderivWithin ℝ u (cubeClosed d R)) (cubeClosed d R) :=
    hu_cd.fderivWithin (uniqueDiffOn_cubeClosed d hR) (by norm_num)
  have hg_cd : ∀ i : Fin d, ContDiffOn ℝ 1 (g i) (cubeClosed d R) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
      hu_fd
  have hgrad_edge : ∀ i : Fin d, ∀ t ∈ Icc (0 : ℝ) (2 * R),
      g i (c - t • EuclideanSpace.single i 1) = 0 := by
    intro i t ht
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ c - s • EuclideanSpace.single i 1
    let j : Fin d := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      dsimp [j]
      split_ifs with hi0
      · subst hi0; exact Fin.ne_of_val_ne (by norm_num)
      · exact Ne.symm hi0
    have hγ_fr : ∀ s ∈ Icc (0 : ℝ) (2 * R), γ s ∈ frontier (cubeOpen d R : Set _) := by
      intro s hs
      rw [frontier_cubeOpen_eq d hR]
      refine ⟨fun k ↦ ?_, fun ho ↦ ?_⟩
      · by_cases hki : k = i
        · subst hki
          have hk : γ s k = R - s := by simp [γ, c]
          rw [hk, mem_Icc]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        · have hk : γ s k = R := by simp [γ, c, hki]
          rw [hk]; exact right_mem_Icc.2 (by linarith)
      · have hj := ho j
        have hγj : γ s j = R := by simp [γ, c, hji]
        rw [hγj, mem_Ioo] at hj
        linarith [hj.2]
    have hγ_cl : ∀ s ∈ Icc (0 : ℝ) (2 * R), γ s ∈ cubeClosed d R := fun s hs ↦ by
      have h := hγ_fr s hs
      rw [frontier_cubeOpen_eq d hR] at h
      exact h.1
    have hγ_diff : HasDerivAt γ (-EuclideanSpace.single i 1) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_sub c
    have hu_at : HasFDerivWithinAt u (fderivWithin ℝ u (cubeClosed d R) (γ t))
        (cubeClosed d R) (γ t) :=
      (hu_cd.differentiableOn (by norm_num) (γ t) (hγ_cl t ht)).hasFDerivWithinAt
    have hcomp1 : HasDerivWithinAt (u ∘ γ)
        (fderivWithin ℝ u (cubeClosed d R) (γ t) (-EuclideanSpace.single i 1))
        (Icc 0 (2 * R)) t :=
      hu_at.comp_hasDerivWithinAt t hγ_diff.hasDerivWithinAt hγ_cl
    have hcomp0 : HasDerivWithinAt (u ∘ γ) 0 (Icc 0 (2 * R)) t :=
      (hasDerivWithinAt_const t (Icc 0 (2 * R)) (0 : ℝ)).congr
        (fun s hs ↦ hu_fr (γ s) (hγ_fr s hs))
        (by simp [hu_fr (γ t) (hγ_fr t ht)])
    have hud := uniqueDiffOn_Icc (by positivity : 0 < 2 * R) t ht
    have hneg := (hcomp1.derivWithin hud).symm.trans (hcomp0.derivWithin hud)
    simpa [g, γ] using hneg
  have hgi_c : ∀ i : Fin d, g i c = 0 := fun i ↦ by
    simpa using hgrad_edge i 0 (left_mem_Icc.2 (by positivity))
  have hhess_c : ∀ i : Fin d,
      fderivWithin ℝ (g i) (cubeClosed d R) c (EuclideanSpace.single i 1) = 0 := by
    intro i
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ c - s • EuclideanSpace.single i 1
    have hγ_cl : ∀ s ∈ Icc (0 : ℝ) (2 * R), γ s ∈ cubeClosed d R := by
      intro s hs k
      by_cases hki : k = i
      · subst hki; have hk : γ s k = R - s := by simp [γ, c]
        rw [hk, mem_Icc]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · have hk : γ s k = R := by simp [γ, c, hki]
        rw [hk]; exact right_mem_Icc.2 (by linarith)
    have hγ_diff : HasDerivAt γ (-EuclideanSpace.single i 1) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_sub c
    have hg_at : HasFDerivWithinAt (g i) (fderivWithin ℝ (g i) (cubeClosed d R) c)
        (cubeClosed d R) (γ 0) := by
      have hγ0 : γ 0 = c := by simp [γ]
      rw [hγ0]
      exact ((hg_cd i).differentiableOn one_ne_zero c hc_cl).hasFDerivWithinAt
    have hcomp1 : HasDerivWithinAt (g i ∘ γ)
        (fderivWithin ℝ (g i) (cubeClosed d R) c (-EuclideanSpace.single i 1))
        (Icc 0 (2 * R)) 0 :=
      hg_at.comp_hasDerivWithinAt (0 : ℝ) hγ_diff.hasDerivWithinAt hγ_cl
    have hcomp0 : HasDerivWithinAt (g i ∘ γ) 0 (Icc 0 (2 * R)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 (2 * R)) (0 : ℝ)).congr
        (fun s hs ↦ hgrad_edge i s hs)
        (by simp [γ, hgi_c i])
    have hud := uniqueDiffOn_Icc (by positivity : 0 < 2 * R) 0 (left_mem_Icc.2 (by positivity))
    have hneg := (hcomp1.derivWithin hud).symm.trans (hcomp0.derivWithin hud)
    simpa using hneg
  have hgrad_c : gradWithin d R u c = 0 := by
    ext i
    have hi : gradWithin d R u c i = ⟪gradWithin d R u c, EuclideanSpace.single i 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [hi, inner_gradWithin_single]
    exact hgi_c i
  have hlap_eq : ∀ y ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      Δ u y = ∑ i : Fin d, fderivWithin ℝ (g i) (cubeClosed d R) y (EuclideanSpace.single i 1) := by
    intro y hy
    have hnhds : cubeClosed d R ∈ 𝓝 y :=
      Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hy) (cubeOpen_subset_cubeClosed d R)
    have hfd_eq : fderivWithin ℝ u (cubeClosed d R) =ᶠ[𝓝 y] fderiv ℝ u :=
      Filter.eventually_of_mem ((cubeOpen d R).isOpen.mem_nhds hy) fun z hz ↦
        fderivWithin_of_mem_nhds (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hz)
          (cubeOpen_subset_cubeClosed d R))
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) y :=
      ((hu_fd.differentiableOn one_ne_zero).differentiableAt hnhds).congr_of_eventuallyEq
        hfd_eq.symm
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfd_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply]
    have hgi_eq : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y] g i :=
      hfd_eq.mono fun z hz ↦ by simp [g, hz]
    have h1 := hgi_eq.fderiv_eq (𝕜 := ℝ)
    rw [fderivWithin_of_mem_nhds hnhds]
    exact congrArg (fun L ↦ L (EuclideanSpace.single i 1)) h1
  let σ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • c
  have hσ_mem : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∈ (cubeOpen d R : Set _) := fun t ht i ↦ by
    have hci := hc_cl i; have ht0 := ht.1; have ht1 := ht.2
    simp only [σ, PiLp.smul_apply, smul_eq_mul, mem_Ioo]
    constructor <;> nlinarith [hR, hci.1, hci.2]
  have hσ_cont : Continuous σ := (continuous_const.sub continuous_id).smul continuous_const
  have hσ0 : σ 0 = c := by simp [σ]
  have hc_cl0 : σ 0 ∈ cubeClosed d R := by rw [hσ0]; exact hc_cl
  have hmap : MapsTo σ (Ioo (0 : ℝ) 1) (cubeClosed d R) :=
    fun t ht ↦ cubeOpen_subset_cubeClosed d R (hσ_mem t ht)
  have hu_lim : Tendsto (fun t ↦ u (σ t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have h0 := (hu_cd.continuousOn (σ 0) hc_cl0).comp hσ_cont.continuousWithinAt hmap
    simpa [Function.comp_def, hσ0, huc] using h0.tendsto
  have hgrad_lim : Tendsto (fun t ↦ gradWithin d R u (σ t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hg := continuousOn_gradWithin d hR (hu_cd.of_le (by norm_num))
    simpa [Function.comp_def, hσ0, hgrad_c] using
      ((hg (σ 0) hc_cl0).comp hσ_cont.continuousWithinAt hmap).tendsto
  have hlap_lim : Tendsto (fun t ↦
      ∑ i : Fin d, fderivWithin ℝ (g i) (cubeClosed d R) (σ t) (EuclideanSpace.single i 1))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hterm_lim : ∀ i : Fin d, Tendsto (fun t ↦
        fderivWithin ℝ (g i) (cubeClosed d R) (σ t) (EuclideanSpace.single i 1))
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := fun i ↦ by
      have hfd_i := (hg_cd i).continuousOn_fderivWithin (uniqueDiffOn_cubeClosed d hR) le_rfl
      have hcomp := (hfd_i (σ 0) hc_cl0).comp hσ_cont.continuousWithinAt hmap
      have happ :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto
          _).comp hcomp
      simpa [Function.comp_def, hσ0, hhess_c i] using happ
    suffices h : ∀ s : Finset (Fin d), Tendsto (fun t ↦ ∑ i ∈ s,
        fderivWithin ℝ (g i) (cubeClosed d R) (σ t) (EuclideanSpace.single i 1))
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi, zero_add] using (hterm_lim i).add ih
  have hlim_neg1 : Tendsto (fun t ↦ -eps * (∑ i : Fin d,
        fderivWithin ℝ (g i) (cubeClosed d R) (σ t) (EuclideanSpace.single i 1)) +
      (u (σ t) + ‖gradWithin d R u (σ t)‖ ^ 2 - 1)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (-1)) := by
    simpa using ((tendsto_const_nhds (x := -eps)).mul hlap_lim).add
      ((hu_lim.add (hgrad_lim.norm.pow 2)).sub (tendsto_const_nhds (x := (1 : ℝ))))
  have hev0 : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ),
      -eps * (∑ i : Fin d,
          fderivWithin ℝ (g i) (cubeClosed d R) (σ t) (EuclideanSpace.single i 1)) +
        (u (σ t) + ‖gradWithin d R u (σ t)‖ ^ 2 - 1) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hlap_eq (σ t) (hσ_mem t ht),
      gradWithin_eq_gradient_of_mem_cubeOpen d R (hσ_mem t ht)]
    simpa [F, add_assoc] using hu_pde (σ t) (hσ_mem t ht)
  have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
  have hneg1_eq_0 : (-1 : ℝ) = 0 :=
    tendsto_nhds_unique hlim_neg1 (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  norm_num at hneg1_eq_0

/-- **Counterexample to Remark 2.1 (lines 414--420) and Theorem 2.1**:
For $d = 1$, $R = 1$, $F(x, s, p) = s - 1 \in C^\infty$, and $f = 0 \in C^\infty$,
`VanishingViscosityAssumptions 1 1 F f` holds (`\eqref{assumption 2}` with $\alpha = 1$,
$\partial_s F \equiv 1$, and strict $C^2$ subsolution $\phi \equiv 0$). The unique viscosity
solution is $u \equiv 1$, and for every $\epsilon > 0$ the viscous problem \eqref{2.1} has the
unique classical $C^\infty([-1, 1])$ solution
$u^\epsilon(x) = 1 - \cosh(x / \sqrt{\epsilon}) / \cosh(1 / \sqrt{\epsilon})$, which satisfies
$\|u^\epsilon - u\|_{L^\infty(\Omega)} = 1$ for all $\epsilon > 0$ and hence violates the
$O(\epsilon^{1/2})$ convergence rate $\|u^\epsilon - u\|_{L^\infty(\Omega)} \le C \epsilon^{1/2}$
of Remark 2.1 (as does every continuous family $v^\epsilon$ matching $f = 0$ on $\partial\Omega$).
-/
theorem remark2_1_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ s _ ↦ s - 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let uEps : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun eps x ↦
      1 - Real.cosh (x 0 / Real.sqrt eps) / Real.cosh (1 / Real.sqrt eps)
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      F q.1 q.2.1 q.2.2) ∧
    ContDiff ℝ ⊤ f ∧
    VanishingViscosityAssumptions 1 1 F f ∧
    IsViscositySolution 1 1 F f u ∧
    (∀ v : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsViscositySolution 1 1 F f v → ∀ x ∈ cubeClosed 1 1, v x = u x) ∧
    (∀ eps > 0, ContDiff ℝ ⊤ (uEps eps) ∧
      (∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), uEps eps x = f x) ∧
      (∀ x ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
        -eps * Δ (uEps eps) x + F x (uEps eps x) (gradient (uEps eps) x) = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ 2 v (cubeClosed 1 1) →
        (∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), v x = f x) →
        (∀ x ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
          -eps * Δ v x + F x (v x) (gradient v x) = 0) →
        ∀ x ∈ cubeClosed 1 1, v x = uEps eps x)) ∧
    (¬ ∃ C > 0, ∀ eps ∈ Ioo (0 : ℝ) 1, (eLpNorm (fun x ↦ uEps eps x - u x) ⊤
      (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))))).toReal ≤
        C * Real.sqrt eps) ∧
    (∀ vEps : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ eps ∈ Ioo (0 : ℝ) 1, ContinuousOn (vEps eps) (cubeClosed 1 1) ∧
        ∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), vEps eps x = f x) →
      ¬ ∃ C > 0, ∀ eps ∈ Ioo (0 : ℝ) 1, (eLpNorm (fun x ↦ vEps eps x - u x) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))))).toReal ≤
          C * Real.sqrt eps) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ s _ ↦ s - 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let uEps : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun eps x ↦
    1 - Real.cosh (x 0 / Real.sqrt eps) / Real.cosh (1 / Real.sqrt eps)
  obtain ⟨hF_cd, hVVA, hsol1, huniq⟩ := sub_one_vva_and_vis_sol le_rfl
  have hF_eq : (fun x s p ↦ s - (0 : ℝ) * ‖p‖ ^ 2 - 1) = F := by
    ext x s p; simp [F]
  rw [hF_eq] at hF_cd hVVA hsol1 huniq
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin 1), L y = y 0 := fun y ↦ by
    simp [L, EuclideanSpace.inner_single_left]
  have hL_single : L (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [L]
  have huEps_props : ∀ eps > 0, ContDiff ℝ ⊤ (uEps eps) ∧
      (∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), uEps eps x = f x) ∧
      (∀ x ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
        -eps * Δ (uEps eps) x + F x (uEps eps x) (gradient (uEps eps) x) = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ 2 v (cubeClosed 1 1) →
        (∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), v x = f x) →
        (∀ x ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
          -eps * Δ v x + F x (v x) (gradient v x) = 0) →
        ∀ x ∈ cubeClosed 1 1, v x = uEps eps x) := by
    intro eps heps
    let a : ℝ := 1 / Real.sqrt eps
    let c₁ : ℝ := Real.cosh a
    have hc₁_ne : c₁ ≠ 0 := (Real.cosh_pos a).ne'
    have hu_eq : uEps eps = fun y ↦ 1 + (-(1 / c₁)) * Real.cosh (a * L y) := by
      ext y; dsimp only [uEps, a, c₁]; rw [hL_apply]; ring
    have hu_cd : ContDiff ℝ ⊤ (uEps eps) := by
      rw [hu_eq]
      exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cosh.comp
        (contDiff_const.mul L.contDiff)))
    have hu_fr : ∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
        uEps eps x = f x := by
      intro x hx
      rw [frontier_cubeOpen_eq 1 one_pos] at hx
      have hcc := hx.1 0
      have hoo : ¬ x 0 ∈ Ioo (-1 : ℝ) 1 := fun ho ↦ hx.2 fun i ↦ by fin_cases i; exact ho
      rw [mem_Icc] at hcc; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hoo
      have hx_pm : x 0 = -1 ∨ x 0 = 1 := hoo.imp (fun h ↦ le_antisymm h hcc.1)
        (fun h ↦ le_antisymm hcc.2 h)
      have hcosh : Real.cosh (x 0 / Real.sqrt eps) = Real.cosh (1 / Real.sqrt eps) := by
        rcases hx_pm with hm | hp
        · rw [hm, neg_div, Real.cosh_neg]
        · rw [hp]
      simp [uEps, f, hcosh, (Real.cosh_pos _).ne']
    have hu_pde : ∀ x ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
        -eps * Δ (uEps eps) x + F x (uEps eps x) (gradient (uEps eps) x) = 0 := by
      intro x _
      have hfd1 : ∀ y, fderiv ℝ (uEps eps) y = (-(a / c₁ * Real.sinh (a * L y))) • L := by
        intro y
        have hd : HasFDerivAt (fun z ↦ 1 + (-(1 / c₁)) * Real.cosh (a * L z))
            ((-(1 / c₁)) • (Real.sinh (a * L y) • (a • L))) y :=
          (((Real.hasDerivAt_cosh (a * L y)).comp_hasFDerivAt y
            (L.hasFDerivAt.const_mul a)).const_mul (-(1 / c₁))).const_add 1
        rw [hu_eq, hd.fderiv]
        ext v; simp [smul_apply]; ring
      have hfun : (fun y ↦ fderiv ℝ (uEps eps) y (EuclideanSpace.single 0 (1 : ℝ))) =
          fun y ↦ -(a / c₁) * Real.sinh (a * L y) := by
        ext y; rw [hfd1 y, smul_apply, hL_single, smul_eq_mul]; ring
      have hfd2_raw : HasFDerivAt (fun y ↦ -(a / c₁) * Real.sinh (a * L y))
          ((-(a / c₁)) • (Real.cosh (a * L x) • (a • L))) x :=
        ((Real.hasDerivAt_sinh (a * L x)).comp_hasFDerivAt x
          (L.hasFDerivAt.const_mul a)).const_mul (-(a / c₁))
      have hfd2 : fderiv ℝ (fun y ↦ fderiv ℝ (uEps eps) y (EuclideanSpace.single 0 (1 : ℝ))) x =
          (-(a ^ 2 / c₁ * Real.cosh (a * L x))) • L := by
        rw [hfun, hfd2_raw.fderiv]
        ext v; simp [smul_apply]; ring
      have hu_fderiv_cd : ContDiff ℝ 1 (fderiv ℝ (uEps eps)) := hu_cd.fderiv_right (by simp)
      have hlap_cd : DifferentiableAt ℝ (fderiv ℝ (uEps eps)) x :=
        hu_fderiv_cd.differentiable one_ne_zero x
      have hlap : Δ (uEps eps) x = -(a ^ 2 / c₁ * Real.cosh (a * x 0)) := by
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
          (EuclideanSpace.basisFun (Fin 1) ℝ) hlap_cd,
          Fin.sum_univ_one, EuclideanSpace.basisFun_apply]
        simp [hfd2, hL_single, hL_apply]
      have ha2 : a ^ 2 = 1 / eps := by
        dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt heps.le]
      dsimp only [F, uEps]
      rw [hlap, ha2, show x 0 / Real.sqrt eps = a * x 0 by dsimp [a]; ring]
      change -eps * -((1 / eps) / c₁ * Real.cosh (a * x 0)) +
        ((1 - Real.cosh (a * x 0) / c₁) - 1) = 0
      field_simp [heps.ne', hc₁_ne]; ring
    refine ⟨hu_cd, hu_fr, hu_pde, fun v hv_cd hv_fr hv_pde x hx ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := v - uEps eps
    have hw_cont : ContinuousOn w (cubeClosed 1 1) :=
      hv_cd.continuousOn.sub hu_cd.continuous.continuousOn
    have hne_cl : (cubeClosed 1 1).Nonempty :=
      ⟨0, cubeOpen_subset_cubeClosed 1 1 (zero_mem_cubeOpen 1 one_pos)⟩
    have hw_pde : ∀ y ∈ (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ContDiffAt ℝ 2 w y ∧ -eps * Δ w y + w y = 0 := by
      intro y hy
      have hy_nhds : cubeClosed 1 1 ∈ 𝓝 y :=
        Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hy) (cubeOpen_subset_cubeClosed 1 1)
      have hv_at : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt hy_nhds
      have hu_at : ContDiffAt ℝ 2 (uEps eps) y :=
        (hu_cd.of_le le_top).contDiffAt
      have hsub := hv_at.laplacian_sub hu_at
      refine ⟨hv_at.sub hu_at, ?_⟩
      change -eps * Δ (v - uEps eps) y + (v y - uEps eps y) = 0
      rw [hsub]
      linarith [hv_pde y hy, hu_pde y hy]
    obtain ⟨xmax, hxmax_cl, hxmax⟩ := (isCompact_cubeClosed 1 1).exists_isMaxOn hne_cl hw_cont
    have hw_le0 : w xmax ≤ 0 := by
      by_cases hxo : xmax ∈ (cubeOpen 1 1 : Set _)
      · have hnhds : cubeClosed 1 1 ∈ 𝓝 xmax :=
          Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hxo)
            (cubeOpen_subset_cubeClosed 1 1)
        have hloc : IsLocalMax w xmax :=
          Eventually.mono hnhds fun y hy ↦ hxmax hy
        have hlap_le := TauCeti.laplacian_nonpos_of_isLocalMax (hw_pde xmax hxo).1 hloc
        nlinarith [(hw_pde xmax hxo).2, heps]
      · have hxf : xmax ∈ frontier (cubeOpen 1 1 : Set _) := by
          rw [frontier_cubeOpen_eq 1 one_pos]; exact ⟨hxmax_cl, hxo⟩
        simp [w, hv_fr xmax hxf, hu_fr xmax hxf]
    obtain ⟨xmin, hxmin_cl, hxmin⟩ := (isCompact_cubeClosed 1 1).exists_isMinOn hne_cl hw_cont
    have hw_ge0 : 0 ≤ w xmin := by
      by_cases hxo : xmin ∈ (cubeOpen 1 1 : Set _)
      · have hnhds : cubeClosed 1 1 ∈ 𝓝 xmin :=
          Filter.mem_of_superset ((cubeOpen 1 1).isOpen.mem_nhds hxo)
            (cubeOpen_subset_cubeClosed 1 1)
        have hloc : IsLocalMin w xmin :=
          Eventually.mono hnhds fun y hy ↦ hxmin hy
        have hlap_ge := TauCeti.laplacian_nonneg_of_isLocalMin (hw_pde xmin hxo).1 hloc
        nlinarith [(hw_pde xmin hxo).2, heps]
      · have hxf : xmin ∈ frontier (cubeOpen 1 1 : Set _) := by
          rw [frontier_cubeOpen_eq 1 one_pos]; exact ⟨hxmin_cl, hxo⟩
        simp [w, hv_fr xmin hxf, hu_fr xmin hxf]
    exact sub_eq_zero.1 (le_antisymm ((hxmax hx).trans hw_le0) (hw_ge0.trans (hxmin hx)))
  have hno_rate : ∀ vEps : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ eps ∈ Ioo (0 : ℝ) 1, ContinuousOn (vEps eps) (cubeClosed 1 1) ∧
        ∀ x ∈ frontier (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))), vEps eps x = f x) →
      ¬ ∃ C > 0, ∀ eps ∈ Ioo (0 : ℝ) 1, (eLpNorm (fun x ↦ vEps eps x - u x) ⊤
        (volume.restrict (cubeOpen 1 1 : Set (EuclideanSpace ℝ (Fin 1))))).toReal ≤
          C * Real.sqrt eps := by
    intro vEps hvEps ⟨C, hC, hbdC⟩
    let eps : ℝ := min (1 / 2) (1 / (4 * C ^ 2 + 1))
    have heps_mem : eps ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    obtain ⟨hge, hne⟩ := eLpNorm_sub_one_ge_one_of_zero_bdry (hvEps eps heps_mem).1
      (hvEps eps heps_mem).2
    have h1_le : (1 : ℝ) ≤ C * Real.sqrt eps :=
      (by simpa using ENNReal.toReal_mono hne hge : (1 : ℝ) ≤ _).trans (hbdC eps heps_mem)
    have h1_sq : (1 : ℝ) ≤ C ^ 2 * eps := by
      have := pow_le_pow_left₀ zero_le_one h1_le 2
      rwa [one_pow, mul_pow, Real.sq_sqrt heps_mem.1.le] at this
    have heps_le : eps ≤ 1 / (4 * C ^ 2 + 1) := min_le_right _ _
    have hmul_le : C ^ 2 * eps ≤ C ^ 2 / (4 * C ^ 2 + 1) := by
      calc C ^ 2 * eps ≤ C ^ 2 * (1 / (4 * C ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left heps_le (sq_nonneg C)
        _ = C ^ 2 / (4 * C ^ 2 + 1) := by ring
    have hlt1 : C ^ 2 / (4 * C ^ 2 + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith [sq_nonneg C])
    linarith
  refine ⟨hF_cd, contDiff_const, hVVA, hsol1, huniq, huEps_props,
    hno_rate uEps fun eps heps ↦ ⟨(huEps_props eps heps.1).1.continuous.continuousOn,
      (huEps_props eps heps.1).2.1⟩, hno_rate⟩

/-- **Standing-hypothesis non-vacuity witness for Assumption 2.1 (`VanishingViscosityAssumptions`)
and (1.1)--(1.2) / (2.1)**:
For every dimension $d \in \mathbb{N}$ (in particular $d \ge 1$) and radius $R > 0$, the smooth
strictly monotone coercive Hamiltonian $F(\mathbf{x}, s, \mathbf{p}) = s + \|\mathbf{p}\|^2$ with
boundary datum $f \equiv 0$ satisfies all standing hypotheses ($F \in C^\infty$, $f \in C^\infty$,
`VanishingViscosityAssumptions d R F f`, using the strict subsolution
$\phi(\mathbf{x}) = -\delta \prod_{i=1}^d (R^2 - x_i^2)^2$), admits the viscosity solution
$u \equiv 0$, and admits the classical $C^\infty$ viscous solution $u^\epsilon \equiv 0$ for every
$\epsilon > 0$. -/
theorem vanishingViscosityAssumptions_nonvacuous (d : ℕ) {R : ℝ} (hR : 0 < R) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ s p ↦ s + ‖p‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → ℝ := 0
    let u : EuclideanSpace ℝ (Fin d) → ℝ := 0
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) ∧
    ContDiff ℝ ⊤ f ∧
    VanishingViscosityAssumptions d R F f ∧
    IsViscositySolution d R F f u ∧
    ∀ eps : ℝ, 0 < eps →
      ContDiff ℝ ⊤ u ∧
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u x = f x) ∧
      (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        -eps * Δ u x + F x (u x) (gradient u x) = 0) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ s p ↦ s + ‖p‖ ^ 2
  have hF_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) :=
    (contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).norm_sq ℝ)
  have hds : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)),
      deriv (fun t ↦ F x t p) s = 1 := fun _ s p ↦ by simp [F]
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ i : Fin d, (R ^ 2 - x i ^ 2)
  have hw_cd : ContDiff ℝ ⊤ w := by
    suffices h : ∀ s : Finset (Fin d), ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (R ^ 2 - x i ^ 2)) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      have hcoord : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
        simpa [EuclideanSpace.inner_single_left] using
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
      exact (contDiff_const.sub (hcoord.pow 2)).mul ih
  have hgrad_cont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hw_cd.continuous_fderiv (by simp))
  obtain ⟨K, hK⟩ := (isCompact_cubeClosed d R).exists_bound_of_continuousOn hgrad_cont.continuousOn
  let K₀ : ℝ := max K 0
  let δ : ℝ := 1 / (4 * K₀ ^ 2 + 1)
  have hδ : 0 < δ := by positivity
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -δ * w x ^ 2
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.mul (hw_cd.pow 2)
  have hVVA : VanishingViscosityAssumptions d R F 0 :=
    { exists_alpha := ⟨1, one_pos, fun x _ s p ↦ by simp [hds x s p]⟩
      coercive := coercive_of_unit_deriv hds (fun x s p ↦ by simp [F, gradWithin_def])
      exists_strict_subsolution := ⟨φ, (hφ_cd.of_le le_top).contDiffOn,
        fun x hx ↦ by
          rw [frontier_cubeOpen_eq d hR] at hx
          have hex : ∃ i : Fin d, x i ^ 2 = R ^ 2 := by
            by_contra hall
            push Not at hall
            refine hx.2 fun i ↦ ?_
            have hcc := hx.1 i
            have hne : x i ^ 2 ≠ R ^ 2 := hall i
            rw [mem_Icc] at hcc; rw [mem_Ioo]
            exact ⟨lt_of_le_of_ne hcc.1 fun h ↦ hne (by rw [← h]; ring),
              lt_of_le_of_ne hcc.2 fun h ↦ hne (by rw [h])⟩
          obtain ⟨i, hi⟩ := hex
          have hw0 : w x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])
          simp [φ, hw0],
        fun x hx ↦ by
          have hx_cl : x ∈ cubeClosed d R := cubeOpen_subset_cubeClosed d R hx
          have hw_pos : 0 < w x := Finset.prod_pos fun i _ ↦ by
            have hxi := hx i
            rw [mem_Ioo] at hxi
            nlinarith [hxi.1, hxi.2]
          have hw_diff : DifferentiableAt ℝ w x := hw_cd.differentiable (by simp) x
          have hfd_φ : fderiv ℝ φ x = (-2 * δ * w x) • fderiv ℝ w x := by
            have hd : HasFDerivAt (fun y ↦ -δ * (w y * w y))
                ((-δ) • (w x • fderiv ℝ w x + w x • fderiv ℝ w x)) x :=
              (hw_diff.hasFDerivAt.mul hw_diff.hasFDerivAt).const_mul (-δ)
            have hφ_eq : φ = fun y ↦ -δ * (w y * w y) := by ext y; dsimp [φ]; ring
            rw [hφ_eq, hd.fderiv]
            ext v; simp [smul_apply]; ring
          have hgrad_φ : gradient φ x = (-2 * δ * w x) • gradient w x := by
            simp only [gradient, hfd_φ, map_smul]
          have hnorm_sq : ‖gradient φ x‖ ^ 2 = 4 * δ ^ 2 * w x ^ 2 * ‖gradient w x‖ ^ 2 := by
            rw [hgrad_φ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            ring
          have hKw : ‖gradient w x‖ ^ 2 ≤ K₀ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((hK x hx_cl).trans (le_max_left _ _)) 2
          have hbd_grad : ‖gradient φ x‖ ^ 2 ≤ 4 * δ ^ 2 * w x ^ 2 * K₀ ^ 2 := by
            rw [hnorm_sq]; exact mul_le_mul_of_nonneg_left hKw (by positivity)
          have hF_le : F x (φ x) (gradient φ x) ≤ δ * w x ^ 2 * (4 * δ * K₀ ^ 2 - 1) := by
            dsimp only [F, φ]; linarith only [hbd_grad]
          have hneg : 4 * δ * K₀ ^ 2 - 1 < 0 := by
            dsimp [δ]
            have hpos : (0 : ℝ) < 1 / (4 * K₀ ^ 2 + 1) := by positivity
            have : 4 * (1 / (4 * K₀ ^ 2 + 1)) * K₀ ^ 2 - 1 = -(1 / (4 * K₀ ^ 2 + 1)) := by
              field_simp; ring
            linarith
          exact hF_le.trans_lt (mul_neg_of_pos_of_neg (mul_pos hδ (sq_pos_of_pos hw_pos)) hneg)⟩ }
  have hvis0 : IsViscositySolution d R F 0 0 :=
    isViscositySolution_of_classical d R contDiff_const.contDiffOn
      (fun x _ ↦ by simp [F]) (fun _ _ ↦ rfl)
  refine ⟨hF_cd, contDiff_const, hVVA, hvis0, fun eps _ ↦ ⟨contDiff_const, fun _ _ ↦ rfl,
    fun x _ ↦ by
      rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ (0 : ℝ) from rfl, laplacian_const]
      simp⟩⟩

end ViscosityCounterexamples

end Papers.arxiv_2104_05870
