module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2103_15993.Defs
public import Papers.arxiv_2103_15993.Preliminaries
public import Papers.arxiv_2103_15993.TrustRegionProps

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Convergence and Complexity of the Nonsmooth Trust-Region Algorithm

Formalization of Sections 3.3–3.4 of Aravkin, Baraldi, and Orban, *A Proximal Quasi-Newton
Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993`), under standard
Lean axioms:

- `TRRun.hasLiteralDecrease_of_hasRepairedDecrease`: repaired implies literal decrease.
- `thm_deltasucc_literal_counterexample`, `thm_deltasucc_of_s1_ne_zero`, `thm_deltasucc_repaired`:
  counterexample to literal Theorem 3.4 under `HasLiteralDecrease` and its sharp repair under
  `HasRepairedDecrease`.
- `thm_tr_finite`: finite-successful-step stationarity (Theorem 3.5).
- `delta_ge_deltaMin_of_s1_ne_zero`, `delta_ge_deltaMin`, `xi_ge_xi_deltaMin`: uniform radius and
  optimality-measure lower bounds.
- `exists_tr_stopping_iter`, `lem_cmplx_successful`, `lem_cmplx_unsuccessful`,
  `thm_complexity_bound`: `O(ε⁻²)` iteration complexity bounds for Algorithm 3.1.
- `cor_conv_liminf`: `liminf` convergence of the criticality measure (Corollary 3.9).
- `thm_conv_lim_literal_counterexample`, `thm_conv_lim_repaired`,
  `thm_conv_lim_of_nu_const_on_unsucc`, `cor_limit_point_stationary`: counterexample to literal
  full-sequence convergence in Theorem 3.11, sharp repairs along successful iterations and under
  constant unsuccessful steplengths, and stationarity of limit points.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Private algebraic, calculus, subdifferential, and trace helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
variable {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}

private theorem inv_nu_sub_L_ge (hm : ModelAssumptionAll f h φ ψ L)
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) :
    P.α⁻¹ * (R.Δ k)⁻¹ ≤ (R.ν k)⁻¹ - L (R.x k) := by
  have hpos : 0 < L (R.x k) + P.α⁻¹ * (R.Δ k)⁻¹ := by
    have := hm.L_nonneg (R.x k); have := P.hα_pos; have := R.Δ_pos k; positivity
  have hinv := (inv_le_inv₀ (inv_pos.mpr hpos) (R.ν_pos k)).mpr (by simpa [one_div] using R.ν_le k)
  rw [inv_inv] at hinv; linarith

private theorem pg1_decrease_ge_optimMeasure (hm : ModelAssumptionAll f h φ ψ L)
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) :
    optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) ≤
      φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
        (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal) := by
  have hpg := (pg1_decrease_optimMeasure hm (R.ν_pos k) (R.s₁_mem k)).2.2.2
  have hinv := inv_nu_sub_L_ge hm R k
  have hnn : 0 ≤ (R.ν k)⁻¹ - L (R.x k) := by
    have := mul_pos (inv_pos.mpr P.hα_pos) (inv_pos.mpr (R.Δ_pos k)); linarith
  have hquad : 0 ≤ (1 / 2) * ((R.ν k)⁻¹ - L (R.x k)) * ‖R.s₁ k‖ ^ 2 := by positivity
  linarith

private theorem trObj_eq_add_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {nTR : Seminorm ℝ F} {φ : F → F → ℝ} {ψ : F → F → EReal} {Δ : ℝ} {x s : F}
    (hs : nTR s ≤ Δ) : trObj nTR φ ψ Δ x s = (φ s x : EReal) + ψ s x := by
  rw [trObj_def, trIndicator_of_le hs, add_zero]

private theorem trObj_eq_top_of_gt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {nTR : Seminorm ℝ F} {φ : F → F → ℝ} {ψ : F → F → EReal} {Δ : ℝ} {x s : F}
    (hψ_bot : ψ s x ≠ ⊥) (hs : Δ < nTR s) : trObj nTR φ ψ Δ x s = ⊤ := by
  rw [trObj_def, trIndicator_of_lt hs, add_comm]
  exact EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hψ_bot⟩)

private theorem normSeminorm_real_apply (s : ℝ) : normSeminorm ℝ ℝ s = |s| := Real.norm_eq_abs s

private theorem gradient_real_eq_deriv (g : ℝ → ℝ) (x : ℝ) : gradient g x = deriv g x := by
  have h : ⟪gradient g x, (1 : ℝ)⟫ = fderiv ℝ g x 1 :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (y := fderiv ℝ g x) (x := (1 : ℝ))
  rw [RCLike.inner_apply] at h; simpa using h

private theorem hasDerivAt_quad (a b c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * y + b) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (a * (2 * y ^ 1)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t) (b * 1) y := by
    simpa using (hasDerivAt_id y).const_mul b
  convert (h1.fun_add h2).fun_add (hasDerivAt_const y c) using 1; ring

private theorem exists_gt_of_finite {S : Set ℕ} (hS : S.Finite) : ∃ M : ℕ, ∀ k ∈ S, k < M := by
  by_cases hne : S.Nonempty
  · obtain ⟨B, hB⟩ := hS.bddAbove; exact ⟨B + 1, fun k hk ↦ Nat.lt_succ_of_le (hB hk)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun k hk ↦ by rw [hne] at hk; exact hk.elim⟩

private theorem limitingSubdiff_translate_zero_real (h : ℝ → EReal) (x : ℝ) :
    VariationalAnalysis.limitingSubdiff (fun s ↦ h (x + s)) 0 =
      VariationalAnalysis.limitingSubdiff h x := by
  have hfr : ∀ u : ℝ, VariationalAnalysis.frechetSubdiff (fun s ↦ h (x + s)) u =
      VariationalAnalysis.frechetSubdiff h (x + u) := fun u ↦ by
    ext ξ; simp only [VariationalAnalysis.mem_frechetSubdiff_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
    · intro hev
      filter_upwards [(continuous_id.sub continuous_const).continuousAt.tendsto.eventually
        ((add_sub_cancel_left x u) ▸ hev)] with z hz
      simpa [add_sub_cancel, show (z - x) - u = z - (x + u) by ring] using hz
    · intro hev
      filter_upwards [(continuous_const.add continuous_id).continuousAt.tendsto.eventually hev]
        with s hs
      simpa [show (x + s) - (x + u) = s - u by ring] using hs
  ext ξ; simp only [VariationalAnalysis.mem_limitingSubdiff_iff, add_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, η, hη, hu, hval, hη_lim⟩
    exact ⟨fun n ↦ x + u n, η, fun n ↦ (hfr (u n)) ▸ hη n,
      by simpa using tendsto_const_nhds.add hu, hval, hη_lim⟩
  · rintro ⟨v, η, hη, hv, hval, hη_lim⟩
    exact ⟨fun n ↦ v n - x, η, fun n ↦ by rw [hfr, add_sub_cancel]; exact hη n,
      by simpa [sub_self] using hv.sub (tendsto_const_nhds (x := x)),
      by simpa [add_sub_cancel] using hval, hη_lim⟩

private theorem limitingSubdiff_zero_fun_real (x : ℝ) :
    VariationalAnalysis.limitingSubdiff (fun _ : ℝ ↦ (0 : EReal)) x = {0} := by
  have hfr : ∀ u : ℝ, VariationalAnalysis.frechetSubdiff (fun _ : ℝ ↦ (0 : EReal)) u = {0} := by
    intro u; ext ξ; rw [VariationalAnalysis.mem_frechetSubdiff_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hall⟩
      have hle : ∀ sgn : ℝ, |sgn| = 1 → ξ sgn ≤ 0 := fun sgn hsgn ↦ by
        by_contra hpos; push Not at hpos
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hall (ξ sgn / 2) (half_pos hpos))
        have hineq := hball (show dist (u + (δ / 2) • sgn) u < δ by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hsgn, mul_one, abs_of_pos (half_pos hδ)]; linarith)
        rw [EReal.toReal_zero, zero_add, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, hsgn, mul_one, abs_of_pos (half_pos hδ),
          show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hineq
        nlinarith
      ext; have h1 := hle 1 (by norm_num); have h2 := hle (-1) (by norm_num)
      rw [map_neg] at h2; simp only [zero_apply]; linarith
    · rintro rfl
      refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun ε hε ↦ ?_⟩
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [EReal.toReal_zero, zero_add, zero_apply, zero_sub,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      nlinarith [norm_nonneg (y - u)]
  ext ξ; rw [VariationalAnalysis.mem_limitingSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, u, η, hη, _, _, hη_lim⟩
    have hconst : η = fun _ ↦ 0 := by
      ext n; have hn := hη n; rw [hfr, Set.mem_singleton_iff] at hn; simp [hn]
    rw [hconst] at hη_lim; exact tendsto_nhds_unique hη_lim tendsto_const_nhds
  · rintro rfl
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ x, fun _ ↦ 0,
      fun _ ↦ by rw [hfr, Set.mem_singleton_iff],
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

private theorem not_isFirstOrderStationary_of_eventuallyEq_contDiffAt
    {f g : ℝ → ℝ} {h : ℝ → EReal} {x : ℝ}
    (heq : (fun y ↦ (f y : EReal) + h y) =ᶠ[𝓝 x] fun y ↦ (g y : EReal))
    (hg : ContDiffAt ℝ 1 g x) (hderiv : deriv g x ≠ 0) :
    ¬ IsFirstOrderStationary f h x := by
  have hcongr : VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + h y) x =
      VariationalAnalysis.limitingSubdiff (fun y ↦ (g y : EReal)) x := by
    have hfr : ∀ {f₁ f₂ : ℝ → EReal} {z : ℝ}, f₁ =ᶠ[𝓝 z] f₂ →
        VariationalAnalysis.frechetSubdiff f₁ z = VariationalAnalysis.frechetSubdiff f₂ z := by
      intro f₁ f₂ z hz; ext ξ
      simp only [VariationalAnalysis.mem_frechetSubdiff_iff, hz.self_of_nhds]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
      · intro hev; filter_upwards [hev, hz] with y hy hyeq; rwa [← hyeq]
      · intro hev; filter_upwards [hev, hz] with y hy hyeq; rwa [hyeq]
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp heq
    have hsub : ∀ {f₁ f₂ : ℝ → EReal}, (∀ y ∈ U, f₁ y = f₂ y) →
        VariationalAnalysis.limitingSubdiff f₁ x ⊆ VariationalAnalysis.limitingSubdiff f₂ x := by
      intro f₁ f₂ heqU ξ hξ; rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hξ ⊢
      rcases hξ with ⟨hbot, htop, u, η, hη_mem, hu, hval, hη⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu.eventually (hU_open.mem_nhds hxU))
      refine ⟨heqU x hxU ▸ hbot, heqU x hxU ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N),
        fun n ↦ ?_, hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
      · rw [← hfr (Filter.mem_of_superset
          (hU_open.mem_nhds (hN (n + N) (Nat.le_add_left N n))) heqU)]
        exact hη_mem (n + N)
      · have hfun : (fun n ↦ (f₂ (u (n + N))).toReal) = fun n ↦ (f₁ (u (n + N))).toReal := by
          ext n; rw [heqU (u (n + N)) (hN (n + N) (Nat.le_add_left N n))]
        rw [hfun, ← heqU x hxU]; exact hval.comp (tendsto_add_atTop_nat N)
    exact Set.Subset.antisymm (hsub hU_sub) (hsub fun y hy ↦ (hU_sub hy).symm)
  intro hstat; rw [isFirstOrderStationary_iff, hcongr] at hstat
  rw [show (fun y : ℝ ↦ (g y : EReal)) = fun y ↦ (0 : EReal) + (g y : EReal) by ext; rw [zero_add],
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg, zero_sub,
    limitingSubdiff_zero_fun_real, Set.mem_singleton_iff, neg_eq_zero] at hstat
  have h1 : deriv g x = fderiv ℝ g x 1 := rfl
  rw [hstat, zero_apply] at h1; exact hderiv h1

private theorem trRun_obj_antitone (hm : ModelAssumptionAll f h φ ψ L)
    (R : TRRun nTR f h φ ψ L P) (hrep : R.HasRepairedDecrease) :
    Antitone (fun k ↦ f (R.x k) + (h (R.x k)).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hux := R.update_x k; dsimp only at hux; rw [← R.rho_def k] at hux
  by_cases hsucc : P.η₁ ≤ R.rho k
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsucc hn] at hux; rw [hux]
    set D : ℝ := φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
      (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
    have hD_nn : 0 ≤ D := by
      have h1 := pg1_decrease_ge_optimMeasure hm R k
      have h2 := optimMeasure_nonneg_of_mem_pgArgmin (le_of_lt (R.Δ_pos k))
        (hm.ψ_zero (R.x k)) (R.h_finite k) (R.s₁_mem k)
      have hrep_k := (TRRun.hasRepairedDecrease_iff.mp hrep) k
      dsimp only [D]; nlinarith [P.hκmdc_pos]
    have hD_pos : 0 < D := lt_of_le_of_ne hD_nn fun hD0 ↦ by
      have hrho0 : R.rho k = 0 := by rw [R.rho_def]; change _ / D = 0; rw [← hD0, div_zero]
      linarith [P.hη₁_pos]
    have hrho_eq : R.rho k = (f (R.x k) + (h (R.x k)).toReal -
        (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) / D := R.rho_def k
    rw [hrho_eq, le_div_iff₀ hD_pos] at hsucc; nlinarith [P.hη₁_pos]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hsucc] at hux; rw [hux]

private theorem tendsto_atBot_of_antitone_not_bddBelow {u : ℕ → ℝ}
    (hanti : Antitone u) (hnot : ¬ ∃ low : ℝ, ∀ k, low ≤ u k) :
    Tendsto u atTop atBot := by
  rw [tendsto_atBot]; intro b; push Not at hnot; obtain ⟨N, hN⟩ := hnot b
  exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ le_trans (hanti hk) (le_of_lt hN)⟩

private theorem telescope_obj_diff (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u k - u (k + 1)) = u 0 - u N := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private theorem critMeasure_nonneg (R : TRRun nTR f h φ ψ L P) (k : ℕ) :
    0 ≤ R.critMeasure k := by
  rw [R.critMeasure_def]; exact mul_nonneg (le_of_lt (inv_pos.mpr (R.ν_pos k))) (Real.sqrt_nonneg _)

end PrivateHelpers

public section

/-! ### 1. Repaired vs. literal sufficient decrease and Theorems 3.4–3.11 convergence theory -/

section TRConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
variable {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}

/-- Under Model Assumption 3.2 (`asm:parametric-all`), the repaired sufficient-decrease condition
implies the literal sufficient-decrease condition (`eq:decrease_nonlipschitz_xi`). -/
theorem TRRun.hasLiteralDecrease_of_hasRepairedDecrease
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) :
    R.HasLiteralDecrease := by
  rw [TRRun.hasLiteralDecrease_iff]; intro k
  exact le_trans
    (mul_le_mul_of_nonneg_left (pg1_decrease_ge_optimMeasure hm R k) (le_of_lt P.hκmdc_pos))
    ((TRRun.hasRepairedDecrease_iff.mp hrep) k)

/-- Sharp repair of Theorem 3.4 (`thm:deltasucc`, `trustregion.tex:319-339`), step-based form:
if $s_{k,1} \ne 0$ and $\Delta_k \le \Delta_{\mathrm{succ}}$ under `HasRepairedDecrease`, then
iteration $k$ is very successful ($\rho_k \ge \eta_2$) and $\Delta_{k+1} \ge \Delta_k$. -/
theorem thm_deltasucc_of_s1_ne_zero
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) {k : ℕ}
    (hs₁ : R.s₁ k ≠ 0) (hΔ : R.Δ k ≤ deltaSucc P) :
    P.η₂ ≤ R.rho k ∧ R.Δ k ≤ R.Δ (k + 1) := by
  have hpg := (pg1_decrease_optimMeasure hm (R.ν_pos k) (R.s₁_mem k)).2.2.2
  have hxi_nn := optimMeasure_nonneg_of_mem_pgArgmin (le_of_lt (R.Δ_pos k))
    (hm.ψ_zero (R.x k)) (R.h_finite k) (R.s₁_mem k)
  have hinv := inv_nu_sub_L_ge hm R k
  have hs₁_sq_pos : 0 < ‖R.s₁ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs₁)
  set D : ℝ := φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
    (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
  have hD_ge : P.κmdc * ((1 / 2) * P.α⁻¹ * (R.Δ k)⁻¹ * ‖R.s₁ k‖ ^ 2) ≤ D := by
    have := mul_le_mul_of_nonneg_right hinv (le_of_lt hs₁_sq_pos)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt P.hκmdc_pos))
      ((TRRun.hasRepairedDecrease_iff.mp hrep) k)
  have hD_lb_pos : 0 < P.κmdc * ((1 / 2) * P.α⁻¹ * (R.Δ k)⁻¹ * ‖R.s₁ k‖ ^ 2) := by
    have := P.hκmdc_pos; have := P.hα_pos; have := R.Δ_pos k; positivity
  have hD_pos : 0 < D := lt_of_lt_of_le hD_lb_pos hD_ge
  set err : ℝ := (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal) -
    (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
  have hrho_sub : R.rho k - 1 = -err / D := by
    rw [R.rho_def, div_sub_one (ne_of_gt hD_pos)]
    congr 1; dsimp only [D, err]; rw [hm.φ_zero (R.x k), hm.ψ_zero (R.x k)]; ring
  have habs_rho : |R.rho k - 1| ≤ 1 - P.η₂ := by
    rw [hrho_sub, abs_div, abs_neg, abs_of_pos hD_pos]
    have hnum : |err| ≤ P.κm * P.β ^ 2 * ‖R.s₁ k‖ ^ 2 := by
      have hβ0 : 0 ≤ P.β := le_trans zero_le_one P.hβ_ge
      have h2 : ‖R.s k‖ ^ 2 ≤ (P.β * ‖R.s₁ k‖) ^ 2 := by
        nlinarith [R.s_norm_le k, norm_nonneg (R.s k), norm_nonneg (R.s₁ k)]
      calc |err| ≤ P.κm * ‖R.s k‖ ^ 2 := R.model_adeq k
        _ ≤ P.κm * (P.β * ‖R.s₁ k‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (le_of_lt P.hκm_pos)
        _ = P.κm * P.β ^ 2 * ‖R.s₁ k‖ ^ 2 := by ring
    have hdiv1 := div_le_div₀ (by have := P.hκm_pos; positivity) hnum hD_lb_pos hD_ge
    rw [show (P.κm * P.β ^ 2 * ‖R.s₁ k‖ ^ 2) /
        (P.κmdc * ((1 / 2) * P.α⁻¹ * (R.Δ k)⁻¹ * ‖R.s₁ k‖ ^ 2)) =
        (2 * P.κm * P.α * P.β ^ 2 / P.κmdc) * R.Δ k by
      field_simp [ne_of_gt P.hα_pos, ne_of_gt (R.Δ_pos k), ne_of_gt P.hκmdc_pos,
        ne_of_gt hs₁_sq_pos]] at hdiv1
    have hfac_pos : 0 ≤ 2 * P.κm * P.α * P.β ^ 2 / P.κmdc := by
      have := P.hκm_pos; have := P.hα_pos; have := P.hκmdc_pos; positivity
    have heq_rhs : (2 * P.κm * P.α * P.β ^ 2 / P.κmdc) * deltaSucc P = 1 - P.η₂ := by
      rw [deltaSucc_def]; field_simp [ne_of_gt P.hα_pos, ne_of_gt P.hκm_pos,
        ne_of_gt P.hκmdc_pos, ne_of_gt (lt_of_lt_of_le zero_lt_one P.hβ_ge)]
    exact le_trans hdiv1 (heq_rhs ▸ mul_le_mul_of_nonneg_left hΔ hfac_pos)
  have hrho_ge : P.η₂ ≤ R.rho k := by linarith [(abs_le.mp habs_rho).1]
  refine ⟨hrho_ge, ?_⟩
  have hupd := (R.update_Δ k).1; rw [← R.rho_def k] at hupd
  nlinarith [(hupd hrho_ge).1, P.hγ₃_gt, R.Δ_pos k]

/-- Sharp repair of Theorem 3.4 (`thm:deltasucc`, `trustregion.tex:319-339`):
if $x_k$ is not first-order stationary and $\Delta_k \le \Delta_{\mathrm{succ}}$ under
`HasRepairedDecrease`, then iteration $k$ is very successful ($\rho_k \ge \eta_2$) and
$\Delta_{k+1} \ge \Delta_k$. -/
theorem thm_deltasucc_repaired [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) {k : ℕ}
    (hns : ¬ IsFirstOrderStationary f h (R.x k)) (hΔ : R.Δ k ≤ deltaSucc P) :
    P.η₂ ≤ R.rho k ∧ R.Δ k ≤ R.Δ (k + 1) :=
  thm_deltasucc_of_s1_ne_zero hm R hrep (fun hs0 ↦
    hns ((prop_xi_critical hm.toModelAssumptionParam hn hf.contDiffAt (hm.ψ_zero (R.x k))
      (R.h_finite k) (hm.subdiff_ψ_zero (R.x k)) (R.Δ_pos k)).2 (hs0 ▸ R.s₁_mem k))) hΔ

/-- Theorem 3.5 (`thm:tr-finite`, `trustregion.tex:391-403`):
if Algorithm 3.1 generates only finitely many successful iterations under `HasRepairedDecrease`,
then the iterates eventually stabilize at a first-order stationary point $x_{k_0}$. -/
theorem thm_tr_finite [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hfin : R.succSet.Finite) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, R.x k = R.x k₀) ∧ IsFirstOrderStationary f h (R.x k₀) := by
  obtain ⟨k₀, hk₀_lt⟩ := exists_gt_of_finite hfin
  have hk₀ : ∀ k ≥ k₀, k ∉ R.succSet := fun k hk hmem ↦ not_lt_of_ge hk (hk₀_lt k hmem)
  have hx_const : ∀ m : ℕ, R.x (k₀ + m) = R.x k₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hux := R.update_x (k₀ + m); dsimp only at hux; rw [← R.rho_def (k₀ + m)] at hux
      have hns : ¬ P.η₁ ≤ R.rho (k₀ + m) := by
        simpa [TRRun.mem_succSet_iff] using hk₀ (k₀ + m) (Nat.le_add_right k₀ m)
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hns] at hux; rw [← Nat.add_assoc, hux, ih]
  refine ⟨k₀, fun k hk ↦ by rw [show k = k₀ + (k - k₀) from (Nat.add_sub_cancel' hk).symm,
    hx_const], ?_⟩
  by_contra hnotstat
  have hΔ_decay : ∀ m : ℕ, R.Δ (k₀ + m) ≤ P.γ₂ ^ m * R.Δ k₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hupd := (R.update_Δ (k₀ + m)).2.2; rw [← R.rho_def (k₀ + m)] at hupd
      have hlt : R.rho (k₀ + m) < P.η₁ := lt_of_not_ge
        (by simpa [TRRun.mem_succSet_iff] using hk₀ (k₀ + m) (Nat.le_add_right k₀ m))
      have hγ₂_nn : 0 ≤ P.γ₂ := le_of_lt (lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le)
      rw [← Nat.add_assoc, pow_succ']
      calc R.Δ (k₀ + m + 1) ≤ P.γ₂ * R.Δ (k₀ + m) := (hupd hlt).2
        _ ≤ P.γ₂ * (P.γ₂ ^ m * R.Δ k₀) := mul_le_mul_of_nonneg_left ih hγ₂_nn
        _ = P.γ₂ * P.γ₂ ^ m * R.Δ k₀ := by ring
  have htend : Tendsto (fun m : ℕ ↦ P.γ₂ ^ m * R.Δ k₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (le_of_lt (lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le)) P.hγ₂_lt).mul_const (R.Δ k₀)
  obtain ⟨m, hm_lt⟩ := (htend.eventually (Iio_mem_nhds (deltaSucc_pos P))).exists
  have hsucc := (thm_deltasucc_repaired hn hf hm R hrep (by rwa [hx_const m])
    (le_trans (hΔ_decay m) (le_of_lt hm_lt))).1
  exact hk₀ (k₀ + m) (Nat.le_add_right k₀ m) (TRRun.mem_succSet_iff.mpr (le_trans P.hη₁_le hsucc))

private theorem delta_step_ge_deltaMin
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) {k : ℕ}
    (hs₁ : R.s₁ k ≠ 0) (hk : deltaMin P (R.Δ 0) ≤ R.Δ k) :
    deltaMin P (R.Δ 0) ≤ R.Δ (k + 1) := by
  by_cases hle : R.Δ k ≤ deltaSucc P
  · exact le_trans hk (thm_deltasucc_of_s1_ne_zero hm R hrep hs₁ hle).2
  · push Not at hle
    have hupd := R.update_Δ k; dsimp only at hupd; rw [← R.rho_def k] at hupd
    by_cases h2 : P.η₂ ≤ R.rho k
    · exact le_trans hk (by nlinarith [(hupd.1 h2).1, P.hγ₃_gt, R.Δ_pos k])
    · have hmin : deltaMin P (R.Δ 0) ≤ P.γ₁ * R.Δ k := by
        have h1 : deltaMin P (R.Δ 0) ≤ P.γ₁ * deltaSucc P := by
          rw [deltaMin_def]; exact min_le_right _ _
        nlinarith [P.hγ₁_pos]
      by_cases h1 : P.η₁ ≤ R.rho k
      · nlinarith [(hupd.2.1 ⟨h1, lt_of_not_ge h2⟩).1, P.hγ₁_le, R.Δ_pos k]
      · exact le_trans hmin (hupd.2.2 (lt_of_not_ge h1)).1

/-- Uniform trust-region radius lower bound (`eq:deltamin`, `trustregion.tex:407-412`) up to
iteration `N`: if $s_{j,1} \ne 0$ for all $j < N$, then $\Delta_{\min} \le \Delta_k$ for all
$k \le N$. -/
theorem delta_ge_deltaMin_of_s1_ne_zero
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) {N : ℕ} (hs₁ : ∀ j < N, R.s₁ j ≠ 0) :
    ∀ k ≤ N, deltaMin P (R.Δ 0) ≤ R.Δ k := by
  intro k hk; induction k with
  | zero => rw [deltaMin_def]; exact min_le_left _ _
  | succ k ih =>
    exact delta_step_ge_deltaMin hm R hrep
      (hs₁ k (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))

/-- Global lower bound $\Delta_{\min} \le \Delta_k$ (`eq:deltamin`) when $s_{k,1} \ne 0$ for all
$k \in \mathbb{N}$. -/
theorem delta_ge_deltaMin
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hs₁ : ∀ k, R.s₁ k ≠ 0) (k : ℕ) :
    deltaMin P (R.Δ 0) ≤ R.Δ k :=
  delta_ge_deltaMin_of_s1_ne_zero hm R hrep (fun j _ ↦ hs₁ j) k le_rfl

/-- Lower bound on the optimality measure (`eq:xi-deltamin`, `trustregion.tex:413-418`):
$\xi(\Delta_{\min}; x_k, \nu_k) \le \xi(\Delta_k; x_k, \nu_k)$ for all $k$ when
$s_{k,1} \ne 0$ for all $k$. -/
theorem xi_ge_xi_deltaMin [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hs₁ : ∀ k, R.s₁ k ≠ 0) (k : ℕ) :
    optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k) ≤
      optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) :=
  optimMeasure_mono hn (hm.ψ_proper (R.x k)) (hm.ψ_lsc (R.x k)) (hm.ψ_zero (R.x k))
    (R.h_finite k) (le_of_lt (deltaMin_pos P (R.Δ_pos 0))) (delta_ge_deltaMin hm R hrep hs₁ k)

/-- Non-stationary corollary of `delta_ge_deltaMin` and `xi_ge_xi_deltaMin`. -/
theorem delta_and_xi_ge_deltaMin_of_nonstat [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hns : ∀ k, ¬ IsFirstOrderStationary f h (R.x k)) (k : ℕ) :
    deltaMin P (R.Δ 0) ≤ R.Δ k ∧
      optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k) ≤
        optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) := by
  have hs₁ : ∀ j, R.s₁ j ≠ 0 := fun j hs0 ↦
    hns j ((prop_xi_critical hm.toModelAssumptionParam hn hf.contDiffAt (hm.ψ_zero (R.x j))
      (R.h_finite j) (hm.subdiff_ψ_zero (R.x j)) (R.Δ_pos j)).2 (hs0 ▸ R.s₁_mem j))
  exact ⟨delta_ge_deltaMin hm R hrep hs₁ k, xi_ge_xi_deltaMin hn hm R hrep hs₁ k⟩

/-! ### 2. Complexity sets and bounds (`lem:cmplx-successful`, `lem:cmplx-unsuccessful`,
`thm:complexity-bound`) -/

/-- First iteration index $k(\epsilon)$ achieving $\nu_k^{-1} \xi(\Delta_{\min}; x_k, \nu_k)^{1/2}
\le \epsilon$ (`eq:tr-stop`). -/
@[nolint defsWithUnderscore]
noncomputable def TRRun.stopIter (R : TRRun nTR f h φ ψ L P) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | R.critMeasure k ≤ ε}

theorem TRRun.stopIter_def (R : TRRun nTR f h φ ψ L P) (ε : ℝ) :
    R.stopIter ε = sInf {k : ℕ | R.critMeasure k ≤ ε} := by rfl

/-- Successful iterations before $k(\epsilon)$: $\mathcal{S}(\epsilon) = \{k \in \mathcal{S} \mid
k < k(\epsilon)\}$ (`eq:S-U-sets`). -/
@[nolint defsWithUnderscore]
noncomputable def TRRun.succBefore (R : TRRun nTR f h φ ψ L P) (ε : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (· ∈ R.succSet) (Classical.decPred _) (Finset.range (R.stopIter ε))

theorem TRRun.succBefore_def (R : TRRun nTR f h φ ψ L P) (ε : ℝ) :
    R.succBefore ε =
      @Finset.filter ℕ (· ∈ R.succSet) (Classical.decPred _) (Finset.range (R.stopIter ε)) :=
  by rfl

@[simp]
theorem TRRun.mem_succBefore_iff {R : TRRun nTR f h φ ψ L P} {ε : ℝ} {k : ℕ} :
    k ∈ R.succBefore ε ↔ k < R.stopIter ε ∧ k ∈ R.succSet := by
  classical
  rw [TRRun.succBefore_def, Finset.filter_congr_decidable, Finset.mem_filter, Finset.mem_range]

/-- Unsuccessful iterations before $k(\epsilon)$: $\mathcal{U}(\epsilon) = \{k \notin \mathcal{S}
\mid k < k(\epsilon)\}$ (`eq:S-U-sets`). -/
@[nolint defsWithUnderscore]
noncomputable def TRRun.unsuccBefore (R : TRRun nTR f h φ ψ L P) (ε : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (· ∉ R.succSet) (Classical.decPred _) (Finset.range (R.stopIter ε))

theorem TRRun.unsuccBefore_def (R : TRRun nTR f h φ ψ L P) (ε : ℝ) :
    R.unsuccBefore ε =
      @Finset.filter ℕ (· ∉ R.succSet) (Classical.decPred _) (Finset.range (R.stopIter ε)) :=
  by rfl

@[simp]
theorem TRRun.mem_unsuccBefore_iff {R : TRRun nTR f h φ ψ L P} {ε : ℝ} {k : ℕ} :
    k ∈ R.unsuccBefore ε ↔ k < R.stopIter ε ∧ k ∉ R.succSet := by
  classical
  rw [TRRun.unsuccBefore_def, Finset.filter_congr_decidable, Finset.mem_filter, Finset.mem_range]

private theorem optimMeasure_zero_of_s1_zero (hm : ModelAssumptionAll f h φ ψ L)
    (R : TRRun nTR f h φ ψ L P) {k : ℕ} (hs0 : R.s₁ k = 0) :
    optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) = 0 := by
  have hmem := R.s₁_mem k; rw [hs0, pgArgmin_def, mem_trArgmin_iff, ← pgVal_def] at hmem
  rcases hmem with ⟨_, _, heq⟩
  rw [trObj_eq_add_of_le (by simpa using le_of_lt (R.Δ_pos k)), pgQuadModel_def, hm.ψ_zero] at heq
  simp only [inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at heq
  have hh_bot : h (R.x k) ≠ ⊥ := hm.ψ_zero (R.x k) ▸ (hm.ψ_proper (R.x k)).ne_bot 0
  rw [optimMeasure_def, ← heq,
    show (f (R.x k) : EReal) + h (R.x k) = ((f (R.x k) + (h (R.x k)).toReal : ℝ) : EReal) by
      rw [EReal.coe_add, EReal.coe_toReal (R.h_finite k) hh_bot],
    EReal.toReal_coe, sub_self]

private theorem delta_ge_deltaMin_of_crit_gt [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hgt : ∀ j < N, ε < R.critMeasure j) :
    ∀ k ≤ N, deltaMin P (R.Δ 0) ≤ R.Δ k := by
  intro k hk; induction k with
  | zero => rw [deltaMin_def]; exact min_le_left _ _
  | succ k ih =>
    have hΔk := ih (Nat.le_of_succ_le hk)
    refine delta_step_ge_deltaMin hm R hrep (fun hs0 ↦ ?_) hΔk
    have hxi_le : optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k) ≤ 0 := by
      rw [← optimMeasure_zero_of_s1_zero hm R hs0]
      exact optimMeasure_mono hn (hm.ψ_proper (R.x k)) (hm.ψ_lsc (R.x k)) (hm.ψ_zero (R.x k))
        (R.h_finite k) (le_of_lt (deltaMin_pos P (R.Δ_pos 0))) hΔk
    have hxi_nn := optimMeasure_nonneg (f := f) (ν := R.ν k) hn (hm.ψ_proper (R.x k))
      (hm.ψ_lsc (R.x k)) (hm.ψ_zero (R.x k)) (R.h_finite k) (le_of_lt (deltaMin_pos P (R.Δ_pos 0)))
    have hcrit0 : R.critMeasure k = 0 := by
      rw [R.critMeasure_def, le_antisymm hxi_le hxi_nn, Real.sqrt_zero, mul_zero]
    linarith [hgt k (Nat.lt_of_succ_le hk)]

private theorem succ_step_decrease [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) {k : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hsucc : k ∈ R.succSet) (hΔ : deltaMin P (R.Δ 0) ≤ R.Δ k)
    (hcrit : ε ≤ R.critMeasure k) :
    P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2 ≤
      (f (R.x k) + (h (R.x k)).toReal) - (f (R.x (k + 1)) + (h (R.x (k + 1))).toReal) := by
  have hxi_min_nn : 0 ≤ optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k) :=
    optimMeasure_nonneg hn (hm.ψ_proper (R.x k)) (hm.ψ_lsc (R.x k)) (hm.ψ_zero (R.x k))
      (R.h_finite k) (le_of_lt (deltaMin_pos P (R.Δ_pos 0)))
  have hxi_min_ge : (R.ν k) ^ 2 * ε ^ 2 ≤
      optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k) := by
    rw [R.critMeasure_def] at hcrit
    have hmul : R.ν k * ε ≤
        Real.sqrt (optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k)) := by
      have := mul_le_mul_of_nonneg_left hcrit (le_of_lt (R.ν_pos k))
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (R.ν_pos k)), one_mul] at this
    have hsq := mul_self_le_mul_self (mul_nonneg (le_of_lt (R.ν_pos k)) (le_of_lt hε)) hmul
    rw [Real.mul_self_sqrt hxi_min_nn] at hsq; nlinarith
  have hxi_k_ge : (R.ν k) ^ 2 * ε ^ 2 ≤ optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) :=
    le_trans hxi_min_ge (optimMeasure_mono hn (hm.ψ_proper (R.x k)) (hm.ψ_lsc (R.x k))
      (hm.ψ_zero (R.x k)) (R.h_finite k) (le_of_lt (deltaMin_pos P (R.Δ_pos 0))) hΔ)
  have hlit := (TRRun.hasLiteralDecrease_iff.mp
    (R.hasLiteralDecrease_of_hasRepairedDecrease hm hrep)) k
  set D : ℝ := φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
    (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
  have hD_ge : P.κmdc * ((R.ν k) ^ 2 * ε ^ 2) ≤ D :=
    le_trans (mul_le_mul_of_nonneg_left hxi_k_ge (le_of_lt P.hκmdc_pos)) hlit
  have hD_pos : 0 < D :=
    lt_of_lt_of_le (by have := P.hκmdc_pos; have := R.ν_pos k; positivity) hD_ge
  have hrho : P.η₁ ≤ R.rho k := TRRun.mem_succSet_iff.mp hsucc
  have hux := R.update_x k; dsimp only at hux
  rw [← R.rho_def k, ite_eq_left_iff.mpr fun hn ↦ absurd hrho hn] at hux
  rw [R.rho_def, le_div_iff₀ hD_pos] at hrho; rw [hux]
  have hν_sq : hLip.νMin ^ 2 ≤ (R.ν k) ^ 2 := by nlinarith [hLip.ν_ge k, hLip.ν_min_pos]
  have hcoeff : 0 ≤ P.η₁ * P.κmdc * ε ^ 2 := by have := P.hη₁_pos; have := P.hκmdc_pos; positivity
  calc P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2
      = (P.η₁ * P.κmdc * ε ^ 2) * hLip.νMin ^ 2 := by ring
    _ ≤ (P.η₁ * P.κmdc * ε ^ 2) * (R.ν k) ^ 2 := mul_le_mul_of_nonneg_left hν_sq hcoeff
    _ = P.η₁ * (P.κmdc * ((R.ν k) ^ 2 * ε ^ 2)) := by ring
    _ ≤ P.η₁ * D := mul_le_mul_of_nonneg_left hD_ge (le_of_lt P.hη₁_pos)
    _ ≤ (f (R.x k) + (h (R.x k)).toReal) - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal) := hrho

private theorem sum_range_succ_card_bound [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) {low ε : ℝ}
    (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) (hε : 0 < ε) {N : ℕ}
    (hΔ : ∀ k < N, deltaMin P (R.Δ 0) ≤ R.Δ k)
    (hcrit : ∀ k < N, ε ≤ R.critMeasure k) :
    ((@Finset.filter ℕ (· ∈ R.succSet) (Classical.decPred _) (Finset.range N)).card : ℝ) ≤
      (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2) := by
  classical
  rw [Finset.filter_congr_decidable]
  set S : Finset ℕ := (Finset.range N).filter (· ∈ R.succSet)
  set u : ℕ → ℝ := fun k ↦ f (R.x k) + (h (R.x k)).toReal
  set c : ℝ := P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2
  have hc_pos : 0 < c := by
    have := P.hη₁_pos; have := P.hκmdc_pos; have := hLip.ν_min_pos; positivity
  refine (le_div_iff₀ hc_pos).mpr ?_
  calc (S.card : ℝ) * c = ∑ _ ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (u k - u (k + 1)) := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          exact succ_step_decrease hn hm R hrep hLip hε hk.2 (hΔ k hk.1) (hcrit k hk.1)
    _ ≤ ∑ k ∈ Finset.range N, (u k - u (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ ↦ sub_nonneg.mpr (trRun_obj_antitone hm R hrep (Nat.le_succ k)))
    _ = u 0 - u N := telescope_obj_diff u N
    _ ≤ u 0 - low := by linarith [hLow N]

/-- Existence of a stopping iteration attaining `R.critMeasure k ≤ ε` for every `ε > 0`
when $f + h$ is bounded below along the iterates and there are infinitely many successful
iterations. -/
theorem exists_tr_stopping_iter [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, R.critMeasure k ≤ ε := by
  classical
  by_contra hnot; push Not at hnot
  have hΔ_all := fun k ↦ delta_ge_deltaMin_of_crit_gt hn hm R hrep hε (fun j _ ↦ hnot j) k le_rfl
  obtain ⟨m, hm_gt⟩ := exists_nat_gt
    ((f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2))
  obtain ⟨F, hF_sub, hF_card⟩ := hInf.exists_subset_card_eq m
  let N : ℕ := F.sup id + 1
  have hcard_ge : (m : ℝ) ≤ (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) := by
    rw [← hF_card]
    exact_mod_cast Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hF_sub hk⟩
  have hbound := sum_range_succ_card_bound hn hm R hrep hLip hLow hε
    (fun k _ ↦ hΔ_all k) (fun k _ ↦ le_of_lt (hnot k)) (N := N)
  rw [Finset.filter_congr_decidable] at hbound; linarith

/-- Lemma 3.6 (`lem:cmplx-successful`, `trustregion.tex:482-520`):
stopping attainment and upper bound on the number of successful iterations before stopping
tolerance `ε ∈ (0, 1)`. -/
theorem lem_cmplx_successful [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    R.critMeasure (R.stopIter ε) ≤ ε ∧
      ((R.succBefore ε).card : ℝ) ≤
        (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2) := by
  have hex := exists_tr_stopping_iter hn hm R hrep hLip hInf hLow hε.1
  have hgt : ∀ k < R.stopIter ε, ε < R.critMeasure k := fun k hk ↦
    lt_of_not_ge fun hle ↦ not_le_of_gt hk (Nat.sInf_le hle)
  have hΔ := delta_ge_deltaMin_of_crit_gt hn hm R hrep hε.1 hgt
  refine ⟨R.stopIter_def ε ▸ Nat.sInf_mem (s := {k : ℕ | R.critMeasure k ≤ ε}) hex, ?_⟩
  rw [R.succBefore_def]
  exact sum_range_succ_card_bound hn hm R hrep hLip hLow hε.1
    (fun k hk ↦ hΔ k (le_of_lt hk)) (fun k hk ↦ le_of_lt (hgt k hk))

private theorem delta_upper_pow_count (R : TRRun nTR f h φ ψ L P) (n : ℕ) :
    R.Δ n ≤ R.Δ 0 *
      P.γ₂ ^ (@Finset.filter ℕ (· ∉ R.succSet) (Classical.decPred _) (Finset.range n)).card *
      P.γ₄ ^ (@Finset.filter ℕ (· ∈ R.succSet) (Classical.decPred _) (Finset.range n)).card := by
  classical
  have hγ₂_nn : 0 ≤ P.γ₂ := le_of_lt (lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le)
  have hγ₄_pos : 0 < P.γ₄ := lt_trans zero_lt_one (lt_of_lt_of_le P.hγ₃_gt P.hγ₃_le)
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
  induction n with
  | zero => simp
  | succ n ih =>
    have hupd := R.update_Δ n; dsimp only at hupd; rw [← R.rho_def n] at hupd
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hnm : n ∉ Finset.range n := Finset.notMem_range_self
    by_cases hsucc : n ∈ R.succSet
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hsucc hp,
        ite_eq_left_iff.mpr fun hn ↦ absurd hsucc hn,
        Finset.card_insert_of_notMem (fun hm ↦ hnm (Finset.mem_filter.mp hm).1), pow_succ]
      have hstep : R.Δ (n + 1) ≤ P.γ₄ * R.Δ n := by
        by_cases h2 : P.η₂ ≤ R.rho n
        · exact (hupd.1 h2).2
        · have h1 := (hupd.2.1 ⟨TRRun.mem_succSet_iff.mp hsucc, lt_of_not_ge h2⟩).2
          have hγ₄_ge1 : 1 ≤ P.γ₄ := le_of_lt (lt_of_lt_of_le P.hγ₃_gt P.hγ₃_le)
          nlinarith [R.Δ_pos n]
      calc R.Δ (n + 1) ≤ P.γ₄ * R.Δ n := hstep
        _ ≤ P.γ₄ * _ := mul_le_mul_of_nonneg_left ih (le_of_lt hγ₄_pos)
        _ = _ := by ring
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsucc hn,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hsucc,
        Finset.card_insert_of_notMem (fun hm ↦ hnm (Finset.mem_filter.mp hm).1), pow_succ]
      have hlt : R.rho n < P.η₁ := lt_of_not_ge fun hle ↦ hsucc (TRRun.mem_succSet_iff.mpr hle)
      calc R.Δ (n + 1) ≤ P.γ₂ * R.Δ n := (hupd.2.2 hlt).2
        _ ≤ P.γ₂ * _ := mul_le_mul_of_nonneg_left ih hγ₂_nn
        _ = _ := by ring

/-- Lemma 3.7 (`lem:cmplx-unsuccessful`, `trustregion.tex:524-551`):
stopping attainment and upper bound on the number of unsuccessful iterations before stopping
tolerance `ε ∈ (0, 1)`. -/
theorem lem_cmplx_unsuccessful [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    R.critMeasure (R.stopIter ε) ≤ ε ∧
      ((R.unsuccBefore ε).card : ℝ) ≤
        Real.logb P.γ₂ (deltaMin P (R.Δ 0) / R.Δ 0) +
          ((R.succBefore ε).card : ℝ) * |Real.logb P.γ₂ P.γ₄| := by
  have hex := exists_tr_stopping_iter hn hm R hrep hLip hInf hLow hε.1
  refine ⟨R.stopIter_def ε ▸ Nat.sInf_mem (s := {k : ℕ | R.critMeasure k ≤ ε}) hex, ?_⟩
  have hgt : ∀ k < R.stopIter ε, ε < R.critMeasure k := fun k hk ↦
    lt_of_not_ge fun hle ↦ not_le_of_gt hk (Nat.sInf_le hle)
  have hΔ_lb := delta_ge_deltaMin_of_crit_gt hn hm R hrep hε.1 hgt (R.stopIter ε) le_rfl
  have hΔ_ub := delta_upper_pow_count R (R.stopIter ε)
  rw [← R.unsuccBefore_def, ← R.succBefore_def] at hΔ_ub
  have hγ₂_pos : 0 < P.γ₂ := lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le
  have hγ₄_gt1 : 1 < P.γ₄ := lt_of_lt_of_le P.hγ₃_gt P.hγ₃_le
  have hdiv : deltaMin P (R.Δ 0) / R.Δ 0 ≤
      P.γ₂ ^ (R.unsuccBefore ε).card * P.γ₄ ^ (R.succBefore ε).card := by
    rw [div_le_iff₀ (R.Δ_pos 0)]
    linarith [hΔ_lb, hΔ_ub, show R.Δ 0 * P.γ₂ ^ (R.unsuccBefore ε).card *
      P.γ₄ ^ (R.succBefore ε).card =
      P.γ₂ ^ (R.unsuccBefore ε).card * P.γ₄ ^ (R.succBefore ε).card * R.Δ 0 by ring]
  have hlog : Real.log (deltaMin P (R.Δ 0) / R.Δ 0) ≤
      ((R.unsuccBefore ε).card : ℝ) * Real.log P.γ₂ +
        ((R.succBefore ε).card : ℝ) * Real.log P.γ₄ := by
    have h1 := Real.log_le_log (div_pos (deltaMin_pos P (R.Δ_pos 0)) (R.Δ_pos 0)) hdiv
    rwa [Real.log_mul (ne_of_gt (pow_pos hγ₂_pos _))
      (ne_of_gt (pow_pos (lt_trans zero_lt_one hγ₄_gt1) _)), Real.log_pow, Real.log_pow] at h1
  have hlog_γ₂_neg : Real.log P.γ₂ < 0 := Real.log_neg hγ₂_pos P.hγ₂_lt
  have hlogb_neg : Real.logb P.γ₂ P.γ₄ < 0 :=
    div_neg_of_pos_of_neg (Real.log_pos hγ₄_gt1) hlog_γ₂_neg
  rw [abs_of_neg hlogb_neg]
  have hdiv_neg : (((R.unsuccBefore ε).card : ℝ) * Real.log P.γ₂ +
      ((R.succBefore ε).card : ℝ) * Real.log P.γ₄) / Real.log P.γ₂ ≤
      Real.log (deltaMin P (R.Δ 0) / R.Δ 0) / Real.log P.γ₂ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hlog (inv_nonpos.mpr (le_of_lt hlog_γ₂_neg))
  have hlhs : (((R.unsuccBefore ε).card : ℝ) * Real.log P.γ₂ +
      ((R.succBefore ε).card : ℝ) * Real.log P.γ₄) / Real.log P.γ₂ =
      ((R.unsuccBefore ε).card : ℝ) + ((R.succBefore ε).card : ℝ) * Real.logb P.γ₂ P.γ₄ := by
    rw [Real.logb, add_div, mul_div_cancel_right₀ _ (ne_of_lt hlog_γ₂_neg), mul_div_assoc]
  rw [hlhs, ← Real.logb] at hdiv_neg; linarith

/-- Theorem 3.8 (`thm:complexity-bound`, `trustregion.tex:557-565`):
the total number of iterations $|\mathcal{S}(\epsilon)| + |\mathcal{U}(\epsilon)|$ before the
stopping condition is first attained is $O(\epsilon^{-2})$ uniformly over $\epsilon \in (0, 1)$. -/
theorem thm_complexity_bound [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) :
    ∃ C > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      R.critMeasure (R.stopIter ε) ≤ ε ∧
        (((R.succBefore ε).card + (R.unsuccBefore ε).card : ℕ) : ℝ) ≤ C * ε ^ (-2 : ℤ) := by
  set A : ℝ := (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * P.κmdc * hLip.νMin ^ 2)
  set B : ℝ := Real.logb P.γ₂ (deltaMin P (R.Δ 0) / R.Δ 0)
  set M : ℝ := |Real.logb P.γ₂ P.γ₄|
  have hA_nn : 0 ≤ A := div_nonneg (sub_nonneg.mpr (hLow 0))
    (by have := P.hη₁_pos; have := P.hκmdc_pos; have := hLip.ν_min_pos; positivity)
  have hB_nn : 0 ≤ B := div_nonneg_of_nonpos
    (Real.log_nonpos (le_of_lt (div_pos (deltaMin_pos P (R.Δ_pos 0)) (R.Δ_pos 0)))
      ((div_le_one (R.Δ_pos 0)).mpr (by rw [deltaMin_def]; exact min_le_left _ _)))
    (le_of_lt (Real.log_neg (lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le) P.hγ₂_lt))
  have hM_nn : 0 ≤ M := abs_nonneg _
  refine ⟨(1 + M) * A + B + 1, by nlinarith, fun ε hε ↦ ?_⟩
  have hS := lem_cmplx_successful hn hm R hrep hLip hInf hLow hε
  have hU := lem_cmplx_unsuccessful hn hm R hrep hLip hInf hLow hε
  refine ⟨hS.1, ?_⟩
  have hS' : ((R.succBefore ε).card : ℝ) ≤ A / ε ^ 2 := by
    simpa [A, div_div] using hS.2
  have hinv_ge : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε.1)]; nlinarith [hε.1, hε.2]
  rw [Nat.cast_add, zpow_neg, zpow_ofNat, ← one_div]
  have hB_le : B ≤ B / ε ^ 2 := by
    have := mul_le_mul_of_nonneg_left hinv_ge hB_nn
    linarith [show B * (1 / ε ^ 2) = B / ε ^ 2 by ring]
  have hU_le : ((R.unsuccBefore ε).card : ℝ) ≤ B / ε ^ 2 + M * (A / ε ^ 2) := by
    have := mul_le_mul_of_nonneg_right hS' hM_nn; linarith [hU.2]
  have h1_le : (0 : ℝ) ≤ 1 / ε ^ 2 := by positivity
  calc ((R.succBefore ε).card : ℝ) + ((R.unsuccBefore ε).card : ℝ)
      ≤ A / ε ^ 2 + (B / ε ^ 2 + M * (A / ε ^ 2)) := by linarith
    _ = ((1 + M) * A + B) * (1 / ε ^ 2) := by ring
    _ ≤ ((1 + M) * A + B + 1) * (1 / ε ^ 2) := by linarith

/-! ### 3. Convergence along successful iterations and `liminf` (Corollary 3.9 & Theorem 3.11) -/

private theorem succ_crit_ge_finite [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R)
    (hns : ∀ k, ¬ IsFirstOrderStationary f h (R.x k))
    {low ε : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) (hε : 0 < ε) :
    {k ∈ R.succSet | ε ≤ R.critMeasure k}.Finite := by
  by_contra hinf
  have hInfBad : {k ∈ R.succSet | ε ≤ R.critMeasure k}.Infinite := hinf
  set u : ℕ → ℝ := fun k ↦ f (R.x k) + (h (R.x k)).toReal
  set c : ℝ := P.η₁ * P.κmdc * hLip.νMin ^ 2 * ε ^ 2
  have hc_pos : 0 < c := by
    have := P.hη₁_pos; have := P.hκmdc_pos; have := hLip.ν_min_pos; positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((u 0 - low) / c)
  obtain ⟨F, hF_sub, hF_card⟩ := hInfBad.exists_subset_card_eq m
  let N : ℕ := F.sup id + 1
  have hsum : (m : ℝ) * c ≤ u 0 - low := by
    calc (m : ℝ) * c = (F.card : ℝ) * c := by rw [hF_card]
      _ = ∑ _ ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ F, (u k - u (k + 1)) := Finset.sum_le_sum fun k hk ↦ by
            rcases hF_sub hk with ⟨hsucc, hcrit⟩
            exact succ_step_decrease hn hm R hrep hLip hε hsucc
              (delta_and_xi_ge_deltaMin_of_nonstat hn hf hm R hrep hns k).1 hcrit
      _ ≤ ∑ k ∈ Finset.range N, (u k - u (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
              (fun k _ _ ↦ sub_nonneg.mpr (trRun_obj_antitone hm R hrep (Nat.le_succ k)))
      _ = u 0 - u N := telescope_obj_diff u N
      _ ≤ u 0 - low := by linarith [hLow N]
  linarith [(le_div_iff₀ hc_pos).mpr hsum]

/-- Corollary 3.9 (`cor:conv-liminf`, `trustregion.tex:578-587`):
when there are infinitely many successful iterations and no iterate is stationary, either
$f(x_k) + h(x_k) \to -\infty$ or the criticality measure frequently drops below every $\epsilon > 0$
and has $\liminf = 0$. -/
theorem cor_conv_liminf [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    (h_nonstat : ∀ k, ¬ IsFirstOrderStationary f h (R.x k)) :
    Tendsto (fun k ↦ f (R.x k) + (h (R.x k)).toReal) atTop atBot ∨
      (∀ ε > 0, ∃ᶠ k in atTop, R.critMeasure k ≤ ε) ∧
        Filter.liminf (fun k ↦ (R.critMeasure k : EReal)) atTop = 0 := by
  by_cases hbdd : ∃ low : ℝ, ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal
  · obtain ⟨low, hLow⟩ := hbdd
    right
    have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, R.critMeasure k ≤ ε := fun ε hε ↦ by
      have hbad := succ_crit_ge_finite hn hf hm R hrep hLip h_nonstat hLow hε
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨k, hk_mem, hk_ge⟩ := (hInf.sdiff hbad).exists_gt N
      exact ⟨k, le_of_lt hk_ge, le_of_lt (lt_of_not_ge fun hle ↦ hk_mem.2 ⟨hk_mem.1, hle⟩)⟩
    refine ⟨hfreq, le_antisymm ?_ ?_⟩
    · by_contra hgt; push Not at hgt
      obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ,
          0 < r ∧ (r : EReal) < Filter.liminf (fun k ↦ (R.critMeasure k : EReal)) atTop := by
        cases hL : Filter.liminf (fun k ↦ (R.critMeasure k : EReal)) atTop using EReal.rec with
        | bot => rw [hL] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
        | top => exact ⟨1, one_pos, EReal.coe_lt_top 1⟩
        | coe v =>
          rw [hL, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hgt
          exact ⟨v / 2, half_pos hgt, EReal.coe_lt_coe_iff.mpr (half_lt_self hgt)⟩
      exact not_le_of_gt hr_lt (Filter.liminf_le_of_frequently_le'
        ((hfreq r hr_pos).mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk))
    · exact Filter.le_liminf_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun k ↦ by
          rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
          exact critMeasure_nonneg R k)
  · left; exact tendsto_atBot_of_antitone_not_bddBelow (trRun_obj_antitone hm R hrep) hbdd

/-- Sharp repair of Theorem 3.11 (`thm:conv-lim`, `trustregion.tex:650-671`):
along the subsequence of successful iterations $\mathcal{S}$, either $f(x_k) + h(x_k) \to -\infty$
or the criticality measure converges to $0$. -/
theorem thm_conv_lim_repaired [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    (h_nonstat : ∀ k, ¬ IsFirstOrderStationary f h (R.x k)) :
    Tendsto (fun k ↦ f (R.x k) + (h (R.x k)).toReal) atTop atBot ∨
      (∀ ε > 0, {k ∈ R.succSet | ε ≤ R.critMeasure k}.Finite) ∧
        Tendsto (fun j ↦ R.critMeasure (Nat.nth (· ∈ R.succSet) j)) atTop (𝓝 0) := by
  by_cases hbdd : ∃ low : ℝ, ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal
  · obtain ⟨low, hLow⟩ := hbdd; right
    have hfin_bad : ∀ ε > 0, {k ∈ R.succSet | ε ≤ R.critMeasure k}.Finite :=
      fun ε hε ↦ succ_crit_ge_finite hn hf hm R hrep hLip h_nonstat hLow hε
    refine ⟨hfin_bad, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_gt_of_finite (hfin_bad (ε / 2) (half_pos hε))
    refine ⟨M, fun j hj ↦ ?_⟩
    have hmem : Nat.nth (· ∈ R.succSet) j ∈ R.succSet := Nat.nth_mem_of_infinite hInf j
    have hge : M ≤ Nat.nth (· ∈ R.succSet) j := le_trans hj ((Nat.nth_strictMono hInf).id_le j)
    have hlt : R.critMeasure (Nat.nth (· ∈ R.succSet) j) < ε / 2 := by
      by_contra hnot; push Not at hnot; exact not_lt_of_ge hge (hM _ ⟨hmem, hnot⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (critMeasure_nonneg R _)]; linarith
  · left; exact tendsto_atBot_of_antitone_not_bddBelow (trRun_obj_antitone hm R hrep) hbdd

/-- Full-sequence convergence repair of Theorem 3.11 (`thm:conv-lim`): if the proximal steplength
$\nu_k$ is kept constant across unsuccessful iterations, then either $f(x_k) + h(x_k) \to -\infty$
or the full sequence `R.critMeasure` converges to $0$. -/
theorem thm_conv_lim_of_nu_const_on_unsucc [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    (hrep : R.HasRepairedDecrease) (hLip : LipschitzBounded R) (hInf : R.succSet.Infinite)
    (h_nonstat : ∀ k, ¬ IsFirstOrderStationary f h (R.x k))
    (hν_unsucc : ∀ k, k ∉ R.succSet → R.ν (k + 1) = R.ν k) :
    Tendsto (fun k ↦ f (R.x k) + (h (R.x k)).toReal) atTop atBot ∨
      Tendsto R.critMeasure atTop (𝓝 0) := by
  rcases thm_conv_lim_repaired hn hf hm R hrep hLip hInf h_nonstat with hbot | ⟨hfin_bad, _⟩
  · exact Or.inl hbot
  · right
    have hstep_eq : ∀ k, k ∉ R.succSet → R.critMeasure (k + 1) = R.critMeasure k := fun k hk ↦ by
      have hux := R.update_x k; dsimp only at hux
      rw [← R.rho_def k, ite_eq_right_iff.mpr fun hp ↦ absurd (TRRun.mem_succSet_iff.mpr hp) hk]
        at hux
      rw [R.critMeasure_def, R.critMeasure_def, hux, hν_unsucc k hk]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_gt_of_finite (hfin_bad (ε / 2) (half_pos hε))
    refine ⟨M, fun k hk ↦ ?_⟩
    have hex : ({j : ℕ | k ≤ j ∧ j ∈ R.succSet}).Nonempty := by
      obtain ⟨m, hm_mem, hm_gt⟩ := hInf.exists_gt k; exact ⟨m, le_of_lt hm_gt, hm_mem⟩
    let m : ℕ := sInf {j : ℕ | k ≤ j ∧ j ∈ R.succSet}
    have hm_prop : k ≤ m ∧ m ∈ R.succSet := Nat.sInf_mem hex
    have hcrit_eq : R.critMeasure k = R.critMeasure m := by
      have haux : ∀ d : ℕ, d ≤ m - k → R.critMeasure (k + d) = R.critMeasure k := fun d hd ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          have hnot_succ : k + d ∉ R.succSet := fun hs ↦
            not_le_of_gt (by omega : k + d < m) (Nat.sInf_le (⟨Nat.le_add_right k d, hs⟩ :
              k + d ∈ {j : ℕ | k ≤ j ∧ j ∈ R.succSet}))
          rw [← Nat.add_assoc, hstep_eq (k + d) hnot_succ, ih (Nat.le_of_succ_le hd)]
      have heq := haux (m - k) le_rfl; rw [Nat.add_sub_cancel' hm_prop.1] at heq; exact heq.symm
    have hlt_m : R.critMeasure m < ε / 2 := by
      by_contra hnot; push Not at hnot; have := hM m ⟨hm_prop.2, hnot⟩; omega
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (critMeasure_nonneg R k), hcrit_eq]; linarith

/-- Limit-point stationarity corollary (`trustregion.tex:633-645`):
if a subsequence `(R.x (k j), R.ν (k j))` converges to `(x̄, ν̄)` with `0 < ν̄`, `h x̄ ≠ ⊤`,
`R.critMeasure (k j) → 0`, and `optimMeasure` is lower semicontinuous at `(x̄, ν̄)`, then `x̄` is
first-order stationary for $\min (f + h)$. -/
theorem cor_limit_point_stationary [FiniteDimensional ℝ E]
    (hn : IsTrustRegionNorm nTR) (hf : ContDiff ℝ 1 f)
    (hm : ModelAssumptionAll f h φ ψ L) (R : TRRun nTR f h φ ψ L P)
    {k : ℕ → ℕ} {x_bar : E} {ν_bar : ℝ}
    (hh_top : h x_bar ≠ ⊤) (hν_pos : 0 < ν_bar)
    (hx_tend : Tendsto (fun j ↦ R.x (k j)) atTop (𝓝 x_bar))
    (hν_tend : Tendsto (fun j ↦ R.ν (k j)) atTop (𝓝 ν_bar))
    (hcrit : Tendsto (fun j ↦ R.critMeasure (k j)) atTop (𝓝 0))
    (hlsc : LowerSemicontinuousAt
      (fun p : E × ℝ ↦ optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) p.1 p.2) (x_bar, ν_bar)) :
    IsFirstOrderStationary f h x_bar := by
  have hΔmin_pos : 0 < deltaMin P (R.Δ 0) := deltaMin_pos P (R.Δ_pos 0)
  have hξ_nn : ∀ j, 0 ≤ optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x (k j)) (R.ν (k j)) :=
    fun j ↦ optimMeasure_nonneg hn (hm.ψ_proper (R.x (k j))) (hm.ψ_lsc (R.x (k j)))
      (hm.ψ_zero (R.x (k j))) (R.h_finite (k j)) (le_of_lt hΔmin_pos)
  have hξ_tend : Tendsto
      (fun j ↦ optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x (k j)) (R.ν (k j)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := 2 * ν_bar)).mul hcrit).pow 2)
      (Filter.Eventually.of_forall hξ_nn) ?_
    filter_upwards [hν_tend.eventually (Iio_mem_nhds (by linarith : ν_bar < 2 * ν_bar))] with j hj
    rw [show optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x (k j)) (R.ν (k j)) =
        (R.ν (k j) * R.critMeasure (k j)) ^ 2 by
      rw [R.critMeasure_def, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (R.ν_pos (k j))), one_mul,
        Real.sq_sqrt (hξ_nn j)]]
    exact pow_le_pow_left₀ (mul_nonneg (le_of_lt (R.ν_pos (k j))) (critMeasure_nonneg R (k j)))
      (mul_le_mul_of_nonneg_right (le_of_lt hj) (critMeasure_nonneg R (k j))) 2
  have hξ_bar_le : optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) x_bar ν_bar ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨j, hj1, hj2⟩ := (((hx_tend.prodMk_nhds hν_tend).eventually
      (hlsc _ (half_lt_self hpos))).and (hξ_tend.eventually (Iio_mem_nhds (half_pos hpos)))).exists
    exact not_lt_of_gt hj1 hj2
  have hξ_bar_nn : 0 ≤ optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) x_bar ν_bar :=
    optimMeasure_nonneg hn (hm.ψ_proper x_bar) (hm.ψ_lsc x_bar)
      (hm.ψ_zero x_bar) hh_top (le_of_lt hΔmin_pos)
  have hcrit_prop := prop_xi_critical (ν := ν_bar) hm.toModelAssumptionParam hn hf.contDiffAt
    (hm.ψ_zero x_bar) hh_top (hm.subdiff_ψ_zero x_bar) hΔmin_pos
  exact hcrit_prop.2 (hcrit_prop.1.mp (le_antisymm hξ_bar_le hξ_bar_nn))

end TRConvergence

/-! ### 4. Counterexample to literal Theorem 3.4 under `HasLiteralDecrease` -/

section ThmDeltaSuccCounterexample

private noncomputable def ex1HReal (y : ℝ) : ℝ :=
  if 0 ≤ y then -(9 / 2) * y ^ 2 - (1 / 100) * y else -(16 / 100) * y ^ 2 - (1 / 100) * y

private noncomputable def ex1HRealDeriv (y : ℝ) : ℝ :=
  -9 * max y 0 - (32 / 100) * min y 0 - 1 / 100

private theorem ex1HReal_continuous : Continuous ex1HReal := by
  have heq : ex1HReal = fun y ↦
      -(9 / 2) * (max y 0) ^ 2 - (16 / 100) * (min y 0) ^ 2 - (1 / 100) * y := by
    ext y; unfold ex1HReal; split_ifs with hy
    · rw [max_eq_left hy, min_eq_right hy]; ring
    · have hy' : y ≤ 0 := le_of_not_ge hy; rw [max_eq_right hy', min_eq_left hy']; ring
  rw [heq]; fun_prop

private theorem ex1HReal_hasDerivAt (y : ℝ) : HasDerivAt ex1HReal (ex1HRealDeriv y) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : ex1HReal =ᶠ[𝓝 y] fun t ↦ -(16 / 100) * t ^ 2 + -(1 / 100) * t + 0 := by
      filter_upwards [Iio_mem_nhds hy_neg] with t ht
      simp only [ex1HReal, not_le.mpr ht, ↓reduceIte]; ring
    have hd : ex1HRealDeriv y = 2 * -(16 / 100) * y + -(1 / 100) := by
      unfold ex1HRealDeriv
      rw [max_eq_right (le_of_lt hy_neg), min_eq_left (le_of_lt hy_neg)]; ring
    rw [hd]; exact (hasDerivAt_quad (-(16 / 100)) (-(1 / 100)) 0 y).congr_of_eventuallyEq hev
  · rw [show ex1HRealDeriv 0 = -(1 / 100) by unfold ex1HRealDeriv; norm_num,
      hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ (9 / 2 : ℝ) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (9 / 2 : ℝ) * |t|).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hnorm.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t ht hne
    have ht_ne : t ≠ 0 := hne
    rw [Real.dist_eq, show ex1HReal 0 = 0 by simp [ex1HReal], zero_add, sub_zero, smul_eq_mul,
      show t⁻¹ * ex1HReal t - -(1 / 100) = if 0 ≤ t then -(9 / 2) * t else -(16 / 100) * t by
        unfold ex1HReal; split_ifs <;> field_simp [ht_ne] <;> ring]
    refine lt_of_le_of_lt ?_ ht
    split_ifs
    · rw [abs_mul, abs_of_neg (by norm_num : -(9 / 2 : ℝ) < 0)]; linarith [abs_nonneg t]
    · rw [abs_mul, abs_of_neg (by norm_num : -(16 / 100 : ℝ) < 0)]; linarith [abs_nonneg t]
  · have hev : ex1HReal =ᶠ[𝓝 y] fun t ↦ -(9 / 2) * t ^ 2 + -(1 / 100) * t + 0 := by
      filter_upwards [Ioi_mem_nhds hy_pos] with t ht
      simp only [ex1HReal, le_of_lt ht, ↓reduceIte]; ring
    have hd : ex1HRealDeriv y = 2 * -(9 / 2) * y + -(1 / 100) := by
      unfold ex1HRealDeriv
      rw [max_eq_left (le_of_lt hy_pos), min_eq_right (le_of_lt hy_pos)]; ring
    rw [hd]; exact (hasDerivAt_quad (-(9 / 2)) (-(1 / 100)) 0 y).congr_of_eventuallyEq hev

private theorem ex1HReal_contDiff : ContDiff ℝ 1 ex1HReal := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (ex1HReal_hasDerivAt y).differentiableAt, ?_⟩
  have hfd : fderiv ℝ ex1HReal = fun y ↦ ex1HRealDeriv y • (1 : ℝ →L[ℝ] ℝ) := by
    ext y; rw [(ex1HReal_hasDerivAt y).hasFDerivAt.fderiv]; simp
  have hcd : Continuous ex1HRealDeriv := by unfold ex1HRealDeriv; fun_prop
  rw [hfd]; exact hcd.smul continuous_const

private noncomputable def ex1Params : TRParams :=
  { η₁ := 1 / 4, η₂ := 1 / 2, γ₁ := 1 / 4, γ₂ := 1 / 2, γ₃ := 2, γ₄ := 3,
    α := 1, β := 1, κm := 1, κmdc := 1 / 2, hη₁_pos := by norm_num, hη₁_le := by norm_num,
    hη₂_lt := by norm_num, hγ₁_pos := by norm_num, hγ₁_le := by norm_num, hγ₂_lt := by norm_num,
    hγ₃_gt := by norm_num, hγ₃_le := by norm_num, hα_pos := by norm_num, hβ_ge := by norm_num,
    hκm_pos := by norm_num, hκmdc_pos := by norm_num, hκmdc_lt := by norm_num }

private theorem ex1_pgVal_zero :
    pgVal (normSeminorm ℝ ℝ) (fun x : ℝ ↦ x ^ 2)
      (fun s x ↦ (ex1HReal (x + s) : EReal)) (1 / 8) 0 (1 / 9) = ((-(1 / 800) : ℝ) : EReal) := by
  have hgrad0 : gradient (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    rw [gradient_real_eq_deriv, (hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
  have hquad : ∀ s : ℝ, pgQuadModel (fun x : ℝ ↦ x ^ 2) (1 / 9) s 0 = (9 / 2) * s ^ 2 := fun s ↦ by
    rw [pgQuadModel_def, hgrad0]
    simp only [zero_pow two_ne_zero, inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs]; ring
  apply le_antisymm
  · rw [pgVal_def, trVal_def]; refine le_trans (iInf_le _ (1 / 8)) ?_
    rw [trObj_eq_add_of_le (by rw [normSeminorm_real_apply]; norm_num), hquad, zero_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]; unfold ex1HReal; norm_num
  · rw [pgVal_def, trVal_def]; refine le_iInf fun s ↦ ?_
    by_cases hs : normSeminorm ℝ ℝ s ≤ 1 / 8
    · rw [trObj_eq_add_of_le hs, hquad, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [normSeminorm_real_apply] at hs; have hs_le : s ≤ 1 / 8 := (abs_le.mp hs).2
      unfold ex1HReal; split_ifs with h0
      · linarith
      · have hneg : s < 0 := lt_of_not_ge h0; nlinarith [sq_nonneg s]
    · rw [trObj_eq_top_of_gt (F := ℝ) (EReal.coe_ne_bot _) (lt_of_not_ge hs)]; exact le_top

/-- Counterexample to the literal statement of Theorem 3.4 (`thm:deltasucc`,
`trustregion.tex:319-339`) under the literal sufficient-decrease condition `R.HasLiteralDecrease`:
on $E = \mathbb{R}$ with $f(x) = x^2$, $\varphi(s; x) = x^2 + 2xs$, $L \equiv 1$, and a $C^1$
regularizer $h$, there exists a valid execution trace `R` satisfying all problem, model, and
literal step assumptions at a non-stationary iterate $x_0 = 0$ with
$\Delta_0 = \Delta_{\mathrm{succ}}$, yet $\rho_0 < \eta_2$ and $\Delta_1 < \Delta_0$. -/
theorem thm_deltasucc_literal_counterexample :
    ∃ (f : ℝ → ℝ) (h : ℝ → EReal) (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → EReal) (L : ℝ → ℝ)
      (P : TRParams) (R : TRRun (normSeminorm ℝ ℝ) f h φ ψ L P),
      ProblemAssumption f h ∧ ModelAssumptionAll f h φ ψ L ∧ R.HasLiteralDecrease ∧
      ¬ IsFirstOrderStationary f h (R.x 0) ∧ R.Δ 0 ≤ deltaSucc P ∧
      R.rho 0 < P.η₂ ∧ R.Δ 1 < R.Δ 0 := by
  let nTR : Seminorm ℝ ℝ := normSeminorm ℝ ℝ
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let h : ℝ → EReal := fun y ↦ (ex1HReal y : EReal)
  let φ : ℝ → ℝ → ℝ := fun s x ↦ x ^ 2 + 2 * x * s
  let ψ : ℝ → ℝ → EReal := fun s x ↦ (ex1HReal (x + s) : EReal)
  let L : ℝ → ℝ := fun _ ↦ 1
  let P : TRParams := ex1Params
  have hProb : ProblemAssumption f h :=
    { f_contDiff := contDiff_id.pow 2
      h_proper := VariationalAnalysis.isProperPotential_iff.mpr
        ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      h_lsc := (continuous_coe_real_ereal.comp ex1HReal_continuous).lowerSemicontinuous }
  have hφ_deriv : ∀ x s, HasDerivAt (fun t : ℝ ↦ φ t x) (2 * x) s := fun x s ↦ by
    convert hasDerivAt_quad 0 (2 * x) (x ^ 2) s using 1
    · ext t; dsimp [φ]; ring
    · ring
  have hMod : ModelAssumptionAll f h φ ψ L :=
    { φ_contDiff := fun _ ↦ contDiff_const.add (contDiff_const.mul contDiff_id)
      ψ_proper := fun _ ↦ VariationalAnalysis.isProperPotential_iff.mpr
        ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      ψ_lsc := fun _ ↦ (continuous_coe_real_ereal.comp
        (ex1HReal_continuous.comp (continuous_const.add continuous_id))).lowerSemicontinuous
      φ_zero := fun x ↦ by dsimp [φ, f]; ring
      grad_φ_zero := fun x ↦ (hφ_deriv x 0).hasFDerivAt.fderiv.trans
        (by simpa [f] using hasDerivAt_pow 2 x : HasDerivAt f (2 * x) x).hasFDerivAt.fderiv.symm
      L_nonneg := fun _ ↦ zero_le_one
      grad_φ_lip := fun x s₁ s₂ ↦ by
        have hg : ∀ s, gradient (fun t : ℝ ↦ φ t x) s = 2 * x := fun s ↦ by
          rw [gradient_real_eq_deriv, (hφ_deriv x s).deriv]
        simp [hg, L]
      ψ_zero := fun x ↦ by simp [ψ, h]
      subdiff_ψ_zero := fun x ↦ limitingSubdiff_translate_zero_real h x }
  have hne_pg : ∀ (x Δ : ℝ), 0 < Δ → (pgArgmin nTR f ψ Δ x (1 / (1 + Δ⁻¹))).Nonempty := by
    intro x Δ hΔ; rw [pgArgmin_def]
    exact ((prop_tr_parametric_lsc_nonempty_compact (x := x)
      { φ_contDiff := fun y ↦ pgQuadModel_contDiff f _ y, ψ_proper := hMod.ψ_proper,
        ψ_lsc := hMod.ψ_lsc } isTrustRegionNorm_normSeminorm
      (EReal.coe_ne_top _)).2.2 Δ (le_of_lt hΔ)).1
  let pickS1 : ℝ → ℝ → ℝ := fun x Δ ↦ if hΔ : 0 < Δ then (hne_pg x Δ hΔ).choose else 0
  have hpickS1_mem : ∀ x Δ, 0 < Δ → pickS1 x Δ ∈ pgArgmin nTR f ψ Δ x (1 / (1 + Δ⁻¹)) := by
    intro x Δ hΔ; dsimp only [pickS1]; split_ifs; exact (hne_pg x Δ hΔ).choose_spec
  let stepRatio : ℝ → ℝ → ℝ := fun x s ↦
    (f x + (h x).toReal - (f (x + s) + (h (x + s)).toReal)) /
      (φ 0 x + (ψ 0 x).toReal - (φ s x + (ψ s x).toReal))
  let nextState : ℕ → ℝ × ℝ → ℝ × ℝ := fun k st ↦
    let s := if k = 0 then -(1 / 8 : ℝ) else pickS1 st.1 st.2
    let ρ := stepRatio st.1 s
    (if P.η₁ ≤ ρ then st.1 + s else st.1, if P.η₂ ≤ ρ then P.γ₃ * st.2 else P.γ₂ * st.2)
  let state : ℕ → ℝ × ℝ := Nat.rec ((0 : ℝ), (1 / 8 : ℝ)) nextState
  let xSeq : ℕ → ℝ := fun k ↦ (state k).1
  let ΔSeq : ℕ → ℝ := fun k ↦ (state k).2
  have hΔ_pos : ∀ k, 0 < ΔSeq k := fun k ↦ by
    induction k with
    | zero => change (0 : ℝ) < 1 / 8; norm_num
    | succ k ih =>
      change 0 < (nextState k (state k)).2; dsimp only [nextState]
      split_ifs <;> first
        | exact mul_pos (lt_trans zero_lt_one P.hγ₃_gt) ih
        | exact mul_pos (lt_of_lt_of_le P.hγ₁_pos P.hγ₁_le) ih
  let νSeq : ℕ → ℝ := fun k ↦ 1 / (1 + (ΔSeq k)⁻¹)
  let s1Seq : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 8 : ℝ) else pickS1 (xSeq k) (ΔSeq k)
  let sSeq : ℕ → ℝ := fun k ↦ if k = 0 then -(1 / 8 : ℝ) else pickS1 (xSeq k) (ΔSeq k)
  have hν_pos : ∀ k, 0 < νSeq k := fun k ↦ by
    dsimp only [νSeq]; have := inv_pos.mpr (hΔ_pos k); positivity
  have hs1_0_mem : (1 / 8 : ℝ) ∈ pgArgmin nTR f ψ (1 / 8) 0 (1 / 9) := by
    rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def, ex1_pgVal_zero]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    have hgrad0 : gradient f 0 = 0 := by
      rw [gradient_real_eq_deriv, (hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
    rw [trObj_eq_add_of_le (by rw [normSeminorm_real_apply]; norm_num), pgQuadModel_def, hgrad0]
    simp only [f, ψ, zero_pow two_ne_zero, inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]; unfold ex1HReal; norm_num
  have hs1_mem : ∀ k, s1Seq k ∈ pgArgmin nTR f ψ (ΔSeq k) (xSeq k) (νSeq k) := fun k ↦ by
    cases k with
    | zero =>
      have hν0 : νSeq 0 = 1 / 9 := by change 1 / (1 + (1 / 8 : ℝ)⁻¹) = 1 / 9; norm_num
      simpa [s1Seq, xSeq, ΔSeq, state, hν0] using hs1_0_mem
    | succ k =>
      simp only [s1Seq, Nat.succ_ne_zero, ↓reduceIte]
      exact hpickS1_mem (xSeq (k + 1)) (ΔSeq (k + 1)) (hΔ_pos (k + 1))
  have hs_tr : ∀ k, nTR (sSeq k) ≤ ΔSeq k := fun k ↦ by
    cases k with
    | zero => change normSeminorm ℝ ℝ (-(1 / 8 : ℝ)) ≤ 1 / 8; rw [normSeminorm_real_apply]; norm_num
    | succ k =>
      simpa [sSeq, s1Seq] using
        (pg1_decrease_optimMeasure hMod (hν_pos (k + 1)) (hs1_mem (k + 1))).2.2.1
  let R : TRRun nTR f h φ ψ L P :=
    { x := xSeq, Δ := ΔSeq, ν := νSeq, s₁ := s1Seq, s := sSeq,
      h_finite_init := EReal.coe_ne_top _, h_finite := fun _ ↦ EReal.coe_ne_top _,
      h_finite_step := fun _ ↦ EReal.coe_ne_top _, ψ_finite_step := fun _ ↦ EReal.coe_ne_top _,
      Δ_pos := hΔ_pos, ν_pos := hν_pos, ν_le := fun k ↦ by dsimp [νSeq, L, P, ex1Params]; simp,
      s₁_mem := hs1_mem, s_tr := hs_tr,
      s_norm_le := fun k ↦ by cases k <;> simp [sSeq, s1Seq, P, ex1Params],
      model_adeq := fun k ↦ by
        rw [show (f (xSeq k + sSeq k) + (h (xSeq k + sSeq k)).toReal) -
            (φ (sSeq k) (xSeq k) + (ψ (sSeq k) (xSeq k)).toReal) = (sSeq k) ^ 2 by
          simp only [f, h, φ, ψ, EReal.toReal_coe]; ring, abs_of_nonneg (sq_nonneg _),
          Real.norm_eq_abs, sq_abs]; dsimp [P, ex1Params]; linarith,
      update_x := fun _ ↦ rfl,
      update_Δ := fun k ↦ by
        have hΔk := hΔ_pos k
        have hnext : ΔSeq (k + 1) =
            if P.η₂ ≤ stepRatio (xSeq k) (sSeq k) then P.γ₃ * ΔSeq k else P.γ₂ * ΔSeq k := rfl
        change (P.η₂ ≤ stepRatio (xSeq k) (sSeq k) → _) ∧
          (P.η₁ ≤ stepRatio (xSeq k) (sSeq k) ∧ stepRatio (xSeq k) (sSeq k) < P.η₂ → _) ∧
          (stepRatio (xSeq k) (sSeq k) < P.η₁ → _)
        refine ⟨fun h2 ↦ ?_, fun ⟨_, h2⟩ ↦ ?_, fun h1 ↦ ?_⟩
        · rw [hnext, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
          exact ⟨le_rfl, mul_le_mul_of_nonneg_right P.hγ₃_le (le_of_lt hΔk)⟩
        · rw [hnext, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr h2)]
          exact ⟨le_rfl, by nlinarith [P.hγ₂_lt]⟩
        · rw [hnext, ite_eq_right_iff.mpr fun hp ↦
            absurd hp (not_le.mpr (lt_of_lt_of_le h1 P.hη₁_le))]
          exact ⟨mul_le_mul_of_nonneg_right P.hγ₁_le (le_of_lt hΔk), le_rfl⟩ }
  have hLit : R.HasLiteralDecrease := by
    rw [TRRun.hasLiteralDecrease_iff]; intro k; cases k with
    | zero =>
      have hν0 : R.ν 0 = 1 / 9 := by change 1 / (1 + (1 / 8 : ℝ)⁻¹) = 1 / 9; norm_num
      have hxi : optimMeasure nTR f h ψ (R.Δ 0) (R.x 0) (R.ν 0) = 1 / 800 := by
        rw [optimMeasure_def, hν0]
        change f 0 + (h 0).toReal - (pgVal nTR f ψ (1 / 8) 0 (1 / 9)).toReal = 1 / 800
        rw [ex1_pgVal_zero]; simp only [f, h, EReal.toReal_coe]; unfold ex1HReal; norm_num
      rw [hxi]; change P.κmdc * (1 / 800) ≤
        φ 0 0 + (ψ 0 0).toReal - (φ (-(1 / 8)) 0 + (ψ (-(1 / 8)) 0).toReal)
      simp only [φ, ψ, EReal.toReal_coe]; unfold ex1HReal P ex1Params; norm_num
    | succ k =>
      have hstep := pg1_decrease_ge_optimMeasure hMod R (k + 1)
      have hxi_nn := optimMeasure_nonneg_of_mem_pgArgmin (le_of_lt (R.Δ_pos (k + 1)))
        (hMod.ψ_zero (R.x (k + 1))) (R.h_finite (k + 1)) (R.s₁_mem (k + 1))
      rw [show R.s (k + 1) = R.s₁ (k + 1) by simp [R, sSeq, s1Seq]]
      have hκ_le : P.κmdc ≤ 1 := le_of_lt P.hκmdc_lt; nlinarith
  have hnotstat : ¬ IsFirstOrderStationary f h (R.x 0) := by
    have hd : deriv (fun y : ℝ ↦ f y + ex1HReal y) 0 ≠ 0 := by
      have hf0 : HasDerivAt f 0 0 := by simpa [f] using hasDerivAt_pow 2 (0 : ℝ)
      rw [(hf0.fun_add (ex1HReal_hasDerivAt 0)).deriv]; unfold ex1HRealDeriv; norm_num
    exact not_isFirstOrderStationary_of_eventuallyEq_contDiffAt
      (Filter.Eventually.of_forall fun y ↦ (EReal.coe_add (f y) (ex1HReal y)).symm)
      (hProb.f_contDiff.add ex1HReal_contDiff).contDiffAt hd
  have hst0 : stepRatio 0 (-(1 / 8)) = -(23 / 2 : ℝ) := by
    dsimp only [stepRatio, f, h, φ, ψ]; simp only [EReal.toReal_coe]; unfold ex1HReal; norm_num
  have hΔ1 : R.Δ 1 = 1 / 16 := by
    change (nextState 0 (0, 1 / 8)).2 = 1 / 16; dsimp only [nextState]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, hst0,
      ite_eq_right_iff.mpr fun hp ↦ by dsimp [P, ex1Params] at hp; linarith]
    dsimp [P, ex1Params]; norm_num
  refine ⟨f, h, φ, ψ, L, P, R, hProb, hMod, hLit, hnotstat, ?_, ?_, ?_⟩
  · rw [deltaSucc_def]; change (1 / 8 : ℝ) ≤ _; dsimp [P, ex1Params]; norm_num
  · rw [R.rho_def]; change stepRatio 0 (-(1 / 8)) < _; rw [hst0]; dsimp [P, ex1Params]; norm_num
  · rw [hΔ1]; change (1 / 16 : ℝ) < 1 / 8; norm_num

end ThmDeltaSuccCounterexample

/-! ### 5. Counterexample to literal full-sequence Theorem 3.11 (`thm:conv-lim`) -/

section ThmConvLimCounterexample

private noncomputable def ex2H (y : ℝ) : EReal :=
  if y = 1 / 128 then ((-(11 / 8) * (1 / 128) ^ 2 : ℝ) : EReal) else ((4 * y ^ 2 : ℝ) : EReal)

private theorem ex2H_ne_bot (y : ℝ) : ex2H y ≠ ⊥ := by
  unfold ex2H; split_ifs <;> exact EReal.coe_ne_bot _
private theorem ex2H_ne_top (y : ℝ) : ex2H y ≠ ⊤ := by
  unfold ex2H; split_ifs <;> exact EReal.coe_ne_top _

private theorem ex2H_at_spike : ex2H (1 / 128) = ((-(11 / 8) * (1 / 128) ^ 2 : ℝ) : EReal) := by
  unfold ex2H; exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn

private theorem ex2H_of_ne_spike {y : ℝ} (hy : y ≠ 1 / 128) :
    ex2H y = ((4 * y ^ 2 : ℝ) : EReal) := by
  unfold ex2H; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hy

private theorem ex2H_lsc : LowerSemicontinuous ex2H := by
  intro y₀ a ha; by_cases hy₀ : y₀ = 1 / 128
  · subst hy₀; rw [ex2H_at_spike] at ha
    refine Filter.Eventually.of_forall fun y ↦ ?_; change a < ex2H y
    by_cases hy : y = 1 / 128
    · subst hy; rwa [ex2H_at_spike]
    · rw [ex2H_of_ne_spike hy]
      exact lt_of_lt_of_le ha (EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg y]))
  · have hev : ex2H =ᶠ[𝓝 y₀] fun y ↦ ((4 * y ^ 2 : ℝ) : EReal) := by
      filter_upwards [isOpen_ne.mem_nhds hy₀] with y hy; exact ex2H_of_ne_spike hy
    have hcont : ContinuousAt (fun y : ℝ ↦ ((4 * y ^ 2 : ℝ) : EReal)) y₀ :=
      (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_id.pow 2))).continuousAt
    filter_upwards [hcont.eventually (Ioi_mem_nhds (by rwa [ex2H_of_ne_spike hy₀] at ha)), hev]
      with y hy hyeq; rwa [hyeq]

private noncomputable def ex2Params : TRParams :=
  { η₁ := 3 / 4, η₂ := 5 / 6, γ₁ := 1 / 4, γ₂ := 1 / 2, γ₃ := 2, γ₄ := 2,
    α := 1, β := 1, κm := 1, κmdc := 1 / 2, hη₁_pos := by norm_num, hη₁_le := by norm_num,
    hη₂_lt := by norm_num, hγ₁_pos := by norm_num, hγ₁_le := by norm_num, hγ₂_lt := by norm_num,
    hγ₃_gt := by norm_num, hγ₃_le := by norm_num, hα_pos := by norm_num, hβ_ge := by norm_num,
    hκm_pos := by norm_num, hκmdc_pos := by norm_num, hκmdc_lt := by norm_num }

private noncomputable def ex2U (j : ℕ) : ℝ := (3 / 11 : ℝ) ^ j * (1 / 100000)
private theorem ex2U_pos (j : ℕ) : 0 < ex2U j := by unfold ex2U; positivity
private theorem ex2U_le (j : ℕ) : ex2U j ≤ 1 / 100000 := by
  unfold ex2U; have : (3 / 11 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
private theorem ex2U_ne_spike (j : ℕ) : ex2U j ≠ 1 / 128 := by linarith [ex2U_le j]

private theorem ex2_pgQuadModel_zero (ν s x : ℝ) :
    pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) ν s x = (2 * ν)⁻¹ * s ^ 2 := by
  rw [pgQuadModel_def, show gradient (fun _ : ℝ ↦ (0 : ℝ)) x = 0 by simp [gradient]]
  simp only [inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs]

private theorem ex2_even_pgVal {x Δ : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1 / 100000)
    (hΔ : 1 / 128 ≤ Δ) :
    pgVal (normSeminorm ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun s y ↦ ex2H (y + s)) Δ x (2 / 5) =
      (((5 / 4) * (1 / 128 - x) ^ 2 - (11 / 8) * (1 / 128) ^ 2 : ℝ) : EReal) := by
  have hs_le : normSeminorm ℝ ℝ (1 / 128 - x) ≤ Δ := by
    rw [normSeminorm_real_apply, abs_of_pos (by linarith)]; linarith
  have hval_neg : (5 / 4 : ℝ) * (1 / 128 - x) ^ 2 - (11 / 8) * (1 / 128) ^ 2 < 0 := by nlinarith
  apply le_antisymm
  · rw [pgVal_def, trVal_def]; refine le_trans (iInf_le _ (1 / 128 - x)) ?_
    rw [trObj_eq_add_of_le hs_le, ex2_pgQuadModel_zero, show x + (1 / 128 - x) = 1 / 128 by ring,
      ex2H_at_spike, ← EReal.coe_add, EReal.coe_le_coe_iff]; ring_nf; rfl
  · rw [pgVal_def, trVal_def]; refine le_iInf fun s ↦ ?_
    by_cases hs : normSeminorm ℝ ℝ s ≤ Δ
    · rw [trObj_eq_add_of_le hs, ex2_pgQuadModel_zero]
      by_cases hsp : x + s = 1 / 128
      · rw [hsp, ex2H_at_spike, show s = 1 / 128 - x by linarith, ← EReal.coe_add,
          EReal.coe_le_coe_iff]; ring_nf; rfl
      · rw [ex2H_of_ne_spike hsp, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [show 0 ≤ (2 * (2 / 5 : ℝ))⁻¹ * s ^ 2 + 4 * (x + s) ^ 2 by positivity]
    · rw [trObj_eq_top_of_gt (F := ℝ) (ex2H_ne_bot _) (lt_of_not_ge hs)]; exact le_top

private theorem ex2_odd_pgVal {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1 / 100000) :
    pgVal (normSeminorm ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun s y ↦ ex2H (y + s)) 1 x (1 / 3) =
      (((12 / 11) * x ^ 2 : ℝ) : EReal) := by
  have hs_le : normSeminorm ℝ ℝ (-(8 / 11) * x) ≤ 1 := by
    rw [normSeminorm_real_apply, abs_of_neg (by linarith)]; linarith
  apply le_antisymm
  · rw [pgVal_def, trVal_def]; refine le_trans (iInf_le _ (-(8 / 11) * x)) ?_
    rw [trObj_eq_add_of_le hs_le, ex2_pgQuadModel_zero,
      ex2H_of_ne_spike (by linarith : x + -(8 / 11) * x ≠ 1 / 128), ← EReal.coe_add,
      EReal.coe_le_coe_iff]; ring_nf; rfl
  · rw [pgVal_def, trVal_def]; refine le_iInf fun s ↦ ?_
    by_cases hs : normSeminorm ℝ ℝ s ≤ 1
    · rw [trObj_eq_add_of_le hs, ex2_pgQuadModel_zero]
      by_cases hsp : x + s = 1 / 128
      · rw [hsp, ex2H_at_spike, show s = 1 / 128 - x by linarith, ← EReal.coe_add,
          EReal.coe_le_coe_iff]; nlinarith
      · rw [ex2H_of_ne_spike hsp, ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [show 0 ≤ (11 / 2 : ℝ) * (s + (8 / 11) * x) ^ 2 by positivity]
    · rw [trObj_eq_top_of_gt (F := ℝ) (ex2H_ne_bot _) (lt_of_not_ge hs)]; exact le_top

/-- Counterexample to the literal full-sequence statement of Theorem 3.11 (`thm:conv-lim`,
`trustregion.tex:650-671`): on $E = \mathbb{R}$ with $f \equiv 0$, $\varphi(s; x) = -s^2$,
$L \equiv 2$, and a proper lsc bounded-below regularizer $h$, there exists a valid execution trace
`R` satisfying all problem, model, repaired step, and Lipschitz-boundedness assumptions, with
infinitely many successful iterations, non-stationary iterates, and $f(x_k) + h(x_k) \ge 0$,
yet `R.critMeasure` is bounded below by a positive constant on all even iterations and does not
converge to $0$. -/
theorem thm_conv_lim_literal_counterexample :
    ∃ (f : ℝ → ℝ) (h : ℝ → EReal) (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → EReal) (L : ℝ → ℝ)
      (P : TRParams) (R : TRRun (normSeminorm ℝ ℝ) f h φ ψ L P),
      ProblemAssumption f h ∧ ModelAssumptionAll f h φ ψ L ∧ R.HasRepairedDecrease ∧
      Nonempty (LipschitzBounded R) ∧ R.succSet.Infinite ∧
      (∀ k, ¬ IsFirstOrderStationary f h (R.x k)) ∧
      (∀ k, (0 : ℝ) ≤ f (R.x k) + (h (R.x k)).toReal) ∧
      (∃ c > (0 : ℝ), ∀ j : ℕ, c ≤ R.critMeasure (2 * j)) ∧
      ¬ Tendsto R.critMeasure atTop (𝓝 0) := by
  let nTR : Seminorm ℝ ℝ := normSeminorm ℝ ℝ
  let f : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → EReal := ex2H
  let φ : ℝ → ℝ → ℝ := fun s _ ↦ -s ^ 2
  let ψ : ℝ → ℝ → EReal := fun s x ↦ ex2H (x + s)
  let L : ℝ → ℝ := fun _ ↦ 2
  let P : TRParams := ex2Params
  have hProb : ProblemAssumption f h :=
    { f_contDiff := contDiff_const, h_lsc := ex2H_lsc,
      h_proper := VariationalAnalysis.isProperPotential_iff.mpr ⟨ex2H_ne_bot, ⟨0, ex2H_ne_top 0⟩⟩ }
  have hφ_deriv : ∀ x s, HasDerivAt (fun t : ℝ ↦ φ t x) (-2 * s) s := fun _ s ↦ by
    convert hasDerivAt_quad (-1) 0 0 s using 1
    · ext t; dsimp [φ]; ring
    · ring
  have hMod : ModelAssumptionAll f h φ ψ L :=
    { φ_contDiff := fun _ ↦ (contDiff_id.pow 2).neg
      ψ_proper := fun x ↦ VariationalAnalysis.isProperPotential_iff.mpr
        ⟨fun s ↦ ex2H_ne_bot (x + s), ⟨0, ex2H_ne_top (x + 0)⟩⟩
      ψ_lsc := fun x s a ha ↦
        ((continuous_const.add continuous_id).continuousAt (x := s)).eventually
          (ex2H_lsc (x + s) a ha)
      φ_zero := fun _ ↦ by simp [φ, f]
      grad_φ_zero := fun x ↦
        (by simpa using hφ_deriv x 0 : HasDerivAt (fun t : ℝ ↦ φ t x) 0 0).hasFDerivAt.fderiv.trans
          (hasDerivAt_const x (0 : ℝ)).hasFDerivAt.fderiv.symm
      L_nonneg := fun _ ↦ by norm_num [L]
      grad_φ_lip := fun x s₁ s₂ ↦ by
        have hg : ∀ s, gradient (fun t : ℝ ↦ φ t x) s = -2 * s := fun s ↦ by
          rw [gradient_real_eq_deriv, (hφ_deriv x s).deriv]
        rw [hg s₁, hg s₂, Real.norm_eq_abs, Real.norm_eq_abs,
          show -2 * s₁ - -2 * s₂ = (-2) * (s₁ - s₂) by ring, abs_mul,
          show |(-2 : ℝ)| = 2 by norm_num]
      ψ_zero := fun x ↦ by simp [ψ, h]
      subdiff_ψ_zero := fun x ↦ limitingSubdiff_translate_zero_real h x }
  let xSeq : ℕ → ℝ := fun k ↦ ex2U (k / 2)
  let ΔSeq : ℕ → ℝ := fun k ↦ if Even k then 2 else 1
  let νSeq : ℕ → ℝ := fun k ↦ if Even k then 2 / 5 else 1 / 3
  let sSeq : ℕ → ℝ := fun k ↦ if Even k then 1 / 128 - ex2U (k / 2) else -(8 / 11) * ex2U (k / 2)
  have hs_pg : ∀ k, sSeq k ∈ pgArgmin nTR f ψ (ΔSeq k) (xSeq k) (νSeq k) := fun k ↦ by
    have hpos := ex2U_pos (k / 2); have hle := ex2U_le (k / 2)
    by_cases hk : Even k
    · simp only [sSeq, ΔSeq, νSeq, hk, ↓reduceIte]
      rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def,
        ex2_even_pgVal hpos hle (by norm_num : (1 / 128 : ℝ) ≤ 2)]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
      rw [trObj_eq_add_of_le (by dsimp only [nTR]; rw [normSeminorm_real_apply,
        abs_of_pos (by linarith)]; linarith), ex2_pgQuadModel_zero]; dsimp only [ψ, xSeq]
      rw [show ex2U (k / 2) + (1 / 128 - ex2U (k / 2)) = 1 / 128 by ring, ex2H_at_spike,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    · simp only [sSeq, ΔSeq, νSeq, hk, ↓reduceIte]
      rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def, ex2_odd_pgVal hpos hle]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
      rw [trObj_eq_add_of_le (by dsimp only [nTR]; rw [normSeminorm_real_apply,
        abs_of_neg (by linarith)]; linarith), ex2_pgQuadModel_zero]; dsimp only [ψ, xSeq]
      rw [ex2H_of_ne_spike (by linarith : ex2U (k / 2) + -(8 / 11) * ex2U (k / 2) ≠ 1 / 128),
        ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  have hrho_even : ∀ k, Even k →
      (f (xSeq k) + (h (xSeq k)).toReal - (f (xSeq k + sSeq k) + (h (xSeq k + sSeq k)).toReal)) /
        (φ 0 (xSeq k) + (ψ 0 (xSeq k)).toReal -
          (φ (sSeq k) (xSeq k) + (ψ (sSeq k) (xSeq k)).toReal)) < P.η₁ := fun k hk ↦ by
    have hpos := ex2U_pos (k / 2); have hle := ex2U_le (k / 2)
    simp only [sSeq, hk, ↓reduceIte, f, h, φ, ψ, xSeq, add_zero]
    rw [ex2H_of_ne_spike (ex2U_ne_spike (k / 2)),
      show ex2U (k / 2) + (1 / 128 - ex2U (k / 2)) = 1 / 128 by ring,
      ex2H_at_spike, EReal.toReal_coe, EReal.toReal_coe,
      div_lt_iff₀ (by nlinarith : 0 < -0 ^ 2 + 4 * ex2U (k / 2) ^ 2 -
        (-(1 / 128 - ex2U (k / 2)) ^ 2 + -(11 / 8) * (1 / 128) ^ 2))]
    dsimp [P, ex2Params]; nlinarith
  have hrho_odd : ∀ k, ¬ Even k →
      (f (xSeq k) + (h (xSeq k)).toReal - (f (xSeq k + sSeq k) + (h (xSeq k + sSeq k)).toReal)) /
        (φ 0 (xSeq k) + (ψ 0 (xSeq k)).toReal -
          (φ (sSeq k) (xSeq k) + (ψ (sSeq k) (xSeq k)).toReal)) = 7 / 8 := fun k hk ↦ by
    have hpos := ex2U_pos (k / 2); have hle := ex2U_le (k / 2)
    simp only [sSeq, hk, ↓reduceIte, f, h, φ, ψ, xSeq, add_zero]
    rw [ex2H_of_ne_spike (ex2U_ne_spike (k / 2)),
      ex2H_of_ne_spike (by linarith : ex2U (k / 2) + -(8 / 11) * ex2U (k / 2) ≠ 1 / 128),
      EReal.toReal_coe, EReal.toReal_coe,
      show 0 + 4 * ex2U (k / 2) ^ 2 - (0 + 4 * (ex2U (k / 2) + -(8 / 11) * ex2U (k / 2)) ^ 2) =
        (448 / 121) * ex2U (k / 2) ^ 2 by ring,
      show -0 ^ 2 + 4 * ex2U (k / 2) ^ 2 -
        (-(-(8 / 11) * ex2U (k / 2)) ^ 2 + 4 * (ex2U (k / 2) + -(8 / 11) * ex2U (k / 2)) ^ 2) =
        (512 / 121) * ex2U (k / 2) ^ 2 by ring,
      mul_div_mul_right _ _ (ne_of_gt (sq_pos_of_pos hpos))]; norm_num
  let R : TRRun nTR f h φ ψ L P :=
    { x := xSeq, Δ := ΔSeq, ν := νSeq, s₁ := sSeq, s := sSeq,
      h_finite_init := ex2H_ne_top _, h_finite := fun _ ↦ ex2H_ne_top _,
      h_finite_step := fun _ ↦ ex2H_ne_top _, ψ_finite_step := fun _ ↦ ex2H_ne_top _,
      Δ_pos := fun k ↦ by dsimp [ΔSeq]; split_ifs <;> norm_num,
      ν_pos := fun k ↦ by dsimp [νSeq]; split_ifs <;> norm_num,
      ν_le := fun k ↦ by dsimp [νSeq, ΔSeq, L, P, ex2Params]; split_ifs <;> norm_num,
      s₁_mem := hs_pg, s_norm_le := fun k ↦ by dsimp [P, ex2Params]; simp,
      s_tr := fun k ↦ (pg1_decrease_optimMeasure hMod
        (by dsimp [νSeq]; split_ifs <;> norm_num) (hs_pg k)).2.2.1,
      model_adeq := fun k ↦ by
        rw [show (f (xSeq k + sSeq k) + (h (xSeq k + sSeq k)).toReal) -
            (φ (sSeq k) (xSeq k) + (ψ (sSeq k) (xSeq k)).toReal) = (sSeq k) ^ 2 by
          simp only [f, h, φ, ψ]; ring, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        dsimp [P, ex2Params]; linarith,
      update_x := fun k ↦ by
        dsimp only; by_cases hk : Even k
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr (hrho_even k hk))]
          dsimp only [xSeq]; rw [show (k + 1) / 2 = k / 2 by rcases hk with ⟨j, rfl⟩; omega]
        · rw [hrho_odd k hk,
            ite_eq_left_iff.mpr fun hn ↦ absurd (by dsimp [P, ex2Params]; norm_num) hn]
          simp only [xSeq, sSeq, hk, ↓reduceIte]
          rw [show (k + 1) / 2 = k / 2 + 1 by rw [Nat.even_iff] at hk; omega]
          unfold ex2U; rw [pow_succ]; ring,
      update_Δ := fun k ↦ by
        dsimp only; by_cases hk : Even k
        · have hlt := hrho_even k hk
          have hnext : ¬ Even (k + 1) := by rcases hk with ⟨j, rfl⟩; rw [Nat.even_iff]; omega
          refine ⟨fun h2 ↦ absurd h2 (not_le.mpr (lt_of_lt_of_le hlt P.hη₁_le)),
            fun ⟨h1, _⟩ ↦ absurd h1 (not_le.mpr hlt), fun _ ↦ ?_⟩
          simp only [ΔSeq, hk, hnext, ↓reduceIte, P, ex2Params]; norm_num
        · have heq := hrho_odd k hk
          have hnext : Even (k + 1) := by rw [Nat.even_iff] at hk ⊢; omega
          refine ⟨fun _ ↦ ?_,
            fun ⟨_, h2⟩ ↦ absurd h2 (by rw [heq]; dsimp [P, ex2Params]; norm_num),
            fun h1 ↦ absurd h1 (by rw [heq]; dsimp [P, ex2Params]; norm_num)⟩
          simp only [ΔSeq, hk, hnext, ↓reduceIte, P, ex2Params]; norm_num }
  have hRep : R.HasRepairedDecrease := by
    rw [TRRun.hasRepairedDecrease_iff]; intro k
    have hstep := pg1_decrease_ge_optimMeasure hMod R k
    have hxi_nn := optimMeasure_nonneg_of_mem_pgArgmin (le_of_lt (R.Δ_pos k))
      (hMod.ψ_zero (R.x k)) (R.h_finite k) (R.s₁_mem k)
    change P.κmdc * (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
        (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal)) ≤
      φ 0 (R.x k) + (ψ 0 (R.x k)).toReal - (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal)
    have hκ : P.κmdc ≤ 1 := le_of_lt P.hκmdc_lt; nlinarith
  have hLip : LipschitzBounded R :=
    { LMax := 2, νMin := 1 / 3, L_max_pos := by norm_num, ν_min_pos := by norm_num,
      L_pos := fun _ ↦ by norm_num [L], L_le := fun _ ↦ by norm_num [L],
      ν_ge := fun k ↦ by change 1 / 3 ≤ νSeq k; dsimp [νSeq]; split_ifs <;> norm_num }
  have hInf : R.succSet.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ 2 * j + 1)
      (fun a b hab ↦ by dsimp only at hab; omega) fun j ↦ ?_
    rw [TRRun.mem_succSet_iff, R.rho_def]
    have heq := hrho_odd (2 * j + 1) (by rw [Nat.even_iff]; omega)
    dsimp only [R] at heq ⊢; rw [heq]; dsimp [P, ex2Params]; norm_num
  have hNonstat : ∀ k, ¬ IsFirstOrderStationary f h (R.x k) := fun k ↦ by
    have heq : (fun y : ℝ ↦ (f y : EReal) + h y) =ᶠ[𝓝 (ex2U (k / 2))]
        fun y ↦ ((4 * y ^ 2 : ℝ) : EReal) := by
      filter_upwards [isOpen_ne.mem_nhds (ex2U_ne_spike (k / 2))] with y hy
      simp only [f, h, ex2H_of_ne_spike hy, EReal.coe_zero, zero_add]
    have hd : deriv (fun y : ℝ ↦ 4 * y ^ 2) (ex2U (k / 2)) ≠ 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * ex2U (k / 2)) (ex2U (k / 2)) := by
        convert hasDerivAt_quad 4 0 0 (ex2U (k / 2)) using 1
        · ext y; ring
        · ring
      rw [h1.deriv]; linarith [ex2U_pos (k / 2)]
    exact not_isFirstOrderStationary_of_eventuallyEq_contDiffAt heq
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt hd
  have hObj_nn : ∀ k, (0 : ℝ) ≤ f (R.x k) + (h (R.x k)).toReal := fun k ↦ by
    change (0 : ℝ) ≤ 0 + (ex2H (ex2U (k / 2))).toReal
    rw [ex2H_of_ne_spike (ex2U_ne_spike (k / 2)), EReal.toReal_coe]; positivity
  let c : ℝ := (5 / 2 : ℝ) * Real.sqrt ((1 / 8) * (1 / 128) ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcrit_lb : ∀ j : ℕ, c ≤ R.critMeasure (2 * j) := fun j ↦ by
    have heven : Even (2 * j) := ⟨j, by ring⟩
    rw [R.critMeasure_def, show R.Δ 0 = 2 by simp [R, ΔSeq],
      show deltaMin P 2 = 1 / 96 by
        rw [deltaMin_def, deltaSucc_def]; dsimp [P, ex2Params]; norm_num,
      show R.ν (2 * j) = 2 / 5 by simp [R, νSeq, heven],
      show R.x (2 * j) = ex2U j by
        change ex2U (2 * j / 2) = ex2U j; rw [Nat.mul_div_right j (by norm_num)]]
    have hxi : optimMeasure nTR f h ψ (1 / 96) (ex2U j) (2 / 5) =
        4 * (ex2U j) ^ 2 + ((11 / 8) * (1 / 128) ^ 2 - (5 / 4) * (1 / 128 - ex2U j) ^ 2) := by
      rw [optimMeasure_def,
        ex2_even_pgVal (ex2U_pos j) (ex2U_le j) (by norm_num : (1 / 128 : ℝ) ≤ 1 / 96)]
      simp only [f, h, ex2H_of_ne_spike (ex2U_ne_spike j), EReal.toReal_coe]; ring
    rw [hxi, show (2 / 5 : ℝ)⁻¹ = 5 / 2 by norm_num]
    have hsq := Real.sqrt_le_sqrt
      (by nlinarith [ex2U_pos j, ex2U_le j] : (1 / 8) * (1 / 128) ^ 2 ≤
        4 * (ex2U j) ^ 2 + ((11 / 8) * (1 / 128) ^ 2 - (5 / 4) * (1 / 128 - ex2U j) ^ 2))
    dsimp [c]; nlinarith
  have hnot_tend : ¬ Tendsto R.critMeasure atTop (𝓝 0) := fun htend ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) c hc_pos
    have h1 := hN (2 * N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (critMeasure_nonneg R _)] at h1
    linarith [hcrit_lb N]
  exact ⟨f, h, φ, ψ, L, P, R, hProb, hMod, hRep, ⟨hLip⟩, hInf, hNonstat, hObj_nn,
    ⟨c, hc_pos, hcrit_lb⟩, hnot_tend⟩

end ThmConvLimCounterexample

end

end Papers.arxiv_2103_15993
