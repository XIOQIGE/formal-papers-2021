module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2102_06065.TravelingWave

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2102_06065.LinearODE

/-!
# Finite-Slab Problem and A Priori Estimates

Formalizes the finite-slab boundary value problem on `[-a, a]` with homotopy parameter `τ ∈ [0, 1]`
and establishes the a priori estimates required for Leray–Schauder existence, the infinite-slab
limit, and slow/fast speed analysis in arXiv:2102.06065:

1. Piecewise-constant slab extension `slabExt`, nonlocal advection `slabAdvection` and its
   derivative `slabAdvectionDeriv`, monotonicity threshold `slabMonThreshold`, and the slab
   solution predicate `IsSlabSolution`, together with `errata_theta0_nonpos_counterexample`.
2. Uniform `L^∞` upper bound, advection bounds, interior strict positivity, Hopf derivative sign
   at `a`, small-density monotonicity, `u(0) = θ`, and left-half lower bound `u ≥ θ` on `[-a, 0]`.
3. Preliminary speed upper bound `c ≤ 2 √(1 + τ |χ| / σ) + τ |χ| / 2`.
4. Exponential Harnack inequality on `[-a + 1, a - 1]`.
5. Asymptotic speed lower bound `c ≥ 2 - ε` for small `θ` and large `a`, plus uniform `1 ≤ c` for
   small `|χ| (1 + σ⁻¹)` and uniform `C²`/Lipschitz bounds `slab_c2_lip_bounds`.

## Main declarations

- `slabExt`, `slabAdvection`, `slabAdvectionDeriv`,
  `slabMonThreshold`, `errata_theta0_nonpos_counterexample`,
  `IsSlabSolution`
- `slab_upper_bound`, `slab_advection_bounds`,
  `slab_pos_Ico`, `slab_deriv_neg_right_endpoint`,
  `slab_deriv_nonpos_of_lt`, `slab_deriv_nonpos_right`,
  `slab_antitone_right`, `slab_at_zero_eq_theta`,
  `slab_ge_theta_left`
- `slab_speed_upper_bound`, `slab_harnack`,
  `slab_speed_lower_bound`, `slab_speed_ge_one_of_small_param`,
  `slab_c2_lip_bounds`

## Source correspondence

- `negative_chemo.tex`:
  - `\label{e.u_tilde}`, `\label{e:slab}`, `\label{e.theta_0}`: `slabExt`, `slabAdvection`,
    `slabAdvectionDeriv`, `slabMonThreshold`, `IsSlabSolution`,
    `errata_theta0_nonpos_counterexample`.
  - `\label{l:upper_bound_a}`, `\label{e:v_bound}`: `slab_upper_bound`, `slab_advection_bounds`,
    `slab_deriv_nonpos_right`, `slab_at_zero_eq_theta`, `slab_ge_theta_left`.
  - `\label{l:speed_upper_bound}`: `slab_speed_upper_bound`.
  - `\label{l:harnack}`: `slab_harnack`.
  - `\label{l:speed_lower_bound}`: `slab_speed_lower_bound`.

## Formalization notes

- In `\eqref{e.theta_0}`, the preprint writes
  `\theta_0 < \min\{1/100, (1 - 2|\chi|/\sigma)/(1 + |\chi|/\sigma)\}`, which becomes nonpositive
  when `\chi \le 0` and `|\chi|/\sigma \ge 1/2` (witnessed by
  `errata_theta0_nonpos_counterexample` at `χ = -1, σ = 1` on `kellerSegelKernel`). The
  monotonicity threshold actually used in `\label{l:monotonicity}` and `\label{l:upper_bound_a}` is
  `slabMonThreshold χ σ = min (1 / 100) (monThreshold χ σ)`, which is strictly positive for all
  `σ > 0` and `χ / σ < 1 / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Metric Real Set Topology

/-! ### 1. Slab Extension, Threshold, and Problem Definition -/

/-- Piecewise-constant extension `ũ` of a slab profile `u` from `[-a, a]` to `ℝ` (`e.u_tilde`):
`1` on `(-∞, -a]`, `u(x)` on `(-a, a)`, and `0` on `[a, ∞)`. -/
noncomputable def slabExt (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ -a then 1 else if x < a then u x else 0

lemma slabExt_def (a : ℝ) (u : ℝ → ℝ) :
    slabExt a u = fun x ↦ if x ≤ -a then 1 else if x < a then u x else 0 := rfl

lemma slabExt_apply (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    slabExt a u x = if x ≤ -a then 1 else if x < a then u x else 0 := rfl

lemma slabExt_of_le_neg {a : ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : x ≤ -a) :
    slabExt a u x = 1 := by simp [slabExt, hx]

lemma slabExt_of_mem_Ioo {a : ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    slabExt a u x = u x := by simp [slabExt, not_le.mpr hx.1, hx.2]

lemma slabExt_of_ge {a : ℝ} {u : ℝ → ℝ} {x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    slabExt a u x = 0 := by simp [slabExt, show ¬ x ≤ -a by linarith, not_lt.mpr hx]

lemma slabExt_of_mem_Icc {a : ℝ} {u : ℝ → ℝ} {x : ℝ} (ha : 0 < a)
    (hL : u (-a) = 1) (hR : u a = 0) (hx : x ∈ Icc (-a) a) : slabExt a u x = u x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1; · rw [slabExt_of_le_neg le_rfl, hL]
  rcases eq_or_lt_of_le hx.2 with rfl | hx2; · rw [slabExt_of_ge ha le_rfl, hR]
  exact slabExt_of_mem_Ioo ⟨hx1, hx2⟩

private lemma slabExt_eq_clamp {a : ℝ} {u : ℝ → ℝ} (ha : 0 < a)
    (hL : u (-a) = 1) (hR : u a = 0) (x : ℝ) : slabExt a u x = u (max (min x a) (-a)) := by
  by_cases h1 : x ≤ -a
  · rw [min_eq_left (by linarith : x ≤ a), max_eq_right h1, hL, slabExt_of_le_neg h1]
  · push Not at h1
    by_cases h2 : x < a
    · rw [min_eq_left h2.le, max_eq_left h1.le, slabExt_of_mem_Ioo ⟨h1, h2⟩]
    · push Not at h2
      rw [min_eq_right h2, max_eq_left (by linarith : -a ≤ a), hR, slabExt_of_ge ha h2]

/-- Continuity of `slabExt a u` on `ℝ` when `u` is continuous on `[-a, a]` with `u (-a) = 1`
and `u a = 0`. -/
lemma continuous_slabExt {a : ℝ} {u : ℝ → ℝ} (ha : 0 < a)
    (hu : ContinuousOn u (Icc (-a) a)) (hL : u (-a) = 1) (hR : u a = 0) :
    Continuous (slabExt a u) :=
  (hu.comp_continuous ((continuous_id.min continuous_const).max continuous_const) fun x ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩).congr
      fun x ↦ (slabExt_eq_clamp ha hL hR x).symm

/-- Pointwise bound on `slabExt a u` from a bound on `u` over `[-a, a]`. -/
lemma abs_slabExt_le {a M : ℝ} {u : ℝ → ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (hu : ∀ x ∈ Icc (-a) a, |u x| ≤ M) (x : ℝ) : |slabExt a u x| ≤ M := by
  by_cases h1 : x ≤ -a; · rw [slabExt_of_le_neg h1, abs_one]; exact hM
  push Not at h1
  by_cases h2 : x < a; · rw [slabExt_of_mem_Ioo ⟨h1, h2⟩]; exact hu x ⟨h1.le, h2.le⟩
  push Not at h2; rw [slabExt_of_ge ha h2, abs_zero]; linarith

/-- Nonnegativity of `slabExt a u` when `u ≥ 0` on `[-a, a]`. -/
lemma slabExt_nonneg {a : ℝ} {u : ℝ → ℝ} (ha : 0 < a)
    (hu : ∀ x ∈ Icc (-a) a, 0 ≤ u x) (x : ℝ) : 0 ≤ slabExt a u x := by
  by_cases h1 : x ≤ -a; · rw [slabExt_of_le_neg h1]; exact zero_le_one
  push Not at h1
  by_cases h2 : x < a; · rw [slabExt_of_mem_Ioo ⟨h1, h2⟩]; exact hu x ⟨h1.le, h2.le⟩
  push Not at h2; rw [slabExt_of_ge ha h2]

/-- Nonlocal advection field `ṽ = χ (K_σ * ũ)` associated with a slab profile `u`. -/
noncomputable def slabAdvection (K : ℝ → ℝ) (χ σ a : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  advection K χ σ (slabExt a u)

lemma slabAdvection_def (K : ℝ → ℝ) (χ σ a : ℝ) (u : ℝ → ℝ) :
    slabAdvection K χ σ a u = advection K χ σ (slabExt a u) := rfl

/-- Spatial derivative `ṽ_x` of the slab advection field `ṽ = χ (K_σ * ũ)`. -/
noncomputable def slabAdvectionDeriv (K : ℝ → ℝ) (χ σ a : ℝ) (u : ℝ → ℝ) : ℝ → ℝ :=
  advectionDeriv K χ σ (slabExt a u)

lemma slabAdvectionDeriv_def (K : ℝ → ℝ) (χ σ a : ℝ) (u : ℝ → ℝ) :
    slabAdvectionDeriv K χ σ a u = advectionDeriv K χ σ (slabExt a u) := rfl

/-- Slab monotonicity threshold `min (1 / 100) (monThreshold χ σ)` (`e.theta_0`). -/
noncomputable def slabMonThreshold (χ σ : ℝ) : ℝ := min (1 / 100) (monThreshold χ σ)

lemma slabMonThreshold_def (χ σ : ℝ) :
    slabMonThreshold χ σ = min (1 / 100) (monThreshold χ σ) := rfl

/-- The slab monotonicity threshold is strictly positive whenever `σ > 0` and `χ / σ < 1 / 2`. -/
theorem slabMonThreshold_pos {χ σ : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) :
    0 < slabMonThreshold χ σ := lt_min (by norm_num) (monThreshold_pos hσ hχσ)

lemma slabMonThreshold_le_monThreshold (χ σ : ℝ) : slabMonThreshold χ σ ≤ monThreshold χ σ :=
  min_le_right _ _

lemma slabMonThreshold_le_hundredth (χ σ : ℝ) : slabMonThreshold χ σ ≤ 1 / 100 :=
  min_le_left _ _

/-- Counterexample showing that the literal expression `(1 - 2 |χ| / σ) / (1 + |χ| / σ)` in
`\eqref{e.theta_0}` of arXiv:2102.06065 becomes nonpositive under the paper's own standing
assumptions (`e:chi_sigma`, `IsAdmissibleKernel kellerSegelKernel`) at `χ = -1`, `σ = 1`,
whereas `slabMonThreshold (-1) 1 > 0`. -/
theorem errata_theta0_nonpos_counterexample :
    IsAdmissibleKernel kellerSegelKernel ∧
      standingParamBounds (-1) 1 ∧
      min (1 / 100 : ℝ) ((1 - 2 * |(-1 : ℝ)| / 1) / (1 + |(-1 : ℝ)| / 1)) ≤ 0 ∧
      0 < slabMonThreshold (-1) 1 := by
  refine ⟨isAdmissibleKernel_kellerSegelKernel, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · norm_num
  · exact slabMonThreshold_pos one_pos (by norm_num)

/-- Classical solution `(c, u)` of the finite-slab problem (`e:slab`) on `[-a, a]` with homotopy
parameter `τ` and normalization `max_{x ∈ [0, a]} u(x) = θ`. -/
def IsSlabSolution (K : ℝ → ℝ) (χ σ a τ θ c : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < a ∧ ContinuousOn u (Icc (-a) a) ∧ ContinuousOn (deriv u) (Icc (-a) a) ∧
  ContinuousOn (deriv (deriv u)) (Icc (-a) a) ∧
  (∀ x ∈ Ioo (-a) a, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
  (∀ x ∈ Icc (-a) a, 0 ≤ u x) ∧ 0 ≤ c ∧ u (-a) = 1 ∧ u a = 0 ∧
  IsGreatest (u '' Icc 0 a) θ ∧
  ∀ x ∈ Ioo (-a) a,
    -c * deriv u x +
        τ * (slabAdvectionDeriv K χ σ a u x * u x + slabAdvection K χ σ a u x * deriv u x) =
      deriv (deriv u) x + u x * (1 - u x)

lemma isSlabSolution_def (K : ℝ → ℝ) (χ σ a τ θ c : ℝ) (u : ℝ → ℝ) :
    IsSlabSolution K χ σ a τ θ c u =
      (0 < a ∧ ContinuousOn u (Icc (-a) a) ∧ ContinuousOn (deriv u) (Icc (-a) a) ∧
      ContinuousOn (deriv (deriv u)) (Icc (-a) a) ∧
      (∀ x ∈ Ioo (-a) a,
        HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
      (∀ x ∈ Icc (-a) a, 0 ≤ u x) ∧ 0 ≤ c ∧ u (-a) = 1 ∧ u a = 0 ∧
      IsGreatest (u '' Icc 0 a) θ ∧
      ∀ x ∈ Ioo (-a) a,
        -c * deriv u x +
            τ * (slabAdvectionDeriv K χ σ a u x * u x + slabAdvection K χ σ a u x * deriv u x) =
          deriv (deriv u) x + u x * (1 - u x)) := rfl

lemma isSlabSolution_iff (K : ℝ → ℝ) (χ σ a τ θ c : ℝ) (u : ℝ → ℝ) :
    IsSlabSolution K χ σ a τ θ c u ↔
      0 < a ∧ ContinuousOn u (Icc (-a) a) ∧ ContinuousOn (deriv u) (Icc (-a) a) ∧
      ContinuousOn (deriv (deriv u)) (Icc (-a) a) ∧
      (∀ x ∈ Ioo (-a) a,
        HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
      (∀ x ∈ Icc (-a) a, 0 ≤ u x) ∧ 0 ≤ c ∧ u (-a) = 1 ∧ u a = 0 ∧
      IsGreatest (u '' Icc 0 a) θ ∧
      ∀ x ∈ Ioo (-a) a,
        -c * deriv u x +
            τ * (slabAdvectionDeriv K χ σ a u x * u x + slabAdvection K χ σ a u x * deriv u x) =
          deriv (deriv u) x + u x * (1 - u x) := Iff.rfl

namespace IsSlabSolution

variable {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}

lemma a_pos (h : IsSlabSolution K χ σ a τ θ c u) : 0 < a := h.1
lemma continuousOn (h : IsSlabSolution K χ σ a τ θ c u) : ContinuousOn u (Icc (-a) a) := h.2.1
lemma continuousOn_deriv (h : IsSlabSolution K χ σ a τ θ c u) :
    ContinuousOn (deriv u) (Icc (-a) a) := h.2.2.1
lemma continuousOn_deriv2 (h : IsSlabSolution K χ σ a τ θ c u) :
    ContinuousOn (deriv (deriv u)) (Icc (-a) a) := h.2.2.2.1
lemma hasDerivAt_pair (h : IsSlabSolution K χ σ a τ θ c u) {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x := h.2.2.2.2.1 x hx
lemma nonneg (h : IsSlabSolution K χ σ a τ θ c u) {x : ℝ} (hx : x ∈ Icc (-a) a) : 0 ≤ u x :=
  h.2.2.2.2.2.1 x hx
lemma c_nonneg (h : IsSlabSolution K χ σ a τ θ c u) : 0 ≤ c := h.2.2.2.2.2.2.1
lemma left_eq (h : IsSlabSolution K χ σ a τ θ c u) : u (-a) = 1 := h.2.2.2.2.2.2.2.1
lemma right_eq (h : IsSlabSolution K χ σ a τ θ c u) : u a = 0 := h.2.2.2.2.2.2.2.2.1
lemma isGreatest_right (h : IsSlabSolution K χ σ a τ θ c u) : IsGreatest (u '' Icc 0 a) θ :=
  h.2.2.2.2.2.2.2.2.2.1
lemma ode (h : IsSlabSolution K χ σ a τ θ c u) {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    -c * deriv u x +
        τ * (slabAdvectionDeriv K χ σ a u x * u x + slabAdvection K χ σ a u x * deriv u x) =
      deriv (deriv u) x + u x * (1 - u x) := h.2.2.2.2.2.2.2.2.2.2 x hx
lemma continuous_slabExt (h : IsSlabSolution K χ σ a τ θ c u) : Continuous (slabExt a u) :=
  Papers.arxiv_2102_06065.continuous_slabExt h.a_pos h.continuousOn h.left_eq h.right_eq
lemma le_theta_of_mem_Icc_zero (h : IsSlabSolution K χ σ a τ θ c u) {x : ℝ} (hx : x ∈ Icc 0 a) :
    u x ≤ θ := h.isGreatest_right.2 ⟨x, hx, rfl⟩

lemma bounded_slabExt (h : IsSlabSolution K χ σ a τ θ c u) :
    ∃ M, 1 ≤ M ∧ ∀ x, 0 ≤ slabExt a u x ∧ slabExt a u x ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith [h.a_pos], h.a_pos.le⟩
    h.continuousOn
  refine ⟨max 1 (u x₀), le_max_left _ _, fun x ↦ ⟨slabExt_nonneg h.a_pos (fun _ ht ↦ h.nonneg ht) x,
    ?_⟩⟩
  rw [slabExt_eq_clamp h.a_pos h.left_eq h.right_eq]
  exact (hmax ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [h.a_pos])⟩).trans
    (le_max_right _ _)

/-- Product-rule differentiability of `ṽ · u` on `(-a, a)`. -/
lemma hasDerivAt_slabAdvection_mul (h : IsSlabSolution K χ σ a τ θ c u)
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (fun y ↦ slabAdvection K χ σ a u y * u y)
      (slabAdvectionDeriv K χ σ a u x * u x + slabAdvection K χ σ a u x * deriv u x) x := by
  obtain ⟨M, _, hM⟩ := h.bounded_slabExt
  exact (hasDerivAt_advection hK hσ (χ := χ) h.continuous_slabExt
    ⟨M, fun y ↦ by rw [abs_of_nonneg (hM y).1]; exact (hM y).2⟩ x).mul (h.hasDerivAt_pair hx).1

/-- Equivalent divergence form `-c u' + τ (ṽ u)' = u'' + u (1 - u)` of the slab ODE. -/
lemma ode_deriv_mul (h : IsSlabSolution K χ σ a τ θ c u)
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    -c * deriv u x + τ * deriv (fun y ↦ slabAdvection K χ σ a u y * u y) x =
      deriv (deriv u) x + u x * (1 - u x) := by
  rw [(h.hasDerivAt_slabAdvection_mul hK hσ hx).deriv]; exact h.ode hx

end IsSlabSolution

/-! ### 2. Lemma `l:upper_bound_a`: `L^∞` Bound, Advection Bounds, Positivity, Monotonicity -/

private lemma symSum_kernelMeasure_integrable {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ M : ℝ}
    (hσ : 0 < σ) {f : ℝ → ℝ} (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ f (x - y) + f (x + y)) (Ioi 0) (kernelMeasure K σ) := by
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  refine (integrable_const (2 * M)).mono'
    ((hf.comp (continuous_const.sub continuous_id)).add
      (hf.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_add_le (f (x - y)) (f (x + y)), hM (x - y), hM (x + y)])

private lemma integral_const_kernelMeasure_Ioi_eq {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {σ : ℝ}
    (hσ : 0 < σ) (c : ℝ) : ∫ _ in Ioi 0, c ∂(kernelMeasure K σ) = 1 / (2 * σ) * c := by
  rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]

/-- Uniform `L^∞` upper bound for any slab solution (`l:upper_bound_a`):
`u(x) ≤ max 1 (1 - χ / σ)⁻¹` on `[-a, a]`. -/
theorem slab_upper_bound {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    ∀ x ∈ Icc (-a) a, u x ≤ max 1 (1 - χ / σ)⁻¹ := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, by linarith [hsol.a_pos], hsol.a_pos.le⟩ hsol.continuousOn
  have hM_le : u x₀ ≤ max 1 (1 - χ / σ)⁻¹ := by
    by_cases hle1 : u x₀ ≤ 1; · exact hle1.trans (le_max_left _ _)
    push Not at hle1
    have hx₀_oo : x₀ ∈ Ioo (-a) a :=
      ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by linarith [h ▸ hsol.left_eq],
       lt_of_le_of_ne hx₀.2 fun h ↦ by linarith [h ▸ hsol.right_eq]⟩
    have hloc := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
      (hmax.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2))
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦ (hsol.hasDerivAt_pair ht).1)
      (hsol.hasDerivAt_pair hx₀_oo).2
    have hode := hsol.ode hx₀_oo; rw [hloc.1, mul_zero, mul_zero, add_zero, zero_add] at hode
    have hu_pos : 0 < u x₀ := by linarith
    have hvx_le : τ * slabAdvectionDeriv K χ σ a u x₀ ≤ 1 - u x₀ := by nlinarith [hloc.2]
    have h_ext_nn := slabExt_nonneg hsol.a_pos fun _ ht ↦ hsol.nonneg ht
    have h_ext_le : ∀ y, slabExt a u y ≤ u x₀ := fun y ↦ by
      rw [slabExt_eq_clamp hsol.a_pos hsol.left_eq hsol.right_eq]
      exact hmax ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hsol.a_pos])⟩
    have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
    have hint := symSum_kernelMeasure_integrable hK hσ hsol.continuous_slabExt
      (fun y ↦ by rw [abs_of_nonneg (h_ext_nn y)]; exact h_ext_le y) x₀
    have hInt_nn : 0 ≤ ∫ y in Ioi 0, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y))
        ∂(kernelMeasure K σ) := integral_nonneg fun _ ↦ add_nonneg (h_ext_nn _) (h_ext_nn _)
    have hInt_le : ∫ y in Ioi 0, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y))
        ∂(kernelMeasure K σ) ≤ u x₀ / σ :=
      (integral_mono hint (integrable_const (2 * u x₀)) fun y ↦ by
        linarith [h_ext_le (x₀ - y), h_ext_le (x₀ + y)]).trans_eq <| by
          rw [integral_const_kernelMeasure_Ioi_eq hK hσ (2 * u x₀)]; field_simp [hσ.ne']
    rw [slabAdvectionDeriv_def, advectionDeriv_apply, slabExt_of_mem_Ioo hx₀_oo] at hvx_le
    rcases le_or_gt χ 0 with hχ | hχ
    · have hvx_nn : 0 ≤ -(χ / σ) * u x₀ + χ * ∫ y in Ioi 0,
          (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ) := by
        linarith [mul_le_mul_of_nonpos_left hInt_le hχ,
          show -(χ / σ) * u x₀ + χ * (u x₀ / σ) = 0 by ring]
      linarith [mul_nonneg hτ.1 hvx_nn]
    · have hvx_ge : -(χ / σ) * u x₀ ≤ -(χ / σ) * u x₀ + χ * ∫ y in Ioi 0,
          (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ) := by
        linarith [mul_nonneg hχ.le hInt_nn]
      have hτ_ge : -(χ / σ) * u x₀ ≤ τ * (-(χ / σ) * u x₀) := by
        have := mul_nonneg (div_nonneg hχ.le hσ.le) hu_pos.le; nlinarith [hτ.2]
      have h1 : (1 - χ / σ) * u x₀ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hvx_ge hτ.1]
      exact (((le_inv_mul_iff₀ (by linarith : 0 < 1 - χ / σ)).mpr (by linarith)).trans_eq
        (mul_one _)).trans (le_max_right _ _)
  exact fun x hx ↦ (hmax hx).trans hM_le

/-- Pointwise bound on `slabExt a u` over all of `ℝ`. -/
lemma slabExt_le_upper_bound {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u) (x : ℝ) :
    0 ≤ slabExt a u x ∧ slabExt a u x ≤ max 1 (1 - χ / σ)⁻¹ := by
  refine ⟨slabExt_nonneg hsol.a_pos (fun _ ht ↦ hsol.nonneg ht) x, ?_⟩
  rw [slabExt_eq_clamp hsol.a_pos hsol.left_eq hsol.right_eq]
  exact slab_upper_bound hK hσ hχσ hτ hsol _
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hsol.a_pos])⟩

/-- Uniform `L^∞` bounds on the slab advection field and its derivative (`e:v_bound`). -/
theorem slab_advection_bounds {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    (∀ x, |slabAdvection K χ σ a u x| ≤ |χ| / 2 * max 1 (1 - χ / σ)⁻¹) ∧
      (∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ |χ| / σ * max 1 (1 - χ / σ)⁻¹) :=
  ⟨fun x ↦ abs_advection_le hK hσ hsol.continuous_slabExt
      (slabExt_le_upper_bound hK hσ hχσ hτ hsol) x,
   fun x ↦ abs_advectionDeriv_le hK hσ hsol.continuous_slabExt
      (slabExt_le_upper_bound hK hσ hχσ hτ hsol) x⟩

private lemma slab_linear_ode_coeffs_of_speed_le {K : ℝ → ℝ} {χ σ a τ θ c C_c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hCc : c ≤ C_c) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    let M_u := max 1 (1 - χ / σ)⁻¹
    let B := max (C_c + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u)
    0 ≤ B ∧ ∀ x ∈ Ioo (-a) a,
      |c - τ * slabAdvection K χ σ a u x| ≤ B ∧
      |1 - u x - τ * slabAdvectionDeriv K χ σ a u x| ≤ B ∧
      deriv (deriv u) x + (c - τ * slabAdvection K χ σ a u x) * deriv u x +
        (1 - u x - τ * slabAdvectionDeriv K χ σ a u x) * u x = 0 := by
  set M_u : ℝ := max 1 (1 - χ / σ)⁻¹
  set B : ℝ := max (C_c + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u)
  have hM := slab_upper_bound hK hσ hχσ hτ hsol
  have hv := slab_advection_bounds hK hσ hχσ hτ hsol
  have hM_nn : 0 ≤ M_u := le_trans zero_le_one (le_max_left _ _)
  refine ⟨le_trans (by positivity) (le_max_right _ _),
    fun x hx ↦ ⟨?_, ?_, by linarith [hsol.ode hx]⟩⟩
  · have h1 := abs_sub c (τ * slabAdvection K χ σ a u x)
    rw [abs_of_nonneg hsol.c_nonneg, abs_mul, abs_of_nonneg hτ.1] at h1
    have h2 := (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hv.1 x)
    exact (h1.trans (by linarith)).trans (le_max_left _ _)
  · have h1 := abs_sub (1 - u x) (τ * slabAdvectionDeriv K χ σ a u x)
    rw [abs_mul, abs_of_nonneg hτ.1] at h1
    have h2 : |1 - u x| ≤ 1 + M_u := abs_le.mpr
      ⟨by linarith [hM x (Ioo_subset_Icc_self hx)],
       by linarith [hsol.nonneg (Ioo_subset_Icc_self hx)]⟩
    have h3 := (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hv.2 x)
    exact (h1.trans (by linarith)).trans (le_max_right _ _)

/-- Strict positivity of any slab solution on `[-a, a)` via the 1D strong maximum principle. -/
theorem slab_pos_Ico {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    ∀ x ∈ Ico (-a) a, 0 < u x := by
  have hode := slab_linear_ode_coeffs_of_speed_le hK hσ hχσ hτ le_rfl hsol
  exact pos_of_nonneg_secondOrderODE_Icc hsol.a_pos hsol.continuousOn hsol.continuousOn_deriv
    (fun _ hx ↦ hsol.hasDerivAt_pair hx) (fun _ hx ↦ hsol.nonneg hx)
    (by rw [hsol.left_eq]; exact zero_lt_one) ⟨_, hode.1, hode.2⟩

/-- 1D Hopf lemma at the right slab endpoint: `u'(a) < 0`. -/
theorem slab_deriv_neg_right_endpoint {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u) : deriv u a < 0 := by
  have hode := slab_linear_ode_coeffs_of_speed_le hK hσ hχσ hτ le_rfl hsol
  exact deriv_neg_at_right_of_nonneg_secondOrderODE_Icc hsol.a_pos hsol.continuousOn
    hsol.continuousOn_deriv (fun _ hx ↦ hsol.hasDerivAt_pair hx) (fun _ hx ↦ hsol.nonneg hx)
    (by rw [hsol.left_eq]; exact zero_lt_one) hsol.right_eq ⟨_, hode.1, hode.2⟩

private lemma slab_no_left_global_min_below {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-a) a) (huy₀ : u y₀ < monThreshold χ σ)
    (hmin : IsLocalMin u y₀) (hleft : ∀ x ∈ Icc (-a) y₀, u y₀ ≤ u x) : False := by
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin hmin
    (eventually_of_mem (isOpen_Ioo.mem_nhds hy₀) fun t ht ↦ (hsol.hasDerivAt_pair ht).1)
    (hsol.hasDerivAt_pair hy₀).2
  have hode := hsol.ode hy₀; rw [hloc.1, mul_zero, mul_zero, add_zero, zero_add] at hode
  have huy₀_pos : 0 < u y₀ := slab_pos_Ico hK hσ hχσ hτ hsol y₀ ⟨hy₀.1.le, hy₀.2⟩
  have h_le : 1 - u y₀ - τ * slabAdvectionDeriv K χ σ a u y₀ ≤ 0 := by nlinarith [hloc.2]
  have h_ext_bd := slabExt_le_upper_bound hK hσ hχσ hτ hsol
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hint := symSum_kernelMeasure_integrable hK hσ hsol.continuous_slabExt
    (fun y ↦ by rw [abs_of_nonneg (h_ext_bd y).1]; exact (h_ext_bd y).2) y₀
  have hpos_rhs : 0 < 1 - u y₀ - τ * slabAdvectionDeriv K χ σ a u y₀ := by
    rw [slabAdvectionDeriv_def, advectionDeriv_apply, slabExt_of_mem_Ioo hy₀]
    rcases le_or_gt χ 0 with hχ | hχ
    · rw [monThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hχ h] at huy₀
      have hden_pos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]
      have hInt_ge : 1 / (2 * σ) * u y₀ ≤
          ∫ y in Ioi 0, (slabExt a u (y₀ - y) + slabExt a u (y₀ + y)) ∂(kernelMeasure K σ) := by
        rw [← integral_const_kernelMeasure_Ioi_eq hK hσ (u y₀)]
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Ioi
          fun y hy ↦ ?_
        have hleft_ext : u y₀ ≤ slabExt a u (y₀ - y) := by
          by_cases h1 : y₀ - y ≤ -a
          · rw [slabExt_of_le_neg h1]
            exact huy₀.le.trans (inv_le_one_of_one_le₀
              (by linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]))
          · push Not at h1; rw [slabExt_of_mem_Ioo ⟨h1, by linarith [hy₀.2, Set.mem_Ioi.mp hy]⟩]
            exact hleft (y₀ - y) ⟨h1.le, by linarith [Set.mem_Ioi.mp hy]⟩
        linarith [(h_ext_bd (y₀ + y)).1]
      have hvx_le : -(χ / σ) * u y₀ + χ * ∫ y in Ioi 0,
          (slabExt a u (y₀ - y) + slabExt a u (y₀ + y)) ∂(kernelMeasure K σ) ≤
          -(χ / (2 * σ)) * u y₀ := by
        linarith [mul_le_mul_of_nonpos_left hInt_ge hχ,
          show -(χ / σ) * u y₀ + χ * (1 / (2 * σ) * u y₀) = -(χ / (2 * σ)) * u y₀ by ring]
      have hnn : 0 ≤ -(χ / (2 * σ)) * u y₀ := mul_nonneg
        (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hχ (by positivity))) huy₀_pos.le
      have hτ_le := (mul_le_mul_of_nonneg_left hvx_le hτ.1).trans (mul_le_of_le_one_left hnn hτ.2)
      have hmul_lt := mul_lt_mul_of_pos_right huy₀ hden_pos
      rw [inv_mul_cancel₀ hden_pos.ne'] at hmul_lt; linarith
    · rw [monThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hχ)] at huy₀
      set t : ℝ := χ / σ; have ht_pos : 0 < t := div_pos hχ hσ
      have h1t_pos : 0 < 1 - t := by linarith
      have hmax_eq : max 1 (1 - χ / σ)⁻¹ = (1 - t)⁻¹ :=
        max_eq_right ((one_le_inv₀ h1t_pos).mpr (by linarith))
      have hInt_le : ∫ y in Ioi 0, (slabExt a u (y₀ - y) + slabExt a u (y₀ + y))
          ∂(kernelMeasure K σ) ≤ (1 - t)⁻¹ / σ :=
        (integral_mono hint (integrable_const (2 * (1 - t)⁻¹)) fun y ↦ by
          have h1 := (h_ext_bd (y₀ - y)).2; have h2 := (h_ext_bd (y₀ + y)).2
          rw [hmax_eq] at h1 h2; linarith).trans_eq <| by
            rw [integral_const_kernelMeasure_Ioi_eq hK hσ]; field_simp [hσ.ne']
      have hvx_le : -(t * u y₀) + χ * ∫ y in Ioi 0,
          (slabExt a u (y₀ - y) + slabExt a u (y₀ + y)) ∂(kernelMeasure K σ) ≤
          -(t * u y₀) + t * (1 - t)⁻¹ := by
        linarith [mul_le_mul_of_nonneg_left hInt_le hχ.le,
          show χ * ((1 - t)⁻¹ / σ) = t * (1 - t)⁻¹ by dsimp [t]; ring]
      have hu_le : u y₀ ≤ (1 - t)⁻¹ := by
        have := (h_ext_bd y₀).2; rwa [slabExt_of_mem_Ioo hy₀, hmax_eq] at this
      have hτ_le := (mul_le_mul_of_nonneg_left hvx_le hτ.1).trans
        (mul_le_of_le_one_left (by nlinarith : 0 ≤ -(t * u y₀) + t * (1 - t)⁻¹) hτ.2)
      have hmul : u y₀ * (1 - t) < (1 - 2 * t) / (1 - t) ^ 2 * (1 - t) := by
        rw [show 2 * χ / σ = 2 * t by dsimp [t]; ring] at huy₀
        exact mul_lt_mul_of_pos_right huy₀ h1t_pos
      have hrhs : (1 - 2 * t) / (1 - t) ^ 2 * (1 - t) = 1 - t * (1 - t)⁻¹ := by
        field_simp [h1t_pos.ne']; ring
      rw [show -(χ / σ) * u y₀ = -(t * u y₀) by dsimp [t]; ring]; linarith
  linarith

/-- Small-density monotonicity on the slab (`l:upper_bound_a` / `l:monotonicity`):
if `x ∈ (-a, a)` and `u x < monThreshold χ σ`, then `deriv u x ≤ 0`. -/
theorem slab_deriv_nonpos_of_lt {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hsol : IsSlabSolution K χ σ a τ θ c u)
    {x : ℝ} (hx : x ∈ Ioo (-a) a) (hux : u x < monThreshold χ σ) : deriv u x ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨x, right_mem_Icc.mpr hx.1.le⟩ (hsol.continuousOn.mono (Icc_subset_Icc_right hx.2.le))
  have hy₀_ne_L : y₀ ≠ -a := fun h ↦ by
    have h1 : u y₀ ≤ u x := hmin (right_mem_Icc.mpr hx.1.le)
    rw [h, hsol.left_eq] at h1; linarith [monThreshold_le_one hσ hχσ]
  have hy₀_ne_R : y₀ ≠ x := fun h ↦ by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hsol.hasDerivAt_pair hx).1).mono_left
      (nhdsWithin_mono x fun (t : ℝ) (ht : t ∈ Iio x) ↦ ne_of_lt ht)
    have hnonpos : deriv u x ≤ 0 := le_of_tendsto hslope <| by
      filter_upwards [Ioc_mem_nhdsLT hx.1, self_mem_nhdsWithin] with t ht hlt
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h ▸ hmin ⟨ht.1.le, ht.2⟩))
        (sub_nonpos.mpr hlt.le)
    linarith
  have hy₀_oo : y₀ ∈ Ioo (-a) x :=
    ⟨lt_of_le_of_ne hy₀.1 (Ne.symm hy₀_ne_L), lt_of_le_of_ne hy₀.2 hy₀_ne_R⟩
  exact slab_no_left_global_min_below hK hσ hχσ hτ hsol
    ⟨hy₀_oo.1, hy₀_oo.2.trans hx.2⟩ ((hmin (right_mem_Icc.mpr hx.1.le)).trans_lt hux)
    (hmin.isLocalMin (Icc_mem_nhds hy₀_oo.1 hy₀_oo.2)) (fun t ht ↦ hmin ⟨ht.1, ht.2.trans hy₀.2⟩)

/-- Nonpositivity of `u'` on `[0, a]` whenever `θ < monThreshold χ σ` (`l:upper_bound_a`). -/
theorem slab_deriv_nonpos_right {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ_lt : θ < monThreshold χ σ)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : ∀ x ∈ Icc 0 a, deriv u x ≤ 0 := by
  have h_oo : ∀ x ∈ Ioo 0 a, deriv u x ≤ 0 := fun x hx ↦
    slab_deriv_nonpos_of_lt hK hσ hχσ hτ hsol ⟨by linarith [hsol.a_pos, hx.1], hx.2⟩
      ((hsol.le_theta_of_mem_Icc_zero (Ioo_subset_Icc_self hx)).trans_lt hθ_lt)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · refine le_of_tendsto
      ((hsol.continuousOn_deriv 0 ⟨by linarith [hsol.a_pos], hsol.a_pos.le⟩).mono_left <|
        nhdsWithin_le_iff.mpr <| Filter.mem_of_superset (Ioo_mem_nhdsGT hsol.a_pos)
          fun t ht ↦ ⟨by linarith [hsol.a_pos, ht.1], ht.2.le⟩) ?_
    filter_upwards [Ioo_mem_nhdsGT hsol.a_pos] with t ht; exact h_oo t ht
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · exact (slab_deriv_neg_right_endpoint hK hσ hχσ hτ hsol).le
    · exact h_oo x ⟨hx1, hx2⟩

/-- Monotonicity (`AntitoneOn`) of `u` on `[0, a]` (`l:upper_bound_a`). -/
theorem slab_antitone_right {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ_lt : θ < monThreshold χ σ)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : AntitoneOn u (Icc 0 a) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
    (hsol.continuousOn.mono (Icc_subset_Icc_left (by linarith [hsol.a_pos])))
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hsol.hasDerivAt_pair ⟨by linarith [hsol.a_pos, hx.1],
        hx.2⟩).1.differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact slab_deriv_nonpos_right hK hσ hχσ hτ hθ_lt hsol x (Ioo_subset_Icc_self hx))

/-- Normalization at the origin: `u 0 = θ`. -/
theorem slab_at_zero_eq_theta {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ_lt : θ < monThreshold χ σ)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : u 0 = θ := by
  have hanti := slab_antitone_right hK hσ hχσ hτ hθ_lt hsol
  obtain ⟨x, hx, hux⟩ := hsol.isGreatest_right.1
  exact le_antisymm (hsol.le_theta_of_mem_Icc_zero ⟨le_rfl, hsol.a_pos.le⟩)
    (hux ▸ hanti ⟨le_rfl, hsol.a_pos.le⟩ hx hx.1)

/-- Left-half lower bound (`p:slab`): `θ ≤ u x` for all `x ∈ [-a, 0]`. -/
theorem slab_ge_theta_left {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ_lt : θ < monThreshold χ σ)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : ∀ x ∈ Icc (-a) 0, θ ≤ u x := by
  have hu0 := slab_at_zero_eq_theta hK hσ hχσ hτ hθ_lt hsol
  intro x hx; by_contra hlt; push Not at hlt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩
    (hsol.continuousOn.mono (Icc_subset_Icc_right hsol.a_pos.le))
  have huy₀_lt : u y₀ < θ := (hmin hx).trans_lt hlt
  have hy₀_oo : y₀ ∈ Ioo (-a) 0 :=
    ⟨lt_of_le_of_ne hy₀.1 fun h ↦ by
      rw [← h, hsol.left_eq] at huy₀_lt; linarith [monThreshold_le_one hσ hχσ],
     lt_of_le_of_ne hy₀.2 fun h ↦ by linarith [h ▸ huy₀_lt]⟩
  exact slab_no_left_global_min_below hK hσ hχσ hτ hsol
    ⟨hy₀_oo.1, hy₀_oo.2.trans hsol.a_pos⟩ (huy₀_lt.trans hθ_lt)
    (hmin.isLocalMin (Icc_mem_nhds hy₀_oo.1 hy₀_oo.2)) (fun t ht ↦ hmin ⟨ht.1, ht.2.trans hy₀.2⟩)

/-! ### 3. Lemma `l:speed_upper_bound`: Preliminary Upper Bound on `c` -/

private lemma slab_exp_touch_point {K : ℝ → ℝ} {χ σ a τ θ c lam : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ : 0 < θ) (hθ_lt : θ < monThreshold χ σ)
    (ha : Real.log (1 / θ) < a) (hlam : 1 ≤ lam) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    ∃ x₀ ∈ Ioo (-a) a, 0 < u x₀ ∧
      (∀ x ∈ Icc (-a) a, u x ≤ u x₀ * Real.exp (-lam * (x - x₀))) ∧
      0 ≤ lam ^ 2 + 1 - u x₀ - c * lam +
        lam * τ * slabAdvection K χ σ a u x₀ - τ * slabAdvectionDeriv K χ σ a u x₀ := by
  have hu0 := slab_at_zero_eq_theta hK hσ hχσ hτ hθ_lt hsol
  have hlog_pos : 0 < Real.log (1 / θ) :=
    Real.log_pos ((one_lt_div hθ).mpr (hθ_lt.trans_le (monThreshold_le_one hσ hχσ)))
  let f : ℝ → ℝ := fun x ↦ u x * Real.exp (lam * x)
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, by linarith [hsol.a_pos], hsol.a_pos.le⟩
    (hsol.continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  let A₀ : ℝ := f x₀
  have hA₀_ge : θ ≤ A₀ := by simpa [f, A₀, hu0] using hmax ⟨by linarith [hsol.a_pos], hsol.a_pos.le⟩
  have hx₀_ne_L : x₀ ≠ -a := fun h ↦ by
    have hA : A₀ = Real.exp (-lam * a) := by simp [A₀, f, h, hsol.left_eq, mul_neg]
    have hexp : 1 / θ < Real.exp (lam * a) := by
      rw [← Real.exp_log (div_pos one_pos hθ)]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hA_lt : A₀ < θ := by
      rw [hA, neg_mul, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) hθ).mpr (by simpa [one_div] using hexp)
    linarith
  have hx₀_oo : x₀ ∈ Ioo (-a) a :=
    ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne_L),
     lt_of_le_of_ne hx₀.2 fun h ↦ by
       have h0 : A₀ = 0 := by simp [A₀, f, h, hsol.right_eq]
       linarith⟩
  have hu₀_pos : 0 < u x₀ := slab_pos_Ico hK hσ hχσ hτ hsol x₀ ⟨hx₀_oo.1.le, hx₀_oo.2⟩
  let ψ : ℝ → ℝ := fun x ↦ A₀ * Real.exp (-lam * x)
  have hψ_ge : ∀ x ∈ Icc (-a) a, u x ≤ ψ x := fun x hx ↦ by
    simpa [ψ, A₀, f, mul_assoc, ← Real.exp_add] using
      mul_le_mul_of_nonneg_right (hmax hx) (Real.exp_pos (-lam * x)).le
  have hψ_eq : ψ x₀ = u x₀ := by
    simp only [ψ, A₀, f, mul_assoc, ← Real.exp_add]
    rw [show lam * x₀ + -lam * x₀ = 0 by ring, Real.exp_zero, mul_one]
  have hψ_d1 : ∀ t, HasDerivAt ψ (-lam * ψ t) t := fun t ↦ by
    convert ((show HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t by
      simpa using (hasDerivAt_id t).const_mul (-lam)).exp.const_mul A₀) using 1
    simp [ψ]; ring
  have hψ_d2 : HasDerivAt (fun t ↦ -lam * ψ t) (lam ^ 2 * ψ x₀) x₀ := by
    convert (hψ_d1 x₀).const_mul (-lam) using 1; ring
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
      simp [hψ_eq, sub_nonneg.mpr (hψ_ge t ht)])
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦
      (hψ_d1 t).fun_sub (hsol.hasDerivAt_pair ht).1)
    (hψ_d2.fun_sub (hsol.hasDerivAt_pair hx₀_oo).2)
  rw [hψ_eq] at hloc
  have hode := hsol.ode hx₀_oo; rw [show deriv u x₀ = -lam * u x₀ by linarith [hloc.1]] at hode
  have hineq : 0 ≤ u x₀ * (lam ^ 2 + 1 - u x₀ - c * lam +
      lam * τ * slabAdvection K χ σ a u x₀ - τ * slabAdvectionDeriv K χ σ a u x₀) := by
    nlinarith [hloc.2, hode]
  refine ⟨x₀, hx₀_oo, hu₀_pos, fun x hx ↦ (hψ_ge x hx).trans_eq ?_,
    nonneg_of_mul_nonneg_right hineq hu₀_pos⟩
  simp only [ψ, A₀, f, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Preliminary upper bound on the finite-slab wave speed (`l:speed_upper_bound`):
for `0 < θ < monThreshold χ σ` and `log (1 / θ) < a`,
`c ≤ 2 √(1 + τ |χ| / σ) + τ |χ| / 2 ≤ 2 + τ |χ| / σ + τ |χ| / 2`. -/
theorem slab_speed_upper_bound {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ : 0 < θ) (hθ_lt : θ < monThreshold χ σ)
    (ha : Real.log (1 / θ) < a) (hsol : IsSlabSolution K χ σ a τ θ c u) :
    c ≤ 2 * Real.sqrt (1 + τ * |χ| / σ) + τ * |χ| / 2 ∧
      2 * Real.sqrt (1 + τ * |χ| / σ) + τ * |χ| / 2 ≤ 2 + τ * |χ| / σ + τ * |χ| / 2 := by
  have hτ0 : 0 ≤ τ := hτ.1
  have ht_nn : 0 ≤ τ * |χ| / σ := div_nonneg (mul_nonneg hτ0 (abs_nonneg χ)) hσ.le
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + τ * |χ| / σ) :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have hsqrt_le : 2 * Real.sqrt (1 + τ * |χ| / σ) ≤ 2 + τ * |χ| / σ := by
    have : Real.sqrt (1 + τ * |χ| / σ) ≤ 1 + (τ * |χ| / σ) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  refine ⟨?_, by linarith⟩
  rcases le_or_gt χ 0 with hχ0 | hχ0
  · by_contra hgt; push Not at hgt
    let lam : ℝ := (c - τ * |χ| / 2) / 2
    have hlam_gt : Real.sqrt (1 + τ * |χ| / σ) < lam := by dsimp [lam]; linarith
    obtain ⟨x₀, _, hu₀_pos, _, hineq⟩ :=
      slab_exp_touch_point hK hσ hχσ hτ hθ hθ_lt ha (hsqrt_ge.trans hlam_gt.le) hsol
    have hM1 : max 1 (1 - χ / σ)⁻¹ = 1 :=
      max_eq_left (inv_le_one_of_one_le₀ (by linarith [div_nonpos_of_nonpos_of_nonneg hχ0 hσ.le]))
    have hv := slab_advection_bounds hK hσ hχσ hτ hsol
    have hv1 : slabAdvection K χ σ a u x₀ ≤ |χ| / 2 := by
      have := (abs_le.mp (hv.1 x₀)).2; rwa [hM1, mul_one] at this
    have hv2 : -slabAdvectionDeriv K χ σ a u x₀ ≤ |χ| / σ := by
      have := (abs_le.mp (hv.2 x₀)).1; rw [hM1, mul_one] at this; linarith
    have hquad : 0 ≤ -(lam ^ 2) + 1 + τ * |χ| / σ := by
      have h1 := mul_le_mul_of_nonneg_left hv1
        (mul_nonneg (lt_of_lt_of_le zero_lt_one (hsqrt_ge.trans hlam_gt.le)).le hτ0)
      have h2 := mul_le_mul_of_nonneg_left hv2 hτ0
      have h3 : lam ^ 2 - c * lam + lam * τ * (|χ| / 2) = -(lam ^ 2) := by dsimp [lam]; ring
      linarith [show τ * (|χ| / σ) = τ * |χ| / σ by ring]
    have hsq_gt := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlam_gt
    rw [Real.mul_self_sqrt (by linarith), ← sq] at hsq_gt; linarith
  · obtain ⟨x₀, hx₀, hu₀_pos, htouch, hineq⟩ :=
      slab_exp_touch_point hK hσ hχσ hτ hθ hθ_lt ha le_rfl hsol
    have h_ext_bd := slabExt_le_upper_bound hK hσ hχσ hτ hsol
    have hM_abs : ∀ y, |slabExt a u y| ≤ max 1 (1 - χ / σ)⁻¹ := fun y ↦ by
      rw [abs_of_nonneg (h_ext_bd y).1]; exact (h_ext_bd y).2
    have hv_le : slabAdvection K χ σ a u x₀ ≤ (χ / 2) * u x₀ := by
      rw [slabAdvection_def, advection_eq_integral_Ioi hK hσ hsol.continuous_slabExt ⟨_, hM_abs⟩ x₀]
      have h_int_sub : IntegrableOn
          (fun y ↦ scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y)))
          (Ioi 0) volume :=
        ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const
          (2 * max 1 (1 - χ / σ)⁻¹)).mono'
          ((integrable_scaledKernel hK hσ).aestronglyMeasurable.restrict.mul
            ((hsol.continuous_slabExt.comp (continuous_const.sub continuous_id)).sub
              (hsol.continuous_slabExt.comp
                (continuous_const.add continuous_id))).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by linarith [abs_sub (slabExt a u (x₀ - y)) (slabExt a u (x₀ + y)),
                hM_abs (x₀ - y), hM_abs (x₀ + y)]) (abs_nonneg _))
      have hInt_le : ∫ y in Ioi 0,
          scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y)) ≤ (1 / 2) * u x₀ :=
        (setIntegral_mono_on h_int_sub
          ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const (u x₀))
          measurableSet_Ioi fun y hy ↦ by
            have hK_np := scaledKernel_nonpos_of_pos hK hσ hy
            have hu_right : slabExt a u (x₀ + y) ≤ u x₀ := by
              by_cases hlt : x₀ + y < a
              · rw [slabExt_of_mem_Ioo ⟨by linarith [hx₀.1, Set.mem_Ioi.mp hy], hlt⟩]
                exact (htouch (x₀ + y) ⟨by linarith [hx₀.1, Set.mem_Ioi.mp hy], hlt.le⟩).trans <|
                  (mul_le_mul_of_nonneg_left
                    (Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hy])) hu₀_pos.le).trans_eq
                    (mul_one _)
              · push Not at hlt; rw [slabExt_of_ge hsol.a_pos hlt]; exact hu₀_pos.le
            have h1 := mul_nonpos_of_nonpos_of_nonneg hK_np (h_ext_bd (x₀ - y)).1
            rw [abs_of_nonpos hK_np]; nlinarith).trans_eq <| by
              rw [integral_mul_const, integral_abs_scaledKernel_Ioi hK hσ]
      linarith [mul_le_mul_of_nonneg_left hInt_le hχ0.le,
        show χ * ((1 / 2) * u x₀) = χ / 2 * u x₀ by ring]
    have hvx_ge : -(χ / σ) * u x₀ ≤ slabAdvectionDeriv K χ σ a u x₀ := by
      rw [slabAdvectionDeriv_def, advectionDeriv_apply, slabExt_of_mem_Ioo hx₀]
      linarith [mul_nonneg hχ0.le
        (integral_nonneg fun (_ : ℝ) ↦ add_nonneg (h_ext_bd _).1 (h_ext_bd _).1 :
          0 ≤ ∫ y in Ioi 0, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ))]
    have hc_le2 : c ≤ 2 := by
      have hcoeff : -1 + τ * (χ / 2) + τ * (χ / σ) ≤ 0 := by
        have : 0 ≤ χ / σ := div_nonneg hχ0.le hσ.le; nlinarith [hτ0, hτ.2, hχ, hχσ]
      have h1 := mul_le_mul_of_nonneg_left hv_le hτ0
      have h2 := mul_le_mul_of_nonneg_left hvx_ge hτ0
      have h3 := mul_nonpos_of_nonpos_of_nonneg hcoeff hu₀_pos.le
      linarith [hineq, show τ * (χ / 2 * u x₀) = τ * (χ / 2) * u x₀ by ring,
        show τ * (-(χ / σ) * u x₀) = -(τ * (χ / σ) * u x₀) by ring]
    have : 0 ≤ τ * |χ| / 2 := by positivity
    linarith

/-! ### 4. Lemma `l:harnack`: Exponential Harnack Inequality -/

private lemma slab_harnack_of_speed_le {K : ℝ → ℝ} {χ σ a τ θ c C_c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hCc : c ≤ C_c) (hsol : IsSlabSolution K χ σ a τ θ c u)
    {x y : ℝ} (hx : x ∈ Icc (-a + 1) (a - 1)) (hy : y ∈ Icc (-a + 1) (a - 1)) :
    let M_u := max 1 (1 - χ / σ)⁻¹
    let B := max (C_c + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u)
    u x ≤ u y * Real.exp ((2 * B + 2) * |x - y|) := by
  have hode := slab_linear_ode_coeffs_of_speed_le hK hσ hχσ hτ hCc hsol
  exact harnack_exp_bound_Icc (b := fun t ↦ c - τ * slabAdvection K χ σ a u t)
    (d := fun t ↦ 1 - u t - τ * slabAdvectionDeriv K χ σ a u t) hode.1 hsol.continuousOn
    hsol.continuousOn_deriv (fun _ ht ↦ hsol.hasDerivAt_pair ht)
    (fun t ht ↦ slab_pos_Ico hK hσ hχσ hτ hsol t ⟨ht.1.le, ht.2⟩) hode.2 hx hy

/-- Uniform exponential Harnack inequality on `[-a + 1, a - 1]` (`l:harnack`):
there exists `C_H ≥ 1` depending only on `χ` and `χ / σ` such that
`u x ≤ u y * exp (C_H * |x - y|)` for all `x, y ∈ [-a + 1, a - 1]`. -/
theorem slab_harnack {K : ℝ → ℝ} {χ σ : ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2) :
    ∃ C_H : ℝ, 1 ≤ C_H ∧
      ∀ a τ θ c : ℝ, ∀ u : ℝ → ℝ,
        τ ∈ Icc (0 : ℝ) 1 → 0 < θ → θ < monThreshold χ σ →
        Real.log (1 / θ) < a → IsSlabSolution K χ σ a τ θ c u →
        ∀ x ∈ Icc (-a + 1) (a - 1), ∀ y ∈ Icc (-a + 1) (a - 1),
          u x ≤ u y * Real.exp (C_H * |x - y|) := by
  set M_u : ℝ := max 1 (1 - χ / σ)⁻¹; set C_c : ℝ := 2 + |χ| / σ + |χ| / 2
  set B : ℝ := max (C_c + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u)
  have hM_nn : 0 ≤ M_u := le_trans zero_le_one (le_max_left _ _)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  refine ⟨2 * B + 2, by linarith, fun a τ θ c u hτ hθ hθ_lt ha hsol x hx y hy ↦ ?_⟩
  have hspd := slab_speed_upper_bound hK hσ hχ hχσ hτ hθ hθ_lt ha hsol
  have hc_le : c ≤ C_c := by
    have h1 := hspd.1.trans hspd.2
    have h2 : τ * |χ| / σ ≤ |χ| / σ := by
      rw [show τ * |χ| / σ = τ * (|χ| / σ) by ring]
      exact mul_le_of_le_one_left (div_nonneg (abs_nonneg χ) hσ.le) hτ.2
    have h3 : τ * |χ| / 2 ≤ |χ| / 2 := by
      rw [show τ * |χ| / 2 = τ * (|χ| / 2) by ring]
      exact mul_le_of_le_one_left (by positivity) hτ.2
    dsimp [C_c]; linarith
  exact slab_harnack_of_speed_le hK hσ hχσ hτ hc_le hsol hx hy

/-! ### 5. Lemma `l:speed_lower_bound`: Asymptotic Speed Lower Bound `c ≥ 2 - ε` -/

/-- Cosine subsolution touching lemma on `[0, R]`: if `u > 0` on `[0, R]` satisfies
`u'' + b₀ u' + q₀ u ≤ 0` on `(0, R)`, then `q₀ - b₀ ^ 2 / 4 - π ^ 2 / R ^ 2 ≤ 0`. -/
lemma cosine_subsolution_touch {u : ℝ → ℝ} {R b₀ q₀ : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (Icc 0 R))
    (hu_diff : ∀ x ∈ Ioo 0 R,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_pos : ∀ x ∈ Icc 0 R, 0 < u x)
    (hpoint : ∀ x₀ ∈ Ioo 0 R, deriv (deriv u) x₀ + b₀ * deriv u x₀ + q₀ * u x₀ ≤ 0) :
    q₀ - b₀ ^ 2 / 4 - Real.pi ^ 2 / R ^ 2 ≤ 0 := by
  let lam : ℝ := b₀ / 2; let ω : ℝ := Real.pi / R
  let α : ℝ → ℝ := fun x ↦ Real.pi * (2 * x - R) / (2 * R)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-lam * x) * Real.cos (α x)
  let g' : ℝ → ℝ := fun x ↦ Real.exp (-lam * x) * (-lam * Real.cos (α x) - ω * Real.sin (α x))
  have hα_d : ∀ x, HasDerivAt α ω x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - R) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const R
    convert (h1.const_mul Real.pi).div_const (2 * R) using 1; dsimp [ω]; field_simp [hR.ne']
  have he_d : ∀ x, HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * x) * (-lam)) x :=
    fun x ↦ by simpa using ((hasDerivAt_id x).const_mul (-lam)).exp
  have hc_d : ∀ x, HasDerivAt (fun s ↦ Real.cos (α s)) (-Real.sin (α x) * ω) x := fun x ↦
    (Real.hasDerivAt_cos (α x)).comp x (hα_d x)
  have hs_d : ∀ x, HasDerivAt (fun s ↦ Real.sin (α s)) (Real.cos (α x) * ω) x := fun x ↦
    (Real.hasDerivAt_sin (α x)).comp x (hα_d x)
  have hg_d1 : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    convert (he_d x).fun_mul (hc_d x) using 1; dsimp [g']; ring
  have hg_d2 : ∀ x, HasDerivAt g'
      (Real.exp (-lam * x) *
        ((lam ^ 2 - ω ^ 2) * Real.cos (α x) + 2 * lam * ω * Real.sin (α x))) x := fun x ↦ by
    convert (he_d x).fun_mul (((hc_d x).const_mul (-lam)).fun_sub ((hs_d x).const_mul ω)) using 1
    ring
  have hg_pos : ∀ x ∈ Ioo 0 R, 0 < g x := fun x hx ↦
    mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [α]; rw [lt_div_iff₀ (by positivity : 0 < 2 * R)]; nlinarith [Real.pi_pos, hx.1],
       by dsimp [α]; rw [div_lt_iff₀ (by positivity : 0 < 2 * R)]; nlinarith [Real.pi_pos, hx.2]⟩)
  have hg0 : g 0 = 0 := by
    have hα0 : α 0 = -(Real.pi / 2) := by dsimp [α]; field_simp [hR.ne']; ring
    simp only [g, hα0, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hgR : g R = 0 := by
    have hαR : α R = Real.pi / 2 := by dsimp [α]; field_simp [hR.ne']; ring
    simp only [g, hαR, Real.cos_pi_div_two, mul_zero]
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨R / 2, by linarith, by linarith⟩
    ((continuous_iff_continuousAt.mpr fun x ↦ (hg_d1 x).continuousAt).continuousOn.div hu_cont
      fun x hx ↦ (hu_pos x hx).ne')
  have hr₀_pos : 0 < g x₀ / u x₀ := lt_of_lt_of_le (div_pos
    (hg_pos (R / 2) ⟨by linarith, by linarith⟩) (hu_pos (R / 2) ⟨by linarith, by linarith⟩))
    (hmax ⟨by linarith, by linarith⟩)
  have hx₀_oo : x₀ ∈ Ioo 0 R :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by simp [← h, hg0] at hr₀_pos,
     lt_of_le_of_ne hx₀.2 fun h ↦ by simp [h, hgR] at hr₀_pos⟩
  let c₀ : ℝ := (g x₀ / u x₀)⁻¹; have hc₀_pos : 0 < c₀ := inv_pos.mpr hr₀_pos
  have hw_le : ∀ x ∈ Icc 0 R, c₀ * g x ≤ u x := fun x hx ↦ by
    calc c₀ * g x ≤ c₀ * ((g x₀ / u x₀) * u x) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (hu_pos x hx)).mp (hmax hx)) hc₀_pos.le
      _ = (c₀ * (g x₀ / u x₀)) * u x := by ring
      _ = u x := by rw [show c₀ * (g x₀ / u x₀) = 1 from inv_mul_cancel₀ hr₀_pos.ne', one_mul]
  have hw_eq : c₀ * g x₀ = u x₀ := by
    dsimp [c₀]; field_simp [(hu_pos x₀ (Ioo_subset_Icc_self hx₀_oo)).ne', (hg_pos x₀ hx₀_oo).ne']
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
      simp [hw_eq, sub_nonneg.mpr (hw_le t ht)])
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦
      (hu_diff t ht).1.fun_sub ((hg_d1 t).const_mul c₀))
    ((hu_diff x₀ hx₀_oo).2.fun_sub ((hg_d2 x₀).const_mul c₀))
  have hineq := hpoint x₀ hx₀_oo
  rw [show deriv u x₀ = c₀ * g' x₀ by linarith [hloc.1], ← hw_eq] at hineq
  have hcomb : (q₀ - b₀ ^ 2 / 4 - Real.pi ^ 2 / R ^ 2) * (c₀ * g x₀) =
      c₀ * (Real.exp (-lam * x₀) *
        ((lam ^ 2 - ω ^ 2) * Real.cos (α x₀) + 2 * lam * ω * Real.sin (α x₀))) +
      b₀ * (c₀ * g' x₀) + q₀ * (c₀ * g x₀) := by dsimp [g, g', lam, ω]; ring
  exact nonpos_of_mul_nonpos_left
    (show (q₀ - b₀ ^ 2 / 4 - Real.pi ^ 2 / R ^ 2) * u x₀ ≤ 0 by
      rw [← hw_eq, hcomb]; linarith [hloc.2, hineq]) (hu_pos x₀ (Ioo_subset_Icc_self hx₀_oo))

/-- Elementary bound `π^2 / (2 π / √δ + 1)^2 < δ / 4` for `δ > 0`. -/
lemma pi_sq_div_R_sq_lt {δ : ℝ} (hδ : 0 < δ) :
    Real.pi ^ 2 / (2 * Real.pi / Real.sqrt δ + 1) ^ 2 < δ / 4 := by
  let R : ℝ := 2 * Real.pi / Real.sqrt δ + 1; have hR_pos : 0 < R := by dsimp [R]; positivity
  have hq : 0 < 2 * Real.pi / Real.sqrt δ := by positivity
  have hsqR : (2 * Real.pi / Real.sqrt δ) ^ 2 < R ^ 2 :=
    sq_lt_sq' (by dsimp [R]; linarith) (by dsimp [R]; linarith)
  rw [div_pow, mul_pow, Real.sq_sqrt hδ.le] at hsqR
  rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
  have hmul := mul_lt_mul_of_pos_left hsqR (show (0 : ℝ) < δ / 4 by positivity)
  have heq : δ / 4 * (2 ^ 2 * Real.pi ^ 2 / δ) = Real.pi ^ 2 := by field_simp [hδ.ne']; ring
  linarith

private lemma slab_advection_small_of_harnack {K : ℝ → ℝ} {χ σ a τ θ c R L : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hc2 : c ≤ 2) (hL : 0 < L) (ha : R + L + 1 < a)
    (hsol : IsSlabSolution K χ σ a τ θ c u) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 R) :
    let M_u := max 1 (1 - χ / σ)⁻¹
    let B := max (2 + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u)
    let C_H := 2 * B + 2
    |slabAdvection K χ σ a u x₀| ≤
      |χ| / 2 * θ * Real.exp (C_H * L) + |χ| * M_u * kernelAntideriv K (L / σ) ∧
    |slabAdvectionDeriv K χ σ a u x₀| ≤
      |χ| / σ * θ * (1 + Real.exp (C_H * L)) + 2 * |χ| * M_u * (-scaledKernel K σ L) := by
  set M_u : ℝ := max 1 (1 - χ / σ)⁻¹
  set B : ℝ := max (2 + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u); set C_H : ℝ := 2 * B + 2
  have hM_nn : 0 ≤ M_u := le_trans zero_le_one (le_max_left _ _)
  have hCH_nn : 0 ≤ C_H := by have : 0 ≤ B := le_trans (by positivity) (le_max_right _ _); linarith
  have h_ext_bd := slabExt_le_upper_bound hK hσ hχσ hτ hsol
  have hM_abs : ∀ y, |slabExt a u y| ≤ M_u := fun y ↦ by
    rw [abs_of_nonneg (h_ext_bd y).1]; exact (h_ext_bd y).2
  have hθ_nn : 0 ≤ θ := (hsol.nonneg ⟨by linarith [hsol.a_pos], hsol.a_pos.le⟩).trans
    (hsol.le_theta_of_mem_Icc_zero ⟨le_rfl, hsol.a_pos.le⟩)
  have hR_nn : 0 ≤ R := hx₀.1.trans hx₀.2
  have hu₀_le : u x₀ ≤ θ := hsol.le_theta_of_mem_Icc_zero ⟨hx₀.1, by linarith [hx₀.2]⟩
  have hx₀_mem : x₀ ∈ Icc (-a + 1) (a - 1) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  set E : ℝ := θ * Real.exp (C_H * L); have hE_nn : 0 ≤ E := by positivity
  have hnear : ∀ y ∈ Ioc 0 L, slabExt a u (x₀ - y) ≤ E ∧ slabExt a u (x₀ + y) ≤ E := fun y hy ↦ by
    have hstep : ∀ z, |z - x₀| ≤ L → slabExt a u z ≤ E := fun z hzx ↦ by
      have hz : z ∈ Icc (-a + 1) (a - 1) :=
        ⟨by linarith [(abs_le.mp hzx).1, hx₀.1], by linarith [(abs_le.mp hzx).2, hx₀.2]⟩
      rw [slabExt_of_mem_Ioo ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      exact (slab_harnack_of_speed_le hK hσ hχσ hτ hc2 hsol hz hx₀_mem).trans
        (mul_le_mul hu₀_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzx hCH_nn))
          (Real.exp_pos _).le hθ_nn)
    exact ⟨hstep _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hy.1]; exact hy.2),
      hstep _ (by rw [add_sub_cancel_left, abs_of_pos hy.1]; exact hy.2)⟩
  constructor
  · rw [slabAdvection_def, advection_eq_integral_Ioi hK hσ hsol.continuous_slabExt ⟨_, hM_abs⟩ x₀,
      abs_mul]
    have hint_diff : IntegrableOn
        (fun y ↦ |scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))|)
        (Ioi 0) volume :=
      ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const (2 * M_u)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          ((integrable_scaledKernel hK hσ).aestronglyMeasurable.restrict.mul
            ((hsol.continuous_slabExt.comp (continuous_const.sub continuous_id)).sub
              (hsol.continuous_slabExt.comp
                (continuous_const.add continuous_id))).aestronglyMeasurable))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by linarith [abs_sub (slabExt a u (x₀ - y)) (slabExt a u (x₀ + y)),
              hM_abs (x₀ - y), hM_abs (x₀ + y)]) (abs_nonneg _))
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := L))
      measurableSet_Ioi (hint_diff.mono_set Set.Ioc_subset_Ioi_self)
      (hint_diff.mono_set (Set.Ioi_subset_Ioi hL.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hL.le] at hsplit
    have hpart1 : ∫ y in Ioc 0 L,
        |scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))| ≤ (1 / 2) * E :=
      (setIntegral_mono_on (hint_diff.mono_set Set.Ioc_subset_Ioi_self)
        ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const E) measurableSet_Ioc
        fun y hy ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
            ⟨by linarith [(h_ext_bd (x₀ - y)).1, (hnear y hy).2],
             by linarith [(h_ext_bd (x₀ + y)).1, (hnear y hy).1]⟩) (abs_nonneg _)).trans <|
      (setIntegral_mono_set ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const E)
        (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans_eq
        (by rw [integral_mul_const, integral_abs_scaledKernel_Ioi hK hσ])
    have hpart2 : ∫ y in Ioi L,
        |scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))| ≤
        M_u * kernelAntideriv K (L / σ) :=
      (setIntegral_mono_on (hint_diff.mono_set (Set.Ioi_subset_Ioi hL.le))
        ((integrable_scaledKernel hK hσ).abs.integrableOn.mul_const M_u) measurableSet_Ioi
        fun y _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr
            ⟨by linarith [(h_ext_bd (x₀ - y)).1, (h_ext_bd (x₀ + y)).2],
             by linarith [(h_ext_bd (x₀ + y)).1, (h_ext_bd (x₀ - y)).2]⟩) (abs_nonneg _)).trans_eq
        (by
          rw [integral_mul_const, mul_comm]
          have hEq := integral_abs_scaledKernel_Ioi_mul hK hσ (x := L / σ) (div_nonneg hL.le hσ.le)
          rw [div_mul_cancel₀ L hσ.ne'] at hEq; rw [hEq])
    have htot :
        ∫ y in Ioi 0, |scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))| ≤
          1 / 2 * E + M_u * kernelAntideriv K (L / σ) := by linarith [hsplit, hpart1, hpart2]
    calc |χ| * |∫ y in Ioi 0, scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))|
        ≤ |χ| * ∫ y in Ioi 0,
            |scaledKernel K σ y * (slabExt a u (x₀ - y) - slabExt a u (x₀ + y))| :=
          mul_le_mul_of_nonneg_left
            (abs_integral_le_integral_abs (μ := volume.restrict (Ioi 0))) (abs_nonneg χ)
      _ ≤ |χ| * (1 / 2 * E + M_u * kernelAntideriv K (L / σ)) :=
          mul_le_mul_of_nonneg_left htot (abs_nonneg χ)
      _ = |χ| / 2 * θ * Real.exp (C_H * L) + |χ| * M_u * kernelAntideriv K (L / σ) := by
          dsimp [E]; ring
  · have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
    have hint := symSum_kernelMeasure_integrable hK hσ hsol.continuous_slabExt hM_abs x₀
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := L))
      measurableSet_Ioi (IntegrableOn.mono_set hint Set.Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hint (Set.Ioi_subset_Ioi hL.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hL.le] at hsplit
    have hI1 : ∫ y in Ioc 0 L, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ) ≤
        1 / σ * E :=
      (setIntegral_mono_on (IntegrableOn.mono_set hint Set.Ioc_subset_Ioi_self)
        (integrableOn_const (C := 2 * E) (by simp)) measurableSet_Ioc fun y hy ↦ by
          linarith [(hnear y hy).1, (hnear y hy).2]).trans <|
      (setIntegral_mono_set (integrableOn_const (C := 2 * E) (by simp))
        (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans_eq
        (by rw [integral_const_kernelMeasure_Ioi_eq hK hσ]; field_simp [hσ.ne'])
    have hI2 : ∫ y in Ioi L, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ) ≤
        2 * M_u * (-scaledKernel K σ L) :=
      (setIntegral_mono_on (IntegrableOn.mono_set hint (Set.Ioi_subset_Ioi hL.le))
        (integrableOn_const (C := 2 * M_u) (by simp)) measurableSet_Ioi fun y _ ↦ by
          linarith [(h_ext_bd (x₀ - y)).2, (h_ext_bd (x₀ + y)).2]).trans <| by
        rw [setIntegral_const, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (kernelMeasure_real_Ioi_le hK hσ hL)
          (by positivity)).trans_eq (by ring)
    have hInt_nn : 0 ≤ ∫ y in Ioi 0, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y))
        ∂(kernelMeasure K σ) := integral_nonneg fun _ ↦ add_nonneg (h_ext_bd _).1 (h_ext_bd _).1
    rw [slabAdvectionDeriv_def, advectionDeriv_apply,
      slabExt_of_mem_Ioo ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩]
    have htri := abs_add_le (-(χ / σ) * u x₀)
      (χ * ∫ y in Ioi 0, (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ))
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hσ,
      abs_of_nonneg (hsol.nonneg ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩),
      abs_mul, abs_of_nonneg hInt_nn] at htri
    have h1 := mul_le_mul_of_nonneg_left hu₀_le (show 0 ≤ |χ| / σ by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show ∫ y in Ioi 0,
        (slabExt a u (x₀ - y) + slabExt a u (x₀ + y)) ∂(kernelMeasure K σ) ≤
        1 / σ * E + 2 * M_u * (-scaledKernel K σ L) by linarith [hsplit]) (abs_nonneg χ)
    linarith [show |χ| / σ * θ + |χ| * (1 / σ * E + 2 * M_u * (-scaledKernel K σ L)) =
      |χ| / σ * θ * (1 + Real.exp (C_H * L)) + 2 * |χ| * M_u * (-scaledKernel K σ L) by
        dsimp [E]; ring]

/-- Asymptotic speed lower bound on the finite slab (`l:speed_lower_bound`):
for every `ε > 0`, there exist `θ_ε ∈ (0, slabMonThreshold χ σ)` and `a_ε ≥ 1` (independent of
`τ ∈ [0, 1]`) such that every slab solution with `θ ∈ (0, θ_ε)` and `a > a_ε` satisfies
`2 - ε ≤ c`. -/
theorem slab_speed_lower_bound {K : ℝ → ℝ} {χ σ ε : ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) (hε : 0 < ε) :
    ∃ θ_ε ∈ Ioo (0 : ℝ) (slabMonThreshold χ σ), ∃ a_ε ≥ (1 : ℝ),
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo 0 θ_ε, ∀ a > a_ε, ∀ c : ℝ, ∀ u : ℝ → ℝ,
        IsSlabSolution K χ σ a τ θ c u → 2 - ε ≤ c := by
  let δ : ℝ := min ε 1; have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _; have hδ_leε : δ ≤ ε := min_le_left _ _
  let η : ℝ := δ / 16; have hη_pos : 0 < η := by dsimp [η]; positivity
  set M_u : ℝ := max 1 (1 - χ / σ)⁻¹
  set B : ℝ := max (2 + |χ| / 2 * M_u) (1 + M_u + |χ| / σ * M_u); set C_H : ℝ := 2 * B + 2
  have hM_nn : 0 ≤ M_u := le_trans zero_le_one (le_max_left _ _)
  let R : ℝ := 2 * Real.pi / Real.sqrt δ + 1; have hR_pos : 0 < R := by dsimp [R]; positivity
  have htL₁ : Tendsto (fun L : ℝ ↦ |χ| * M_u * kernelAntideriv K (L / σ)) atTop (𝓝 0) := by
    simpa using (hK.tendsto_kernelAntideriv_atTop.comp
      (tendsto_id.atTop_div_const hσ)).const_mul (|χ| * M_u)
  obtain ⟨L₁, hL₁⟩ :=
    (htL₁.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))).exists_forall_of_atTop
  have htL₂ : Tendsto (fun L : ℝ ↦ 2 * |χ| * M_u * (-scaledKernel K σ L)) atTop (𝓝 0) := by
    simpa using (tendsto_scaledKernel_atTop hK hσ).neg.const_mul (2 * |χ| * M_u)
  obtain ⟨L₂, hL₂⟩ :=
    (htL₂.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))).exists_forall_of_atTop
  let L : ℝ := max 1 (max L₁ L₂)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht1 := hL₁ L ((le_max_left L₁ L₂).trans (le_max_right 1 _))
  have ht2 := hL₂ L ((le_max_right L₁ L₂).trans (le_max_right 1 _))
  let D : ℝ := (|χ| / 2 + |χ| / σ) * (1 + Real.exp (C_H * L)) + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let θ_ε : ℝ := min (slabMonThreshold χ σ / 2) (min η (η / (2 * D)))
  have hθ_ε_pos : 0 < θ_ε := lt_min (by linarith [slabMonThreshold_pos hσ hχσ])
    (lt_min hη_pos (div_pos hη_pos (by positivity)))
  have hθ_ε_lt : θ_ε < slabMonThreshold χ σ :=
    (min_le_left _ _).trans_lt (by linarith [slabMonThreshold_pos hσ hχσ])
  refine ⟨θ_ε, ⟨hθ_ε_pos, hθ_ε_lt⟩, max 1 (R + L + 1), le_max_left _ _,
    fun τ hτ θ hθ a ha c u hsol ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hc_lt : c < 2 - δ := by linarith
  have hθ_mon := (hθ.2.trans hθ_ε_lt).trans_le (slabMonThreshold_le_monThreshold χ σ)
  have hθ_η : θ < η := lt_of_lt_of_le hθ.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_D : θ < η / (2 * D) := lt_of_lt_of_le hθ.2 ((min_le_right _ _).trans (min_le_right _ _))
  have ha_big : R + L + 1 < a := (le_max_right 1 _).trans_lt ha
  have hmain := cosine_subsolution_touch (u := u) (R := R) (b₀ := 2 - δ + η) (q₀ := 1 - θ - η)
    hR_pos (hsol.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx ↦ hsol.hasDerivAt_pair ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx ↦ slab_pos_Ico hK hσ hχσ hτ hsol x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x₀ hx₀ ↦ ?_
  · have hpiR := pi_sq_div_R_sq_lt hδ_pos; dsimp [η] at hθ_η hmain ⊢; nlinarith
  · have hsm := slab_advection_small_of_harnack hK hσ hχσ hτ (by linarith) hL_pos ha_big
      hsol (Ioo_subset_Icc_self hx₀)
    have hθD_lt : θ * D < η / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp hθ_D; linarith
    have hv_lt : |slabAdvection K χ σ a u x₀| < η := by
      have h1 : |χ| / 2 * θ * Real.exp (C_H * L) ≤ θ * D := by
        have : 0 ≤ |χ| / σ * (1 + Real.exp (C_H * L)) := by positivity
        have : 0 ≤ |χ| / 2 := by positivity
        dsimp [D]; nlinarith [hθ.1]
      linarith [hsm.1]
    have hvx_lt : |slabAdvectionDeriv K χ σ a u x₀| < η := by
      have h1 : |χ| / σ * θ * (1 + Real.exp (C_H * L)) ≤ θ * D := by
        have : 0 ≤ |χ| / 2 * (1 + Real.exp (C_H * L)) := by positivity
        dsimp [D]; nlinarith [hθ.1]
      linarith [hsm.2]
    have hdu_np := slab_deriv_nonpos_right hK hσ hχσ hτ hθ_mon hsol x₀
      ⟨hx₀.1.le, by linarith [hx₀.2]⟩
    have hu_le := hsol.le_theta_of_mem_Icc_zero ⟨hx₀.1.le, by linarith [hx₀.2]⟩
    have hu_pos := slab_pos_Ico hK hσ hχσ hτ hsol x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have hτv : -η ≤ τ * slabAdvection K χ σ a u x₀ := by
      have := (abs_le.mp hv_lt.le).1; nlinarith [hτ.1, hτ.2]
    have hτvx : τ * slabAdvectionDeriv K χ σ a u x₀ ≤ η := by
      have := (abs_le.mp hvx_lt.le).2; nlinarith [hτ.1, hτ.2]
    have hode := hsol.ode (x := x₀) ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have ht1' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 - δ + η - c + τ * slabAdvection K χ σ a u x₀ by linarith) hdu_np
    have ht2' := mul_nonpos_of_nonpos_of_nonneg
      (show 1 - θ - η - (1 - u x₀) + τ * slabAdvectionDeriv K χ σ a u x₀ ≤ 0 by linarith) hu_pos.le
    linarith

/-- Uniform `1 ≤ c` speed lower bound when `|χ| (1 + σ⁻¹) ≤ 1 / 64`, `0 < θ < 1 / 100`, and
`2 π + 1 < a`, independent of `(χ, σ)` and `τ ∈ [0, 1]`. -/
theorem slab_speed_ge_one_of_small_param {K : ℝ → ℝ} {χ σ a τ θ c : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hsm : |χ| * (1 + σ⁻¹) ≤ 1 / 64)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) (ha : 2 * Real.pi + 1 < a)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : 1 ≤ c := by
  have hχ_bd : |χ| ≤ 1 / 64 :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith [inv_pos.mpr hσ])).trans hsm
  have hχσ_bd : |χ| / σ ≤ 1 / 64 := by
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hsm
  have hχσ : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hMu : max 1 (1 - χ / σ)⁻¹ ≤ 2 :=
    max_le (by norm_num) ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith))
  have hmon : (1 / 100 : ℝ) ≤ monThreshold χ σ := by
    rw [monThreshold_def]; split_ifs with hχ
    · have h1 : -(χ / (2 * σ)) ≤ 1 / 128 := by
        rw [← neg_div, ← abs_of_nonpos hχ]; linarith [show |χ| / (2 * σ) = (|χ| / σ) / 2 by ring]
      have hpos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ (by positivity : (0 : ℝ) ≤ 2 * σ)]
      exact le_trans (by norm_num) ((inv_le_inv₀ two_pos hpos).mpr (by linarith))
    · push Not at hχ
      have hχσ' : χ / σ ≤ 1 / 64 := (by rwa [abs_of_pos hχ] at hχσ_bd : χ / σ ≤ 1 / 64)
      have hden : (1 - χ / σ) ^ 2 ≤ 1 := by have := div_pos hχ hσ; nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith [show 2 * χ / σ = 2 * (χ / σ) by ring]
  have hθ_mon : θ < monThreshold χ σ := hθ.2.trans_le hmon
  have hv := slab_advection_bounds hK hσ hχσ hτ hsol
  by_contra hlt; push Not at hlt
  let R : ℝ := 2 * Real.pi + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hmain := cosine_subsolution_touch (u := u) (R := R) (b₀ := 65 / 64) (q₀ := 15 / 16)
    hR_pos (hsol.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx ↦ hsol.hasDerivAt_pair ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx ↦ slab_pos_Ico hK hσ hχσ hτ hsol x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x₀ hx₀ ↦ ?_
  · have hpiR : Real.pi ^ 2 / R ^ 2 < 1 / 4 := by
      have h1 : 4 * Real.pi ^ 2 < R ^ 2 := by
        have := Real.pi_pos; dsimp [R]; nlinarith
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]; linarith
    linarith
  · have hv_x₀ : |slabAdvection K χ σ a u x₀| ≤ 1 / 64 := by
      have := hv.1 x₀; have := mul_le_mul_of_nonneg_left hMu (by positivity : 0 ≤ |χ| / 2); linarith
    have hvx_x₀ : |slabAdvectionDeriv K χ σ a u x₀| ≤ 1 / 32 := by
      have := hv.2 x₀; have := mul_le_mul_of_nonneg_left hMu (div_nonneg (abs_nonneg χ) hσ.le)
      linarith
    have hdu_np := slab_deriv_nonpos_right hK hσ hχσ hτ hθ_mon hsol x₀
      ⟨hx₀.1.le, by linarith [hx₀.2]⟩
    have hu_le := hsol.le_theta_of_mem_Icc_zero ⟨hx₀.1.le, by linarith [hx₀.2]⟩
    have hu_pos := slab_pos_Ico hK hσ hχσ hτ hsol x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have hτv : -(1 / 64) ≤ τ * slabAdvection K χ σ a u x₀ := by
      have := (abs_le.mp hv_x₀).1; nlinarith [hτ.1, hτ.2]
    have hτvx : τ * slabAdvectionDeriv K χ σ a u x₀ ≤ 1 / 32 := by
      have := (abs_le.mp hvx_x₀).2; nlinarith [hτ.1, hτ.2]
    have hode := hsol.ode (x := x₀) ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    have ht1' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 65 / 64 - c + τ * slabAdvection K χ σ a u x₀ by linarith) hdu_np
    have ht2' := mul_nonpos_of_nonpos_of_nonneg
      (show 15 / 16 - (1 - u x₀) + τ * slabAdvectionDeriv K χ σ a u x₀ ≤ 0 by linarith [hθ.2])
      hu_pos.le
    linarith

private lemma abs_sub_le_of_deriv_Ioo {f f' : ℝ → ℝ} {a b C x y : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_d : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hfb : ∀ t ∈ Ioo a b, |f' t| ≤ C) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ C * |x - y| := by
  have hlt_bd : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v → |f v - f u| ≤ C * |v - u| := by
    intro u v hu hv huv
    obtain ⟨η, hη, hEq⟩ := exists_hasDerivAt_eq_slope f f' huv
      (hf_cont.mono (Icc_subset_Icc hu.1 hv.2))
      (fun t ht ↦ hf_d t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩)
    rw [show |f v - f u| = |f' η| * |v - u| by
      rw [hEq, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr huv.ne'))]]
    exact mul_le_mul_of_nonneg_right (hfb η ⟨hu.1.trans_lt hη.1, hη.2.trans_le hv.2⟩) (abs_nonneg _)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_sub_comm x]; exact hlt_bd hx hy hlt
  · simp
  · exact hlt_bd hy hx hgt

/-- Domain-independent `C²` and second-derivative Lipschitz bounds for any slab solution with
`a ≥ 1`, `c ≤ C_c`, `|u| ≤ M₀`, `|ṽ| ≤ M_v`, and `|ṽ_x| ≤ M_vx`. -/
theorem slab_c2_lip_bounds {K : ℝ → ℝ} {χ σ a τ θ c C_c M₀ M_v M_vx : ℝ} {u : ℝ → ℝ}
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (ha1 : 1 ≤ a) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hM₀ : 1 ≤ M₀) (hCc : 0 ≤ C_c) (hMv : 0 ≤ M_v) (hMvx : 0 ≤ M_vx)
    (hc_bd : c ≤ C_c) (hu_bd : ∀ x ∈ Icc (-a) a, |u x| ≤ M₀)
    (hv_bd : ∀ x, |slabAdvection K χ σ a u x| ≤ M_v)
    (hvx_bd : ∀ x, |slabAdvectionDeriv K χ σ a u x| ≤ M_vx)
    (hsol : IsSlabSolution K χ σ a τ θ c u) :
    let B₁ := C_c + M_v
    let B₂ := (1 + M₀ + M_vx) * M₀
    let M₁ := 8 * M₀ * (4 * B₁ + 1) + B₂
    let M₂ := B₁ * M₁ + B₂
    let L₂ := M_vx * M₁ + B₁ * M₂ + (2 * |χ| / σ * M₁) * M₀ + M_vx * M₁ + (2 * M₀ + 1) * M₁
    (∀ x ∈ Icc (-a) a, |deriv u x| ≤ M₁) ∧ (∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ M₂) ∧
    (∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (-a) a,
      |deriv (deriv u) x - deriv (deriv u) y| ≤ L₂ * |x - y|) := by
  set B₁ : ℝ := C_c + M_v; set B₂ : ℝ := (1 + M₀ + M_vx) * M₀
  set M₁ : ℝ := 8 * M₀ * (4 * B₁ + 1) + B₂; set M₂ : ℝ := B₁ * M₁ + B₂
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hu''_lin : ∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ B₁ * |deriv u x| + B₂ := fun x hx ↦ by
    have hode := hsol.ode hx
    rw [show deriv (deriv u) x = (-c + τ * slabAdvection K χ σ a u x) * deriv u x +
        (τ * slabAdvectionDeriv K χ σ a u x - (1 - u x)) * u x by linarith]
    have h1 : |-c + τ * slabAdvection K χ σ a u x| ≤ B₁ := (abs_add_le _ _).trans <| by
      rw [abs_neg, abs_of_nonneg hsol.c_nonneg, abs_mul, abs_of_nonneg hτ.1]
      have hτv := (mul_le_of_le_one_left (abs_nonneg (slabAdvection K χ σ a u x)) hτ.2).trans
        (hv_bd x)
      dsimp [B₁]; linarith
    have h2 : |τ * slabAdvectionDeriv K χ σ a u x - (1 - u x)| ≤ 1 + M₀ + M_vx :=
      (abs_sub _ _).trans <| by
        rw [abs_mul, abs_of_nonneg hτ.1]
        have h3 : |1 - u x| ≤ 1 + M₀ :=
          (abs_sub _ _).trans (by norm_num; linarith [hu_bd x (Ioo_subset_Icc_self hx)])
        have hτvx := (mul_le_of_le_one_left
          (abs_nonneg (slabAdvectionDeriv K χ σ a u x)) hτ.2).trans (hvx_bd x)
        linarith
    have htri := (abs_add_le ((-c + τ * slabAdvection K χ σ a u x) * deriv u x)
      ((τ * slabAdvectionDeriv K χ σ a u x - (1 - u x)) * u x)).trans_eq
        (by rw [abs_mul, abs_mul])
    have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (deriv u x))
    have h5 := mul_le_mul h2 (hu_bd x (Ioo_subset_Icc_self hx)) (abs_nonneg _) (by positivity)
    dsimp [B₂]; linarith
  have hu'_bd : ∀ x ∈ Icc (-a) a, |deriv u x| ≤ M₁ := fun x hx ↦
    deriv_bound_of_ode_Icc ha1 (by positivity) hB₁_nn hB₂_nn hsol.continuousOn
      hsol.continuousOn_deriv (fun _ ht ↦ hsol.hasDerivAt_pair ht) hu_bd hu''_lin x hx
  have hu''_bd : ∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ M₂ := fun x hx ↦
    (hu''_lin x hx).trans (by
      have := mul_le_mul_of_nonneg_left (hu'_bd x (Ioo_subset_Icc_self hx)) hB₁_nn
      dsimp [M₂]; linarith)
  refine ⟨hu'_bd, hu''_bd, fun x hx y hy ↦ ?_⟩
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv u x)).trans (hu'_bd x (Ioo_subset_Icc_self hx))
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (deriv (deriv u) x)).trans (hu''_bd x hx)
  have hlip_u : ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, |u s - u t| ≤ M₁ * |s - t| := fun s hs t ht ↦
    abs_sub_le_of_deriv_Ioo hsol.continuousOn (fun z hz ↦ (hsol.hasDerivAt_pair hz).1)
      (fun z hz ↦ hu'_bd z (Ioo_subset_Icc_self hz)) hs ht
  have hlip_u' : |deriv u x - deriv u y| ≤ M₂ * |x - y| :=
    abs_sub_le_of_deriv_Ioo hsol.continuousOn_deriv (fun z hz ↦ (hsol.hasDerivAt_pair hz).2)
      hu''_bd (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  have hlip_ext : ∀ s t : ℝ, |slabExt a u s - slabExt a u t| ≤ M₁ * |s - t| := fun s t ↦ by
    rw [slabExt_eq_clamp hsol.a_pos hsol.left_eq hsol.right_eq,
      slabExt_eq_clamp hsol.a_pos hsol.left_eq hsol.right_eq]
    have hclamp : ∀ z, max (min z a) (-a) ∈ Icc (-a) a := fun z ↦
      ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hsol.a_pos])⟩
    have hdist : |max (min s a) (-a) - max (min t a) (-a)| ≤ |s - t| := by
      simpa [Real.dist_eq] using ((LipschitzWith.id.min_const a).max_const (-a)).dist_le_mul s t
    exact (hlip_u _ (hclamp s) _ (hclamp t)).trans (mul_le_mul_of_nonneg_left hdist hM₁_nn)
  have hv_lip : |slabAdvection K χ σ a u x - slabAdvection K χ σ a u y| ≤ M_vx * |x - y| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := slabAdvection K χ σ a u) (f' := slabAdvectionDeriv K χ σ a u) (C := M_vx)
      (fun z _ ↦ (hasDerivAt_advection hK hσ hsol.continuous_slabExt
        ⟨M₀, abs_slabExt_le hsol.a_pos hM₀ hu_bd⟩ z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hvx_bd z) convex_univ (mem_univ y) (mem_univ x)
  have hvx_lip : |slabAdvectionDeriv K χ σ a u x - slabAdvectionDeriv K χ σ a u y| ≤
      2 * |χ| / σ * M₁ * |x - y| :=
    lipschitz_advectionDeriv hK (χ := χ) hσ
      ⟨M₀, abs_slabExt_le hsol.a_pos hM₀ hu_bd⟩ hlip_ext x y
  have hxode := hsol.ode hx; have hyode := hsol.ode hy
  set vx := slabAdvection K χ σ a u x; set vy := slabAdvection K χ σ a u y
  set vxx := slabAdvectionDeriv K χ σ a u x; set vxy := slabAdvectionDeriv K χ σ a u y
  rw [show deriv (deriv u) x - deriv (deriv u) y =
      (-c + τ * vx) * (deriv u x - deriv u y) + (τ * (vx - vy)) * deriv u y +
      (τ * (vxx - vxy)) * u x + (τ * vxy - 1 + (u x + u y)) * (u x - u y) by linarith]
  have hA : |-c + τ * vx| ≤ B₁ := (abs_add_le _ _).trans <| by
    rw [abs_neg, abs_of_nonneg hsol.c_nonneg, abs_mul, abs_of_nonneg hτ.1]
    have hτv := (mul_le_of_le_one_left (abs_nonneg vx) hτ.2).trans (hv_bd x)
    dsimp [B₁]; linarith
  have hD : |τ * vxy - 1 + (u x + u y)| ≤ 1 + M_vx + 2 * M₀ := (abs_add_le _ _).trans <| by
    have h1 : |τ * vxy - 1| ≤ M_vx + 1 := (abs_sub _ _).trans <| by
      rw [abs_mul, abs_of_nonneg hτ.1, abs_one]
      have hτvxy := (mul_le_of_le_one_left (abs_nonneg vxy) hτ.2).trans (hvx_bd y)
      linarith
    have h2 : |u x + u y| ≤ 2 * M₀ := (abs_add_le _ _).trans <| by
      linarith [hu_bd x (Ioo_subset_Icc_self hx), hu_bd y (Ioo_subset_Icc_self hy)]
    linarith
  have htri : |(-c + τ * vx) * (deriv u x - deriv u y) + (τ * (vx - vy)) * deriv u y +
      (τ * (vxx - vxy)) * u x + (τ * vxy - 1 + (u x + u y)) * (u x - u y)| ≤
      |-c + τ * vx| * |deriv u x - deriv u y| + |τ * (vx - vy)| * |deriv u y| +
      |τ * (vxx - vxy)| * |u x| + |τ * vxy - 1 + (u x + u y)| * |u x - u y| := by
    have h1 := abs_add_le ((-c + τ * vx) * (deriv u x - deriv u y) + (τ * (vx - vy)) * deriv u y +
      (τ * (vxx - vxy)) * u x) ((τ * vxy - 1 + (u x + u y)) * (u x - u y))
    have h2 := abs_add_le ((-c + τ * vx) * (deriv u x - deriv u y) + (τ * (vx - vy)) * deriv u y)
      ((τ * (vxx - vxy)) * u x)
    have h3 := abs_add_le ((-c + τ * vx) * (deriv u x - deriv u y)) ((τ * (vx - vy)) * deriv u y)
    simp only [abs_mul] at h1 h2 h3 ⊢; linarith
  have hτv_lip : |τ * (vx - vy)| ≤ M_vx * |x - y| := by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hv_lip
  have hτvx_lip : |τ * (vxx - vxy)| ≤ 2 * |χ| / σ * M₁ * |x - y| := by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hvx_lip
  have h1' := mul_le_mul hA hlip_u' (abs_nonneg _) hB₁_nn
  have h2' := mul_le_mul hτv_lip (hu'_bd y (Ioo_subset_Icc_self hy)) (abs_nonneg _) (by positivity)
  have h3' := mul_le_mul hτvx_lip (hu_bd x (Ioo_subset_Icc_self hx)) (abs_nonneg _) (by positivity)
  have h4' := mul_le_mul hD (hlip_u x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
    (abs_nonneg _) (by positivity)
  have hring : (M_vx * M₁ + B₁ * M₂ + (2 * |χ| / σ * M₁) * M₀ + M_vx * M₁ +
      (2 * M₀ + 1) * M₁) * |x - y| =
      B₁ * (M₂ * |x - y|) + M_vx * |x - y| * M₁ + 2 * |χ| / σ * M₁ * |x - y| * M₀ +
      (1 + M_vx + 2 * M₀) * (M₁ * |x - y|) := by ring
  linarith

end Papers.arxiv_2102_06065
