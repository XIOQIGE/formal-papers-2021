module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Causal Single-Layer Potential and Volterra Boundary Operators for the 1D Wave Equation

This module formalizes the causal single-layer potential `\widetilde{V}w` and boundary integral
operators `V_0, V_L, \partial_t V, V` on `L^2(\Sigma)` from Section 2 of Steinbach, Urzúa-Torres,
and Zank (`arXiv:2106.01646v1`).

## Main declarations

* `Papers.arxiv_2106_01646.singleLayerPotential`,
  `Papers.arxiv_2106_01646.singleLayerPotential_initial_val`,
  `Papers.arxiv_2106_01646.singleLayerPotential_initial_deriv`,
  `Papers.arxiv_2106_01646.singleLayerPotential_wave_eq`,
  `Papers.arxiv_2106_01646.singleLayerPotential_zero`,
  `Papers.arxiv_2106_01646.singleLayerPotential_right`: pointwise causal single-layer potential,
  homogeneous initial conditions, 1D wave PDE, and boundary traces.
* `Papers.arxiv_2106_01646.L2Interval`, `Papers.arxiv_2106_01646.L2Sigma`,
  `Papers.arxiv_2106_01646.norm_sq_l2Sigma`, `Papers.arxiv_2106_01646.inner_l2Sigma`: canonical
  `L^2` spaces on `(0, T)` and `\Sigma = \{0, L\} \times (0, T)`.
* `Papers.arxiv_2106_01646.shiftDelayCLM`, `Papers.arxiv_2106_01646.volterraL2`,
  `Papers.arxiv_2106_01646.backwardVolterraL2`, `Papers.arxiv_2106_01646.dtSingleLayerOp`,
  `Papers.arxiv_2106_01646.singleLayerL2Op`: causal shift, forward/backward Volterra operators,
  `\partial_t V`, and `V` on `L^2(\Sigma)`.

## Source correspondence

* `paper.tex`, Section 2 (`lines 137–226`, `446–492`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. 1D Wave Dirichlet BVP and Causal Single-Layer Potential -/

section SingleLayerPotential

/-- Pointwise causal zero-extended single-layer potential `\widetilde{V}w(x, t)` for the 1D
wave equation on `(0, L) \times (0, T)` with zero extension of the densities outside `(0, T)`. -/
noncomputable def singleLayerPotential (L T : ℝ) (w₀ wL : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - |x|), (Set.Ioo 0 T).indicator w₀ s) +
  (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - |x - L|), (Set.Ioo 0 T).indicator wL s)

/-- Definitional expansion of `singleLayerPotential`. -/
theorem singleLayerPotential_def (L T : ℝ) (w₀ wL : ℝ → ℝ) (x t : ℝ) :
    singleLayerPotential L T w₀ wL x t =
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - |x|), (Set.Ioo 0 T).indicator w₀ s) +
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - |x - L|), (Set.Ioo 0 T).indicator wL s) := by
  rfl

/-- Initial value condition `u(x, 0) = 0` for the causal single-layer potential. -/
theorem singleLayerPotential_initial_val (L T : ℝ) (w₀ wL : ℝ → ℝ) (x : ℝ) :
    singleLayerPotential L T w₀ wL x 0 = 0 := by
  simp [singleLayerPotential_def]

private lemma singleLayerPotential_eventually_zero_nhds_zero {L T : ℝ} (w₀ wL : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    ∀ᶠ t in 𝓝 (0 : ℝ), singleLayerPotential L T w₀ wL x t = 0 := by
  let r : ℝ := min x (L - x)
  have hr : 0 < r := lt_min hx.1 (sub_pos.mpr hx.2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have htx : t < |x| := by
    have ht1 : t < x := (le_abs_self t).trans_lt (ht.trans_le (min_le_left _ _))
    rwa [abs_of_pos hx.1]
  have htxL : t < |x - L| := by
    have ht2 : t < L - x := (le_abs_self t).trans_lt (ht.trans_le (min_le_right _ _))
    rw [abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    exact ht2
  rw [singleLayerPotential_def, max_eq_left (sub_nonpos.mpr htx.le),
    max_eq_left (sub_nonpos.mpr htxL.le)]
  simp

/-- Initial time-derivative condition `\partial_t u(x, 0) = 0` for `x \in (0, L)`. -/
theorem singleLayerPotential_initial_deriv {L T : ℝ} (w₀ wL : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 L) :
    deriv (singleLayerPotential L T w₀ wL x) 0 = 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  exact (h0.congr_of_eventuallyEq (singleLayerPotential_eventually_zero_nhds_zero w₀ wL hx)).deriv

private lemma integral_max_zero_indicator_eq {T : ℝ} {w : ℝ → ℝ}
    (hsupp : ∀ s < 0, w s = 0) {r : ℝ} (hr : r < T) :
    ∫ s in (0 : ℝ)..max 0 r, (Set.Ioo 0 T).indicator w s = ∫ s in (0 : ℝ)..r, w s := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [max_eq_left hr0, intervalIntegral.integral_same]
    symm
    rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hr0,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hsupp s hs.2
  · rw [max_eq_right hr0.le, intervalIntegral.integral_of_le hr0.le,
      intervalIntegral.integral_of_le hr0.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs.1, hs.2.trans hr⟩) w

private lemma hasDerivAt_primitive_of_continuous {w : ℝ → ℝ} (hw : Continuous w) (r : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s) (w r) r :=
  intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 r)
    (hw.stronglyMeasurableAtFilter volume (𝓝 r)) hw.continuousAt

private lemma hasDerivAt_second_wave_branch {w₀ wL : ℝ → ℝ} (hw₀ : ContDiff ℝ 1 w₀)
    (hwL : ContDiff ℝ 1 wL) {c : ℝ} (hc : c = 1 ∨ c = -1) (a₀ aL s : ℝ) :
    HasDerivAt
      (deriv fun u ↦ (1 / 2) * (∫ r in (0 : ℝ)..a₀ + c * u, w₀ r) +
        (1 / 2) * (∫ r in (0 : ℝ)..aL + u, wL r))
      ((1 / 2) * deriv w₀ (a₀ + c * s) + (1 / 2) * deriv wL (aL + s)) s := by
  have hd1 : ∀ u, HasDerivAt
      (fun y ↦ (1 / 2) * (∫ r in (0 : ℝ)..a₀ + c * y, w₀ r) +
        (1 / 2) * (∫ r in (0 : ℝ)..aL + y, wL r))
      ((1 / 2) * (w₀ (a₀ + c * u) * c) + (1 / 2) * wL (aL + u)) u := fun u ↦ by
    have h1 := ((hasDerivAt_primitive_of_continuous hw₀.continuous (a₀ + c * u)).comp u
      ((hasDerivAt_const u a₀).fun_add ((hasDerivAt_id u).const_mul c))).const_mul (1 / 2 : ℝ)
    have h2 := ((hasDerivAt_primitive_of_continuous hwL.continuous (aL + u)).comp u
      ((hasDerivAt_const u aL).fun_add (hasDerivAt_id u))).const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_apply, id_eq, zero_add, mul_one] using h1.fun_add h2
  have h1' := ((((hw₀.differentiable one_ne_zero (a₀ + c * s)).hasDerivAt).comp s
    ((hasDerivAt_const s a₀).fun_add ((hasDerivAt_id s).const_mul c))).mul_const c).const_mul
      (1 / 2 : ℝ)
  have h2' := (((hwL.differentiable one_ne_zero (aL + s)).hasDerivAt).comp s
    ((hasDerivAt_const s aL).fun_add (hasDerivAt_id s))).const_mul (1 / 2 : ℝ)
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> ring
  have hd2 : HasDerivAt (fun u ↦ (1 / 2) * (w₀ (a₀ + c * u) * c) + (1 / 2) * wL (aL + u))
      ((1 / 2) * deriv w₀ (a₀ + c * s) + (1 / 2) * deriv wL (aL + s)) s := by
    have hsum := h1'.fun_add h2'
    have hval : (1 / 2) * (deriv w₀ (a₀ + c * s) * (0 + c * 1) * c) +
        (1 / 2) * (deriv wL (aL + s) * (0 + 1)) =
        (1 / 2) * deriv w₀ (a₀ + c * s) + (1 / 2) * deriv wL (aL + s) := by
      linear_combination (1 / 2) * deriv w₀ (a₀ + c * s) * hc2
    simpa only [Function.comp_apply, id_eq, hval] using hsum
  exact hd2.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hd1 u).deriv)

/-- On the space-time cylinder `Q = (0, L) \times (0, T)`, for `C^1` densities supported on
`[0, \infty)`, the causal single-layer potential satisfies the homogeneous 1D wave equation
`\partial_{tt} u(x, t) - \partial_{xx} u(x, t) = 0`. -/
theorem singleLayerPotential_wave_eq {L T : ℝ} {w₀ wL : ℝ → ℝ}
    (hw₀ : ContDiff ℝ 1 w₀) (hwL : ContDiff ℝ 1 wL)
    (hsupp₀ : ∀ s < 0, w₀ s = 0) (hsuppL : ∀ s < 0, wL s = 0)
    {x t : ℝ} (hx : x ∈ Set.Ioo 0 L) (ht : t ∈ Set.Ioo 0 T) :
    deriv (deriv (fun τ ↦ singleLayerPotential L T w₀ wL x τ)) t -
      deriv (deriv (fun ξ ↦ singleLayerPotential L T w₀ wL ξ t)) x = 0 := by
  have hgτ : (fun τ ↦ singleLayerPotential L T w₀ wL x τ) =ᶠ[𝓝 t]
      fun τ ↦ (1 / 2) * (∫ r in (0 : ℝ)..(-x) + 1 * τ, w₀ r) +
        (1 / 2) * (∫ r in (0 : ℝ)..(x - L) + τ, wL r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [singleLayerPotential_def, abs_of_pos hx.1, abs_of_neg (sub_neg.mpr hx.2), neg_sub,
      integral_max_zero_indicator_eq hsupp₀ (by linarith [hτ.2, hx.1]),
      integral_max_zero_indicator_eq hsuppL (by linarith [hτ.2, hx.2])]
    congr 2 <;> [congr 1; congr 1] <;> ring
  have hgξ : (fun ξ ↦ singleLayerPotential L T w₀ wL ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ (1 / 2) * (∫ r in (0 : ℝ)..t + (-1) * ξ, w₀ r) +
        (1 / 2) * (∫ r in (0 : ℝ)..(t - L) + ξ, wL r) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
    rw [singleLayerPotential_def, abs_of_pos hξ.1, abs_of_neg (sub_neg.mpr hξ.2), neg_sub,
      integral_max_zero_indicator_eq hsupp₀ (by linarith [ht.2, hξ.1]),
      integral_max_zero_indicator_eq hsuppL (by linarith [ht.2, hξ.2])]
    congr 2 <;> [congr 1; congr 1] <;> ring
  have htt :=
    ((hasDerivAt_second_wave_branch hw₀ hwL (Or.inl rfl) (-x) (x - L) t).congr_of_eventuallyEq
      hgτ.deriv).deriv
  have hxx :=
    ((hasDerivAt_second_wave_branch hw₀ hwL (Or.inr rfl) t (t - L) x).congr_of_eventuallyEq
      hgξ.deriv).deriv
  rw [htt, hxx, sub_eq_zero]
  congr 1 <;> [congr 2; congr 2] <;> ring

/-- Boundary trace of `singleLayerPotential` at `x = 0` (`V_0 w`). -/
theorem singleLayerPotential_zero {L : ℝ} (hL : 0 ≤ L) (T : ℝ) (w₀ wL : ℝ → ℝ) (t : ℝ) :
    singleLayerPotential L T w₀ wL 0 t =
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 t, (Set.Ioo 0 T).indicator w₀ s) +
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - L), (Set.Ioo 0 T).indicator wL s) := by
  simp [singleLayerPotential_def, abs_of_nonneg hL]

/-- Boundary trace of `singleLayerPotential` at `x = L` (`V_L w`). -/
theorem singleLayerPotential_right {L : ℝ} (hL : 0 ≤ L) (T : ℝ) (w₀ wL : ℝ → ℝ) (t : ℝ) :
    singleLayerPotential L T w₀ wL L t =
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - L), (Set.Ioo 0 T).indicator w₀ s) +
      (1 / 2) * (∫ s in (0 : ℝ)..max 0 t, (Set.Ioo 0 T).indicator wL s) := by
  simp [singleLayerPotential_def, abs_of_nonneg hL]

/-- Spatial continuity of `singleLayerPotential` for `L¹(0, T)` boundary densities, yielding the
boundary limit traces as `x \to 0⁺` and `x \to L⁻`. -/
theorem continuous_singleLayerPotential_fst {L T : ℝ} {w₀ wL : ℝ → ℝ}
    (hw₀ : IntegrableOn w₀ (Set.Ioo 0 T) volume)
    (hwL : IntegrableOn wL (Set.Ioo 0 T) volume) (t : ℝ) :
    Continuous (fun x ↦ singleLayerPotential L T w₀ wL x t) := by
  have hint₀ : Integrable ((Set.Ioo 0 T).indicator w₀) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hw₀
  have hintL : Integrable ((Set.Ioo 0 T).indicator wL) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hwL
  have hc₀ : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, (Set.Ioo 0 T).indicator w₀ s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hint₀.intervalIntegrable) 0
  have hcL : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, (Set.Ioo 0 T).indicator wL s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hintL.intervalIntegrable) 0
  have hleft : Continuous (fun x : ℝ ↦
      (1 / 2) * ∫ s in (0 : ℝ)..max 0 (t - |x|), (Set.Ioo 0 T).indicator w₀ s) :=
    continuous_const.mul (hc₀.comp (continuous_const.max (continuous_const.sub continuous_abs)))
  have hright : Continuous (fun x : ℝ ↦
      (1 / 2) * ∫ s in (0 : ℝ)..max 0 (t - |x - L|), (Set.Ioo 0 T).indicator wL s) :=
    continuous_const.mul (hcL.comp (continuous_const.max
      (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))))
  simpa only [singleLayerPotential_def] using hleft.fun_add hright

/-- Limit trace `\lim_{x \to 0⁺} \widetilde{V}w(x, t) = \widetilde{V}w(0, t)`. -/
theorem tendsto_singleLayerPotential_zero {L T : ℝ} {w₀ wL : ℝ → ℝ}
    (hw₀ : IntegrableOn w₀ (Set.Ioo 0 T) volume)
    (hwL : IntegrableOn wL (Set.Ioo 0 T) volume) (t : ℝ) :
    Tendsto (fun x ↦ singleLayerPotential L T w₀ wL x t) (𝓝[>] 0)
      (𝓝 (singleLayerPotential L T w₀ wL 0 t)) :=
  (continuous_singleLayerPotential_fst hw₀ hwL t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit trace `\lim_{x \to L⁻} \widetilde{V}w(x, t) = \widetilde{V}w(L, t)`. -/
theorem tendsto_singleLayerPotential_right {L T : ℝ} {w₀ wL : ℝ → ℝ}
    (hw₀ : IntegrableOn w₀ (Set.Ioo 0 T) volume)
    (hwL : IntegrableOn wL (Set.Ioo 0 T) volume) (t : ℝ) :
    Tendsto (fun x ↦ singleLayerPotential L T w₀ wL x t) (𝓝[<] L)
      (𝓝 (singleLayerPotential L T w₀ wL L t)) :=
  (continuous_singleLayerPotential_fst hw₀ hwL t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end SingleLayerPotential

/-! ### 2. Canonical Hilbert Spaces `L^2(0, T)` and `L^2(\Sigma)` -/

section L2Spaces

/-- Canonical Hilbert space `L^2(0, T)` with respect to Lebesgue measure restricted to `(0, T)`. -/
abbrev L2Interval (T : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))

/-- Canonical lateral boundary Hilbert space `L^2(\Sigma) = L^2(0, T) \times L^2(0, T)` with the
Euclidean product Hilbert norm. -/
abbrev L2Sigma (T : ℝ) : Type :=
  WithLp 2 (L2Interval T × L2Interval T)

/-- Squared-norm formula on `L^2(\Sigma)`: `‖z‖² = ‖z₀‖² + ‖z_L‖²`. -/
theorem norm_sq_l2Sigma {T : ℝ} (z : L2Sigma T) :
    ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

/-- Inner-product formula on `L^2(\Sigma)`: `⟪z, v⟫ = ⟪z₀, v₀⟫ + ⟪z_L, v_L⟫`. -/
theorem inner_l2Sigma {T : ℝ} (z v : L2Sigma T) :
    ⟪z, v⟫_ℝ = ⟪(WithLp.ofLp z).1, (WithLp.ofLp v).1⟫_ℝ +
      ⟪(WithLp.ofLp z).2, (WithLp.ofLp v).2⟫_ℝ :=
  WithLp.prod_inner_apply z v

end L2Spaces

/-! ### 3. Causal Shift, Volterra Operators, and Single-Layer Operator on `L^2(\Sigma)` -/

section CausalOperators

lemma norm_sq_l2Interval {T : ℝ} (f : L2Interval T) :
    ‖f‖ ^ 2 = ∫ t in Set.Ioo 0 T, (f t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [sq]

lemma inner_l2Interval {T : ℝ} (f g : L2Interval T) :
    ⟪f, g⟫_ℝ = ∫ t in Set.Ioo 0 T, g t * f t := by
  rw [L2.inner_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp

private lemma integrableOn_l2Interval {T : ℝ} (f : L2Interval T) :
    IntegrableOn f (Set.Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact (Lp.memLp f).integrable one_le_two

private lemma intervalIntegrable_l2Interval {T : ℝ} (f : L2Interval T)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable f volume a b := by
  have hsub : Set.uIoc a b ⊆ Set.Icc 0 T := Set.uIoc_subset_uIcc.trans
    (fun s hs ↦ ⟨le_trans (le_min ha.1 hb.1) hs.1, le_trans hs.2 (max_le ha.2 hb.2)⟩)
  rw [intervalIntegrable_iff]
  have hint_cc : IntegrableOn f (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact integrableOn_l2Interval f
  exact hint_cc.mono_set hsub

lemma measurePreserving_shift {a b L : ℝ} :
    MeasurePreserving (fun t : ℝ ↦ t - L)
      (volume.restrict (Set.Ioo a b)) (volume.restrict (Set.Ioo (a - L) (b - L))) := by
  have hmp :=
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-L)).restrict_preimage
      (measurableSet_Ioo (a := a - L) (b := b - L))
  have hpre : (fun t : ℝ ↦ t + -L) ⁻¹' Set.Ioo (a - L) (b - L) = Set.Ioo a b := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [hpre] at hmp
  simpa only [sub_eq_add_neg] using hmp

private lemma ae_shift_of_ae_restrict {L T : ℝ} (hL : 0 < L) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), P s) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), L < t → P (t - L) := by
  rcases le_or_gt T L with hTL | hLT
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht hLt
    exact absurd (hLt.trans ht.2) (not_lt.mpr hTL)
  · have hsub : Set.Ioo (L - L) (T - L) ⊆ Set.Ioo 0 T := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, hL]⟩
    have hP_sub : ∀ᵐ s ∂volume.restrict (Set.Ioo (L - L) (T - L)), P s :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hP
    have hP_shift : ∀ᵐ t ∂volume.restrict (Set.Ioo L T), P (t - L) :=
      (measurePreserving_shift (a := L) (b := T) (L := L)).quasiMeasurePreserving.ae hP_sub
    rw [ae_restrict_iff' measurableSet_Ioo] at hP_shift ⊢
    filter_upwards [hP_shift] with t ht ht0 hLt
    exact ht ⟨hLt, ht0.2⟩

private def shiftRaw (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if L < t then f (t - L) else 0

private lemma memLp_shiftRaw {L T : ℝ} (hL : 0 < L) (f : L2Interval T) :
    MemLp (shiftRaw L f) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      ∫ t in Set.Ioo 0 T, (shiftRaw L f t) ^ 2 ≤ ∫ t in Set.Ioo 0 T, (f t) ^ 2 := by
  rcases le_or_gt T L with hTL | hLT
  · have hae : shiftRaw L f =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [shiftRaw, not_lt.mpr (ht.2.le.trans hTL)]
    refine ⟨MemLp.zero.ae_eq hae.symm, ?_⟩
    have h0 : ∫ t in Set.Ioo 0 T, (shiftRaw L f t) ^ 2 = ∫ _ in Set.Ioo 0 T, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        simp [shiftRaw, not_lt.mpr (ht.2.le.trans hTL)]
    rw [h0, integral_zero]
    exact setIntegral_nonneg measurableSet_Ioo fun t _ ↦ sq_nonneg (f t)
  · have hsub_src : Set.Ioo (L - L) (T - L) ⊆ Set.Ioo 0 T := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, hL]⟩
    have hf_sub : MemLp f 2 (volume.restrict (Set.Ioo (L - L) (T - L))) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono hsub_src le_rfl)
    have hf_shift : MemLp (fun t : ℝ ↦ f (t - L)) 2 (volume.restrict (Set.Ioo L T)) :=
      hf_sub.comp_measurePreserving (measurePreserving_shift (a := L) (b := T) (L := L))
    have hind : MemLp ((Set.Ioo L T).indicator (fun t : ℝ ↦ f (t - L))) 2
        (volume.restrict (Set.Ioo 0 T)) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.Ioo_inter_Ioo, max_eq_left hL.le, min_eq_left le_rfl]
      exact hf_shift
    have hae : shiftRaw L f =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (Set.Ioo L T).indicator (fun t : ℝ ↦ f (t - L)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hLt : L < t <;> simp [shiftRaw, hLt, ht.2]
    refine ⟨hind.ae_eq hae.symm, ?_⟩
    have hsq_eq : ∫ t in Set.Ioo 0 T, (shiftRaw L f t) ^ 2 =
        ∫ t in Set.Ioo L T, (f (t - L)) ^ 2 := by
      have hpt : Set.EqOn (fun t ↦ (shiftRaw L f t) ^ 2)
          ((Set.Ioo L T).indicator (fun t ↦ (f (t - L)) ^ 2)) (Set.Ioo 0 T) := fun t ht ↦ by
        by_cases hLt : L < t <;> simp [shiftRaw, hLt, ht.2]
      rw [setIntegral_congr_fun measurableSet_Ioo hpt, setIntegral_indicator measurableSet_Ioo,
        Set.Ioo_inter_Ioo, max_eq_right hL.le, min_eq_left le_rfl]
    rw [hsq_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hLT.le,
      intervalIntegral.integral_comp_sub_right (fun s ↦ (f s) ^ 2) L, sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hLT.le),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_mono_set (Lp.memLp f).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, by linarith [hs.2, hL]⟩)

/-- Causal time-shift operator `S_L : L^2(0, T) \to L^2(0, T)` sending `f` to `t \mapsto f(t - L)`
for `L < t < T` and `0` for `0 < t \le L`. -/
def shiftDelayCLM {L T : ℝ} (hL : 0 < L) (_hT : 0 < T) :
    L2Interval T →L[ℝ] L2Interval T :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_shiftRaw hL f).1.toLp (shiftRaw L f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_shift_of_ae_restrict hL (Lp.coeFn_add f g)] with t ht
        by_cases hLt : L < t
        · dsimp only [shiftRaw, Pi.add_apply]
          simp only [hLt, ↓reduceIte]
          exact ht hLt
        · simp [shiftRaw, hLt]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_shift_of_ae_restrict hL (Lp.coeFn_smul c f)] with t ht
        by_cases hLt : L < t
        · dsimp only [shiftRaw, Pi.smul_apply]
          simp only [hLt, ↓reduceIte]
          exact ht hLt
        · simp [shiftRaw, hLt] }
    1
    (fun f ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [norm_sq_l2Interval, norm_sq_l2Interval]
      have hcoe := MemLp.coeFn_toLp (memLp_shiftRaw hL f).1
      have hsq : ∫ t in Set.Ioo 0 T, (((memLp_shiftRaw hL f).1.toLp (shiftRaw L f) :
          L2Interval T) t) ^ 2 = ∫ t in Set.Ioo 0 T, (shiftRaw L f t) ^ 2 :=
        integral_congr_ae (hcoe.mono fun t ht ↦ congr_arg (· ^ 2) ht)
      exact hsq.le.trans (memLp_shiftRaw hL f).2)

/-- Almost-everywhere pointwise characterization of `shiftDelayCLM`. -/
theorem coeFn_shiftDelayCLM {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f : L2Interval T) :
    (shiftDelayCLM hL hT f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ if L < t then (f : ℝ → ℝ) (t - L) else 0 := by
  change (((memLp_shiftRaw hL f).1.toLp (shiftRaw L f) : L2Interval T) : ℝ → ℝ) =ᵐ[_] _
  exact MemLp.coeFn_toLp (memLp_shiftRaw hL f).1

/-- Operator norm bound `‖S_L‖ \le 1` on `L^2(0, T)`. -/
theorem norm_shiftDelayCLM_le_one {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖shiftDelayCLM hL hT‖ ≤ 1 := by
  unfold shiftDelayCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise contraction bound `‖S_L f‖ \le ‖f‖` on `L^2(0, T)`. -/
theorem norm_shiftDelayCLM_apply_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (f : L2Interval T) :
    ‖shiftDelayCLM hL hT f‖ ≤ ‖f‖ :=
  ((shiftDelayCLM hL hT).le_opNorm f).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_shiftDelayCLM_le_one hL hT) (norm_nonneg f))

/-- When `T \le L`, the causal shift operator `S_L` vanishes identically on `L^2(0, T)`. -/
theorem shiftDelayCLM_eq_zero_of_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hTL : T ≤ L) :
    shiftDelayCLM hL hT = 0 := by
  ext1 f
  rw [zero_apply, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_shiftDelayCLM hL hT f, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have hnot : ¬ (L < t) := not_lt.mpr (ht_mem.2.le.trans hTL)
  simp [ht, hnot]

/-- Iterated power characterization of `S_L^m` on `L^2(0, T)`:
`((S_L^m) f)(t) = f(t - m L)` for `m L < t < T` and `0` otherwise. -/
theorem coeFn_shiftDelayCLM_pow {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (f : L2Interval T) :
    (((shiftDelayCLM hL hT) ^ m) f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ if (m : ℝ) * L < t then (f : ℝ → ℝ) (t - (m : ℝ) * L) else 0 := by
  induction m with
  | zero =>
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [ht.1]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [coeFn_shiftDelayCLM hL hT (((shiftDelayCLM hL hT) ^ k) f),
      ae_shift_of_ae_restrict hL ih] with t ht1 ht2
    rw [ht1]
    by_cases hLt : L < t
    · simp only [hLt, ↓reduceIte, ht2 hLt]
      by_cases hk : (k : ℝ) * L < t - L
      · have hk' : ((k : ℝ) + 1) * L < t := by linarith
        simp only [Nat.cast_add, Nat.cast_one, hk, hk', ↓reduceIte]
        congr 1; ring
      · have hk' : ¬ (((k : ℝ) + 1) * L < t) := by linarith
        simp [Nat.cast_add, Nat.cast_one, hk, hk']
    · have hk' : ¬ (((k : ℝ) + 1) * L < t) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * L := by positivity
        linarith
      simp [Nat.cast_add, Nat.cast_one, hLt, hk']

/-- Nilpotency of the causal shift operator: `S_L^{\lceil T / L \rceil} = 0`. -/
theorem shiftDelayCLM_pow_ceil_eq_zero {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (shiftDelayCLM hL hT) ^ (Nat.ceil (T / L)) = 0 := by
  have hTL : T ≤ (Nat.ceil (T / L) : ℝ) * L :=
    (div_le_iff₀ hL).mp (Nat.le_ceil (T / L))
  ext1 f
  rw [zero_apply, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_shiftDelayCLM_pow hL hT (Nat.ceil (T / L)) f,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have hnot : ¬ ((Nat.ceil (T / L) : ℝ) * L < t) := not_lt.mpr (ht_mem.2.le.trans hTL)
  simp [ht, hnot]

private noncomputable def volterraRaw (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

private noncomputable def backwardVolterraRaw (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ s in t..T, f s

lemma continuousOn_volterraRaw {T : ℝ} (_hT : 0 < T) (f : L2Interval T) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Set.Icc 0 T) := by
  let g : ℝ → ℝ := (Set.Ioo 0 T).indicator f
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_l2Interval f)
  have hc : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable) 0
  refine hc.continuousOn.congr fun t ht ↦ ?_
  dsimp only [g]
  rcases eq_or_lt_of_le ht.1 with rfl | _ht0
  · simp
  · rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs.1, hs.2.trans_le ht.2⟩) f).symm

lemma continuousOn_backwardVolterraRaw {T : ℝ} (_hT : 0 < T) (f : L2Interval T) :
    ContinuousOn (fun t ↦ -∫ s in t..T, f s) (Set.Icc 0 T) := by
  let g : ℝ → ℝ := (Set.Ioo 0 T).indicator f
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_l2Interval f)
  have hc0 : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable) 0
  have hc : Continuous (fun t : ℝ ↦ -((∫ s in (0 : ℝ)..T, g s) - (∫ s in (0 : ℝ)..t, g s))) :=
    Continuous.neg ((continuous_const (y := ∫ s in (0 : ℝ)..T, g s)).fun_sub hc0)
  refine hc.continuousOn.congr fun t ht ↦ ?_
  dsimp only [backwardVolterraRaw, g]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := t) (c := T) hg.intervalIntegrable hg.intervalIntegrable
  have hsub : (∫ s in (0 : ℝ)..T, g s) - (∫ s in (0 : ℝ)..t, g s) = ∫ s in t..T, g s := by
    linarith [hadj]
  rw [hsub, neg_inj]
  rcases eq_or_lt_of_le ht.2 with rfl | _htT
  · simp
  · rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩) f).symm

private lemma memLp_of_continuousOn_sq_le {T C : ℝ} (hT : 0 < T) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Icc 0 T)) (hpt : ∀ t ∈ Set.Ioo 0 T, (F t) ^ 2 ≤ C) :
    MemLp F 2 (volume.restrict (Set.Ioo 0 T)) ∧ ∫ t in Set.Ioo 0 T, (F t) ^ 2 ≤ T * C := by
  have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioo 0 T)) :=
    (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioo 0 T) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint : Integrable (fun t ↦ (F t) ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    hconst.mono' (hmeas.pow 2) ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun t ht ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t ht))
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint, ?_⟩
  calc ∫ t in Set.Ioo 0 T, (F t) ^ 2
      ≤ ∫ _ in Set.Ioo 0 T, C := setIntegral_mono_on hint hconst measurableSet_Ioo hpt
    _ = T * C := by simp [Real.volume_real_Ioo_of_le hT.le]

private lemma intervalIntegral_congr_l2 {T a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Set.Ioo 0 T)] g) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := fun s hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
  exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hfg)

private lemma memLp_volterraRaw {T : ℝ} (hT : 0 < T) (f : L2Interval T) :
    MemLp (volterraRaw f) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      ∫ t in Set.Ioo 0 T, (volterraRaw f t) ^ 2 ≤ T ^ 2 * ‖f‖ ^ 2 := by
  have ⟨hm, hle⟩ := memLp_of_continuousOn_sq_le (C := T * ‖f‖ ^ 2) hT
    (continuousOn_volterraRaw hT f) fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hf_sub : MemLp f 2 (volume.restrict (Set.Ioo 0 t)) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl)
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const 1) hf_sub
      simp only [one_mul, one_pow] at hcs
      have hvol : ∫ _ in Set.Ioo 0 t, (1 : ℝ) = t := by simp [Real.volume_real_Ioo_of_le ht.1.le]
      rw [hvol] at hcs
      have hf_mono : ∫ s in Set.Ioo 0 t, (f s) ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_l2Interval]
        exact setIntegral_mono_set (Lp.memLp f).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
      exact hcs.trans (mul_le_mul ht.2.le hf_mono
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hT.le)
  exact ⟨hm, hle.trans_eq (by ring)⟩

private lemma memLp_backwardVolterraRaw {T : ℝ} (hT : 0 < T) (f : L2Interval T) :
    MemLp (backwardVolterraRaw T f) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      ∫ t in Set.Ioo 0 T, (backwardVolterraRaw T f t) ^ 2 ≤ T ^ 2 * ‖f‖ ^ 2 := by
  have ⟨hm, hle⟩ := memLp_of_continuousOn_sq_le (C := T * ‖f‖ ^ 2) hT
    (continuousOn_backwardVolterraRaw hT f) fun t ht ↦ by
      rw [neg_sq, intervalIntegral.integral_of_le ht.2.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hf_sub : MemLp f 2 (volume.restrict (Set.Ioo t T)) :=
        (Lp.memLp f).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ht.1.le) le_rfl)
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const 1) hf_sub
      simp only [one_mul, one_pow] at hcs
      have hvol : ∫ _ in Set.Ioo t T, (1 : ℝ) = T - t := by
        simp [Real.volume_real_Ioo_of_le ht.2.le]
      rw [hvol] at hcs
      have hf_mono : ∫ s in Set.Ioo t T, (f s) ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_l2Interval]
        exact setIntegral_mono_set (Lp.memLp f).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2⟩)
      exact hcs.trans (mul_le_mul (by linarith [ht.1]) hf_mono
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hT.le)
  exact ⟨hm, hle.trans_eq (by ring)⟩

/-- Forward Volterra integration operator `\partial_t^{-1} : L^2(0, T) \to L^2(0, T)` given almost
everywhere by `(\partial_t^{-1} f)(t) = \int_0^t f(s)\,ds`. -/
def volterraL2 {T : ℝ} (hT : 0 < T) : L2Interval T →L[ℝ] L2Interval T :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volterraRaw hT f).1.toLp (volterraRaw f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [volterraRaw, Pi.add_apply]
        rw [intervalIntegral_congr_l2 ht.1.le le_rfl ht.2.le (Lp.coeFn_add f g)]
        exact intervalIntegral.integral_add
          (intervalIntegrable_l2Interval f ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩)
          (intervalIntegrable_l2Interval g ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2.le⟩)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [volterraRaw, Pi.smul_apply, smul_eq_mul]
        rw [intervalIntegral_congr_l2 ht.1.le le_rfl ht.2.le (Lp.coeFn_smul c f)]
        exact intervalIntegral.integral_const_mul c _ }
    T
    (fun f ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, norm_sq_l2Interval]
      have hcoe := MemLp.coeFn_toLp (memLp_volterraRaw hT f).1
      exact (integral_congr_ae (hcoe.mono fun _ ht ↦ congr_arg (· ^ 2) ht)).le.trans
        (memLp_volterraRaw hT f).2)

/-- Almost-everywhere evaluation formula for `volterraL2`. -/
theorem coeFn_volterraL2 {T : ℝ} (hT : 0 < T) (f : L2Interval T) :
    (volterraL2 hT f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ ∫ s in (0 : ℝ)..t, f s := by
  change (((memLp_volterraRaw hT f).1.toLp (volterraRaw f) : L2Interval T) : ℝ → ℝ) =ᵐ[_] _
  exact MemLp.coeFn_toLp (memLp_volterraRaw hT f).1

/-- Backward Volterra integration operator `\overline{\partial}_t^{-1} : L^2(0, T) \to L^2(0, T)`
given almost everywhere by `(\overline{\partial}_t^{-1} f)(t) = -\int_t^T f(s)\,ds`. -/
def backwardVolterraL2 {T : ℝ} (hT : 0 < T) : L2Interval T →L[ℝ] L2Interval T :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_backwardVolterraRaw hT f).1.toLp (backwardVolterraRaw T f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [backwardVolterraRaw, Pi.add_apply]
        rw [intervalIntegral_congr_l2 ht.2.le ht.1.le le_rfl (Lp.coeFn_add f g)]
        have hadd := intervalIntegral.integral_add
          (intervalIntegrable_l2Interval f ⟨ht.1.le, ht.2.le⟩ ⟨hT.le, le_rfl⟩)
          (intervalIntegrable_l2Interval g ⟨ht.1.le, ht.2.le⟩ ⟨hT.le, le_rfl⟩)
        change -(∫ s in t..T, (f s + g s)) = _
        rw [hadd, neg_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [backwardVolterraRaw, Pi.smul_apply, smul_eq_mul]
        rw [intervalIntegral_congr_l2 ht.2.le ht.1.le le_rfl (Lp.coeFn_smul c f)]
        change -(∫ s in t..T, c * f s) = _
        rw [intervalIntegral.integral_const_mul, mul_neg] }
    T
    (fun f ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, norm_sq_l2Interval]
      have hcoe := MemLp.coeFn_toLp (memLp_backwardVolterraRaw hT f).1
      exact (integral_congr_ae (hcoe.mono fun _ ht ↦ congr_arg (· ^ 2) ht)).le.trans
        (memLp_backwardVolterraRaw hT f).2)

/-- Almost-everywhere evaluation formula for `backwardVolterraL2`. -/
theorem coeFn_backwardVolterraL2 {T : ℝ} (hT : 0 < T) (f : L2Interval T) :
    (backwardVolterraL2 hT f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ -∫ s in t..T, f s := by
  change (((memLp_backwardVolterraRaw hT f).1.toLp (backwardVolterraRaw T f) :
      L2Interval T) : ℝ → ℝ) =ᵐ[_] _
  exact MemLp.coeFn_toLp (memLp_backwardVolterraRaw hT f).1

/-- The causal shift operator `S_L` commutes with the forward Volterra operator
`\partial_t^{-1}`. -/
theorem shiftDelayCLM_comp_volterraL2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (shiftDelayCLM hL hT).comp (volterraL2 hT) = (volterraL2 hT).comp (shiftDelayCLM hL hT) := by
  ext1 f
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_shiftDelayCLM hL hT (volterraL2 hT f),
    ae_shift_of_ae_restrict hL (coeFn_volterraL2 hT f),
    coeFn_volterraL2 hT (shiftDelayCLM hL hT f),
    ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 ht_mem
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ht1, ht3]
  have hcongr_rhs : ∫ s in (0 : ℝ)..t, (shiftDelayCLM hL hT f : ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..t, (if L < s then (f : ℝ → ℝ) (s - L) else 0) := by
    rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae
      (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht_mem.2.le) le_rfl)
        (coeFn_shiftDelayCLM hL hT f))
  rw [hcongr_rhs]
  by_cases hLt : L < t
  · simp only [hLt, ↓reduceIte, ht2 hLt]
    let g : ℝ → ℝ := fun s ↦ if L < s then (f : ℝ → ℝ) (s - L) else 0
    have hg_int_0L : IntervalIntegrable g volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
      exact integrableOn_congr_fun (fun s hs ↦ by simp [g, not_lt.mpr hs.2.le]) measurableSet_Ioo
        |>.mpr (integrableOn_zero (s := Set.Ioo 0 L))
    have hg_int_LT : IntervalIntegrable g volume L t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hLt.le]
      have hf_sub : IntegrableOn f (Set.Ioo (L - L) (t - L)) volume :=
        (integrableOn_l2Interval f).mono_set fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, ht_mem.2, hL]⟩
      have hf_shift : IntegrableOn (fun s : ℝ ↦ f (s - L)) (Set.Ioo L t) volume :=
        (measurePreserving_shift (a := L) (b := t) (L := L)).integrable_comp_of_integrable hf_sub
      exact integrableOn_congr_fun (fun s hs ↦ by simp [g, hs.1]) measurableSet_Ioo |>.mpr hf_shift
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_0L hg_int_LT]
    have h0L : ∫ s in (0 : ℝ)..L, g s = 0 := by
      rw [intervalIntegral.integral_of_le hL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [g, not_lt.mpr hs.2.le]
    have hLt_eq : ∫ s in L..t, g s = ∫ s in L..t, (f : ℝ → ℝ) (s - L) := by
      rw [intervalIntegral.integral_of_le hLt.le, intervalIntegral.integral_of_le hLt.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [g, hs.1]
    rw [h0L, zero_add, hLt_eq, intervalIntegral.integral_comp_sub_right (f : ℝ → ℝ) L, sub_self]
  · simp only [hLt, ↓reduceIte]
    rw [intervalIntegral.integral_of_le ht_mem.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp [not_lt.mpr (hs.2.le.trans (not_lt.mp hLt))]

/-- Injectivity of the forward Volterra operator `\partial_t^{-1}` on `L^2(0, T)`. -/
theorem volterraL2_injective {T : ℝ} (hT : 0 < T) : Function.Injective (volterraL2 hT) := by
  intro f g hfg
  rw [← sub_eq_zero] at hfg ⊢
  rw [← map_sub] at hfg
  set h := f - g
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hae0 : volterraRaw h =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
    filter_upwards [coeFn_volterraL2 hT h, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 T))]
      with t ht ht0
    change ∫ s in (0 : ℝ)..t, h s = 0
    rw [← ht, hfg, ht0, Pi.zero_apply]
  have heq0 : Set.EqOn (volterraRaw h) 0 (Set.Ioo 0 T) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae0
      ((continuousOn_volterraRaw hT h).mono Set.Ioo_subset_Icc_self) continuousOn_const
  have hint_0T : IntervalIntegrable h volume 0 T :=
    intervalIntegrable_l2Interval h ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
  filter_upwards [ae_restrict_of_ae hint_0T.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.le
  have hd : HasDerivAt (volterraRaw h) (h t) t :=
    ht (huIcc ▸ ⟨ht_mem.1.le, ht_mem.2.le⟩) 0 (huIcc ▸ ⟨le_rfl, hT.le⟩)
  have hev : volterraRaw h =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    exact heq0 hs
  exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Injectivity of the backward Volterra operator `\overline{\partial}_t^{-1}` on `L^2(0, T)`. -/
theorem backwardVolterraL2_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (backwardVolterraL2 hT) := by
  intro f g hfg
  rw [← sub_eq_zero] at hfg ⊢
  rw [← map_sub] at hfg
  set h := f - g
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hae0 : backwardVolterraRaw T h =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
    filter_upwards [coeFn_backwardVolterraL2 hT h,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 T))] with t ht ht0
    change -∫ s in t..T, h s = 0
    rw [← ht, hfg, ht0, Pi.zero_apply]
  have heq0 : Set.EqOn (backwardVolterraRaw T h) 0 (Set.Ioo 0 T) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae0
      ((continuousOn_backwardVolterraRaw hT h).mono Set.Ioo_subset_Icc_self) continuousOn_const
  have hint_T0 : IntervalIntegrable h volume T 0 :=
    intervalIntegrable_l2Interval h ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩
  filter_upwards [ae_restrict_of_ae hint_T0.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have huIcc : Set.uIcc T 0 = Set.Icc 0 T := by rw [Set.uIcc_comm, Set.uIcc_of_le hT.le]
  have hd : HasDerivAt (fun s ↦ ∫ r in T..s, h r) (h t) t :=
    ht (huIcc ▸ ⟨ht_mem.1.le, ht_mem.2.le⟩) T (huIcc ▸ ⟨hT.le, le_rfl⟩)
  have hfn_eq : (fun s ↦ ∫ r in T..s, h r) = backwardVolterraRaw T h := by
    ext s
    dsimp only [backwardVolterraRaw]
    rw [intervalIntegral.integral_symm]
  rw [hfn_eq] at hd
  have hev : backwardVolterraRaw T h =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    exact heq0 hs
  exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Integration-by-parts duality between `backwardVolterraL2` and `volterraL2` on `L^2(0, T)`:
`⟪\overline{\partial}_t^{-1} u, v⟫_{L^2(0, T)} = -⟪u, \partial_t^{-1} v⟫_{L^2(0, T)}`. -/
theorem inner_backwardVolterraL2 {T : ℝ} (hT : 0 < T) (u v : L2Interval T) :
    ⟪backwardVolterraL2 hT u, v⟫_ℝ = -⟪u, volterraL2 hT v⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hu_int : Integrable u μ := integrableOn_l2Interval u
  have hv_int : Integrable v μ := integrableOn_l2Interval v
  have hprod : Integrable (fun p : ℝ × ℝ ↦ v p.1 * u p.2) (μ.prod μ) := hv_int.mul_prod hu_int
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let F : ℝ → ℝ → ℝ := fun t s ↦ S.indicator (fun p ↦ v p.1 * u p.2) (t, s)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := hprod.indicator hS_meas
  have hlhs : ⟪backwardVolterraL2 hT u, v⟫_ℝ = -∫ t, ∫ s, F t s ∂μ ∂μ := by
    rw [inner_l2Interval, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_backwardVolterraL2 hT u, ae_restrict_mem measurableSet_Ioo]
      with t ht ht_mem
    rw [ht, mul_neg, neg_inj, intervalIntegral.integral_of_le ht_mem.2.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
    have hset : Set.Ioo t T = Set.Ioi t ∩ Set.Ioo 0 T := by
      ext s
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
      exact ⟨fun hs ↦ ⟨hs.1, ht_mem.1.trans hs.1, hs.2⟩, fun hs ↦ ⟨hs.1, hs.2.2⟩⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      by_cases hts : t < s <;> simp [F, S, hts])
  have hrhs : ⟪u, volterraL2 hT v⟫_ℝ = ∫ s, ∫ t, F t s ∂μ ∂μ := by
    rw [inner_l2Interval]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_volterraL2 hT v, ae_restrict_mem measurableSet_Ioo]
      with s hs hs_mem
    rw [hs, intervalIntegral.integral_of_le hs_mem.1.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_mul_const]
    have hset : Set.Ioo 0 s = Set.Iio s ∩ Set.Ioo 0 T := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun ht ↦ ⟨ht.2, ht.1, ht.2.trans hs_mem.2⟩, fun ht ↦ ⟨ht.2.1, ht.1⟩⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Iio,
      ← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      by_cases hts : t < s <;> simp [F, S, hts])
  rw [hlhs, hrhs, integral_integral_swap hF_int]

/-- Adjoint identity `(volterraL2 hT).adjoint = -backwardVolterraL2 hT` on `L^2(0, T)`. -/
theorem adjoint_volterraL2 {T : ℝ} (hT : 0 < T) :
    ContinuousLinearMap.adjoint (volterraL2 hT) = -backwardVolterraL2 hT := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right]
  have h1 : ⟪volterraL2 hT u, v⟫_ℝ = ⟪v, volterraL2 hT u⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪backwardVolterraL2 hT v, u⟫_ℝ = ⟪u, backwardVolterraL2 hT v⟫_ℝ := real_inner_comm _ _
  linarith [inner_backwardVolterraL2 hT v u]

/-- Density of the range of `volterraL2` in `L^2(0, T)`. -/
theorem denseRange_volterraL2 {T : ℝ} (hT : 0 < T) : DenseRange (volterraL2 hT) := by
  let K : Submodule ℝ (L2Interval T) := LinearMap.range (volterraL2 hT).toLinearMap
  change Dense (K : Set (L2Interval T))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hker : ContinuousLinearMap.adjoint (volterraL2 hT) v = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hv (volterraL2 hT u) ⟨u, rfl⟩
  rw [adjoint_volterraL2 hT, neg_apply, neg_eq_zero] at hker
  exact backwardVolterraL2_injective hT (by rw [hker, map_zero])

/-- Density of the range of `backwardVolterraL2` in `L^2(0, T)`. -/
theorem denseRange_backwardVolterraL2 {T : ℝ} (hT : 0 < T) :
    DenseRange (backwardVolterraL2 hT) := by
  let K : Submodule ℝ (L2Interval T) := LinearMap.range (backwardVolterraL2 hT).toLinearMap
  change Dense (K : Set (L2Interval T))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hu0 : volterraL2 hT v = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    have h0 : ⟪backwardVolterraL2 hT u, v⟫_ℝ = 0 := hv (backwardVolterraL2 hT u) ⟨u, rfl⟩
    rw [inner_backwardVolterraL2 hT u v, neg_eq_zero] at h0
    rwa [inner_zero_right]
  exact volterraL2_injective hT (by rw [hu0, map_zero])

/-- Diagonal lift of two continuous linear maps on `L^2(0, T)` to `L^2(\Sigma)`. -/
def prodMapL2Sigma {T : ℝ}
    (A B : L2Interval T →L[ℝ] L2Interval T) : L2Sigma T →L[ℝ] L2Sigma T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).symm.toContinuousLinearMap
    ∘L (A.prodMap B) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).toContinuousLinearMap

@[simp]
theorem prodMapL2Sigma_fst {T : ℝ} (A B : L2Interval T →L[ℝ] L2Interval T) (w : L2Sigma T) :
    WithLp.fst (prodMapL2Sigma A B w) = A (WithLp.fst w) := by
  rfl

@[simp]
theorem prodMapL2Sigma_snd {T : ℝ} (A B : L2Interval T →L[ℝ] L2Interval T) (w : L2Sigma T) :
    WithLp.snd (prodMapL2Sigma A B w) = B (WithLp.snd w) := by
  rfl

/-- Componentwise forward Volterra operator `\partial_t^{-1} : L^2(\Sigma) \to L^2(\Sigma)`. -/
def volterraSigma {T : ℝ} (hT : 0 < T) : L2Sigma T →L[ℝ] L2Sigma T :=
  prodMapL2Sigma (volterraL2 hT) (volterraL2 hT)

/-- Definitional expansion of `volterraSigma`. -/
theorem volterraSigma_def {T : ℝ} (hT : 0 < T) :
    volterraSigma hT = prodMapL2Sigma (volterraL2 hT) (volterraL2 hT) := by
  rfl

@[simp]
theorem volterraSigma_fst {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst (volterraSigma hT w) = volterraL2 hT (WithLp.fst w) := by
  rfl

@[simp]
theorem volterraSigma_snd {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd (volterraSigma hT w) = volterraL2 hT (WithLp.snd w) := by
  rfl

/-- Componentwise backward Volterra operator
`\overline{\partial}_t^{-1} : L^2(\Sigma) \to L^2(\Sigma)`. -/
def backwardVolterraSigma {T : ℝ} (hT : 0 < T) : L2Sigma T →L[ℝ] L2Sigma T :=
  prodMapL2Sigma (backwardVolterraL2 hT) (backwardVolterraL2 hT)

/-- Definitional expansion of `backwardVolterraSigma`. -/
theorem backwardVolterraSigma_def {T : ℝ} (hT : 0 < T) :
    backwardVolterraSigma hT = prodMapL2Sigma (backwardVolterraL2 hT) (backwardVolterraL2 hT) := by
  rfl

@[simp]
theorem backwardVolterraSigma_fst {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst (backwardVolterraSigma hT w) = backwardVolterraL2 hT (WithLp.fst w) := by
  rfl

@[simp]
theorem backwardVolterraSigma_snd {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd (backwardVolterraSigma hT w) = backwardVolterraL2 hT (WithLp.snd w) := by
  rfl

/-- Integration-by-parts duality between `backwardVolterraSigma` and `volterraSigma` on
`L^2(\Sigma)`. -/
theorem inner_backwardVolterraSigma {T : ℝ} (hT : 0 < T) (u v : L2Sigma T) :
    ⟪backwardVolterraSigma hT u, v⟫_ℝ = -⟪u, volterraSigma hT v⟫_ℝ := by
  rw [inner_l2Sigma, inner_l2Sigma]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, backwardVolterraSigma_fst, backwardVolterraSigma_snd,
    volterraSigma_fst, volterraSigma_snd, inner_backwardVolterraL2 hT]
  ring

/-- Time-differentiated boundary single-layer operator
`\partial_t V : L^2(\Sigma) \to L^2(\Sigma)`, mapping `(w_0, w_L)` to
`\frac{1}{2}(w_0 + S_L w_L, S_L w_0 + w_L)`. -/
def dtSingleLayerOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    L2Sigma T →L[ℝ] L2Sigma T :=
  let π₁ : L2Sigma T →L[ℝ] L2Interval T := WithLp.fstL 2 ℝ (L2Interval T) (L2Interval T)
  let π₂ : L2Sigma T →L[ℝ] L2Interval T := WithLp.sndL 2 ℝ (L2Interval T) (L2Interval T)
  let S := shiftDelayCLM hL hT
  (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).symm.toContinuousLinearMap
    ∘L (((1 / 2 : ℝ) • (π₁ + S.comp π₂)).prod ((1 / 2 : ℝ) • (S.comp π₁ + π₂)))

@[simp]
theorem dtSingleLayerOp_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst (dtSingleLayerOp hL hT w) =
      (1 / 2 : ℝ) • (WithLp.fst w + shiftDelayCLM hL hT (WithLp.snd w)) := by
  rfl

@[simp]
theorem dtSingleLayerOp_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd (dtSingleLayerOp hL hT w) =
      (1 / 2 : ℝ) • (shiftDelayCLM hL hT (WithLp.fst w) + WithLp.snd w) := by
  rfl

/-- Single-layer boundary integral operator `V : L^2(\Sigma) \to L^2(\Sigma)`, defined as
`V = \partial_t^{-1} (\partial_t V)`. -/
def singleLayerL2Op {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    L2Sigma T →L[ℝ] L2Sigma T :=
  (volterraSigma hT).comp (dtSingleLayerOp hL hT)

/-- Definitional expansion of `singleLayerL2Op`. -/
theorem singleLayerL2Op_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    singleLayerL2Op hL hT = (volterraSigma hT).comp (dtSingleLayerOp hL hT) := by
  rfl

@[simp]
theorem singleLayerL2Op_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst (singleLayerL2Op hL hT w) =
      volterraL2 hT (WithLp.fst (dtSingleLayerOp hL hT w)) := by
  rfl

@[simp]
theorem singleLayerL2Op_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd (singleLayerL2Op hL hT w) =
      volterraL2 hT (WithLp.snd (dtSingleLayerOp hL hT w)) := by
  rfl

/-- Commutation `\partial_t V \circ \partial_t^{-1} = V` on `L^2(\Sigma)` (`V \partial_t z =
\partial_t V z` for `z = \partial_t^{-1} w`). -/
theorem dtSingleLayerOp_comp_volterraSigma {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (dtSingleLayerOp hL hT).comp (volterraSigma hT) = singleLayerL2Op hL hT := by
  ext1 w; apply (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).injective
  ext1
  · simp only [WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.comp_apply,
      WithLp.ofLp_fst, dtSingleLayerOp_fst, volterraSigma_fst, volterraSigma_snd,
      singleLayerL2Op_fst, map_smul, map_add]
    exact congr_arg _ (congr_arg _ (DFunLike.congr_fun (shiftDelayCLM_comp_volterraL2 hL hT) _))
  · simp only [WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.comp_apply,
      WithLp.ofLp_snd, dtSingleLayerOp_snd, volterraSigma_fst, volterraSigma_snd,
      singleLayerL2Op_snd, map_smul, map_add]
    exact congr_arg _ (congr_arg (· + _)
      (DFunLike.congr_fun (shiftDelayCLM_comp_volterraL2 hL hT) _))

/-- Commutation `V \circ \partial_t^{-1} = \partial_t^{-1} \circ V` on `L^2(\Sigma)`. -/
theorem singleLayerL2Op_comp_volterraSigma {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (singleLayerL2Op hL hT).comp (volterraSigma hT) =
      (volterraSigma hT).comp (singleLayerL2Op hL hT) := by
  nth_rw 1 [singleLayerL2Op_def]
  rw [ContinuousLinearMap.comp_assoc, dtSingleLayerOp_comp_volterraSigma]

private lemma coeFn_half_volterra_add_shift {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u v : L2Interval T) :
    (((1 / 2 : ℝ) • (volterraL2 hT u + shiftDelayCLM hL hT (volterraL2 hT v)) :
        L2Interval T) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ (1 / 2) * (∫ s in (0 : ℝ)..max 0 t, (Set.Ioo 0 T).indicator u s) +
        (1 / 2) * (∫ s in (0 : ℝ)..max 0 (t - L), (Set.Ioo 0 T).indicator v s) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (volterraL2 hT u + shiftDelayCLM hL hT (volterraL2 hT v)),
    Lp.coeFn_add (volterraL2 hT u) (shiftDelayCLM hL hT (volterraL2 hT v)),
    coeFn_volterraL2 hT u, coeFn_shiftDelayCLM hL hT (volterraL2 hT v),
    ae_shift_of_ae_restrict hL (coeFn_volterraL2 hT v),
    ae_restrict_mem measurableSet_Ioo] with t hsm had hv1 hs2 hv2 ht_mem
  rw [hsm, Pi.smul_apply, smul_eq_mul, had, Pi.add_apply, hv1, hs2, max_eq_right ht_mem.1.le]
  have hint1 : ∫ s in (0 : ℝ)..t, (Set.Ioo 0 T).indicator u s = ∫ s in (0 : ℝ)..t, u s := by
    rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs.1, hs.2.trans ht_mem.2⟩) _
  rw [hint1]
  by_cases hLt : L < t
  · have htl : 0 < t - L := sub_pos.mpr hLt
    simp only [hLt, ↓reduceIte, hv2 hLt, max_eq_right htl.le]
    have hint2 : ∫ s in (0 : ℝ)..t - L, (Set.Ioo 0 T).indicator v s =
        ∫ s in (0 : ℝ)..t - L, v s := by
      rw [intervalIntegral.integral_of_le htl.le, intervalIntegral.integral_of_le htl.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs.1, by linarith [hs.2, ht_mem.2, hL]⟩) _
    rw [hint2]; ring
  · simp only [hLt, ↓reduceIte, max_eq_left (sub_nonpos.mpr (not_lt.mp hLt)),
      intervalIntegral.integral_same]
    ring

/-- Explicit boundary integral formula for `(V w)_0` on `(0, T)` matching `singleLayerPotential`
at `x = 0` (``). -/
theorem coeFn_singleLayerL2Op_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    ((WithLp.ofLp (singleLayerL2Op hL hT w)).1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ singleLayerPotential L T ((WithLp.ofLp w).1 : ℝ → ℝ)
        ((WithLp.ofLp w).2 : ℝ → ℝ) 0 t := by
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w
  have hw1 : (WithLp.ofLp (singleLayerL2Op hL hT w)).1 =
      (1 / 2 : ℝ) • (volterraL2 hT (WithLp.ofLp w).1 +
        shiftDelayCLM hL hT (volterraL2 hT (WithLp.ofLp w).2)) := by
    simpa only [ContinuousLinearMap.comp_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      dtSingleLayerOp_fst, volterraSigma_fst, volterraSigma_snd] using
      congr_arg WithLp.fst hw.symm
  rw [hw1]
  refine (coeFn_half_volterra_add_shift hL hT (WithLp.ofLp w).1 (WithLp.ofLp w).2).mono
    fun t ht ↦ ?_
  dsimp only
  rw [ht, singleLayerPotential_zero hL.le]

/-- Explicit boundary integral formula for `(V w)_L` on `(0, T)` matching `singleLayerPotential`
at `x = L` (``). -/
theorem coeFn_singleLayerL2Op_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    ((WithLp.ofLp (singleLayerL2Op hL hT w)).2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ singleLayerPotential L T ((WithLp.ofLp w).1 : ℝ → ℝ)
        ((WithLp.ofLp w).2 : ℝ → ℝ) L t := by
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w
  have hw2 : (WithLp.ofLp (singleLayerL2Op hL hT w)).2 =
      (1 / 2 : ℝ) • (volterraL2 hT (WithLp.ofLp w).2 +
        shiftDelayCLM hL hT (volterraL2 hT (WithLp.ofLp w).1)) := by
    have h := congr_arg WithLp.snd hw.symm
    simpa only [ContinuousLinearMap.comp_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      dtSingleLayerOp_snd, volterraSigma_fst, volterraSigma_snd, add_comm] using h
  rw [hw2]
  refine (coeFn_half_volterra_add_shift hL hT (WithLp.ofLp w).2 (WithLp.ofLp w).1).mono
    fun t ht ↦ ?_
  dsimp only
  rw [ht, singleLayerPotential_right hL.le]; ring

end CausalOperators

end Papers.arxiv_2106_01646
