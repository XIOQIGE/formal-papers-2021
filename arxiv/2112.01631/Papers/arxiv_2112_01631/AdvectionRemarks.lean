module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.AdvectionHigherOrder
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Benchmark Problem and Remarks on Semidiscrete Advection Schemes

Formalization of `main.tex` §4.1 benchmark (`lines 400–409`) and
§4 Remarks 4.1–4.3 (`lines 632–651, 837–870`, `arXiv:2112.01631v1`) in `Papers.arxiv_2112_01631`
under standard Lean axioms.

## Main declarations

* `advec1BenchmarkPhi`, `advec1BenchmarkBC`, `advec1BenchmarkExact`, `advec1BenchmarkExact_pde`,
  `advec1BenchmarkExact_ic`, `advec1BenchmarkExact_right_bc`,
  `erratum_advec1_benchmark_left_bc`: two-peak hyperbolic-secant benchmark solution and boundary
  placement erratum counterexample.
* `advec2_forward_stencils_det`, `advec2_forward_stencils_elim`,
  `advec2_centered_and_forward_stencils_same_g1`, `advec2_forward_first_stencil_isBigO`,
  `advec2_forward_second_stencil_isBigO`, `advec2_centered_second_rescaled_isBigO`,
  `advec2_forward_second_rescaled_isBigO`: Remark 1 alternative forward boundary stencils,
  linear independence, rescaled truncation errors, and identity of the resulting `g₁` closure.
* `IsAdvec1Forward2LowSol`, `advec1Forward2LowSDUTM`, `soln_advec_forward2_low_eq_sol`,
  `advec1Forward2SDUTM_sub_low`, `advec2_low_modified_bc_isBigO`,
  `erratum_advec2_low_modified_bc`: Remark 1 first-order forward Neumann boundary closure,
  lower-order SD-UTM integral formula, exact `h^2 / (4 c^2)` difference identity, continuum
  limit, and modified boundary equation erratum counterexample.
* `IsAdvec1BackwardSol`, `advecGridReflect`, `isAdvec1ForwardSol_advecGridReflect_iff`,
  `eq_advec1Backward_reflected_SDUTM`: Remark 2 reflection duality between backward-stencil
  discretization of `q_t = -c q_x` (`q_0 = u₀`) and forward-stencil discretization of
  `q_t = c q_x` (`q_{N+1} = v₀`).
* `advecCenteredDispersion`, `advecCenteredSymm`, `advecCenteredDispersion_advecCenteredSymm`,
  `neg_advecCenteredDispersion_re_eq`, `advecCenteredDispersion_uhp_growth`,
  `advecCenteredDispersion_lhp_growth`, `localRelation_advecCentered`,
  `globalRelation_advecCentered`, `IsAdvecCenteredIBVPSol`, `advecCentered_ibvp_nonunique`:
  Remark 3 centered dispersion relation, symmetry `ν₁(k) = -k - π / h`, bidirectional half-plane
  growth, global relation, and underdetermined non-uniqueness without right-boundary closure.

## Source correspondence
* `main.tex`:
  - `\eqref{advec1_numerical1_FI}` (§4.1, lines 400–409): `advec1BenchmarkPhi`,
    `advec1BenchmarkBC`, `advec1BenchmarkExact`, `erratum_advec1_benchmark_left_bc`.
  - Remark 1, `\eqref{advec1_neumann_bc_g3}`–`\eqref{advec1_neumann_bc_g4}` and
    `\eqref{soln_advec_forward2_low}` (lines 632–651): `advec2_forward_stencils_elim`,
    `advec2_centered_second_rescaled_isBigO`, `advec2_forward_second_rescaled_isBigO`,
    `IsAdvec1Forward2LowSol`, `advec1Forward2LowSDUTM`, `soln_advec_forward2_low_eq_sol`,
    `advec1Forward2SDUTM_sub_low`, `tendsto_advec2_low_ghost_correction_nhds`,
    `advec2_low_modified_bc_isBigO`, `erratum_advec2_low_modified_bc`.
  - Remark 2 (lines 837–839): `IsAdvec1BackwardSol`, `advecGridReflect`,
    `isAdvec1ForwardSol_advecGridReflect_iff`, `eq_advec1Backward_reflected_SDUTM`.
  - Remark 3, `\eqref{W_advec2_centered}`, `\eqref{advec2_prob}`, `\eqref{GR_advec2_centered}`
    (lines 841–870): `advecCenteredDispersion`, `advecCenteredSymm`,
    `neg_advecCenteredDispersion_re_eq`, `advecCenteredDispersion_uhp_growth`,
    `advecCenteredDispersion_lhp_growth`, `globalRelation_advecCentered`,
    `IsAdvecCenteredIBVPSol`, `advecCentered_ibvp_nonunique`.
## Formalization notes
* `main.tex` line 405 (`\eqref{advec1_numerical1_FI}`): the third line prints the boundary
  condition at the outflow endpoint `q(0, t) = v^{(0)}(t) = φ(1 + t)` instead of the inflow
  endpoint `q(1, t) = v^{(0)}(t) = φ(1 + t)` of `q_t = q_x` on `(0, 1)`; disproved for the
  exact traveling-wave continuation `q(x, t) = φ(x + t)` at both `t = 0` and `t = 1 > 0` by
  `erratum_advec1_benchmark_left_bc`.
* `main.tex` line 650 (Remark 1): from `(q_{N+2} - q_{N+1}) / h = v̇(t) / c`, Taylor expansion at
  `x = L` gives `p_x(L, t) = v̇(t) / c - (h / 2) p_{xx}(L, t) + O(h^2)`, whereas line 650 prints
  `p_x(L, t) = v̇(t) + (h / 2) p_{xx}(L, t)` (omitting `/ c` and flipping the sign of
  `(h / 2) p_{xx}(L, t)`); disproved on an exact quadratic profile satisfying the discrete
  stencil identically by `erratum_advec2_low_modified_bc`.
-/
public section
namespace Papers.arxiv_2112_01631
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Interval Nat Real

/-! ### 1. Two-Peak Hyperbolic-Secant Benchmark and Boundary-Placement Erratum -/
/-- Two-peak hyperbolic-secant initial profile
`φ(x) = (cosh (200 * (x - 0.925)))⁻¹ + (cosh (40 * (x - 0.425)))⁻¹`. -/
def advec1BenchmarkPhi (x : ℝ) : ℝ := (Real.cosh (200 * (x - 0.925)))⁻¹ + (Real.cosh (40 * (x -
    0.425)))⁻¹
/-- Definitional formula for `advec1BenchmarkPhi`. -/
theorem advec1BenchmarkPhi_def : advec1BenchmarkPhi = fun x : ℝ ↦ (Real.cosh (200 * (x -
    0.925)))⁻¹ + (Real.cosh (40 * (x - 0.425)))⁻¹ := by rfl
/-- Evaluation of `advec1BenchmarkPhi`. -/
@[simp, grind =] theorem advec1BenchmarkPhi_apply (x : ℝ) : advec1BenchmarkPhi x = (Real.cosh (200
    * (x - 0.925)))⁻¹ + (Real.cosh (40 * (x - 0.425)))⁻¹ := by rfl
/-- Continuation boundary datum `v^{(0)}(t) = φ(1 + t)`. -/
def advec1BenchmarkBC (t : ℝ) : ℝ := advec1BenchmarkPhi (1 + t)
/-- Definitional formula for `advec1BenchmarkBC`. -/
theorem advec1BenchmarkBC_def : advec1BenchmarkBC = fun t : ℝ ↦ advec1BenchmarkPhi (1 + t) := by
  rfl
/-- Evaluation of `advec1BenchmarkBC`. -/
@[simp, grind =] theorem advec1BenchmarkBC_apply (t : ℝ) : advec1BenchmarkBC t =
    advec1BenchmarkPhi (1 + t) := by rfl
/-- Exact traveling-wave benchmark solution `q(x, t) = φ(x + t)` for `q_t = q_x`. -/
def advec1BenchmarkExact (x t : ℝ) : ℝ := advec1BenchmarkPhi (x + t)
/-- Definitional formula for `advec1BenchmarkExact`. -/
theorem advec1BenchmarkExact_def : advec1BenchmarkExact = fun x t : ℝ ↦ advec1BenchmarkPhi (x + t)
    := by rfl
/-- Evaluation of `advec1BenchmarkExact`. -/
@[simp, grind =] theorem advec1BenchmarkExact_apply (x t : ℝ) : advec1BenchmarkExact x t =
    advec1BenchmarkPhi (x + t) := by rfl
private lemma hasDerivAt_advec1BenchmarkPhi (z : ℝ) : HasDerivAt advec1BenchmarkPhi (-(Real.sinh
    (200 * (z - 0.925)) * 200) / Real.cosh (200 * (z - 0.925)) ^ 2 + -(Real.sinh (40 * (z -
    0.425)) * 40) / Real.cosh (40 * (z - 0.425)) ^ 2) z := by
  rw [advec1BenchmarkPhi_def]
  have h1 : HasDerivAt (fun u : ℝ ↦ 200 * (u - 0.925)) 200 z := by
    simpa using ((hasDerivAt_id z).sub_const (0.925 : ℝ)).const_mul (200 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ 40 * (u - 0.425)) 40 z := by
    simpa using ((hasDerivAt_id z).sub_const (0.425 : ℝ)).const_mul (40 : ℝ)
  have hc1 := ((Real.hasDerivAt_cosh _).comp z h1).inv (Real.cosh_pos _).ne'
  have hc2 := ((Real.hasDerivAt_cosh _).comp z h2).inv (Real.cosh_pos _).ne'
  exact hc1.add hc2
/-- `advec1BenchmarkExact` is differentiable in both `t` and `x` and solves `q_t = q_x`
everywhere on `ℝ × ℝ`. -/
theorem advec1BenchmarkExact_pde (x t : ℝ) : DifferentiableAt ℝ (fun τ ↦ advec1BenchmarkExact x τ)
    t ∧ DifferentiableAt ℝ (fun ξ ↦ advec1BenchmarkExact ξ t) x ∧ deriv (fun τ ↦
    advec1BenchmarkExact x τ) t = deriv (fun ξ ↦ advec1BenchmarkExact ξ t) x := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, HasDerivAt advec1BenchmarkPhi d (x + t) := ⟨_,
    hasDerivAt_advec1BenchmarkPhi (x + t)⟩
  have hlin_t : HasDerivAt (fun τ ↦ x + τ) 1 t := by
    simpa using (hasDerivAt_id t).const_add x
  have hlin_x : HasDerivAt (fun ξ ↦ ξ + t) 1 x := by
    simpa using (hasDerivAt_id x).add_const t
  have ht : HasDerivAt (fun τ ↦ advec1BenchmarkExact x τ) (d * 1) t := by
    rw [advec1BenchmarkExact_def]; exact hd.comp t hlin_t
  have hx : HasDerivAt (fun ξ ↦ advec1BenchmarkExact ξ t) (d * 1) x := by
    rw [advec1BenchmarkExact_def]; exact hd.comp x hlin_x
  exact ⟨ht.differentiableAt, hx.differentiableAt, ht.deriv.trans hx.deriv.symm⟩
/-- `advec1BenchmarkExact` satisfies the initial condition `q(x, 0) = advec1BenchmarkPhi x`. -/
theorem advec1BenchmarkExact_ic (x : ℝ) :
    advec1BenchmarkExact x 0 = advec1BenchmarkPhi x := by simp
/-- `advec1BenchmarkExact` satisfies the right inflow boundary condition
`q(1, t) = advec1BenchmarkBC t` for all `t : ℝ`. -/
theorem advec1BenchmarkExact_right_bc (t : ℝ) :
    advec1BenchmarkExact 1 t = advec1BenchmarkBC t := by simp
/-- Counterexample refuting the left-endpoint placement `q(0, t) = v^{(0)}(t) = φ(1 + t)` for
the traveling-wave continuation `advec1BenchmarkExact`: the equality fails both at `t = 0` and on
the interior time domain `t > 0` (witnessed at `t = 1`). -/
theorem erratum_advec1_benchmark_left_bc : advec1BenchmarkExact 0 0 ≠ advec1BenchmarkBC 0 ∧
    advec1BenchmarkExact 0 1 ≠ advec1BenchmarkBC 1 := by
  refine ⟨?_, ?_⟩
  · simp only [advec1BenchmarkExact_apply, advec1BenchmarkBC_apply, advec1BenchmarkPhi_apply]
    norm_num
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hc17 : 2 * Real.cosh 15 < Real.cosh 17 := by
      have hem17 : 0 < Real.exp (-17) := Real.exp_pos (-17)
      have hem15 : Real.exp (-15) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hep15 : 1 < Real.exp 15 := Real.one_lt_exp_iff.mpr (by norm_num)
      have hexp17 : Real.exp 17 = Real.exp 2 * Real.exp 15 := by
        rw [← Real.exp_add]; congr 1; norm_num
      have hmul : 4 * Real.exp 15 < Real.exp 2 * Real.exp 15 := mul_lt_mul_of_pos_right he2
        (Real.exp_pos 15)
      rw [Real.cosh_eq, Real.cosh_eq, hexp17]
      linarith
    have hc185 : Real.cosh 17 < Real.cosh 185 :=
      Real.cosh_lt_cosh.mpr (by norm_num)
    have hpos15 : 0 < Real.cosh 15 := Real.cosh_pos 15
    have hpos23 : 0 < (Real.cosh 23)⁻¹ := inv_pos.mpr (Real.cosh_pos 23)
    have hi17 : (Real.cosh 17)⁻¹ < (2 * Real.cosh 15)⁻¹ :=
      inv_strictAnti₀ (by positivity) hc17
    have hi185 : (Real.cosh 185)⁻¹ < (2 * Real.cosh 15)⁻¹ :=
      inv_strictAnti₀ (by positivity) (hc17.trans hc185)
    have hhalf : (2 * Real.cosh 15)⁻¹ + (2 * Real.cosh 15)⁻¹ = (Real.cosh 15)⁻¹ := by
      field_simp [hpos15.ne']; ring
    linarith
  · simp only [advec1BenchmarkExact_apply, advec1BenchmarkBC_apply, advec1BenchmarkPhi_apply]
    norm_num
    have hi1 : (Real.cosh 215)⁻¹ < (Real.cosh 15)⁻¹ :=
      inv_strictAnti₀ (Real.cosh_pos 15) (Real.cosh_lt_cosh.mpr (by norm_num))
    have hi2 : (Real.cosh 63)⁻¹ < (Real.cosh 23)⁻¹ :=
      inv_strictAnti₀ (Real.cosh_pos 23) (Real.cosh_lt_cosh.mpr (by norm_num))
    linarith

/-! ### 2. Remark 1: Alternative Forward Boundary Stencils and Lower-Order Neumann Closure -/
/-- Nonzero determinant `1 / h^3 ≠ 0` of the `(g₁, g₂)` linear system formed by the second-order
forward first-derivative stencil and first-order forward second-derivative stencil. -/
theorem advec2_forward_stencils_det {h : ℂ} (hh : h ≠ 0) : (4 / (2 * h)) * (1 / h ^ 2) - (-1 / (2
    * h)) * (-2 / h ^ 2) = 1 / h ^ 3 ∧ (1 : ℂ) / h ^ 3 ≠ 0 := by
  refine ⟨by field_simp [hh]; ring, one_div_ne_zero (pow_ne_zero 3 hh)⟩
/-- Algebraic elimination of `g₁` and `g₂` from the forward first- and second-derivative boundary
stencils `(-3 g₀ + 4 g₁ - g₂) / (2 h) = dV / c` and `(g₀ - 2 g₁ + g₂) / h^2 = ddV / c^2`. -/
theorem advec2_forward_stencils_elim {h c g₀ g₁ g₂ dV ddV : ℂ} (hh : h ≠ 0) (hc : c ≠ 0) (h1 : (-3
    * g₀ + 4 * g₁ - g₂) / (2 * h) = dV / c) (h2 : (g₀ - 2 * g₁ + g₂) / h ^ 2 = ddV / c ^ 2) : g₁ =
    g₀ + (h / c) * dV + (h ^ 2 / (2 * c ^ 2)) * ddV ∧ g₂ = g₀ + (2 * h / c) * dV + (2 * h ^ 2 / c
    ^ 2) * ddV := by
  have h1' : -3 * g₀ + 4 * g₁ - g₂ = (2 * h / c) * dV := by
    have := congrArg (· * (2 * h)) h1; field_simp [hh, hc] at this ⊢; linear_combination this
  have h2' : g₀ - 2 * g₁ + g₂ = (h ^ 2 / c ^ 2) * ddV := by
    have := congrArg (· * h ^ 2) h2; field_simp [hh, hc] at this ⊢; linear_combination this
  exact ⟨by linear_combination (h1' + h2') / 2, by linear_combination h1' + 2 * h2'⟩
/-- The centered stencil pair and the one-sided forward stencil pair yield the exact same ghost
expression for `g₁`. -/
theorem advec2_centered_and_forward_stencils_same_g1 {h c g₀ g₁_cent g_m1 g₁_fwd g₂ dV ddV : ℂ}
    (hh : h ≠ 0) (hc : c ≠ 0) (hc1 : (g₁_cent - g_m1) / (2 * h) = dV / c) (hc2 : (g₁_cent - 2 * g₀
    + g_m1) / h ^ 2 = ddV / c ^ 2) (hf1 : (-3 * g₀ + 4 * g₁_fwd - g₂) / (2 * h) = dV / c) (hf2 :
    (g₀ - 2 * g₁_fwd + g₂) / h ^ 2 = ddV / c ^ 2) : g₁_cent = g₁_fwd :=
    (advec2_centered_stencils_elim hh hc hc1 hc2).1.trans (advec2_forward_stencils_elim hh hc hf1
    hf2).1.symm
/-- Closing the right boundary via the forward stencil pair yields an `IsAdvec1Forward2Sol` and
therefore the identical SD-UTM representation `advec1Forward2SDUTM`. -/
theorem soln_advec_forward2_of_forward_stencils {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {N : ℕ} {phi :
    ℤ → ℂ} {v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (0
    : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ) * (-3 * q n t + 4 * q (n + 1) t -
    q (n + 2) t) / (2 * (meshStep L N : ℂ))) t) (hic : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n 0 =
    phi n) (hbc0 : ∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) (hf1 : ∀ t ∈ Icc (0 : ℝ) T, (-3
    * q ((N : ℤ) + 1) t + 4 * q ((N : ℤ) + 2) t - q ((N : ℤ) + 3) t) / (2 * (meshStep L N : ℂ)) =
    dv₀ t / (c : ℂ)) (hf2 : ∀ t ∈ Icc (0 : ℝ) T, (q ((N : ℤ) + 1) t - 2 * q ((N : ℤ) + 2) t + q
    ((N : ℤ) + 3) t) / (meshStep L N : ℂ) ^ 2 = ddv₀ t / (c : ℂ) ^ 2) (hv₀ : IntervalIntegrable v₀
    volume 0 T) (hdv₀ : IntervalIntegrable dv₀ volume 0 T) (hddv₀ : IntervalIntegrable ddv₀ volume
    0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : q n T = advec1Forward2SDUTM c L N phi v₀
    dv₀ ddv₀ n T := by
  refine soln_advec_forward2_eq_sol hc.le hL hT (isAdvec1Forward2Sol_def _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨hode, hic, hbc0, fun t ht ↦ ?_⟩) hv₀ hdv₀ hddv₀ hn
  have hh' : (meshStep L N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_ne_zero hL.ne' N)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have h1 := hf1 t ht; have h2 := hf2 t ht; rw [hbc0 t ht] at h1 h2
  exact (advec2_forward_stencils_elim hh' hc' h1 h2).1
/-- Second-order `O(h^2)` accuracy of the forward first-derivative boundary stencil
`(-3 p(x) + 4 p(x + h) - p(x + 2 h)) / (2 h)`. -/
theorem advec2_forward_first_stencil_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) : (fun h : ℝ
    ↦ (-3 * p x + 4 * p (x + h) - p (x + 2 * h)) / (2 * (h : ℂ)) - deriv p x) =O[𝓝[≠] (0 : ℝ)]
    (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 2) (b := x + 2)).bddAbove_image
    ((hp.continuous_iteratedDeriv 3 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (x - 2) (x + 2), ‖iteratedDeriv 3 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨3 * M, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb1 := norm_sub_taylor_sum_le (n := 2) hp x (r := 2) hM' (t := h) (by linarith)
  have hb2 := norm_sub_taylor_sum_le (n := 2) hp x (r := 2) hM' (t := 2 * h)
    (by rw [abs_mul, abs_of_pos two_pos]; linarith)
  let R1 := p (x + h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p x
  let R2 := p (x + 2 * h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * (2 * h) ^ k : ℝ) : ℂ) *
    iteratedDeriv k p x
  have hlin : (-3 * p x + 4 * p (x + h) - p (x + 2 * h)) / (2 * (h : ℂ)) - deriv p x =
      (2 * (h : ℂ))⁻¹ * (4 * R1 - R2) := by
    dsimp only [R1, R2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero,
      pow_one, Nat.cast_one, Nat.cast_ofNat]; push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hR1 : ‖R1‖ ≤ M * |h| ^ 3 / 2 := by simpa [R1] using hb1
  have hR2 : ‖R2‖ ≤ 4 * M * |h| ^ 3 := by
    calc ‖R2‖ ≤ M * |2 * h| ^ 3 / (2 ! : ℝ) := hb2
      _ = 4 * M * |h| ^ 3 := by rw [abs_mul, abs_of_pos two_pos]; norm_num; ring
  have htri : ‖4 * R1 - R2‖ ≤ 4 * ‖R1‖ + ‖R2‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_ofNat])
  calc (2 * |h|)⁻¹ * ‖4 * R1 - R2‖
      ≤ (2 * |h|)⁻¹ * (4 * (M * |h| ^ 3 / 2) + 4 * M * |h| ^ 3) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hR2)) (by positivity)
    _ = 3 * M * |h| ^ 2 := by field_simp [habs_pos.ne']; ring
/-- First-order `O(h)` accuracy of the forward second-derivative boundary stencil
`(p(x) - 2 p(x + h) + p(x + 2 h)) / h^2`. -/
theorem advec2_forward_second_stencil_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) : (fun h :
    ℝ ↦ (p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x) =O[𝓝[≠] (0 :
    ℝ)] (fun h : ℝ ↦ h) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 2) (b := x + 2)).bddAbove_image
    ((hp.continuous_iteratedDeriv 3 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (x - 2) (x + 2), ‖iteratedDeriv 3 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨5 * M, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb1 := norm_sub_taylor_sum_le (n := 2) hp x (r := 2) hM' (t := h) (by linarith)
  have hb2 := norm_sub_taylor_sum_le (n := 2) hp x (r := 2) hM' (t := 2 * h)
    (by rw [abs_mul, abs_of_pos two_pos]; linarith)
  let R1 := p (x + h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p x
  let R2 := p (x + 2 * h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * (2 * h) ^ k : ℝ) : ℂ) *
    iteratedDeriv k p x
  have hlin : (p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x =
      ((h : ℂ) ^ 2)⁻¹ * (R2 - 2 * R1) := by
    dsimp only [R1, R2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero,
      pow_one, Nat.cast_one, Nat.cast_ofNat]; push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_eq_abs]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hR1 : ‖R1‖ ≤ M * |h| ^ 3 / 2 := by simpa [R1] using hb1
  have hR2 : ‖R2‖ ≤ 4 * M * |h| ^ 3 := by
    calc ‖R2‖ ≤ M * |2 * h| ^ 3 / (2 ! : ℝ) := hb2
      _ = 4 * M * |h| ^ 3 := by rw [abs_mul, abs_of_pos two_pos]; norm_num; ring
  have htri : ‖R2 - 2 * R1‖ ≤ ‖R2‖ + 2 * ‖R1‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_ofNat])
  calc (|h| ^ 2)⁻¹ * ‖R2 - 2 * R1‖
      ≤ (|h| ^ 2)⁻¹ * (4 * M * |h| ^ 3 + 2 * (M * |h| ^ 3 / 2)) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hR2
          (mul_le_mul_of_nonneg_left hR1 (by norm_num)))) (by positivity)
    _ = 5 * M * |h| := by field_simp [habs_pos.ne']; ring
/-- Rescaled `O(h^3)` truncation bound `(p(x + h) - 2 p(x) + p(x - h)) / h = h p''(x) + O(h^3)`
for the `g₁ / h` contribution of the centered second-derivative stencil. -/
theorem advec2_centered_second_rescaled_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 4 p) : (fun h
    : ℝ ↦ (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) - (h : ℂ) * iteratedDeriv 2 p x) =O[𝓝[≠] (0
    : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (advec2_centered_second_stencil_isBigO x hp)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hh0
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh0
  rw [show (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) - (h : ℂ) * iteratedDeriv 2 p x =
    (h : ℂ) * ((p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x) by
      field_simp [hh'], norm_mul, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [Real.norm_eq_abs, abs_pow] at hh
  calc |h| * ‖(p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x‖
      ≤ |h| * (C * |h| ^ 2) := mul_le_mul_of_nonneg_left hh (abs_nonneg h)
    _ = C * |h| ^ 3 := by ring
/-- Rescaled `O(h^2)` truncation bound `(p(x) - 2 p(x + h) + p(x + 2 h)) / h = h p''(x) + O(h^2)`
for the `g₁ / h` contribution of the forward second-derivative stencil. -/
theorem advec2_forward_second_rescaled_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) : (fun h :
    ℝ ↦ (p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) - (h : ℂ) * iteratedDeriv 2 p x) =O[𝓝[≠]
    (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (advec2_forward_second_stencil_isBigO x hp)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hh0
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh0
  rw [show (p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) - (h : ℂ) * iteratedDeriv 2 p x =
    (h : ℂ) * ((p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x) by
      field_simp [hh'], norm_mul, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [Real.norm_eq_abs] at hh
  calc |h| * ‖(p x - 2 * p (x + h) + p (x + 2 * h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x‖
      ≤ |h| * (C * |h|) := mul_le_mul_of_nonneg_left hh (abs_nonneg h)
    _ = C * |h| ^ 2 := by ring
/-- Solution predicate for the second-order interior forward stencil closed at `x = L` by the
first-order forward Neumann stencil `(q_{N+2} - q_{N+1}) / h = dv₀ / c`, i.e.,
`q_{N+2}(t) = v₀(t) + (h / c) dv₀(t)`. -/
def IsAdvec1Forward2LowSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ →
    ℂ) : Prop := (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ)
    * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (h : ℂ))) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ)
    (N : ℤ), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧ (∀ t ∈ Icc (0 : ℝ)
    T, q ((N : ℤ) + 2) t = v₀ t + ((h : ℂ) / (c : ℂ)) * dv₀ t)
/-- Definitional equivalence for `IsAdvec1Forward2LowSol`. -/
theorem isAdvec1Forward2LowSol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) (T : ℝ) (q : ℤ
    → ℝ → ℂ) : IsAdvec1Forward2LowSol c h N phi v₀ dv₀ T q ↔ (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀
    t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) /
    (2 * (h : ℂ))) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 : ℝ) T,
    q ((N : ℤ) + 1) t = v₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 2) t = v₀ t + ((h : ℂ) / (c :
    ℂ)) * dv₀ t) := by rfl
/-- `IsAdvec1Forward2LowSol` is equivalent to `IsAdvec1Forward2Sol` with vanishing `ddv₀`. -/
theorem isAdvec1Forward2LowSol_iff (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) (T : ℝ) (q : ℤ
    → ℝ → ℂ) : IsAdvec1Forward2LowSol c h N phi v₀ dv₀ T q ↔ IsAdvec1Forward2Sol c h N phi v₀ dv₀
    0 T q := by
  simp [isAdvec1Forward2LowSol_def, isAdvec1Forward2Sol_def]
/-- SD-UTM integral formula for the second-order interior stencil closed by the first-order
forward Neumann boundary stencil. -/
def advec1Forward2LowSDUTM (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
  let h : ℝ := meshStep L N
  let W := advec2Dispersion c h
  (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n : ℂ)
    * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
  ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ)
    * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I * (k :
    ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T - ((h : ℂ) / (2 * (c : ℂ))) *
    timeTransform dv₀ (W (k : ℂ)) 0 T))
/-- Definitional formula for `advec1Forward2LowSDUTM`. -/
theorem advec1Forward2LowSDUTM_def (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) :
    advec1Forward2LowSDUTM c L N phi v₀ dv₀ = fun (n : ℤ) (T : ℝ) ↦
      let h : ℝ := meshStep L N
      let W := advec2Dispersion c h
      (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
        ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I
        * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T -
            ((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T)) := by rfl
/-- Evaluation of `advec1Forward2LowSDUTM`. -/
@[simp, grind =] theorem advec1Forward2LowSDUTM_apply (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ
    → ℂ) (n : ℤ) (T : ℝ) : advec1Forward2LowSDUTM c L N phi v₀ dv₀ n T =
      let h : ℝ := meshStep L N
      let W := advec2Dispersion c h
      (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
        ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I
        * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T -
            ((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T)) := by rfl
/-- `advec1Forward2LowSDUTM` coincides with `advec1Forward2SDUTM` specialized to `ddv₀ = 0`. -/
theorem advec1Forward2LowSDUTM_eq_zero_ddv₀ (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ : ℝ → ℂ) (n :
    ℤ) (T : ℝ) : advec1Forward2LowSDUTM c L N phi v₀ dv₀ n T = advec1Forward2SDUTM c L N phi v₀
    dv₀ 0 n T := by
  let h := meshStep L N; let W := advec2Dispersion c h
  have hW := differentiable_advec2Dispersion c h
  have ht0 := (differentiable_timeTransform_comp (v := v₀) (t₀ := 0) (T := T) hW).continuous.comp
    continuous_ofReal
  have ht1 := (differentiable_timeTransform_comp (v := dv₀) (t₀ := 0) (T := T) hW).continuous.comp
    continuous_ofReal
  have h0 (k : ℝ) : timeTransform (0 : ℝ → ℂ) (W (k : ℂ)) 0 T = 0 := by simp [timeTransform_apply]
  let p1 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((3 - exp (I * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T)
  let p2 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T)
  have hc1 : Continuous p1 := by dsimp only [p1]; fun_prop
  have hc2 : Continuous p2 := by dsimp only [p2]; fun_prop
  rw [advec1Forward2LowSDUTM_apply, advec1Forward2SDUTM_apply]; dsimp only
  simp_rw [show ∀ k : ℝ, timeTransform (0 : ℝ → ℂ) (advec2Dispersion c (meshStep L N) (k : ℂ)) 0 T
    = 0 from h0, mul_zero, add_zero]
  have hpt (k : ℝ) : exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((3 - exp (I * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T - ((h
    : ℂ) / (2 * (c : ℂ))) *
          timeTransform dv₀ (W (k : ℂ)) 0 T) = p1 k - p2 k := by dsimp only [p1, p2]; ring
  dsimp only [h, W] at hpt
  rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_sub
    (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  dsimp only [p1, p2, h, W]; ring
/-- Any `IsAdvec1Forward2LowSol` equals `advec1Forward2LowSDUTM` on `[0, N]`. -/
theorem soln_advec_forward2_low_eq_sol {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ}
    {v₀ dv₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1Forward2LowSol c (meshStep
    L N) N phi v₀ dv₀ T q) (hv₀ : IntervalIntegrable v₀ volume 0 T) (hdv₀ : IntervalIntegrable dv₀
    volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : q n T = advec1Forward2LowSDUTM c L
    N phi v₀ dv₀ n T := by
  rw [advec1Forward2LowSDUTM_eq_zero_ddv₀ c L N phi v₀ dv₀ n T]
  exact soln_advec_forward2_eq_sol hc hL hT ((isAdvec1Forward2LowSol_iff _ _ _ _ _ _ _ _).mp hq)
    hv₀ hdv₀ (intervalIntegrable_const (c := (0 : ℂ))) hn
/-- Exact difference between `advec1Forward2SDUTM` and `advec1Forward2LowSDUTM`: they differ
solely by the `h^2 ddv₀ / (4 c^2)` boundary integral. -/
theorem advec1Forward2SDUTM_sub_low (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ)
    (T : ℝ) : advec1Forward2SDUTM c L N phi v₀ dv₀ ddv₀ n T - advec1Forward2LowSDUTM c L N phi v₀
    dv₀ n T = -((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ k : ℝ in (-(Real.pi / meshStep L N))..(Real.pi
    / meshStep L N), exp (I * (k : ℂ) * ((n : ℂ) * (meshStep L N : ℂ) - (L : ℂ) + (meshStep L N :
    ℂ))) * exp (-advec2Dispersion c (meshStep L N) (k : ℂ) * (T : ℂ)) * (((meshStep L N : ℂ) ^ 2 /
    (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (advec2Dispersion c (meshStep L N) (k : ℂ)) 0 T) := by
  let h := meshStep L N; let W := advec2Dispersion c h
  have hW := differentiable_advec2Dispersion c h
  have ht1 := (differentiable_timeTransform_comp (v := dv₀) (t₀ := 0) (T := T) hW).continuous.comp
    continuous_ofReal
  have ht2 := (differentiable_timeTransform_comp (v := ddv₀) (t₀ := 0) (T := T)
    hW).continuous.comp continuous_ofReal
  rw [advec1Forward2LowSDUTM_eq_zero_ddv₀ c L N phi v₀ dv₀ n T, advec1Forward2SDUTM_apply,
    advec1Forward2SDUTM_apply]; dsimp only
  simp_rw [show ∀ k : ℝ, timeTransform (0 : ℝ → ℂ) (advec2Dispersion c (meshStep L N) (k : ℂ)) 0 T
    = 0 from fun _ ↦ by simp [timeTransform_apply], mul_zero, add_zero]
  let q1 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T)
  let q2 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T)
  have hc1 : Continuous q1 := by dsimp only [q1]; fun_prop
  have hc2 : Continuous q2 := by dsimp only [q2]; fun_prop
  have hpt (k : ℝ) : exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 /
    (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T) =
      q1 k + q2 k := by dsimp only [q1, q2]; ring
  dsimp only [h, W] at hpt
  rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_add
    (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  dsimp only [q1, q2, h, W]; ring
/-- Vanishing of the lower-order Neumann boundary correction `(h / (2 c)) dV` as `h → 0`. -/
theorem tendsto_advec2_low_ghost_correction_nhds (c : ℝ) (dV : ℂ) : Tendsto (fun h : ℝ ↦ ((h : ℂ)
    / (2 * (c : ℂ))) * dV) (𝓝 (0 : ℝ)) (𝓝 0) := by
  simpa using (tendsto_advec2_ghost_correction_nhds c dV 0)
/-- Modified boundary relation for the first-order forward Neumann stencil:
`(p(L + h) - p(L)) / h = p'(L) + (h / 2) p''(L) + O(h^2)`, so equating the stencil to `v̇ / c`
yields `p'(L) = v̇ / c - (h / 2) p''(L) + O(h^2)`. -/
theorem advec2_low_modified_bc_isBigO (L : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) : (fun h : ℝ ↦ (p
    (L + h) - p L) / (h : ℂ) - (deriv p L + ((h / 2 : ℝ) : ℂ) * iteratedDeriv 2 p L)) =O[𝓝[≠] (0 :
    ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := L - 1) (b := L + 1)).bddAbove_image
    ((hp.continuous_iteratedDeriv 3 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (L - 1) (L + 1), ‖iteratedDeriv 3 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb := norm_sub_taylor_sum_le (n := 2) hp L (r := 1) hM' (t := h) habs
  let R := p (L + h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p L
  have hlin : (p (L + h) - p L) / (h : ℂ) -
      (deriv p L + ((h / 2 : ℝ) : ℂ) * iteratedDeriv 2 p L) = (h : ℂ)⁻¹ * R := by
    dsimp only [R]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero,
      pow_one, Nat.cast_one, Nat.cast_ofNat]; push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hR : ‖R‖ ≤ M * |h| ^ 3 / 2 := by simpa [R] using hb
  calc |h|⁻¹ * ‖R‖ ≤ |h|⁻¹ * (M * |h| ^ 3 / 2) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = M / 2 * |h| ^ 2 := by field_simp [habs_pos.ne']
/-- Counterexample refuting the printed modified boundary equation
`p_x(L, t) = v̇(t) + (h / 2) p_{xx}(L, t)` for any `h > 0`: at `c = 2`, `L = 1`, `v = 1`, `dv = 4`,
the smooth quadratic profile `p(x) = x^2 - h x + h` satisfies `p(L) = v` and the exact forward
Neumann stencil `(p(L + h) - p(L)) / h = dv / c` with zero remainder, satisfies the repaired
relation `p'(L) = dv / c - (h / 2) p''(L)`, and violates both `dv + (h / 2) p''(L)` and
`dv / c + (h / 2) p''(L)`. -/
theorem erratum_advec2_low_modified_bc {h : ℝ} (hh : 0 < h) :
    let c : ℝ := 2; let L : ℝ := 1; let v : ℝ := 1; let dv : ℝ := 4
    let p : ℝ → ℝ := fun x ↦ x ^ 2 - h * x + h
    p L = v ∧
    (p (L + h) - p L) / h = dv / c ∧
    deriv p L = dv / c - (h / 2) * iteratedDeriv 2 p L ∧
    deriv p L ≠ dv + (h / 2) * iteratedDeriv 2 p L ∧
    deriv p L ≠ dv / c + (h / 2) * iteratedDeriv 2 p L := by
  intro c L v dv p
  have hd1 : ∀ x : ℝ, HasDerivAt p (2 * x - h) x := fun x ↦ by
    simpa [p] using (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul h)).add_const h
  have hderiv_eq : deriv p = fun x ↦ 2 * x - h := funext fun x ↦ (hd1 x).deriv
  have hd2 : HasDerivAt (deriv p) 2 L := by
    rw [hderiv_eq]; simpa using ((hasDerivAt_id L).const_mul (2 : ℝ)).sub_const h
  have hit2 : iteratedDeriv 2 p L = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2.deriv
  have hp1 : deriv p L = 2 - h := by rw [hderiv_eq]; norm_num [L]
  refine ⟨by norm_num [p, L, v], by dsimp [p, L, dv, c]; field_simp [hh.ne']; ring, ?_, ?_, ?_⟩ <;>
    rw [hp1, hit2] <;> dsimp [dv, c] <;> linarith

/-! ### 3. Remark 2: Backward-Advection Reflection Duality on the Finite Interval -/
/-- Backward-stencil semidiscretization solution predicate for `q_t = -c q_x` (`c > 0`) on
`[1, N + 1] × [0, T]` with left inflow Dirichlet boundary condition `q_0(t) = u₀(t)`. -/
def IsAdvec1BackwardSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (u₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) :
    Prop := (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (q n) (-(c :
    ℂ) * (q n t - q (n - 1) t) / (h : ℂ)) t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), q n 0 =
    phi n) ∧ (∀ t ∈ uIcc (0 : ℝ) T, q 0 t = u₀ t)
/-- Definitional equivalence for `IsAdvec1BackwardSol`. -/
theorem isAdvec1BackwardSol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (u₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ →
    ℂ) : IsAdvec1BackwardSol c h N phi u₀ T q ↔ (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), ∀ t ∈
    uIcc (0 : ℝ) T, HasDerivAt (q n) (-(c : ℂ) * (q n t - q (n - 1) t) / (h : ℂ)) t) ∧ (∀ n ∈
    Finset.Icc (1 : ℤ) ((N : ℤ) + 1), q n 0 = phi n) ∧ (∀ t ∈ uIcc (0 : ℝ) T, q 0 t = u₀ t)
    := by rfl
/-- Spatial grid reflection `n ↦ N + 1 - n` interchanging `[0, N]` with `[1, N + 1]` and node
`N + 1` with node `0`. -/
def advecGridReflect {α : Type*} (N : ℕ) (f : ℤ → α) (n : ℤ) : α := f ((N : ℤ) + 1 - n)
/-- Definitional formula for `advecGridReflect`. -/
theorem advecGridReflect_def {α : Type*} (N : ℕ) (f : ℤ → α) : advecGridReflect N f = fun n : ℤ ↦
    f ((N : ℤ) + 1 - n) := by rfl
/-- Evaluation of `advecGridReflect`. -/
@[simp, grind =] theorem advecGridReflect_apply {α : Type*} (N : ℕ) (f : ℤ → α) (n : ℤ) :
    advecGridReflect N f n = f ((N : ℤ) + 1 - n) := by rfl
/-- `advecGridReflect N` is an involution on grid functions. -/
theorem advecGridReflect_involutive {α : Type*} (N : ℕ) (f : ℤ → α) (n : ℤ) :
    advecGridReflect N (advecGridReflect N f) n = f n := by
  simp only [advecGridReflect_apply]; congr 1; omega
/-- Exact reflection equivalence between the forward-stencil IBVP for `q_t = c q_x` (`q_{N+1} = u₀`)
and the backward-stencil IBVP for `q_t = -c q_x` (`q_0 = u₀`). -/
theorem isAdvec1ForwardSol_advecGridReflect_iff (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (u₀ : ℝ → ℂ) (T :
    ℝ) (q : ℤ → ℝ → ℂ) : IsAdvec1ForwardSol c h N (advecGridReflect N phi) u₀ T (fun n ↦
    advecGridReflect N q n) ↔ IsAdvec1BackwardSol c h N phi u₀ T q := by
  rw [isAdvec1ForwardSol_def, isAdvec1BackwardSol_def]
  simp only [advecGridReflect_apply]
  refine ⟨fun ⟨hode, hic, hbc⟩ ↦ ⟨fun m hm t ht ↦ ?_, fun m hm ↦ ?_, fun t ht ↦ ?_⟩, fun ⟨hode,
    hic, hbc⟩ ↦ ⟨fun n hn t ht ↦ ?_, fun n hn ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hm' := Finset.mem_Icc.mp hm
    have h1 := hode ((N : ℤ) + 1 - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t ht
    rw [show (N : ℤ) + 1 - ((N : ℤ) + 1 - m) = m by omega,
      show (N : ℤ) + 1 - ((N : ℤ) + 1 - m + 1) = m - 1 by omega] at h1
    exact h1.congr_deriv (by ring)
  · have hm' := Finset.mem_Icc.mp hm
    simpa [show (N : ℤ) + 1 - ((N : ℤ) + 1 - m) = m by omega] using
      hic ((N : ℤ) + 1 - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa using hbc t ht
  · have hn' := Finset.mem_Icc.mp hn
    have h1 := hode ((N : ℤ) + 1 - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t ht
    rw [show (N : ℤ) + 1 - n - 1 = (N : ℤ) + 1 - (n + 1) by omega] at h1
    exact h1.congr_deriv (by ring)
  · have hn' := Finset.mem_Icc.mp hn
    exact hic ((N : ℤ) + 1 - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa using hbc t ht
/-- SD-UTM solution representation for `IsAdvec1BackwardSol` obtained via grid reflection from
`advec1ForwardSDUTM`. -/
theorem eq_advec1Backward_reflected_SDUTM {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {phi : ℤ →
    ℂ} {u₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1BackwardSol c (meshStep L
    N) N phi u₀ T q) (hu₀ : IntervalIntegrable u₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (1 : ℤ)
    ((N : ℤ) + 1)) : q n T = advec1ForwardSDUTM c L N (advecGridReflect N phi) u₀ ((N : ℤ) + 1 -
    n) T := by
  have hfwd := (isAdvec1ForwardSol_advecGridReflect_iff c (meshStep L N) N phi u₀ T q).mpr hq
  have hn' := Finset.mem_Icc.mp hn
  have hm : (N : ℤ) + 1 - n ∈ Finset.Icc (0 : ℤ) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have heq := eq_advec1ForwardSDUTM hc hL hT hfwd hu₀ hm
  simpa [advecGridReflect_apply, show (N : ℤ) + 1 - ((N : ℤ) + 1 - n) = n by omega] using heq

/-! ### 4. Remark 3: Centered Discretization, Bidirectional Growth, and Non-Uniqueness -/
/-- Centered-advection dispersion relation
`W(k) = c (exp (I * k * h) - exp (-I * k * h)) / (2 * h)`. -/
def advecCenteredDispersion (c h : ℝ) (k : ℂ) : ℂ := (c : ℂ) * (exp (I * k * (h : ℂ)) - exp (-I *
    k * (h : ℂ))) / (2 * (h : ℂ))
/-- Definitional formula for `advecCenteredDispersion`. -/
theorem advecCenteredDispersion_def (c h : ℝ) : advecCenteredDispersion c h = fun k : ℂ ↦ (c : ℂ)
    * (exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) / (2 * (h : ℂ)) := by rfl
/-- Evaluation of `advecCenteredDispersion`. -/
@[simp, grind =] theorem advecCenteredDispersion_apply (c h : ℝ) (k : ℂ) : advecCenteredDispersion
    c h k = (c : ℂ) * (exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) / (2 * (h : ℂ)) := by rfl
/-- Trigonometric form `advecCenteredDispersion c h k = -c * sin (k * h) / (I * h)`. -/
theorem advecCenteredDispersion_eq_sin (c : ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    advecCenteredDispersion c h k = -(c : ℂ) * Complex.sin (k * (h : ℂ)) / (I * (h : ℂ)) := by
  have hh' := ofReal_ne_zero.mpr hh
  rw [advecCenteredDispersion_apply, Complex.sin,
    show -(k * (h : ℂ)) * I = -I * k * (h : ℂ) by ring,
    show k * (h : ℂ) * I = I * k * (h : ℂ) by ring]
  field_simp [hh', I_ne_zero]; ring
/-- `advecCenteredDispersion` is entire in `k`. -/
@[fun_prop] theorem differentiable_advecCenteredDispersion (c h : ℝ) : Differentiable ℂ
    (advecCenteredDispersion c h) := by
  rw [advecCenteredDispersion_def]; fun_prop
/-- Nontrivial centered spectral symmetry `ν₁(k) = -k - π / h`. -/
def advecCenteredSymm (h : ℝ) (k : ℂ) : ℂ := -k - (Real.pi : ℂ) / (h : ℂ)
/-- Definitional formula for `advecCenteredSymm`. -/
theorem advecCenteredSymm_def (h : ℝ) : advecCenteredSymm h = fun k : ℂ ↦ -k - (Real.pi : ℂ) / (h
    : ℂ) := by rfl
/-- Evaluation of `advecCenteredSymm`. -/
@[simp, grind =] theorem advecCenteredSymm_apply (h : ℝ) (k : ℂ) : advecCenteredSymm h k = -k -
    (Real.pi : ℂ) / (h : ℂ) := by rfl
/-- `advecCenteredSymm h` is an involution on `ℂ`. -/
theorem advecCenteredSymm_involutive (h : ℝ) (k : ℂ) : advecCenteredSymm h
    (advecCenteredSymm h k) = k := by
  simp only [advecCenteredSymm_apply]; ring
/-- Invariance of `advecCenteredDispersion` under `advecCenteredSymm`. -/
theorem advecCenteredDispersion_advecCenteredSymm (c : ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    advecCenteredDispersion c h (advecCenteredSymm h k) = advecCenteredDispersion c h k := by
  have hh' := ofReal_ne_zero.mpr hh
  have he1 : exp (I * advecCenteredSymm h k * (h : ℂ)) = -exp (-I * k * (h : ℂ)) := by
    rw [advecCenteredSymm_apply, show I * (-k - (Real.pi : ℂ) / (h : ℂ)) * (h : ℂ) =
      -I * k * (h : ℂ) + (-((Real.pi : ℂ) * I)) by field_simp [hh']; ring, exp_add, exp_neg,
      exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have he2 : exp (-I * advecCenteredSymm h k * (h : ℂ)) = -exp (I * k * (h : ℂ)) := by
    rw [advecCenteredSymm_apply, show -I * (-k - (Real.pi : ℂ) / (h : ℂ)) * (h : ℂ) =
      I * k * (h : ℂ) + (Real.pi : ℂ) * I by field_simp [hh']; ring, exp_add, exp_pi_mul_I,
      mul_neg, mul_one]
  rw [advecCenteredDispersion_apply, advecCenteredDispersion_apply, he1, he2]; ring
/-- Real-part formula `Re(-W(x + y i)) = (c / h) cos(x h) sinh(y h)` governing the boundedness and
exponential-growth sectors of `exp (-W(k) * T)` in the complex `k`-plane. -/
theorem neg_advecCenteredDispersion_re_eq (c h x y : ℝ) : (-advecCenteredDispersion c h ((x : ℂ) +
    (y : ℂ) * I)).re = (c / h) * Real.cos (x * h) * Real.sinh (y * h) := by
  rw [advecCenteredDispersion_apply,
    show I * ((x : ℂ) + (y : ℂ) * I) * (h : ℂ) = ((-y * h : ℝ) : ℂ) + ((x * h : ℝ) : ℂ) * I by
      push_cast; linear_combination (y : ℂ) * (h : ℂ) * I_sq,
    show -I * ((x : ℂ) + (y : ℂ) * I) * (h : ℂ) = ((y * h : ℝ) : ℂ) + ((-x * h : ℝ) : ℂ) * I by
      push_cast; linear_combination -(y : ℂ) * (h : ℂ) * I_sq,
    show -((c : ℂ) * (exp (((-y * h : ℝ) : ℂ) + ((x * h : ℝ) : ℂ) * I) - exp (((y * h : ℝ) : ℂ) +
      ((-x * h : ℝ) : ℂ) * I)) / (2 * (h : ℂ))) = ((-c / (2 * h) : ℝ) : ℂ) * (exp (((-y * h : ℝ) :
      ℂ) + ((x * h : ℝ) : ℂ) * I) -
        exp (((y * h : ℝ) : ℂ) + ((-x * h : ℝ) : ℂ) * I)) by push_cast; ring,
    re_ofReal_mul]
  simp only [sub_re, exp_re, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, show -x * h = -(x * h) by ring, Real.cos_neg,
    Real.sinh_eq]
  ring_nf
/-- Exact characterization of the shaded boundedness sectors `Re(-W(x + y i)) ≤ 0` for `0 < c`
and `0 < h`. -/
theorem neg_advecCenteredDispersion_re_nonpos_iff {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (x y : ℝ) :
    (-advecCenteredDispersion c h ((x : ℂ) + (y : ℂ) * I)).re ≤ 0 ↔ Real.cos (x * h) * Real.sinh
    (y * h) ≤ 0 := by
  rw [neg_advecCenteredDispersion_re_eq]
  have hch : 0 < c / h := div_pos hc hh
  constructor <;> intro H <;> nlinarith
/-- Exponential growth in the upper half-plane `{Im k > 0}`: along `Re k = 0`, `Im k = y > 0`,
`0 < (-advecCenteredDispersion c h (y * I)).re`. -/
theorem advecCenteredDispersion_uhp_growth {c h y : ℝ} (hc : 0 < c) (hh : 0 < h) (hy : 0 < y) : (0
    : ℝ) < ((y : ℂ) * I).im ∧ 0 < (-advecCenteredDispersion c h ((y : ℂ) * I)).re := by
  refine ⟨by simp [hy], ?_⟩
  rw [show ((y : ℂ) * I) = ((0 : ℝ) : ℂ) + (y : ℂ) * I by simp, neg_advecCenteredDispersion_re_eq,
    zero_mul, Real.cos_zero, mul_one]
  exact mul_pos (div_pos hc hh) (Real.sinh_pos_iff.mpr (mul_pos hy hh))
/-- Exponential growth in the lower half-plane `{Im k < 0}`: along `Re k = π / h`, `Im k = y < 0`,
`0 < (-advecCenteredDispersion c h (π / h + y * I)).re`. -/
theorem advecCenteredDispersion_lhp_growth {c h y : ℝ} (hc : 0 < c) (hh : 0 < h) (hy : y < 0) :
    (((Real.pi / h : ℝ) : ℂ) + (y : ℂ) * I).im < 0 ∧ 0 < (-advecCenteredDispersion c h (((Real.pi
    / h : ℝ) : ℂ) + (y : ℂ) * I)).re := by
  refine ⟨by simp [hy], ?_⟩
  rw [neg_advecCenteredDispersion_re_eq, div_mul_cancel₀ _ hh.ne', Real.cos_pi]
  have hsh : Real.sinh (y * h) < 0 := by
    have := Real.sinh_pos_iff.mpr (mul_pos (neg_pos.mpr hy) hh)
    rwa [neg_mul, Real.sinh_neg, neg_pos] at this
  have hpos : 0 < (c / h) * (-Real.sinh (y * h)) := mul_pos (div_pos hc hh) (neg_pos.mpr hsh)
  linarith
/-- Local divergence relation for the centered semidiscretization
`q̇_n = -c (q_{n+1} - q_{n-1}) / (2 h)`. -/
theorem localRelation_advecCentered {c h : ℝ} (hh : h ≠ 0) (k : ℂ) {n : ℤ} {q : ℤ → ℝ → ℂ} {τ : ℝ}
    (hq : HasDerivAt (q n) (-(c : ℂ) * (q (n + 1) τ - q (n - 1) τ) / (2 * (h : ℂ))) τ) :
    HasDerivAt (fun t : ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) * exp (advecCenteredDispersion c h k
    * (t : ℂ)) * q n t) (exp (advecCenteredDispersion c h k * (τ : ℂ)) * shiftOp (fun m ↦ -((c :
    ℂ) / (2 * (h : ℂ))) * (exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m τ + exp (-I * k * (m :
    ℂ) * (h : ℂ)) * q (m - 1) τ)) n) τ := by
  refine hasDerivAt_exp_mul_shift hq ?_; have hh' := ofReal_ne_zero.mpr hh
  rw [shiftOp_apply, advecCenteredDispersion_apply,
    show ((n + 1 - 1 : ℤ) : ℂ) = (n : ℂ) by push_cast; ring,
    show n + 1 - 1 = n by omega,
    show -I * k * ((n + 1 : ℤ) : ℂ) * (h : ℂ) =
      -I * k * (n : ℂ) * (h : ℂ) + (-I * k * (h : ℂ)) by push_cast; ring,
    show -I * k * ((n - 1 : ℤ) : ℂ) * (h : ℂ) =
      -I * k * (n : ℂ) * (h : ℂ) + I * k * (h : ℂ) by push_cast; ring, exp_add, exp_add]
  field_simp [hh']; ring
/-- Global relation for the centered semidiscretization of `q_t = -c q_x` on `1 ≤ n ≤ N + 1`,
exhibiting simultaneous dependence on the three unknown boundary transforms `f₁`, `g₀`, `g₁`. -/
theorem globalRelation_advecCentered {c L : ℝ} (hL : L ≠ 0) {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ →
    ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n)
    (-(c : ℂ) * (q (n + 1) t - q (n - 1) t) / (2 * (meshStep L N : ℂ))) t) (hq0 :
    IntervalIntegrable (q 0) volume 0 T) (hqN2 : IntervalIntegrable (q ((N : ℤ) + 2)) volume 0 T)
    (k : ℂ) :
    let h := meshStep L N; let W := advecCenteredDispersion c h k
    exp (W * (T : ℂ)) * sdFourier h 1 ((N : ℤ) + 1) (fun n ↦ q n T) k - sdFourier h 1 ((N : ℤ) +
      1) (fun n ↦ q n 0) k - (c : ℂ) * ((exp (-I * k * (h : ℂ)) * leftTimeTransform 0 q W T +
      leftTimeTransform 1 q W T - exp (-I * k * (L : ℂ)) * (exp (-I * k * (h : ℂ)) *
      rightTimeTransform N 0 q W T +
          rightTimeTransform N 1 q W T)) / 2) = 0 := by
  intro h W
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_ne_zero hL N)
  have hq_int : ∀ m ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 2), IntervalIntegrable (q m) volume 0 T := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    by_cases hm0 : m = 0
    · exact hm0 ▸ hq0
    · by_cases hmN2 : m = (N : ℤ) + 2
      · exact hmN2 ▸ hqN2
      · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT]
        exact fun t ht ↦
          (hode m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t ht).continuousAt.continuousWithinAt
  let B (τ : ℝ) (m : ℤ) : ℂ := -((c : ℂ) / (2 * (h : ℂ))) * (exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h
    : ℂ)) * q m τ + exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) τ)
  have hgr := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 1)
    (b := (N : ℤ) + 1) (by omega)
    (fun n hn τ hτ ↦ localRelation_advecCentered (meshStep_ne_zero hL N) k (hode n hn τ
      (uIcc_of_le hT ▸ hτ)))
    (fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      have h1 := hq_int m (Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩)
      have h2 := hq_int (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact ((h1.const_mul _).add (h2.const_mul _)).const_mul _)
  have hcW : Continuous fun τ : ℝ ↦ exp (W * (τ : ℂ)) := by fun_prop
  have h1_eq : (h : ℂ) * timeTransform (fun τ ↦ B τ 1) W 0 T = -((c : ℂ) / 2) * (exp (-I * k * (h
    : ℂ)) * leftTimeTransform 0 q W T +
        leftTimeTransform 1 q W T) := by
    have hf0 := hq0.continuousOn_mul hcW.continuousOn
    have hf1 := (hq_int 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).continuousOn_mul
      hcW.continuousOn
    have hpt (τ : ℝ) : (h : ℂ) * (exp (W * (τ : ℂ)) * B τ 1) = -((c : ℂ) / 2) * (exp (-I * k * (h
      : ℂ)) * (exp (W * (τ : ℂ)) * q 0 τ) +
          (exp (W * (τ : ℂ)) * q 1 τ)) := by
      dsimp only [B]; rw [show (1 - 1 : ℤ) = 0 by omega]; push_cast
      simp only [mul_zero, zero_mul, exp_zero, one_mul, mul_one]; field_simp [hh']; ring
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun τ _ ↦ hpt τ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf0.const_mul _) hf1, intervalIntegral.integral_const_mul]
    simp only [leftTimeTransform_apply]
  have hN_eq : (h : ℂ) * timeTransform (fun τ ↦ B τ ((N : ℤ) + 1 + 1)) W 0 T = -((c : ℂ) / 2) *
    (exp (-I * k * (L : ℂ)) * (exp (-I * k * (h : ℂ)) * rightTimeTransform N 0 q W T +
          rightTimeTransform N 1 q W T)) := by
    have hg0 := (hq_int ((N : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).continuousOn_mul
      hcW.continuousOn
    have hg1 := hqN2.continuousOn_mul hcW.continuousOn
    have hL_id := intCast_add_one_mul_ofReal_meshStep L N
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hL_id
    have he1 : exp (-I * k * (((N : ℤ) + 1 + 1 - 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) := by
      congr 1; dsimp only [h]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linear_combination -I * k * hL_id
    have he2 : exp (-I * k * (((N : ℤ) + 1 + 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (-I * k * (h : ℂ)) := by
      rw [← exp_add]; congr 1; dsimp only [h]
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      linear_combination -I * k * hL_id
    have hpt (τ : ℝ) : (h : ℂ) * (exp (W * (τ : ℂ)) * B τ ((N : ℤ) + 1 + 1)) = -((c : ℂ) / 2) *
      exp (-I * k * (L : ℂ)) * (exp (-I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q ((N : ℤ) + 1) τ) +
            (exp (W * (τ : ℂ)) * q ((N : ℤ) + 2) τ)) := by
      dsimp only [B]; rw [he1, he2, show (N : ℤ) + 1 + 1 - 1 = (N : ℤ) + 1 by omega,
        show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by omega]; field_simp [hh']; ring
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun τ _ ↦ hpt τ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hg0.const_mul _) hg1, intervalIntegral.integral_const_mul]
    simp only [rightTimeTransform_apply, add_zero,
      show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by omega]; ring
  rw [mul_sub, hN_eq, h1_eq] at hgr; linear_combination hgr
/-- Centered-stencil IBVP predicate for `q_t = -c q_x` on `1 ≤ n ≤ N + 1` with initial condition
`phi` and left Dirichlet boundary condition `q_0(t) = u₀(t)` (and no right-boundary closure). -/
def IsAdvecCenteredIBVPSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (u₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) :
    Prop := (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) (-(c :
    ℂ) * (q (n + 1) t - q (n - 1) t) / (2 * (h : ℂ))) t) ∧ (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) +
    1), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t)
/-- Definitional equivalence for `IsAdvecCenteredIBVPSol`. -/
theorem isAdvecCenteredIBVPSol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (u₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ
    → ℂ) : IsAdvecCenteredIBVPSol c h N phi u₀ T q ↔ (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), ∀ t
    ∈ Icc (0 : ℝ) T, HasDerivAt (q n) (-(c : ℂ) * (q (n + 1) t - q (n - 1) t) / (2 * (h : ℂ))) t)
    ∧ (∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀
    t) := by rfl
private def advecCenteredNullPoly (α : ℝ) (N : ℕ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.X ^ (N + 2)
  | m + 2 => advecCenteredNullPoly α N m + Polynomial.C α * Polynomial.derivative
    (advecCenteredNullPoly α N (m + 1))
private lemma advecCenteredNullPoly_coeff_eq_zero (α : ℝ) (N : ℕ) : ∀ m j : ℕ, m + j < N + 2 →
    (advecCenteredNullPoly α N m).coeff j = 0
  | 0, j, _ => by simp [advecCenteredNullPoly]
  | 1, j, hlt => by
      simp only [advecCenteredNullPoly, Polynomial.coeff_X_pow]
      exact ite_eq_right_iff.mpr (by omega)
  | m + 2, j, hlt => by
      simp only [advecCenteredNullPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative]
      rw [advecCenteredNullPoly_coeff_eq_zero α N m j (by omega),
        advecCenteredNullPoly_coeff_eq_zero α N (m + 1) (j + 1) (by omega), zero_mul, mul_zero,
        add_zero]
private lemma advecCenteredNullPoly_coeff_nonneg {α : ℝ} (hα : 0 ≤ α) (N : ℕ) : ∀ m j : ℕ, 0 ≤
    (advecCenteredNullPoly α N m).coeff j
  | 0, j => by simp [advecCenteredNullPoly]
  | 1, j => by simp only [advecCenteredNullPoly, Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  | m + 2, j => by
      simp only [advecCenteredNullPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative]
      have ih1 := advecCenteredNullPoly_coeff_nonneg hα N m j
      have ih2 := advecCenteredNullPoly_coeff_nonneg hα N (m + 1) (j + 1)
      positivity
private lemma advecCenteredNullPoly_lead_pos {α : ℝ} (hα : 0 < α) (N : ℕ) : ∀ m : ℕ, m ≤ N → 0 <
    (advecCenteredNullPoly α N (m + 1)).coeff (N + 2 - m)
  | 0, _ => by simp [advecCenteredNullPoly]
  | m + 1, hm => by
      simp only [advecCenteredNullPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative]
      have hnn := advecCenteredNullPoly_coeff_nonneg hα.le N m (N + 2 - (m + 1))
      have hidx : N + 2 - (m + 1) + 1 = N + 2 - m := by omega
      rw [hidx]
      have ih := advecCenteredNullPoly_lead_pos hα N m (by omega)
      have hdeg : (0 : ℝ) < ((N + 2 - (m + 1) : ℕ) : ℝ) + 1 := by positivity
      exact add_pos_of_nonneg_of_pos hnn (mul_pos hα (mul_pos ih hdeg))
/-- Underdetermined non-uniqueness of the centered-stencil IBVP without right-boundary closure:
for any `0 < c`, `0 < h`, `N : ℕ`, and `0 < T`, there exist two smooth solutions `q₁, q₂` of
`IsAdvecCenteredIBVPSol c h N 0 0 T` (driven by distinct unprescribed ghost trajectories `q_{N+2}`)
such that `q₁ (N + 1) T ≠ q₂ (N + 1) T`; consequently, no closed formula depending only on
`(phi, u₀)` can represent all solutions of the centered-discretized IBVP. -/
theorem advecCentered_ibvp_nonunique {c h T : ℝ} (hc : 0 < c) (hh : 0 < h) (N : ℕ) (hT : 0 < T) :
    ∃ q₁ q₂ : ℤ → ℝ → ℂ, IsAdvecCenteredIBVPSol c h N 0 0 T q₁ ∧ IsAdvecCenteredIBVPSol c h N 0 0
    T q₂ ∧ q₁ ((N : ℤ) + 1) T ≠ q₂ ((N : ℤ) + 1) T := by
  let α : ℝ := 2 * h / c
  have hα : 0 < α := div_pos (by positivity) hc
  let P := advecCenteredNullPoly α N
  let q₂ : ℤ → ℝ → ℂ := fun n t ↦ if 0 ≤ n then (-1 : ℂ) ^ n.toNat * (((P n.toNat).eval t : ℝ) :
    ℂ) else 0
  refine ⟨0, q₂, ?_, ?_, ?_⟩
  · rw [isAdvecCenteredIBVPSol_def]
    exact ⟨fun n _ t _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rw [isAdvecCenteredIBVPSol_def]
    refine ⟨fun n hn t _ ↦ ?_, fun n hn ↦ ?_, fun t _ ↦ ?_⟩
    · have hn' := Finset.mem_Icc.mp hn
      let k : ℕ := (n - 1).toNat
      have hk0 : (n - 1).toNat = k := rfl
      have hk1 : n.toNat = k + 1 := by omega
      have hk2 : (n + 1).toNat = k + 2 := by omega
      have hfn : q₂ n = fun τ : ℝ ↦ (-1 : ℂ) ^ (k + 1) * (((P (k + 1)).eval τ : ℝ) : ℂ) := by
        funext τ; dsimp only [q₂]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega) h', hk1]
      rw [hfn]
      have hdR : HasDerivAt (fun τ : ℝ ↦ (P (k + 1)).eval τ) ((Polynomial.derivative (P (k +
        1))).eval t) t := (P (k + 1)).hasDerivAt t
      have hdC : HasDerivAt (fun τ : ℝ ↦ (-1 : ℂ) ^ (k + 1) * (((P (k + 1)).eval τ : ℝ) : ℂ)) ((-1
        : ℂ) ^ (k + 1) * (((Polynomial.derivative (P (k + 1))).eval t : ℝ) : ℂ)) t :=
        (hdR.ofReal_comp).const_mul ((-1 : ℂ) ^ (k + 1))
      refine hdC.congr_deriv ?_
      dsimp only [q₂]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : 0 ≤ n + 1) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : 0 ≤ n - 1) h', hk0, hk2]
      have hrec : (P (k + 2)).eval t =
          (P k).eval t + α * (Polynomial.derivative (P (k + 1))).eval t := by
        simp [P, advecCenteredNullPoly]
      rw [hrec]; push_cast
      have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
      have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
      dsimp only [α]; push_cast; rw [pow_add, pow_add]; norm_num; field_simp [hc', hh']; ring
    · have hn' := Finset.mem_Icc.mp hn
      dsimp only [q₂, Pi.zero_apply]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega) h', ← Polynomial.coeff_zero_eq_eval_zero,
        advecCenteredNullPoly_coeff_eq_zero α N n.toNat 0 (by omega), ofReal_zero, mul_zero]
    · simp [q₂, P, advecCenteredNullPoly]
  · intro heq
    have hval : q₂ ((N : ℤ) + 1) T = 0 := heq.symm
    dsimp only [q₂] at hval
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : 0 ≤ (N : ℤ) + 1) h',
      show ((N : ℤ) + 1).toNat = N + 1 by omega] at hval
    have h1ne : (-1 : ℂ) ^ (N + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hev0 : (P (N + 1)).eval T = 0 := ofReal_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left
      h1ne)
    have hlead : 0 < (P (N + 1)).coeff 2 := by
      simpa [show N + 2 - N = 2 by omega] using advecCenteredNullPoly_lead_pos hα N N le_rfl
    have hmem : 2 ∈ (P (N + 1)).support := Polynomial.mem_support_iff.mpr hlead.ne'
    have hpos : 0 < (P (N + 1)).eval T := by
      rw [Polynomial.eval_eq_sum]
      exact lt_of_lt_of_le (mul_pos hlead (pow_pos hT 2)) (Finset.single_le_sum (fun i _ ↦
        mul_nonneg (advecCenteredNullPoly_coeff_nonneg hα.le N (N + 1) i) (pow_nonneg hT.le i))
        hmem)
    linarith

end
end Papers.arxiv_2112_01631
end
