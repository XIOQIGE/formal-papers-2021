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

public import Papers.arxiv_2112_01631.HeatNeumann

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Modified Neumann Boundary Conditions and Continuous Benchmark Solution

Formalization of the modified boundary equations, sign-reversal erratum counterexample, and exact
continuous Neumann heat benchmark initial-boundary value problem in §5.2.1 of Cisneros–Deconinck
(`arXiv:2112.01631v1`).

## Main declarations

* `heatNeumann_left_modified_bc`, `heatNeumann_right_modified_bc`,
  `heatNeumann_left_modified_bc_transposed`, `heatNeumann_right_modified_bc_transposed`:
  third-order Taylor expansion of the first-order Neumann boundary stencils proving
  `(p(0) - p(-h)) / h = p_x(0) - (h/2) p_{xx}(0) + O(h^2)` and
  `(p(L + h) - p(L)) / h = p_x(L) + (h/2) p_{xx}(L) + O(h^2)` along with the transposed forms
  `p_x(0) = u₁(h) + (h/2) p_{xx}(0) + O(h^2)` and `p_x(L) = v₁(h) - (h/2) p_{xx}(L) + O(h^2)`.
* `erratum_heatNeumann_modified_bc_signs`: smooth heat-equation counterexample `p(x, t) = x^2 + 2t`
  on `[0, L]` (`L > 0`, `h > 0`) witnessing that the displayed formulas with `- (h/2) p_{xx}(0, t)`
  and `+ (h/2) p_{xx}(L, t)` have nonvanishing `O(h)` residuals `2h` and `-2h` (failing to be
  `O(h^2)` as `h → 0`), whereas the transposed signs hold identically.
* `heatNeumannBenchmarkPhi`, `heatNeumannBenchmarkCoeff`, `heatNeumannBenchmarkSol`,
  `heatNeumannBenchmarkSol_pde`, `heatNeumannBenchmarkSol_bc`, `heatNeumannBenchmarkSol_ic`:
  exact continuous Fourier cosine series solution of the inhomogeneous Neumann benchmark problem
  on `[0, 1]` and verification of the heat PDE `q_t = q_{xx}`, boundary conditions `q_x(0, t) = 12`
  and `q_x(1, t) = 30π - 8`, and pointwise initial condition `q(x, 0) = φ(x)` on `[0, 1]`.

## Source correspondence

* `main.tex:1259–1262` (`\eqref{heat_N_stencils}`) and `main.tex:1362–1366`:
  `heatNeumann_left_modified_bc`, `heatNeumann_right_modified_bc`,
  `heatNeumann_left_modified_bc_transposed`, `heatNeumann_right_modified_bc_transposed`.
* `main.tex:1364` (sign-reversal erratum on displayed modified boundary conditions):
  `erratum_heatNeumann_modified_bc_signs`.
* `main.tex:1348–1361` (`\eqref{heat_N_numerical1_FI}`, where the displayed boundary labels write
  `u^{(0)}, v^{(0)}` for the Neumann flux data `u^{(1)}, v^{(1)}`):
  `heatNeumannBenchmarkPhi`, `heatNeumannBenchmarkCoeff`, `heatNeumannBenchmarkSol`,
  `heatNeumannBenchmarkSol_pde`, `heatNeumannBenchmarkSol_bc`, `heatNeumannBenchmarkSol_ic`.

Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### 1. Modified Neumann Boundary Conditions and Sign-Erratum Counterexample -/

section ModifiedBoundaryConditions

private lemma neumann_taylor_shift_isLittleO {k : ℕ} {p : ℝ → ℂ} (hp : ContDiff ℝ k p)
    (x s : ℝ) : (fun h : ℝ ↦ p (x + s * h) - taylorWithinEval p k univ x (x + s * h)) =o[𝓝 0]
      fun h : ℝ ↦ h ^ k :=
  ((taylor_isLittleO_univ (x₀ := x) (n := k) hp).comp_tendsto (by simpa only [mul_zero, add_zero]
    using (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ ↦ x + s * h) 0))).trans_isBigO
    (Asymptotics.isBigO_iff.mpr ⟨|s| ^ k, Eventually.of_forall fun h ↦ by
      simp only [Function.comp_apply, add_sub_cancel_left, norm_pow, Real.norm_eq_abs, abs_mul,
        abs_pow, mul_pow]; rfl⟩)

private lemma div_id_isBigO_sq {F : ℝ → ℂ} (hF : F =O[𝓝 0] fun h : ℝ ↦ h ^ 3) :
    (fun h : ℝ ↦ F h / (h : ℂ)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2 := by
  obtain ⟨c, hc⟩ := hF.bound
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hle hh
  simp only [norm_div, norm_pow, norm_real, Real.norm_eq_abs] at hle ⊢
  rw [div_le_iff₀ (abs_pos.mpr hh)]
  exact hle.trans_eq (by ring)

private lemma taylorWithinEval_three_eval {p : ℝ → ℂ} (x s h : ℝ) :
    taylorWithinEval p 3 univ x (x + s * h) = p x + ((s * h : ℝ) : ℂ) * deriv p x +
      (((s * h) ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 2 p x +
      (((s * h) ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 3 p x := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_univ, add_sub_cancel_left, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, inv_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one, real_smul]
  push_cast; ring

/-- Left Neumann stencil modified equation:
`(p(0) - p(-h)) / h = p_x(0) - (h/2) p_{xx}(0) + O(h^2)` for `C^3` profiles `p`. -/
theorem heatNeumann_left_modified_bc {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) :
    (fun h : ℝ ↦ (p 0 - p (-h)) / (h : ℂ) -
        (deriv p 0 - ((h : ℂ) / 2) * iteratedDeriv 2 p 0)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 := by
  let F (h : ℝ) : ℂ := p 0 - p (-h) -
    ((h : ℂ) * deriv p 0 - ((h : ℂ) ^ 2 / 2) * iteratedDeriv 2 p 0)
  have hpow3 : (fun h : ℝ ↦ ((-(h ^ 3) / 6 : ℝ) : ℂ) * iteratedDeriv 3 p 0) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 3 :=
    Asymptotics.isBigO_iff.mpr ⟨|(-1 / 6 : ℝ)| * ‖iteratedDeriv 3 p 0‖, Eventually.of_forall fun h ↦
      by simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_pow, abs_div, abs_neg,
        abs_pow]; exact le_of_eq (by ring)⟩
  have hF : F =O[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
    refine (((neumann_taylor_shift_isLittleO hp 0 (-1)).isBigO.add hpow3).neg_left).congr_left
      fun h ↦ ?_
    have ht := taylorWithinEval_three_eval (p := p) 0 (-1) h
    dsimp only [F]; rw [ht, show (0 : ℝ) + -1 * h = -h by ring]; push_cast; ring
  exact (div_id_isBigO_sq hF).congr' (eventually_nhdsWithin_of_forall fun h hh ↦ by
    dsimp only [F]; field_simp [ofReal_ne_zero.mpr hh]) EventuallyEq.rfl

/-- Right Neumann stencil modified equation:
`(p(L + h) - p L) / h = p_x(L) + (h/2) p_{xx}(L) + O(h^2)` for `C^3` profiles `p`. -/
theorem heatNeumann_right_modified_bc {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) (L : ℝ) :
    (fun h : ℝ ↦ (p (L + h) - p L) / (h : ℂ) -
        (deriv p L + ((h : ℂ) / 2) * iteratedDeriv 2 p L)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 := by
  let F (h : ℝ) : ℂ := p (L + h) - p L -
    ((h : ℂ) * deriv p L + ((h : ℂ) ^ 2 / 2) * iteratedDeriv 2 p L)
  have hpow3 : (fun h : ℝ ↦ ((h ^ 3 / 6 : ℝ) : ℂ) * iteratedDeriv 3 p L) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 3 :=
    Asymptotics.isBigO_iff.mpr ⟨|(1 / 6 : ℝ)| * ‖iteratedDeriv 3 p L‖, Eventually.of_forall fun h ↦
      by simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_pow, abs_div,
        abs_pow]; exact le_of_eq (by ring)⟩
  have hF : F =O[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
    refine ((neumann_taylor_shift_isLittleO hp L 1).isBigO.add hpow3).congr_left fun h ↦ ?_
    have ht := taylorWithinEval_three_eval (p := p) L 1 h
    dsimp only [F]; rw [ht, show L + 1 * h = L + h by ring]; push_cast; ring
  exact (div_id_isBigO_sq hF).congr' (eventually_nhdsWithin_of_forall fun h hh ↦ by
    dsimp only [F]; field_simp [ofReal_ne_zero.mpr hh]) EventuallyEq.rfl

/-- Transposed left Neumann modified boundary condition: when `u₁ h = (p 0 - p (-h)) / h` for
`h ≠ 0`, `p_x(0) = u₁(h) + (h / 2) p_{xx}(0) + O(h^2)` for `C^3` profiles `p`. -/
theorem heatNeumann_left_modified_bc_transposed {p u₁ : ℝ → ℂ} (hp : ContDiff ℝ 3 p)
    (hu₁ : ∀ h : ℝ, h ≠ 0 → (p 0 - p (-h)) / (h : ℂ) = u₁ h) :
    (fun h : ℝ ↦ deriv p 0 - (u₁ h + ((h : ℂ) / 2) * iteratedDeriv 2 p 0)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 :=
  (heatNeumann_left_modified_bc hp).neg_left.congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ by dsimp only; rw [hu₁ h hh]; ring) EventuallyEq.rfl

/-- Transposed right Neumann modified boundary condition: when `v₁ h = (p (L + h) - p L) / h`
for `h ≠ 0`, `p_x(L) = v₁(h) - (h / 2) p_{xx}(L) + O(h^2)` for `C^3` profiles `p`. -/
theorem heatNeumann_right_modified_bc_transposed {p v₁ : ℝ → ℂ} (hp : ContDiff ℝ 3 p) (L : ℝ)
    (hv₁ : ∀ h : ℝ, h ≠ 0 → (p (L + h) - p L) / (h : ℂ) = v₁ h) :
    (fun h : ℝ ↦ deriv p L - (v₁ h - ((h : ℂ) / 2) * iteratedDeriv 2 p L)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 :=
  (heatNeumann_right_modified_bc hp L).neg_left.congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ by dsimp only; rw [hv₁ h hh]; ring) EventuallyEq.rfl

private lemma const_mul_id_not_isBigO_sq {a : ℝ} (ha : a ≠ 0) :
    ¬ ((fun h : ℝ ↦ a * h) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2) := fun hO ↦ by
  obtain ⟨c, hc⟩ := hO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨ε, hε, hbd⟩ := hc
  let h₀ : ℝ := min (ε / 2) (|a| / (2 * (|c| + 1)))
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hε) (div_pos (abs_pos.mpr ha) (by positivity))
  have h1 := hbd (y := h₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)) hh₀_pos.ne'
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hh₀_pos] at h1
  have h2 : |a| ≤ c * h₀ := le_of_mul_le_mul_right (h1.trans_eq (by ring)) hh₀_pos
  have h3 : c * h₀ ≤ (|c| + 1) * h₀ :=
    mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by linarith)) hh₀_pos.le
  have h4 : (|c| + 1) * h₀ ≤ |a| / 2 := by
    have hm : h₀ ≤ |a| / (2 * (|c| + 1)) := min_le_right _ _
    have hpos : 0 < |c| + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left hm hpos.le).trans_eq (by field_simp [hpos.ne'])
  linarith [abs_pos.mpr ha]

/-- Smooth heat-equation counterexample `p(x, t) = x^2 + 2 t` on `[0, L]` (`L > 0`, `h > 0`)
witnessing that the displayed modified boundary conditions with `- (h / 2) p_{xx}(0, t)` and
`+ (h / 2) p_{xx}(L, t)` have nonvanishing `O(h)` residuals `2 h` and `-2 h` (and hence fail to be
`O(h^2)` as `h → 0`), whereas the transposed signs `+ (h / 2) p_{xx}(0, t)` and
`- (h / 2) p_{xx}(L, t)` hold identically. -/
theorem erratum_heatNeumann_modified_bc_signs {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (t : ℝ) :
    let p : ℝ → ℝ → ℝ := fun x τ ↦ x ^ 2 + 2 * τ
    let u₁ : ℝ → ℝ := fun δ ↦ (p 0 t - p (-δ) t) / δ
    let v₁ : ℝ → ℝ := fun δ ↦ (p (L + δ) t - p L t) / δ
    (∀ x ∈ Icc (0 : ℝ) L, deriv (fun τ ↦ p x τ) t = iteratedDeriv 2 (fun ξ ↦ p ξ t) x) ∧
    0 < deriv (fun ξ ↦ p ξ t) L ∧
    u₁ h = -h ∧
    v₁ h = 2 * L + h ∧
    deriv (fun ξ ↦ p ξ t) 0 - (u₁ h - (h / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) 0) = 2 * h ∧
    2 * h ≠ 0 ∧
    deriv (fun ξ ↦ p ξ t) L - (v₁ h + (h / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) L) = -(2 * h) ∧
    -(2 * h) ≠ 0 ∧
    ¬ ((fun δ : ℝ ↦ deriv (fun ξ ↦ p ξ t) 0 -
        (u₁ δ - (δ / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) 0)) =O[𝓝[≠] 0]
      fun δ : ℝ ↦ δ ^ 2) ∧
    ¬ ((fun δ : ℝ ↦ deriv (fun ξ ↦ p ξ t) L -
        (v₁ δ + (δ / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) L)) =O[𝓝[≠] 0]
      fun δ : ℝ ↦ δ ^ 2) ∧
    u₁ h + (h / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) 0 = deriv (fun ξ ↦ p ξ t) 0 ∧
    v₁ h - (h / 2) * iteratedDeriv 2 (fun ξ ↦ p ξ t) L = deriv (fun ξ ↦ p ξ t) L := by
  intro p u₁ v₁
  have hp_t (x : ℝ) : deriv (fun τ ↦ p x τ) t = 2 :=
    (((hasDerivAt_id' t).const_mul 2).const_add (x ^ 2)).congr_deriv (by ring) |>.deriv
  have hp_x (x : ℝ) : deriv (fun ξ ↦ p ξ t) x = 2 * x :=
    (((hasDerivAt_pow 2 x).add_const (2 * t)).congr_deriv (by ring)).deriv
  have hp_xx (x : ℝ) : iteratedDeriv 2 (fun ξ ↦ p ξ t) x = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hp_x]
    exact ((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring) |>.deriv
  have hu₁_val {δ : ℝ} (hδ : δ ≠ 0) : u₁ δ = -δ := by
    dsimp only [u₁, p]; field_simp [hδ]; ring
  have hv₁_val {δ : ℝ} (hδ : δ ≠ 0) : v₁ δ = 2 * L + δ := by
    dsimp only [v₁, p]; field_simp [hδ]; ring
  refine ⟨fun x _ ↦ by rw [hp_t x, hp_xx x], ?_, hu₁_val hh.ne', hv₁_val hh.ne', ?_,
    mul_ne_zero two_ne_zero hh.ne', ?_, neg_ne_zero.mpr (mul_ne_zero two_ne_zero hh.ne'),
    ?_, ?_, ?_, ?_⟩
  · rw [hp_x L]; linarith
  · rw [hp_x 0, hu₁_val hh.ne', hp_xx 0]; ring
  · rw [hp_x L, hv₁_val hh.ne', hp_xx L]; ring
  · intro hO
    refine const_mul_id_not_isBigO_sq (a := (2 : ℝ)) two_ne_zero ?_
    refine hO.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hp_x 0, hu₁_val hδ, hp_xx 0]; ring
  · intro hO
    refine const_mul_id_not_isBigO_sq (a := (-2 : ℝ)) (by norm_num) ?_
    refine hO.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hp_x L, hv₁_val hδ, hp_xx L]; ring
  · rw [hp_x 0, hu₁_val hh.ne', hp_xx 0]; ring
  · rw [hp_x L, hv₁_val hh.ne', hp_xx L]; ring

end ModifiedBoundaryConditions

/-! ### 2. Exact Continuous Neumann Benchmark Solution -/

section BenchmarkSolution

/-- Initial profile `\phi(x) = 12 x - 10 x^2 + \frac{1}{2} \sin(20 \pi x^3)` for the continuous
Neumann heat benchmark on `[0, 1]`. -/
def heatNeumannBenchmarkPhi (x : ℝ) : ℝ :=
  12 * x - 10 * x ^ 2 + Real.sin (20 * π * x ^ 3) / 2

/-- Definitional formula for `heatNeumannBenchmarkPhi`. -/
theorem heatNeumannBenchmarkPhi_def : heatNeumannBenchmarkPhi = fun (x : ℝ) ↦
    12 * x - 10 * x ^ 2 + Real.sin (20 * π * x ^ 3) / 2 := by
  rfl

/-- Evaluation of `heatNeumannBenchmarkPhi`. -/
@[simp, grind =]
theorem heatNeumannBenchmarkPhi_apply (x : ℝ) : heatNeumannBenchmarkPhi x =
    12 * x - 10 * x ^ 2 + Real.sin (20 * π * x ^ 3) / 2 := by
  rfl

/-- Fourier cosine coefficient `a_n` (`a_0` for `n = 0`, `a_n` for `n ≥ 1`) in the exact
continuous Neumann heat benchmark solution. -/
def heatNeumannBenchmarkCoeff (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 2) * ∫ x in (0 : ℝ)..1,
    (Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) * Real.cos ((n : ℝ) * π * x)

/-- Definitional formula for `heatNeumannBenchmarkCoeff`. -/
theorem heatNeumannBenchmarkCoeff_def : heatNeumannBenchmarkCoeff = fun (n : ℕ) ↦
    (if n = 0 then 1 else 2) * ∫ x in (0 : ℝ)..1,
      (Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) * Real.cos ((n : ℝ) * π * x) := by
  rfl

/-- Evaluation of `heatNeumannBenchmarkCoeff`. -/
@[simp, grind =]
theorem heatNeumannBenchmarkCoeff_apply (n : ℕ) : heatNeumannBenchmarkCoeff n =
    (if n = 0 then 1 else 2) * ∫ x in (0 : ℝ)..1,
      (Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) * Real.cos ((n : ℝ) * π * x) := by
  rfl

/-- Exact continuous benchmark solution on `[0, 1]`:
`q(x, t) = (15\pi - 10) x^2 + 12 x + (30\pi - 20) t + a_0 +
  \sum_{n=1}^{\infty} a_n e^{-(n\pi)^2 t} \cos(n\pi x)`. -/
def heatNeumannBenchmarkSol (x t : ℝ) : ℝ :=
  (15 * π - 10) * x ^ 2 + 12 * x + (30 * π - 20) * t + heatNeumannBenchmarkCoeff 0 +
    ∑' n : ℕ, heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x)

/-- Definitional formula for `heatNeumannBenchmarkSol`. -/
theorem heatNeumannBenchmarkSol_def (x : ℝ) : heatNeumannBenchmarkSol x = fun (t : ℝ) ↦
    (15 * π - 10) * x ^ 2 + 12 * x + (30 * π - 20) * t + heatNeumannBenchmarkCoeff 0 +
      ∑' n : ℕ, heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x) := by
  rfl

/-- Evaluation of `heatNeumannBenchmarkSol`. -/
@[simp, grind =]
theorem heatNeumannBenchmarkSol_apply (x t : ℝ) : heatNeumannBenchmarkSol x t =
    (15 * π - 10) * x ^ 2 + 12 * x + (30 * π - 20) * t + heatNeumannBenchmarkCoeff 0 +
      ∑' n : ℕ, heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x) := by
  rfl

private lemma abs_heatNeumannBenchmarkCoeff_le (n : ℕ) :
    |heatNeumannBenchmarkCoeff n| ≤ 1 + 30 * π := by
  rw [heatNeumannBenchmarkCoeff_apply, abs_mul]
  have h1 : |if n = 0 then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
  have h2 : ‖∫ x in (0 : ℝ)..1, (Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) *
      Real.cos ((n : ℝ) * π * x)‖ ≤ 1 / 2 + 15 * π := by
    have hbd : ∀ x ∈ Ι (0 : ℝ) 1, ‖(Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) *
        Real.cos ((n : ℝ) * π * x)‖ ≤ 1 / 2 + 15 * π := fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc ‖(Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2) * Real.cos ((n : ℝ) * π * x)‖
          = |Real.sin (20 * π * x ^ 3) / 2 - 15 * π * x ^ 2| * |Real.cos ((n : ℝ) * π * x)| := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|Real.sin (20 * π * x ^ 3) / 2| + |15 * π * x ^ 2|) * 1 :=
            mul_le_mul (abs_sub _ _) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ (1 / 2 + 15 * π) * 1 := by
            have h15pi : 0 ≤ 15 * π := mul_nonneg (by norm_num) Real.pi_pos.le
            rw [mul_one, mul_one, abs_div, show |(2 : ℝ)| = 2 by norm_num,
              abs_of_nonneg (mul_nonneg h15pi (sq_nonneg x))]
            exact add_le_add (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) zero_le_two)
              (mul_le_of_le_one_right h15pi hx2)
        _ = 1 / 2 + 15 * π := mul_one _
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at h2
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_two).trans_eq (by ring)

private lemma summable_benchmark_mode_bound (k : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Summable fun n : ℕ ↦ (1 + 30 * π) * π ^ k * (((n + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)) := by
  let r : ℝ := Real.exp (-(π ^ 2 * t₀))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by rwa [Real.norm_of_nonneg hr_nn])).comp_injective
    Nat.succ_injective).mul_left ((1 + 30 * π) * π ^ k)
  refine hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have hsq : (((n + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hle_exp : -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀ ≤ -((n + 1 : ℕ) : ℝ) * (π ^ 2 * t₀) := by
    have h1 : ((n + 1 : ℕ) : ℝ) * (π ^ 2 * t₀) ≤ (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀ := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
    linarith
  calc Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)
      ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * (π ^ 2 * t₀)) := Real.exp_le_exp.mpr hle_exp
    _ = r ^ (n + 1) := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma benchmark_series_deriv_t {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∑' n : ℕ, heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * τ) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x))
      (∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x)) t := by
  let t₀ := t / 2; have ht₀ : 0 < t₀ := half_pos ht
  have ht_mem : t ∈ Ioi t₀ := by simp only [mem_Ioi, t₀]; linarith
  have hu := summable_benchmark_mode_bound 2 ht₀
  have h0 : Summable fun n : ℕ ↦ heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x) := by
    refine (summable_benchmark_mode_bound 0 ht₀).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) ≤
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt ht_mem)
        (neg_nonpos.mpr (by positivity)))
    calc |heatNeumannBenchmarkCoeff (n + 1)| * Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) *
          |Real.cos (((n + 1 : ℕ) : ℝ) * π * x)|
        ≤ ((1 + 30 * π) * Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)) * 1 :=
        mul_le_mul (mul_le_mul (abs_heatNeumannBenchmarkCoeff_le (n + 1)) hexp_le
          (Real.exp_pos _).le (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 + 30 * π) * π ^ 0 * (((n + 1 : ℕ) : ℝ) ^ 0 *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)) := by simp
  refine hasDerivAt_tsum_of_isPreconnected
    (g' := fun n τ ↦ -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * τ) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x))
    hu isOpen_Ioi isPreconnected_Ioi (fun n τ _ ↦ ?_)
    (fun n τ hτ ↦ ?_) ht_mem h0 ht_mem
  · have hd := ((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id' τ).const_mul
      (-(((n + 1 : ℕ) : ℝ) * π) ^ 2))).const_mul (heatNeumannBenchmarkCoeff (n + 1)) |>.mul_const
      (Real.cos (((n + 1 : ℕ) : ℝ) * π * x))
    exact hd.congr_deriv (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_pos Real.pi_pos,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
    have hle : Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * τ) ≤
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hτ)
        (neg_nonpos.mpr (by positivity)))
    calc (((n + 1 : ℕ) : ℝ) * π) ^ 2 * |heatNeumannBenchmarkCoeff (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * τ) * |Real.cos (((n + 1 : ℕ) : ℝ) * π * x)|
        ≤ ((((n + 1 : ℕ) : ℝ) * π) ^ 2 * (1 + 30 * π) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_heatNeumannBenchmarkCoeff_le _) (by positivity))
          hle (Real.exp_pos _).le (by positivity))
          (Real.abs_cos_le_one _) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 + 30 * π) * π ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₀)) := by ring

private lemma benchmark_series_deriv_x (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ ∑' n : ℕ, heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * ξ))
      (∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * x)) x := by
  have hu := summable_benchmark_mode_bound 1 ht
  have h0 : Summable fun n : ℕ ↦ heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * 0) := by
    refine (summable_benchmark_mode_bound 0 ht).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |heatNeumannBenchmarkCoeff (n + 1)| * Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) *
          |Real.cos (((n + 1 : ℕ) : ℝ) * π * 0)|
        ≤ ((1 + 30 * π) * Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (abs_heatNeumannBenchmarkCoeff_le _)
          (Real.exp_pos _).le) (Real.abs_cos_le_one _) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 + 30 * π) * π ^ 0 * (((n + 1 : ℕ) : ℝ) ^ 0 *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) := by simp
  revert x
  refine hasDerivAt_tsum (y₀ := (0 : ℝ))
    (g' := fun n ξ ↦ -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ))
    hu (fun n ξ ↦ ?_) (fun n ξ ↦ ?_) h0
  · have hd := ((Real.hasDerivAt_cos _).comp ξ
      ((hasDerivAt_id' ξ).const_mul (((n + 1 : ℕ) : ℝ) * π))).const_mul
      (heatNeumannBenchmarkCoeff (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t))
    exact hd.congr_deriv (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
    calc ((n + 1 : ℕ) : ℝ) * π * |heatNeumannBenchmarkCoeff (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * |Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ)|
        ≤ (((n + 1 : ℕ) : ℝ) * π * (1 + 30 * π) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_heatNeumannBenchmarkCoeff_le _) (by positivity)) (Real.exp_pos _).le)
          (Real.abs_sin_le_one _) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 + 30 * π) * π ^ 1 * (((n + 1 : ℕ) : ℝ) ^ 1 *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) := by ring

private lemma benchmark_series_deriv_xx (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ))
      (∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x)) x := by
  have hu := summable_benchmark_mode_bound 2 ht
  have h0 : Summable fun n : ℕ ↦ -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * 0) := by
    simp [summable_zero]
  revert x
  refine hasDerivAt_tsum (y₀ := (0 : ℝ))
    (g' := fun n ξ ↦ -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * heatNeumannBenchmarkCoeff (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * ξ))
    hu (fun n ξ ↦ ?_) (fun n ξ ↦ ?_) h0
  · have hd := ((Real.hasDerivAt_sin _).comp ξ
      ((hasDerivAt_id' ξ).const_mul (((n + 1 : ℕ) : ℝ) * π))).const_mul
      (-(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t))
    exact hd.congr_deriv (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_pos Real.pi_pos,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
    calc (((n + 1 : ℕ) : ℝ) * π) ^ 2 * |heatNeumannBenchmarkCoeff (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * |Real.cos (((n + 1 : ℕ) : ℝ) * π * ξ)|
        ≤ ((((n + 1 : ℕ) : ℝ) * π) ^ 2 * (1 + 30 * π) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_heatNeumannBenchmarkCoeff_le _) (by positivity))
          (Real.exp_pos _).le) (Real.abs_cos_le_one _) (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = (1 + 30 * π) * π ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t)) := by ring

/-- Exact heat PDE `q_t = q_{xx}` for `heatNeumannBenchmarkSol` at all `t > 0`. -/
theorem heatNeumannBenchmarkSol_pde {x t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ heatNeumannBenchmarkSol x τ) t =
      deriv (deriv (fun ξ ↦ heatNeumannBenchmarkSol ξ t)) x := by
  have hdt := ((((hasDerivAt_id' t).const_mul (30 * π - 20)).const_add
    ((15 * π - 10) * x ^ 2 + 12 * x)).add_const (heatNeumannBenchmarkCoeff 0)).add
    (benchmark_series_deriv_t (x := x) ht)
  have hdx (ξ : ℝ) : deriv (fun y ↦ heatNeumannBenchmarkSol y t) ξ =
      2 * (15 * π - 10) * ξ + 12 +
        ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ) :=
    ((((((hasDerivAt_pow 2 ξ).const_mul (15 * π - 10)).add
      ((hasDerivAt_id' ξ).const_mul 12)).add_const ((30 * π - 20) * t)).add_const
      (heatNeumannBenchmarkCoeff 0)).add (benchmark_series_deriv_x ξ ht)).congr_deriv (by
        ring) |>.deriv
  have hd2 : HasDerivAt (fun ξ ↦ 2 * (15 * π - 10) * ξ + 12 +
      ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ))
      (2 * (15 * π - 10) +
        ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) ^ 2 * heatNeumannBenchmarkCoeff (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * x)) x :=
    (((((hasDerivAt_id' x).const_mul (2 * (15 * π - 10))).add_const 12).add
      (benchmark_series_deriv_xx x ht))).congr_deriv (by ring)
  rw [(hdt.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    simp only [heatNeumannBenchmarkSol_apply, Pi.add_apply])).deriv, funext hdx, hd2.deriv]
  ring

/-- Exact Neumann boundary conditions `q_x(0, t) = 12` and `q_x(1, t) = 30 π - 8` for
`heatNeumannBenchmarkSol` at all `t > 0`. -/
theorem heatNeumannBenchmarkSol_bc {t : ℝ} (ht : 0 < t) :
    deriv (fun ξ ↦ heatNeumannBenchmarkSol ξ t) 0 = 12 ∧
      deriv (fun ξ ↦ heatNeumannBenchmarkSol ξ t) 1 = 30 * π - 8 := by
  have hdx (ξ : ℝ) : deriv (fun y ↦ heatNeumannBenchmarkSol y t) ξ =
      2 * (15 * π - 10) * ξ + 12 +
        ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * π) * heatNeumannBenchmarkCoeff (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * ξ) :=
    ((((((hasDerivAt_pow 2 ξ).const_mul (15 * π - 10)).add
      ((hasDerivAt_id' ξ).const_mul 12)).add_const ((30 * π - 20) * t)).add_const
      (heatNeumannBenchmarkCoeff 0)).add (benchmark_series_deriv_x ξ ht)).congr_deriv (by
        ring) |>.deriv
  constructor
  · rw [hdx 0]; simp
  · rw [hdx 1]; simp only [mul_one, Real.sin_nat_mul_pi, mul_zero, tsum_zero, add_zero]; ring

private lemma benchmark_even_derivs :
    let ψ : ℝ → ℝ := fun y ↦ Real.sin (20 * π * y ^ 3) / 2 - 15 * π * y ^ 2
    let ψ' : ℝ → ℝ := fun y ↦ 30 * π * y ^ 2 * Real.cos (20 * π * y ^ 3) - 30 * π * y
    let ψ'' : ℝ → ℝ := fun y ↦ 60 * π * y * Real.cos (20 * π * y ^ 3) -
      1800 * π ^ 2 * y ^ 4 * Real.sin (20 * π * y ^ 3) - 30 * π
    let F : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ y else ψ (-y) : ℝ) : ℂ)
    let F' : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ' y else -ψ' (-y) : ℝ) : ℂ)
    let F'' : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ'' y else ψ'' (-y) : ℝ) : ℂ)
    (∀ y : ℝ, HasDerivAt F (F' y) y) ∧ (∀ y : ℝ, HasDerivAt F' (F'' y) y) := by
  intro ψ ψ' ψ'' F F' F''
  have hd1 (y : ℝ) : HasDerivAt ψ (ψ' y) y := by
    have hsin := ((Real.hasDerivAt_sin _).comp y
      ((hasDerivAt_pow 3 y).const_mul (20 * π))).div_const 2
    exact (hsin.sub ((hasDerivAt_pow 2 y).const_mul (15 * π))).congr_deriv
      (by dsimp only [ψ']; ring)
  have hd2 (y : ℝ) : HasDerivAt ψ' (ψ'' y) y := by
    have h1 := ((hasDerivAt_pow 2 y).const_mul (30 * π)).mul
      ((Real.hasDerivAt_cos _).comp y ((hasDerivAt_pow 3 y).const_mul (20 * π)))
    exact (h1.sub ((hasDerivAt_id' y).const_mul (30 * π))).congr_deriv
      (by dsimp only [ψ'', Function.comp_apply]; ring)
  have h1 : ∀ y : ℝ, HasDerivAt F (F' y) y := fun y ↦ by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hneg := ((hd1 (-y)).comp y (hasDerivAt_neg y)).ofReal_comp
      refine hneg.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [isOpen_Iio.mem_nhds hy] with z (hz : z < 0)
        simp [F, not_le.mpr hz]
      · simp [F', not_le.mpr hy]
    · have hp : HasDerivWithinAt F (F' 0) (Ici 0) 0 := by
        have hp0 := (hd1 0).ofReal_comp.hasDerivWithinAt (s := Ici 0)
        rw [show ((ψ' 0 : ℝ) : ℂ) = F' 0 by dsimp only [F']; simp] at hp0
        refine hp0.congr_of_eventuallyEq ?_ ?_
        · exact eventually_nhdsWithin_of_forall fun z (hz : 0 ≤ z) ↦ by simp [F, hz]
        · dsimp only [F]; simp
      have hm : HasDerivWithinAt F (F' 0) (Iic 0) 0 := by
        have h' : HasDerivWithinAt (fun y : ℝ ↦ (ψ (-y) : ℂ)) (F' 0) (Iic 0) 0 :=
          (((hd1 (-0)).comp 0 (hasDerivAt_neg 0)).ofReal_comp.hasDerivWithinAt
            (s := Iic 0)).congr_deriv (by dsimp only [F', ψ']; norm_num)
        refine h'.congr_of_eventuallyEq ?_ ?_
        · exact eventually_nhdsWithin_of_forall fun z (hz : z ≤ 0) ↦ by
            rcases eq_or_lt_of_le hz with rfl | hz'
            · dsimp only [F]; simp
            · simp [F, not_le.mpr hz']
        · dsimp only [F]; simp
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hm.union hp
    · have hpos := (hd1 y).ofReal_comp
      refine hpos.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [isOpen_Ioi.mem_nhds hy] with z (hz : 0 < z)
        simp [F, hz.le]
      · simp [F', hy.le]
  have h2 : ∀ y : ℝ, HasDerivAt F' (F'' y) y := fun y ↦ by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hneg := (((hd2 (-y)).comp y (hasDerivAt_neg y)).neg).ofReal_comp
      refine hneg.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [isOpen_Iio.mem_nhds hy] with z (hz : z < 0)
        simp [F', not_le.mpr hz]
      · simp [F'', not_le.mpr hy]
    · have hp : HasDerivWithinAt F' (F'' 0) (Ici 0) 0 := by
        have hp0 := (hd2 0).ofReal_comp.hasDerivWithinAt (s := Ici 0)
        rw [show ((ψ'' 0 : ℝ) : ℂ) = F'' 0 by dsimp only [F'']; simp] at hp0
        refine hp0.congr_of_eventuallyEq ?_ ?_
        · exact eventually_nhdsWithin_of_forall fun z (hz : 0 ≤ z) ↦ by simp [F', hz]
        · dsimp only [F']; simp
      have hm : HasDerivWithinAt F' (F'' 0) (Iic 0) 0 := by
        have h' : HasDerivWithinAt (fun y : ℝ ↦ -((ψ' (-y) : ℝ) : ℂ)) (F'' 0) (Iic 0) 0 :=
          (((hd2 (-0)).comp 0 (hasDerivAt_neg 0)).ofReal_comp.neg.hasDerivWithinAt
            (s := Iic 0)).congr_deriv (by
              dsimp only [F'']; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, neg_zero]
              push_cast; ring)
        refine h'.congr_of_eventuallyEq ?_ ?_
        · exact eventually_nhdsWithin_of_forall fun z (hz : z ≤ 0) ↦ by
            rcases eq_or_lt_of_le hz with rfl | hz'
            · dsimp only [F', ψ']; simp
            · simp [F', not_le.mpr hz']
        · dsimp only [F', ψ']; simp
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hm.union hp
    · have hpos := (hd2 y).ofReal_comp
      refine hpos.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [isOpen_Ioi.mem_nhds hy] with z (hz : 0 < z)
        simp [F', hz.le]
      · simp [F'', hy.le]
  exact ⟨h1, h2⟩

/-- Exact initial condition `q(x, 0) = \phi(x)` for `heatNeumannBenchmarkSol` on `[0, 1]`. -/
theorem heatNeumannBenchmarkSol_ic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    heatNeumannBenchmarkSol x 0 = heatNeumannBenchmarkPhi x := by
  let _ : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let ψ : ℝ → ℝ := fun y ↦ Real.sin (20 * π * y ^ 3) / 2 - 15 * π * y ^ 2
  let ψ' : ℝ → ℝ := fun y ↦ 30 * π * y ^ 2 * Real.cos (20 * π * y ^ 3) - 30 * π * y
  let ψ'' : ℝ → ℝ := fun y ↦ 60 * π * y * Real.cos (20 * π * y ^ 3) -
    1800 * π ^ 2 * y ^ 4 * Real.sin (20 * π * y ^ 3) - 30 * π
  let F : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ y else ψ (-y) : ℝ) : ℂ)
  let F' : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ' y else -ψ' (-y) : ℝ) : ℂ)
  let F'' : ℝ → ℂ := fun y ↦ ((if 0 ≤ y then ψ'' y else ψ'' (-y) : ℝ) : ℂ)
  obtain ⟨hD1, hD2⟩ := benchmark_even_derivs
  have hF_abs (y : ℝ) : F y = (ψ |y| : ℂ) := by
    dsimp only [F]
    rcases le_or_gt 0 y with hy | hy
    · simp [hy, abs_of_nonneg hy]
    · simp [not_le.mpr hy, abs_of_neg hy]
  have hF_even (y : ℝ) : F (-y) = F y := by rw [hF_abs, hF_abs, abs_neg]
  have hF1_eq : F (-1) = F (-1 + 2) := by rw [show (-1 : ℝ) + 2 = 1 by norm_num, hF_even]
  have hFp_eq : F' 1 = F' (-1) := by
    have hcos : Real.cos (20 * π) = 1 := by
      have hc := Real.cos_nat_mul_pi 20; norm_num at hc; exact hc
    dsimp only [F', ψ']; norm_num [hcos]
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ (hD1 y).continuousAt
  have hFp_cont : Continuous F' := continuous_iff_continuousAt.mpr fun y ↦ (hD2 y).continuousAt
  have hFpp_cont : Continuous F'' := by
    have hψ'' : Continuous ψ'' := by dsimp only [ψ'']; fun_prop
    have h_even_c : Continuous fun y ↦ ψ'' |y| := hψ''.comp continuous_abs
    refine (continuous_ofReal.comp h_even_c).congr fun y ↦ ?_
    dsimp only [F'', Function.comp_apply]
    rcases le_or_gt 0 y with hy | hy
    · simp [hy, abs_of_nonneg hy]
    · simp [not_le.mpr hy, abs_of_neg hy]
  let fC : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 2 (-1) F, AddCircle.liftIco_continuous hF1_eq hF_cont.continuousOn⟩
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hfour_fn (m : ℤ) (y : ℝ) : fourier (-m) (y : AddCircle (2 : ℝ)) =
      exp (-π * I * ↑m * ↑y) := by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  have hfc_eq (k : ℤ) : fourierCoeff fC k = fourierCoeffOn hab F k := by
    simpa [fC, show (-1 : ℝ) + 2 = 1 by norm_num] using
      fourierCoeff_liftIco_eq (T := (2 : ℝ)) (a := (-1 : ℝ)) F k
  have hfc_coeff (k : ℤ) : fourierCoeff fC k =
      ((if k = 0 then heatNeumannBenchmarkCoeff 0 else heatNeumannBenchmarkCoeff k.natAbs / 2 : ℝ) :
        ℂ) := by
    rw [hfc_eq, fourierCoeffOn_eq_integral]
    have heul (y : ℝ) : exp (-π * I * ↑k * ↑y) * F y =
        (Real.cos (π * ↑k * y) : ℂ) * F y - I * ((Real.sin (π * ↑k * y) : ℂ) * F y) := by
      have hc : (Real.cos (π * ↑k * y) : ℂ) - I * (Real.sin (π * ↑k * y) : ℂ) =
          exp (-π * I * ↑k * ↑y) := by
        rw [ofReal_cos, ofReal_sin, Complex.cos, Complex.sin, show ((π * ↑k * y : ℝ) : ℂ) * I =
          π * I * ↑k * ↑y by push_cast; ring, show -((π * ↑k * y : ℝ) : ℂ) * I =
          -π * I * ↑k * ↑y by push_cast; ring]
        linear_combination (exp (π * I * ↑k * ↑y) - exp (-π * I * ↑k * ↑y)) * I_sq / 2
      rw [← hc]; ring
    have hF_i : Continuous (fun y : ℝ ↦ (Real.cos (π * ↑k * y) : ℂ) * F y) := by
      fun_prop
    have hF_s : Continuous (fun y : ℝ ↦ (Real.sin (π * ↑k * y) : ℂ) * F y) := by
      fun_prop
    have hsin_0 : ∫ y in (-1 : ℝ)..1, (Real.sin (π * ↑k * y) : ℂ) * F y = 0 := by
      have hsub := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun y : ℝ ↦ (Real.sin (π * ↑k * y) : ℂ) * F y)
      rw [neg_neg] at hsub
      have hodd : ∫ y in (-1 : ℝ)..1, (Real.sin (π * ↑k * (-y)) : ℂ) * F (-y) =
          -∫ y in (-1 : ℝ)..1, (Real.sin (π * ↑k * y) : ℂ) * F y := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [mul_neg, Real.sin_neg, ofReal_neg, hF_even]; ring
      rw [hodd] at hsub; linear_combination -hsub / 2
    have hcos_even : ∫ y in (-1 : ℝ)..1, (Real.cos (π * ↑k * y) : ℂ) * F y =
        2 * ∫ y in (0 : ℝ)..1, ((ψ y * Real.cos ((k.natAbs : ℝ) * π * y) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (hF_i.intervalIntegrable _ _) (hF_i.intervalIntegrable _ _)]
      have hleft : ∫ y in (-1 : ℝ)..0, (Real.cos (π * ↑k * y) : ℂ) * F y =
          ∫ y in (0 : ℝ)..1, (Real.cos (π * ↑k * y) : ℂ) * F y := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
          (fun y : ℝ ↦ (Real.cos (π * ↑k * y) : ℂ) * F y)
        rw [neg_zero] at hcomp; rw [← hcomp]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [mul_neg, Real.cos_neg, hF_even]
      have hright : ∫ y in (0 : ℝ)..1, (Real.cos (π * ↑k * y) : ℂ) * F y =
          ∫ y in (0 : ℝ)..1, ((ψ y * Real.cos ((k.natAbs : ℝ) * π * y) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le zero_le_one] at hy
        have hcos_abs : Real.cos (π * ↑k * y) = Real.cos ((k.natAbs : ℝ) * π * y) := by
          let m := k.natAbs
          change Real.cos (π * ↑k * y) = Real.cos (↑m * π * y)
          rcases Int.natAbs_eq k with hk | hk
          · rw [hk, show (↑k.natAbs : ℤ) = ↑m from rfl, Int.cast_natCast]; congr 1; ring
          · rw [hk, show (↑k.natAbs : ℤ) = ↑m from rfl, Int.cast_neg, Int.cast_natCast,
              show π * -(m : ℝ) * y = -((m : ℝ) * π * y) by ring, Real.cos_neg]
        simp only [F, hy.1, ↓reduceIte, ofReal_mul, hcos_abs]; ring
      rw [hleft, hright, two_mul]
    simp only [smul_eq_mul, real_smul, ofReal_div, ofReal_one]
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
      intervalIntegral.integral_congr fun y _ ↦ by rw [hfour_fn k y, heul y],
      intervalIntegral.integral_sub (hF_i.intervalIntegrable _ _)
      ((hF_s.intervalIntegrable _ _).const_mul I), intervalIntegral.integral_const_mul, hsin_0,
      mul_zero, sub_zero, hcos_even, intervalIntegral.integral_ofReal]
    split_ifs with hk0
    · subst hk0; rw [heatNeumannBenchmarkCoeff_apply]; dsimp only [ψ]; simp
    · have hk_abs : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      rw [heatNeumannBenchmarkCoeff_apply]; simp only [hk_abs, ↓reduceIte]; dsimp only [ψ]
      push_cast; ring
  have hfc_summable : Summable (fourierCoeff fC) := by
    let M := ∫ y in (-1 : ℝ)..1, ‖F'' y‖
    have hbound : ∀ k : ℤ, k ≠ 0 → ‖fourierCoeff fC k‖ ≤ (M / (2 * π ^ 2)) * (1 / (k : ℝ) ^ 2) :=
      fun k hk ↦ by
        have hpi_c : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        rw [hfc_eq]
        have h1 := fourierCoeffOn_of_hasDerivAt hab (f := F) (f' := F') hk
          (fun y _ ↦ hD1 y) (hFp_cont.intervalIntegrable _ _)
        have h2 := fourierCoeffOn_of_hasDerivAt hab (f := F') (f' := F'') hk
          (fun y _ ↦ hD2 y) (hFpp_cont.intervalIntegrable _ _)
        rw [hF_even 1, sub_self, mul_zero, zero_sub,
          show ((1 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ) = 2 by norm_num] at h1
        rw [hFp_eq, sub_self, mul_zero, zero_sub,
          show ((1 : ℝ) : ℂ) - ((-1 : ℝ) : ℂ) = 2 by norm_num] at h2
        rw [h1, h2, show 1 / (-2 * ↑π * I * ↑k) * -(2 * (1 / (-2 * ↑π * I * ↑k) *
            -(2 * fourierCoeffOn hab F'' k))) = fourierCoeffOn hab F'' k /
            (-((↑π * (k : ℂ)) ^ 2)) by field_simp [hpi_c, I_ne_zero, hk_c]; rw [I_sq]; ring,
          fourierCoeffOn_eq_integral, show (1 : ℝ) - (-1) = 2 by norm_num]
        have hI : ‖∫ x in (-1 : ℝ)..1, fourier (-k) (x : AddCircle (2 : ℝ)) • F'' x‖ ≤ M := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
          exact intervalIntegral.integral_congr fun y _ ↦ by
            rw [smul_eq_mul, norm_mul, hfour_fn k y,
              show -↑π * I * ↑k * ↑y = ((-π * ↑k * y : ℝ) : ℂ) * I by push_cast; ring,
              norm_exp_ofReal_mul_I, one_mul]
        have hnum : ‖(1 / (2 : ℝ)) •
            ∫ x in (-1 : ℝ)..1, fourier (-k) (x : AddCircle (2 : ℝ)) • F'' x‖ ≤ M / 2 := by
          rw [norm_smul, Real.norm_eq_abs, show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
          linarith
        have hden : ‖-((↑π * (k : ℂ)) ^ 2)‖ = π ^ 2 * (k : ℝ) ^ 2 := by
          rw [norm_neg, norm_pow, norm_mul, Complex.norm_real, Complex.norm_intCast,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
        rw [norm_div, hden]
        refine (div_le_div_of_nonneg_right hnum
          (mul_nonneg (sq_nonneg π) (sq_nonneg (k : ℝ)))).trans_eq ?_
        ring
    have hpow_nat : Summable fun n : ℕ ↦ (M / (2 * π ^ 2)) * (1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [Function.comp_def, Nat.cast_succ] using
        (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
          Nat.succ_injective).mul_left (M / (2 * π ^ 2)))
    have hpos : Summable fun n : ℕ ↦ fourierCoeff fC (n : ℤ) := by
      rw [← summable_nat_add_iff 1]
      refine hpow_nat.of_norm_bounded fun n ↦ ?_
      have hb := hbound ((n : ℤ) + 1) (by omega)
      push_cast at hb ⊢
      exact hb
    have hneg : Summable fun n : ℕ ↦ fourierCoeff fC (-((n : ℤ) + 1)) := by
      refine hpow_nat.of_norm_bounded fun n ↦ ?_
      have hb := hbound (-((n : ℤ) + 1)) (by omega)
      push_cast at hb
      simpa only [neg_sq] using hb
    exact Summable.of_nat_of_neg_add_one hpos hneg
  have hsum := has_pointwise_sum_fourier_series_of_summable hfc_summable (x : AddCircle (2 : ℝ))
  have hval : fC (x : AddCircle (2 : ℝ)) = (ψ x : ℂ) := by
    dsimp only [fC, ContinuousMap.coe_mk]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have h1m : ((1 : ℝ) : AddCircle (2 : ℝ)) = ((-1 : ℝ) : AddCircle (2 : ℝ)) := by
        simpa [show (-1 : ℝ) + 2 = 1 by norm_num] using AddCircle.coe_add_period (2 : ℝ) (-1 : ℝ)
      rw [h1m, AddCircle.liftIco_coe_apply (by norm_num : (-1 : ℝ) ∈ Ico (-1) (-1 + 2))]
      dsimp only [F]; simp
    · rw [AddCircle.liftIco_coe_apply (⟨by linarith [hx.1], by linarith⟩ : x ∈ Ico (-1) (-1 + 2))]
      dsimp only [F]; simp [hx.1]
  let g : ℤ → ℂ := fun k ↦ fourierCoeff fC k * fourier k (x : AddCircle (2 : ℝ))
  change HasSum g (fC (x : AddCircle (2 : ℝ))) at hsum
  have hS : Summable g := hsum.summable
  have hSnat : Summable (fun n : ℕ ↦ g ↑n) := hS.comp_injective Int.ofNat_injective
  have hSpos : Summable (fun n : ℕ ↦ g (↑n + 1)) := hS.comp_injective fun _ _ h ↦ by omega
  have hSneg : Summable (fun n : ℕ ↦ g (-(↑n + 1))) := hS.comp_injective fun _ _ h ↦ by omega
  have htsum_int : ∑' k : ℤ, g k = g 0 + ∑' n : ℕ, (g (↑n + 1) + g (-(↑n + 1))) := by
    rw [tsum_of_nat_of_neg_add_one hSnat hSneg, hSnat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc, (hSpos.tsum_add hSneg).symm]
  have hg0 : g 0 = (heatNeumannBenchmarkCoeff 0 : ℂ) := by
    dsimp only [g]; rw [hfc_coeff 0, fourier_coe_apply]; simp
  have hgn (n : ℕ) : g (↑n + 1) + g (-(↑n + 1)) =
      ((heatNeumannBenchmarkCoeff (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * π * x) : ℝ) : ℂ) := by
    have hp_ne : ((n : ℤ) + 1) ≠ 0 := by omega
    have hm_ne : -((n : ℤ) + 1) ≠ 0 := by omega
    have hp_abs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    have hm_abs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    dsimp only [g]
    rw [hfc_coeff (↑n + 1), hfc_coeff (-(↑n + 1))]
    simp only [hp_ne, hm_ne, ↓reduceIte, hp_abs, hm_abs, ← mul_add]
    have hfour_sum : fourier ((n : ℤ) + 1) (x : AddCircle (2 : ℝ)) +
        fourier (-((n : ℤ) + 1)) (x : AddCircle (2 : ℝ)) =
        2 * (Real.cos (((n + 1 : ℕ) : ℝ) * π * x) : ℂ) := by
      rw [fourier_coe_apply, fourier_coe_apply, ofReal_cos, Complex.cos,
        show 2 * (π : ℂ) * I * ↑((n : ℤ) + 1) * ↑x / ↑(2 : ℝ) =
          ((((n + 1 : ℕ) : ℝ) * π * x : ℝ) : ℂ) * I by push_cast; ring,
        show 2 * (π : ℂ) * I * ↑(-((n : ℤ) + 1)) * ↑x / ↑(2 : ℝ) =
          -((((n + 1 : ℕ) : ℝ) * π * x : ℝ) : ℂ) * I by push_cast; ring]
      ring
    rw [hfour_sum]; push_cast; ring
  have hre_eq := congrArg Complex.re (hsum.tsum_eq.trans hval)
  rw [htsum_int, hg0, tsum_congr hgn, add_re, ofReal_re, ofReal_re,
    Complex.re_tsum ((hSpos.add hSneg).congr hgn)] at hre_eq
  simp only [ofReal_re] at hre_eq
  rw [heatNeumannBenchmarkSol_apply, heatNeumannBenchmarkPhi_apply]
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
  dsimp only [ψ] at hre_eq
  linarith

end BenchmarkSolution

end

end Papers.arxiv_2112_01631

end
