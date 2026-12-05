module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2109_08858.CondG

/-!
# ARCS Algorithm, Variance-Reduction Bounds, and One-Step Fundamental Lemmas

Formalizes the Accelerated variance-Reduced Conditional gradient Sliding (`ARCS`) algorithm
(`Algorithm 2`, ``), its finite product probability space and oracle call counters,
the first-order and zeroth-order variance-reduction bounds of Appendix D (`Lemma 18`,
``), and the one-step conditional descent inequalities of Appendix A (`Lemma 9`,
``, and `Lemma 10`, ``) from `arXiv:2109.08858v1`.

## Main declarations

* `Papers.arxiv_2109_08858.epochThreshold`,
  `Papers.arxiv_2109_08858.harmonic_sum_Icc_le_log_add_one`:
  dyadic epoch threshold `⌊log₂ n⌋ + 1` and harmonic sum upper bound `∑_{s=1}^S s⁻¹ ≤ log S + 1`.
* `Papers.arxiv_2109_08858.ArcsSchedule`, `Papers.arxiv_2109_08858.arcsUnder`,
  `Papers.arxiv_2109_08858.arcsPlus`, `Papers.arxiv_2109_08858.arcsBar`,
  `Papers.arxiv_2109_08858.arcsBar_sub_arcsUnder`, `Papers.arxiv_2109_08858.arcsZOGrad`:
  parameter schedule, momentum combinations, difference identity (`main.tex:718-722`), and
  coordinate-wise zeroth-order component gradient family.
* `Papers.arxiv_2109_08858.arcsInnerStep`, `Papers.arxiv_2109_08858.arcsInner`,
  `Papers.arxiv_2109_08858.arcsEpoch`, `Papers.arxiv_2109_08858.ArcsTape`,
  `Papers.arxiv_2109_08858.arcsRun`, `Papers.arxiv_2109_08858.arcsMeasure`:
  executable inner/outer `ARCS` recurrences, uniform finite-tape probability measure, tower
  identity (`integral_arcsMeasure_succ`), inner-step conditional expectation splitting
  (`arcsInner_avg_step_eq`), feasibility invariants, Jensen bound, and oracle call counters
  (`arcsGQOCalls`, `arcsFQOCalls`, `arcsLOCalls`).
* `Papers.arxiv_2109_08858.arcsDelta`, `Papers.arxiv_2109_08858.arcsDelta_fo_avg_eq_zero`,
  `Papers.arxiv_2109_08858.arcsDelta_fo_var_le`,
  `Papers.arxiv_2109_08858.arcsDelta_zo_avg_eq`,
  `Papers.arxiv_2109_08858.arcsDelta_zo_var_le_sharp`,
  `Papers.arxiv_2109_08858.arcsDelta_zo_var_le`:
  stochastic gradient error `δ_t = G_t - ∇f(x̲_t)` and Appendix D variance-reduction bounds.
* `Papers.arxiv_2109_08858.arcs_lemma1`, `Papers.arxiv_2109_08858.arcs_lemma2_fo`,
  `Papers.arxiv_2109_08858.arcs_lemma2_fo_strict`,
  `Papers.arxiv_2109_08858.arcs_lemma2_zo_sharp`, `Papers.arxiv_2109_08858.arcs_lemma2_zo`:
  Appendix A deterministic subproblem descent (`Lemma 9`, ``) and one-step
  conditional expectation bounds (`Lemma 10`, ``) in both first-order and
  zeroth-order regimes.

## Source correspondence

* `main.tex:313-340` (`Algorithm 2`, ``, ``, ``):
  `ArcsSchedule`, `arcsUnder`, `arcsBar`, `arcsZOGrad`, `arcsZOGrad_finiteSumGrad_eq`,
  `arcsInnerStep`, `arcsInner`, `arcsEpoch`, `ArcsTape`, `arcsRun`, `arcsMeasure`,
  `arcsGQOCalls`, `arcsFQOCalls`, `arcsLOCalls`.
* `main.tex:345`: `epochThreshold`, `harmonic_sum_Icc_le_log_add_one`.
* `main.tex:707-723`: `arcsDelta`, `arcsPlus`, `arcsBar_sub_arcsUnder`.
* `main.tex:725-798` (`Lemma 9`, ``): `arcs_lemma1`.
* `main.tex:800-913` (`Lemma 10`, ``): `arcs_lemma2_fo`, `arcs_lemma2_fo_strict`,
  `arcs_lemma2_zo_sharp`, `arcs_lemma2_zo`.
* `main.tex:1806-1834` (`Lemma 18`, ``): `arcsDelta_fo_avg_eq_zero`,
  `arcsDelta_fo_var_le`, `arcsDelta_zo_avg_eq`, `arcsDelta_zo_var_le_sharp`,
  `arcsDelta_zo_var_le`.

## Formalization Notes

* `main.tex:730` (``): the display writes `\frac{\gamma_s\tau}{2}\|x - x_t\|^2` on
  the right-hand side instead of `\frac{\gamma_s\tau}{2}\|x - \underline{x}_t\|^2` (compare
  `main.tex:743` and `main.tex:832`); `arcs_lemma1` states and proves the repaired inequality with
  `γ * τ / 2 * ‖x - xUnder‖ ^ 2`.
* `main.tex:1811` (``): the zeroth-order expectation display appends `\neq 0` to
  `\mathbb{E}[\delta_t] = \hat{\nabla}_{\mathrm{coord}} f(\underline{x}_t) -
  \nabla f(\underline{x}_t)`, whereas the difference vanishes on quadratic objectives (cf.
  `main.tex:483`); `arcsDelta_zo_avg_eq` proves the exact expectation identity without `\neq 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

/-! ### Dyadic Epoch Threshold and Harmonic Sum Bound -/

section EpochThresholdAndHarmonic

/-- Dyadic epoch threshold `⌊log₂ n⌋ + 1` governing the warm-up phase of `ARCS`. -/
def epochThreshold (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Definitional expansion of `epochThreshold`. -/
lemma epochThreshold_def (n : ℕ) : epochThreshold n = Nat.log 2 n + 1 := by rfl

/-- `epochThreshold n` is always at least `1`. -/
theorem epochThreshold_pos (n : ℕ) : 1 ≤ epochThreshold n := Nat.le_add_left 1 (Nat.log 2 n)

/-- Lower dyadic bracket `2 ^ (epochThreshold n - 1) ≤ n` for `0 < n`. -/
theorem two_pow_epochThreshold_sub_one_le {n : ℕ} (hn : 0 < n) :
    2 ^ (epochThreshold n - 1) ≤ n := by
  rw [epochThreshold_def, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 hn.ne'

/-- Strict upper dyadic bracket `n < 2 ^ epochThreshold n`. -/
theorem lt_two_pow_epochThreshold (n : ℕ) : n < 2 ^ epochThreshold n := by
  rw [epochThreshold_def]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n

/-- Real lower bracket `(n : ℝ) / 2 < 2 ^ (epochThreshold n - 1)`. -/
theorem half_lt_two_pow_epochThreshold_sub_one (n : ℕ) :
    (n : ℝ) / 2 < (2 : ℝ) ^ (epochThreshold n - 1) := by
  have hlt : (n : ℝ) < ((2 ^ epochThreshold n : ℕ) : ℝ) :=
    Nat.cast_lt.2 (lt_two_pow_epochThreshold n)
  rw [epochThreshold_def, Nat.add_sub_cancel]
  rw [epochThreshold_def, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt; linarith

/-- Real upper bracket `(n : ℝ) ≤ 2 ^ epochThreshold n`. -/
theorem nat_le_two_pow_epochThreshold (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ epochThreshold n := by
  simpa using (Nat.cast_le.2 (lt_two_pow_epochThreshold n).le :
    (n : ℝ) ≤ ((2 ^ epochThreshold n : ℕ) : ℝ))

/-- Upper bound `2 ^ epochThreshold n ≤ 2 * n` for `0 < n`. -/
theorem two_pow_epochThreshold_le_two_mul {n : ℕ} (hn : 0 < n) :
    2 ^ epochThreshold n ≤ 2 * n := by
  have hle := two_pow_epochThreshold_sub_one_le hn
  rw [epochThreshold_def, Nat.add_sub_cancel] at hle
  rw [epochThreshold_def, pow_succ']; exact Nat.mul_le_mul_left 2 hle

/-- Harmonic sum bound `∑ s ∈ Finset.Icc 1 S, (s : ℝ)⁻¹ ≤ log S + 1` for `1 ≤ S`. -/
theorem harmonic_sum_Icc_le_log_add_one {S : ℕ} (hS : 1 ≤ S) :
    ∑ s ∈ Finset.Icc 1 S, (s : ℝ)⁻¹ ≤ Real.log S + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hS
  induction k with
  | zero => simp
  | succ k ih =>
    set m : ℕ := k + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 k
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hprev : ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ ≤ Real.log m + 1 := ih hm1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ)⁻¹) := by
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
      push_cast; field_simp [hne]; ring
    rw [hfrac] at hlog
    change ∑ s ∈ Finset.Icc 1 (m + 1), (s : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) + 1
    rw [Finset.sum_Icc_succ_top (by omega) (fun s : ℕ ↦ (s : ℝ)⁻¹)]; linarith

end EpochThresholdAndHarmonic

/-! ### Algorithm 2 (``): Momentum Combinations, Trajectories, and Measure -/

section ArcsCombinations

/-- Parameter schedule for `ARCS` across 1-indexed outer epochs `s` and inner steps `t`. -/
structure ArcsSchedule where
  /-- Inner-loop iteration count `T_s` in epoch `s`. -/
  T : ℕ → ℕ
  /-- Subproblem step size `γ_s` in epoch `s`. -/
  γ : ℕ → ℝ
  /-- Momentum weight `α_s` on the primal iterate in epoch `s`. -/
  α : ℕ → ℝ
  /-- Momentum weight `p_s` on the epoch snapshot in epoch `s`. -/
  p : ℕ → ℝ
  /-- Snapshot averaging weight `θ_{s,t}` in epoch `s` at step `t`. -/
  θ : ℕ → ℕ → ℝ
  /-- `CondG` duality-gap stopping tolerance `η_{s,t}` in epoch `s` at step `t`. -/
  η : ℕ → ℕ → ℝ

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolated inner query point
`arcsUnder τ γ α p xBarPrev xPrev xTil = (1 + τ * γ * (1 - α))⁻¹ •
(((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil)`. -/
def arcsUnder (τ γ α p : ℝ) (xBarPrev xPrev xTil : E) : E :=
  ((1 + τ * γ * (1 - α))⁻¹) •
    (((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil)

/-- Definitional formula for `arcsUnder`. -/
lemma arcsUnder_def (τ γ α p : ℝ) (xBarPrev xPrev xTil : E) :
    arcsUnder τ γ α p xBarPrev xPrev xTil = ((1 + τ * γ * (1 - α))⁻¹) •
      (((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil) := by rfl

/-- Evaluation of `arcsUnder`. -/
@[simp]
lemma arcsUnder_apply (τ γ α p : ℝ) (xBarPrev xPrev xTil : E) :
    arcsUnder τ γ α p xBarPrev xPrev xTil = ((1 + τ * γ * (1 - α))⁻¹) •
      (((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil) := by rfl

/-- Proximal-center combination
`arcsPlus τ γ xPrev xUnder = (1 + τ * γ)⁻¹ • (xPrev + (τ * γ) • xUnder)`. -/
def arcsPlus (τ γ : ℝ) (xPrev xUnder : E) : E :=
  ((1 + τ * γ)⁻¹) • (xPrev + (τ * γ) • xUnder)

/-- Definitional formula for `arcsPlus`. -/
lemma arcsPlus_def (τ γ : ℝ) (xPrev xUnder : E) :
    arcsPlus τ γ xPrev xUnder = ((1 + τ * γ)⁻¹) • (xPrev + (τ * γ) • xUnder) := by rfl

/-- Evaluation of `arcsPlus`. -/
@[simp]
lemma arcsPlus_apply (τ γ : ℝ) (xPrev xUnder : E) :
    arcsPlus τ γ xPrev xUnder = ((1 + τ * γ)⁻¹) • (xPrev + (τ * γ) • xUnder) := by rfl

/-- Averaged iterate combination
`arcsBar α p xBarPrev xCurr xTil = (1 - α - p) • xBarPrev + α • xCurr + p • xTil`. -/
def arcsBar (α p : ℝ) (xBarPrev xCurr xTil : E) : E :=
  (1 - α - p) • xBarPrev + α • xCurr + p • xTil

/-- Definitional formula for `arcsBar`. -/
lemma arcsBar_def (α p : ℝ) (xBarPrev xCurr xTil : E) :
    arcsBar α p xBarPrev xCurr xTil = (1 - α - p) • xBarPrev + α • xCurr + p • xTil := by rfl

/-- Evaluation of `arcsBar`. -/
@[simp]
lemma arcsBar_apply (α p : ℝ) (xBarPrev xCurr xTil : E) :
    arcsBar α p xBarPrev xCurr xTil = (1 - α - p) • xBarPrev + α • xCurr + p • xTil := by rfl

/-- Algebraic coupling identity `arcsBar - arcsUnder = α • (xCurr - arcsPlus)` when
`1 + τ * γ ≠ 0` and `1 + τ * γ * (1 - α) ≠ 0`. -/
theorem arcsBar_sub_arcsUnder {τ γ α p : ℝ} (h1 : 1 + τ * γ ≠ 0)
    (h2 : 1 + τ * γ * (1 - α) ≠ 0) (xBarPrev xPrev xCurr xTil : E) :
    arcsBar α p xBarPrev xCurr xTil - arcsUnder τ γ α p xBarPrev xPrev xTil =
      α • (xCurr - arcsPlus τ γ xPrev (arcsUnder τ γ α p xBarPrev xPrev xTil)) := by
  set u : E := arcsUnder τ γ α p xBarPrev xPrev xTil
  have hu : (1 + τ * γ * (1 - α)) • u =
      ((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil :=
    smul_inv_smul₀ h2 _
  have hplus : (1 + τ * γ) • arcsPlus τ γ xPrev u = xPrev + (τ * γ) • u := smul_inv_smul₀ h1 _
  suffices hscaled : (1 + τ * γ) • (arcsBar α p xBarPrev xCurr xTil - u) =
      (1 + τ * γ) • (α • (xCurr - arcsPlus τ γ xPrev u)) by
    rw [← inv_smul_smul₀ h1 (arcsBar α p xBarPrev xCurr xTil - u), hscaled, inv_smul_smul₀ h1]
  have hlhs : (1 + τ * γ) • (arcsBar α p xBarPrev xCurr xTil - u) =
      (((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev + ((1 + τ * γ) * p) • xTil) -
        α • xPrev + ((1 + τ * γ) * α) • xCurr - (1 + τ * γ) • u := by rw [arcsBar_def]; module
  have hrhs : (1 + τ * γ) • (α • (xCurr - arcsPlus τ γ xPrev u)) =
      ((1 + τ * γ) * α) • xCurr - α • ((1 + τ * γ) • arcsPlus τ γ xPrev u) := by module
  rw [hlhs, ← hu, hrhs, hplus]; module

private lemma convex_comb3_mem {C : Set E} (hC : Convex ℝ C) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) {x y z : E}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) : a • x + b • y + c • z ∈ C := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simpa [ha0, hb0, hc1] using hz
  · have hxy : (a / (a + b)) • x + (b / (a + b)) • y ∈ C :=
      hC hx hy (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
        (by rw [← add_div, div_self hab_pos.ne'])
    rw [show a • x + b • y + c • z =
        (a + b) • ((a / (a + b)) • x + (b / (a + b)) • y) + c • z by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
        mul_div_cancel₀ _ hab_pos.ne']]
    exact hC hxy hz hab_pos.le hc habc

/-- Feasibility of `arcsBar` on a convex set `C` when `0 ≤ α`, `0 ≤ p`, and `0 ≤ 1 - α - p`. -/
theorem arcsBar_mem {C : Set E} (hC : Convex ℝ C) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p)
    (h1αp : 0 ≤ 1 - α - p) {xBarPrev xCurr xTil : E}
    (hxBar : xBarPrev ∈ C) (hxCurr : xCurr ∈ C) (hxTil : xTil ∈ C) :
    arcsBar α p xBarPrev xCurr xTil ∈ C :=
  convex_comb3_mem hC h1αp hα hp (by ring) hxBar hxCurr hxTil

/-- Feasibility of `arcsUnder` on a convex set `C` when `0 ≤ τ * γ`, `α ∈ Icc 0 1`, `0 ≤ p`, and
`0 ≤ 1 - α - p`. -/
theorem arcsUnder_mem {C : Set E} (hC : Convex ℝ C) {τ γ α p : ℝ} (hτγ : 0 ≤ τ * γ)
    (hα : α ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p) (h1αp : 0 ≤ 1 - α - p) {xBarPrev xPrev xTil : E}
    (hxBar : xBarPrev ∈ C) (hxPrev : xPrev ∈ C) (hxTil : xTil ∈ C) :
    arcsUnder τ γ α p xBarPrev xPrev xTil ∈ C := by
  set W : ℝ := 1 + τ * γ * (1 - α)
  have hW : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hτγ (sub_nonneg.2 hα.2))
  have h1τγ : 0 ≤ 1 + τ * γ := by linarith
  rw [arcsUnder_def, show W⁻¹ • (((1 + τ * γ) * (1 - α - p)) • xBarPrev + α • xPrev +
        ((1 + τ * γ) * p) • xTil) =
      (W⁻¹ * ((1 + τ * γ) * (1 - α - p))) • xBarPrev + (W⁻¹ * α) • xPrev +
        (W⁻¹ * ((1 + τ * γ) * p)) • xTil by simp only [smul_add, mul_smul]]
  refine convex_comb3_mem hC (by positivity) (mul_nonneg (inv_nonneg.2 hW.le) hα.1)
    (by positivity) ?_ hxBar hxPrev hxTil
  rw [show W⁻¹ * ((1 + τ * γ) * (1 - α - p)) + W⁻¹ * α + W⁻¹ * ((1 + τ * γ) * p) =
      W⁻¹ * W by simp only [W]; ring, inv_mul_cancel₀ hW.ne']

end ArcsCombinations

section ArcsAlgorithmAndMeasure

/-- Component-wise coordinate finite-difference gradient estimator family
`arcsZOGrad f μ i = centralDiffGrad (f i) μ` on `EuclideanSpace ℝ (Fin d)`. -/
def arcsZOGrad {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) :
    Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ centralDiffGrad (f i) μ

/-- Definitional formula for `arcsZOGrad`. -/
lemma arcsZOGrad_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) :
    arcsZOGrad f μ = fun i ↦ centralDiffGrad (f i) μ := by rfl

/-- Evaluation of `arcsZOGrad`. -/
@[simp]
lemma arcsZOGrad_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    arcsZOGrad f μ i x = centralDiffGrad (f i) μ x := by rfl

/-- The uniform component average `finiteSumGrad (arcsZOGrad f μ)` coincides with the full
coordinate-wise finite-difference estimator `centralDiffGrad (finiteSumObj f) μ`. -/
theorem arcsZOGrad_finiteSumGrad_eq {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (xTil : EuclideanSpace ℝ (Fin d)) :
    finiteSumGrad (arcsZOGrad f μ) xTil = centralDiffGrad (finiteSumObj f) μ xTil :=
  (centralDiffGrad_finiteSumObj f μ xTil).symm

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single inner-loop update of `ARCS` updating `(xPrev, xBarPrev)` to `(xCurr, xBarCurr)` at
snapshot `xTil` and sampled component index `i : Fin n`. -/
def arcsInnerStep (C : Set E) (D τ γ α p η : ℝ) {n : ℕ} (gradComp : Fin n → E → E)
    (xTil : E) (i : Fin n) (xPrev xBarPrev : E) : E × E :=
  let xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
  let xCurr := condGSolve C D (katyushaGradEst gradComp xTil xUnder i) xPrev xUnder γ τ η
  (xCurr, arcsBar α p xBarPrev xCurr xTil)

/-- Definitional formula for `arcsInnerStep`. -/
lemma arcsInnerStep_def (C : Set E) (D τ γ α p η : ℝ) {n : ℕ} (gradComp : Fin n → E → E)
    (xTil : E) (i : Fin n) (xPrev xBarPrev : E) :
    arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev =
      let xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
      let xCurr := condGSolve C D (katyushaGradEst gradComp xTil xUnder i) xPrev xUnder γ τ η
      (xCurr, arcsBar α p xBarPrev xCurr xTil) := by rfl

/-- First component `x_t` of `arcsInnerStep`. -/
lemma arcsInnerStep_fst (C : Set E) (D τ γ α p η : ℝ) {n : ℕ} (gradComp : Fin n → E → E)
    (xTil : E) (i : Fin n) (xPrev xBarPrev : E) :
    (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).1 =
      let xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
      condGSolve C D (katyushaGradEst gradComp xTil xUnder i) xPrev xUnder γ τ η := by rfl

/-- Second component `x̄_t` of `arcsInnerStep`. -/
lemma arcsInnerStep_snd (C : Set E) (D τ γ α p η : ℝ) {n : ℕ} (gradComp : Fin n → E → E)
    (xTil : E) (i : Fin n) (xPrev xBarPrev : E) :
    (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).2 =
      arcsBar α p xBarPrev
        (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).1 xTil := by rfl

/-- Inner-epoch trajectory `k ↦ (x_k, x̄_k)` in epoch `s`, starting at `(x0, xTil)` and driven by
component sample tape `σ : Fin (sched.T s) → Fin n`. -/
def arcsInner (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil : E) (σ : Fin (sched.T s) → Fin n) : ℕ → E × E
  | 0 => (x0, xTil)
  | k + 1 =>
    let prev := arcsInner C D τ sched s gradComp x0 xTil σ k
    if h : k < sched.T s then
      arcsInnerStep C D τ (sched.γ s) (sched.α s) (sched.p s) (sched.η s (k + 1))
        gradComp xTil (σ ⟨k, h⟩) prev.1 prev.2
    else prev

/-- Initial inner state `(x0, xTil)` at step `0`. -/
@[simp]
theorem arcsInner_zero (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil : E) (σ : Fin (sched.T s) → Fin n) :
    arcsInner C D τ sched s gradComp x0 xTil σ 0 = (x0, xTil) := by rfl

/-- Active inner-step transition of `arcsInner` at `k + 1` when `k < sched.T s`. -/
@[simp]
theorem arcsInner_succ_of_lt (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil : E) (σ : Fin (sched.T s) → Fin n)
    {k : ℕ} (hk : k < sched.T s) :
    arcsInner C D τ sched s gradComp x0 xTil σ (k + 1) =
      arcsInnerStep C D τ (sched.γ s) (sched.α s) (sched.p s) (sched.η s (k + 1))
        gradComp xTil (σ ⟨k, hk⟩)
        (arcsInner C D τ sched s gradComp x0 xTil σ k).1
        (arcsInner C D τ sched s gradComp x0 xTil σ k).2 := by simp [arcsInner, hk]

/-- Stationary step of `arcsInner` beyond `sched.T s`. -/
theorem arcsInner_succ_of_ge (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil : E) (σ : Fin (sched.T s) → Fin n)
    {k : ℕ} (hk : sched.T s ≤ k) :
    arcsInner C D τ sched s gradComp x0 xTil σ (k + 1) =
      arcsInner C D τ sched s gradComp x0 xTil σ k := by
  simp [arcsInner, not_lt.2 hk]

/-- Single outer epoch `s` of `ARCS`, mapping `(xPrevEpoch, xTilPrev)` and sample tape `σ` to
`(x^s, x̃^s)` with `x̃^s = (∑_{t=1}^{T_s} θ_{s,t})⁻¹ • ∑_{t=1}^{T_s} θ_{s,t} • x̄_t`. -/
def arcsEpoch (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (xPrevEpoch xTilPrev : E)
    (σ : Fin (sched.T s) → Fin n) : E × E :=
  let traj := arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ
  ((traj (sched.T s)).1,
    (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)⁻¹ •
      ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t • (traj t).2)

/-- Definitional formula for `arcsEpoch`. -/
lemma arcsEpoch_def (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (xPrevEpoch xTilPrev : E)
    (σ : Fin (sched.T s) → Fin n) :
    arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ =
      let traj := arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ
      ((traj (sched.T s)).1,
        (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)⁻¹ •
          ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t • (traj t).2) := by rfl

/-- First output `x^s = x_{T_s}` of `arcsEpoch`. -/
lemma arcsEpoch_fst (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (xPrevEpoch xTilPrev : E)
    (σ : Fin (sched.T s) → Fin n) :
    (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 =
      (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ (sched.T s)).1 := by rfl

/-- Second output `x̃^s` of `arcsEpoch`. -/
lemma arcsEpoch_snd (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ}
    (gradComp : Fin n → E → E) (xPrevEpoch xTilPrev : E)
    (σ : Fin (sched.T s) → Fin n) :
    (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 =
      (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)⁻¹ •
        ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t •
          (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 := by rfl

/-- Finite sample-tape type for `S` outer epochs with inner-loop lengths `T (s.1 + 1)` and `n`
components. -/
abbrev ArcsTape (T : ℕ → ℕ) (n S : ℕ) : Type :=
  (s : Fin S) → Fin (T (s.1 + 1)) → Fin n

/-- Multi-epoch `ARCS` execution returning `(x^S, x̃^S)` from initial pair `(x0, xTil0)` along
sample tape `ω : ArcsTape sched.T n S`. -/
def arcsRun (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil0 : E) :
    (S : ℕ) → ArcsTape sched.T n S → E × E
  | 0, _ => (x0, xTil0)
  | S + 1, ω =>
    let prev := arcsRun C D τ sched gradComp x0 xTil0 S (fun s ↦ ω s.castSucc)
    arcsEpoch C D τ sched (S + 1) gradComp prev.1 prev.2 (ω (Fin.last S))

/-- Initial state of `arcsRun` at `S = 0`. -/
@[simp]
theorem arcsRun_zero (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil0 : E) (ω : ArcsTape sched.T n 0) :
    arcsRun C D τ sched gradComp x0 xTil0 0 ω = (x0, xTil0) := by rfl

/-- Epoch transition of `arcsRun` from `S` to `S + 1`. -/
@[simp]
theorem arcsRun_succ (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ}
    (gradComp : Fin n → E → E) (x0 xTil0 : E) (S : ℕ) (ω : ArcsTape sched.T n (S + 1)) :
    arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω =
      let prev := arcsRun C D τ sched gradComp x0 xTil0 S (fun s ↦ ω s.castSucc)
      arcsEpoch C D τ sched (S + 1) gradComp prev.1 prev.2 (ω (Fin.last S)) := by rfl

end Trajectory

/-- Uniform probability measure on the finite sample-tape space `ArcsTape T n S`. -/
def arcsMeasure (T : ℕ → ℕ) (n S : ℕ) : Measure (ArcsTape T n S) :=
  ((Fintype.card (ArcsTape T n S) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional formula for `arcsMeasure`. -/
lemma arcsMeasure_def (T : ℕ → ℕ) (n S : ℕ) :
    arcsMeasure T n S = ((Fintype.card (ArcsTape T n S) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

private def arcsTapeSuccEquiv (T : ℕ → ℕ) (n S : ℕ) :
    ArcsTape T n S × (Fin (T (S + 1)) → Fin n) ≃ ArcsTape T n (S + 1) where
  toFun p := Fin.lastCases (motive := fun s : Fin (S + 1) ↦ Fin (T (s.1 + 1)) → Fin n) p.2 p.1
  invFun ω := (fun s ↦ ω s.castSucc, ω (Fin.last S))
  left_inv := fun ⟨ωPrev, σ⟩ ↦ by
    ext s j
    · simp only [Fin.lastCases_castSucc]
    · simp only [Fin.lastCases_last]
  right_inv ω := funext fun s ↦ by
    induction s using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast s₀ => simp only [Fin.lastCases_castSucc]

private lemma card_arcsTape_succ (T : ℕ → ℕ) (n S : ℕ) :
    Fintype.card (ArcsTape T n (S + 1)) = Fintype.card (ArcsTape T n S) * n ^ T (S + 1) := by
  rw [← Fintype.card_congr (arcsTapeSuccEquiv T n S), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_arcsTape_pos (T : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (S : ℕ) :
    0 < Fintype.card (ArcsTape T n S) := by
  induction S with
  | zero =>
    have hcard : Fintype.card (ArcsTape T n 0) = 1 := by simp [ArcsTape]
    omega
  | succ S ih => rw [card_arcsTape_succ]; exact Nat.mul_pos ih (pow_pos hn _)

/-- Whenever `0 < n`, `arcsMeasure T n S` is a probability measure. -/
theorem isProbabilityMeasure_arcsMeasure (T : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (S : ℕ) :
    IsProbabilityMeasure (arcsMeasure T n S) := by
  have hpos := card_arcsTape_pos T hn S
  refine ⟨?_⟩
  rw [arcsMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral with respect to `arcsMeasure T n S` equals the uniform finite average over
`ArcsTape T n S`. -/
theorem integral_arcsMeasure_eq_avg (T : ℕ → ℕ) (n S : ℕ) (φ : ArcsTape T n S → ℝ) :
    ∫ ω, φ ω ∂arcsMeasure T n S =
      ((Fintype.card (ArcsTape T n S) : ℝ))⁻¹ * ∑ ω : ArcsTape T n S, φ ω := by
  rw [arcsMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Monotonicity of Bochner expectation under `arcsMeasure T n S`. -/
theorem integral_arcsMeasure_mono {T : ℕ → ℕ} {n S : ℕ} {φ ψ : ArcsTape T n S → ℝ}
    (hle : ∀ ω : ArcsTape T n S, φ ω ≤ ψ ω) :
    ∫ ω, φ ω ∂arcsMeasure T n S ≤ ∫ ω, ψ ω ∂arcsMeasure T n S := by
  rw [integral_arcsMeasure_eq_avg, integral_arcsMeasure_eq_avg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hle ω)
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- At `S = 0`, the `arcsMeasure` expectation of `Φ (arcsRun ... 0 ω)` equals `Φ (x0, xTil0)`. -/
theorem integral_arcsMeasure_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ} (gradComp : Fin n → E → E)
    (x0 xTil0 : E) (Φ : E × E → ℝ) :
    ∫ ω, Φ (arcsRun C D τ sched gradComp x0 xTil0 0 ω) ∂arcsMeasure sched.T n 0 =
      Φ (x0, xTil0) := by
  rw [integral_arcsMeasure_eq_avg]; simp

/-- Tower / Fubini decomposition of expectation at epoch `S + 1`: splits `arcsMeasure` over
`(S + 1)` epochs into outer expectation over `ArcsTape sched.T n S` and uniform inner average
over `σ : Fin (sched.T (S + 1)) → Fin n`. -/
theorem integral_arcsMeasure_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ} (gradComp : Fin n → E → E)
    (x0 xTil0 : E) (S : ℕ) (Φ : E × E → ℝ) :
    ∫ ω, Φ (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω)
        ∂arcsMeasure sched.T n (S + 1) =
      ∫ ωPrev,
        (((n ^ sched.T (S + 1) : ℕ) : ℝ)⁻¹ *
          ∑ σ : Fin (sched.T (S + 1)) → Fin n,
            Φ (arcsEpoch C D τ sched (S + 1) gradComp
              (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).1
              (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).2 σ))
        ∂arcsMeasure sched.T n S := by
  rw [integral_arcsMeasure_eq_avg, integral_arcsMeasure_eq_avg, card_arcsTape_succ]
  let e := arcsTapeSuccEquiv sched.T n S
  have hsum :
      ∑ ω : ArcsTape sched.T n (S + 1), Φ (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω) =
        ∑ ωPrev : ArcsTape sched.T n S, ∑ σ : Fin (sched.T (S + 1)) → Fin n,
          Φ (arcsEpoch C D τ sched (S + 1) gradComp
            (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).1
            (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).2 σ) := by
    rw [← Fintype.sum_equiv e
      (fun p ↦ Φ (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) (e p)))
      (fun ω ↦ Φ (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ωPrev _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    change Φ (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) (arcsTapeSuccEquiv sched.T n S
      (ωPrev, σ))) = _
    rw [arcsRun_succ]
    simp only [arcsTapeSuccEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [hsum, ← Finset.mul_sum, Nat.cast_mul, mul_inv]; ring

section InnerSplittingAndFeasibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma arcsInner_update_of_le (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ)
    {n : ℕ} (gradComp : Fin n → E → E) (x0 xTil : E) (σ : Fin (sched.T s) → Fin n)
    (j : Fin (sched.T s)) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      arcsInner C D τ sched s gradComp x0 xTil (Function.update σ j i) r =
        arcsInner C D τ sched s gradComp x0 xTil σ r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkm : k < sched.T s := lt_of_lt_of_le (by omega) j.2.le
    have hkj : (⟨k, hkm⟩ : Fin (sched.T s)) ≠ j := fun h ↦ by
      have hval : k = j.1 := congrArg Fin.val h; omega
    rw [arcsInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkm,
      arcsInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkm, Function.update_of_ne hkj, ih (by omega)]

/-- Inner-tape conditional expectation splitting: for any `k < sched.T s`, averaging a function of
`arcsInner ... σ (k + 1)` uniformly over `σ : Fin (sched.T s) → Fin n` equals averaging its
one-step conditional average over `i : Fin n` given `arcsInner ... σ k`. -/
theorem arcsInner_avg_step_eq (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ)
    {n : ℕ} (hn : 0 < n) (gradComp : Fin n → E → E) (x0 xTil : E)
    {k : ℕ} (hk : k < sched.T s) (ψ : E × E → ℝ) :
    (((n ^ sched.T s : ℕ) : ℝ))⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ψ (arcsInner C D τ sched s gradComp x0 xTil σ (k + 1)) =
      (((n ^ sched.T s : ℕ) : ℝ))⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ψ (arcsInnerStep C D τ (sched.γ s) (sched.α s) (sched.p s) (sched.η s (k + 1))
              gradComp xTil i
              (arcsInner C D τ sched s gradComp x0 xTil σ k).1
              (arcsInner C D τ sched s gradComp x0 xTil σ k).2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let j : Fin (sched.T s) := ⟨k, hk⟩
  set inn := fun σ ↦ arcsInner C D τ sched s gradComp x0 xTil σ
  set st := arcsInnerStep C D τ (sched.γ s) (sched.α s) (sched.p s) (sched.η s (k + 1))
    gradComp xTil
  have hinv : ∀ p : (Fin (sched.T s) → Fin n) × Fin n,
      (Function.update (Function.update p.1 j p.2) j (p.1 j),
        Function.update p.1 j p.2 j) = p :=
    fun ⟨σ, i⟩ ↦ Prod.ext (by ext r; by_cases hr : r = j <;> simp [hr]) (by simp)
  let e : (Fin (sched.T s) → Fin n) × Fin n ≃ (Fin (sched.T s) → Fin n) × Fin n :=
    ⟨fun p ↦ (Function.update p.1 j p.2, p.1 j),
      fun p ↦ (Function.update p.1 j p.2, p.1 j), hinv, hinv⟩
  have hsum_eq : ∑ σ : Fin (sched.T s) → Fin n, ∑ i : Fin n, ψ (st i (inn σ k).1 (inn σ k).2) =
      (n : ℝ) * ∑ σ : Fin (sched.T s) → Fin n, ψ (inn σ (k + 1)) := calc
    ∑ σ, ∑ i, ψ (st i (inn σ k).1 (inn σ k).2)
      = ∑ p : (Fin (sched.T s) → Fin n) × Fin n, ψ (st p.2 (inn p.1 k).1 (inn p.1 k).2) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin (sched.T s) → Fin n) × Fin n,
          ψ (st ((e p).1 j) (inn (e p).1 k).1 (inn (e p).1 k).2) := by
          refine Finset.sum_congr rfl fun ⟨σ, i⟩ _ ↦ ?_
          have hupd : inn (Function.update σ j i) k = inn σ k :=
            arcsInner_update_of_le C D τ sched s gradComp x0 xTil σ j i k le_rfl
          change ψ (st i (inn σ k).1 (inn σ k).2) =
            ψ (st (Function.update σ j i j) (inn (Function.update σ j i) k).1
              (inn (Function.update σ j i) k).2)
          rw [Function.update_self, hupd]
    _ = ∑ p : (Fin (sched.T s) → Fin n) × Fin n, ψ (st (p.1 j) (inn p.1 k).1 (inn p.1 k).2) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ σ : Fin (sched.T s) → Fin n, ∑ _i : Fin n, ψ (inn σ (k + 1)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [show inn σ (k + 1) = st (σ j) (inn σ k).1 (inn σ k).2 from
            arcsInner_succ_of_lt C D τ sched s gradComp x0 xTil σ hk]
    _ = (n : ℝ) * ∑ σ : Fin (sched.T s) → Fin n, ψ (inn σ (k + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
  change (((n ^ sched.T s : ℕ) : ℝ))⁻¹ * ∑ σ, ψ (inn σ (k + 1)) =
    (((n ^ sched.T s : ℕ) : ℝ))⁻¹ * ∑ σ, ((n : ℝ)⁻¹ * ∑ i, ψ (st i (inn σ k).1 (inn σ k).2))
  rw [← Finset.mul_sum, hsum_eq]; field_simp [hn_pos.ne']

/-- Feasibility invariant for `arcsInnerStep`: both `xCurr` and `xBarCurr` belong to `C`. -/
theorem arcsInnerStep_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (τ γ : ℝ)
    {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) (h1αp : 0 ≤ 1 - α - p) (η : ℝ) {n : ℕ}
    (gradComp : Fin n → E → E) {xTil xPrev xBarPrev : E} (hxTil : xTil ∈ C)
    (hxPrev : xPrev ∈ C) (hxBarPrev : xBarPrev ∈ C) (i : Fin n) :
    (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).1 ∈ C ∧
      (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).2 ∈ C := by
  have hxCurr : (arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev).1 ∈ C :=
    condGSolve_mem hC _ hxPrev _ γ τ η
  exact ⟨hxCurr, arcsBar_mem hC.convex hα hp h1αp hxBarPrev hxCurr hxTil⟩

/-- Feasibility invariant for `arcsInner`: every inner iterate pair `(x_k, x̄_k)` lies in
`C × C`. -/
theorem arcsInner_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (τ : ℝ)
    (sched : ArcsSchedule) (s : ℕ) (hα : 0 ≤ sched.α s) (hp : 0 ≤ sched.p s)
    (h1αp : 0 ≤ 1 - sched.α s - sched.p s) {n : ℕ} (gradComp : Fin n → E → E)
    {x0 xTil : E} (hx0 : x0 ∈ C) (hxTil : xTil ∈ C) (σ : Fin (sched.T s) → Fin n) (k : ℕ) :
    (arcsInner C D τ sched s gradComp x0 xTil σ k).1 ∈ C ∧
      (arcsInner C D τ sched s gradComp x0 xTil σ k).2 ∈ C := by
  induction k with
  | zero => exact ⟨hx0, hxTil⟩
  | succ k ih =>
    by_cases hk : k < sched.T s
    · rw [arcsInner_succ_of_lt _ _ _ _ _ _ _ _ _ hk]
      exact arcsInnerStep_mem hC τ (sched.γ s) hα hp h1αp (sched.η s (k + 1)) gradComp
        hxTil ih.1 ih.2 (σ ⟨k, hk⟩)
    · rwa [arcsInner_succ_of_ge _ _ _ _ _ _ _ _ _ (not_lt.1 hk)]

/-- Feasibility invariant for `arcsEpoch`: both `x^s` and `x̃^s` belong to `C`. -/
theorem arcsEpoch_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (τ : ℝ)
    (sched : ArcsSchedule) (s : ℕ) (hα : 0 ≤ sched.α s) (hp : 0 ≤ sched.p s)
    (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hθ_nn : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t) {n : ℕ}
    (gradComp : Fin n → E → E) {xPrevEpoch xTilPrev : E}
    (hxPrev : xPrevEpoch ∈ C) (hxTil : xTilPrev ∈ C) (σ : Fin (sched.T s) → Fin n) :
    (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 ∈ C ∧
      (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 ∈ C := by
  refine ⟨(arcsInner_mem hC τ sched s hα hp h1αp gradComp hxPrev hxTil σ (sched.T s)).1, ?_⟩
  rw [arcsEpoch_snd]
  set W : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
  have hrew : W⁻¹ • ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t •
        (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 =
      ∑ t ∈ Finset.Icc 1 (sched.T s), (W⁻¹ * sched.θ s t) •
        (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul ..).symm
  rw [hrew]
  refine hC.convex.sum_mem (fun t ht ↦ mul_nonneg (inv_nonneg.2 hθ_pos.le) (hθ_nn t ht)) ?_
    (fun t _ ↦ (arcsInner_mem hC τ sched s hα hp h1αp gradComp hxPrev hxTil σ t).2)
  rw [← Finset.mul_sum, inv_mul_cancel₀ hθ_pos.ne']

/-- Multi-epoch feasibility invariant for `arcsRun`: when schedule weights are valid on epochs
`1 ≤ s ≤ S`, `(x^S, x̃^S)` stays in `C × C` for every sample tape `ω`. -/
theorem arcsRun_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (τ : ℝ)
    (sched : ArcsSchedule) {n : ℕ} (gradComp : Fin n → E → E) {x0 xTil0 : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) {S : ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.α s)
    (hp : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.p s)
    (h1αp : ∀ s ∈ Finset.Icc 1 S, 0 ≤ 1 - sched.α s - sched.p s)
    (hθ_nn : ∀ s ∈ Finset.Icc 1 S, ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθ_pos : ∀ s ∈ Finset.Icc 1 S, 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    (ω : ArcsTape sched.T n S) :
    (arcsRun C D τ sched gradComp x0 xTil0 S ω).1 ∈ C ∧
      (arcsRun C D τ sched gradComp x0 xTil0 S ω).2 ∈ C := by
  induction S with
  | zero => exact ⟨hx0, hxTil0⟩
  | succ S ih =>
    have hsub : ∀ s ∈ Finset.Icc 1 S, s ∈ Finset.Icc 1 (S + 1) := fun s hs ↦ by
      simp only [Finset.mem_Icc] at hs ⊢; omega
    have htop : S + 1 ∈ Finset.Icc 1 (S + 1) := by simp
    have hprev := ih (fun s hs ↦ hα s (hsub s hs)) (fun s hs ↦ hp s (hsub s hs))
      (fun s hs ↦ h1αp s (hsub s hs)) (fun s hs ↦ hθ_nn s (hsub s hs))
      (fun s hs ↦ hθ_pos s (hsub s hs)) (fun s ↦ ω s.castSucc)
    exact arcsEpoch_mem hC τ sched (S + 1) (hα _ htop) (hp _ htop) (h1αp _ htop)
      (hθ_nn _ htop) (hθ_pos _ htop) gradComp hprev.1 hprev.2 (ω (Fin.last S))

/-- Jensen inequality for the averaged epoch snapshot `x̃^s = (arcsEpoch ...).2` of a convex
finite-sum objective `finiteSumObj f`. -/
theorem finiteSumObj_arcsEpoch_snd_le {n : ℕ} {f : Fin n → E → ℝ}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i)) (C : Set E) (D τ : ℝ)
    (sched : ArcsSchedule) (s : ℕ) (hθ_nn : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    (gradComp : Fin n → E → E) (xPrevEpoch xTilPrev : E) (σ : Fin (sched.T s) → Fin n) :
    finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 ≤
      (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)⁻¹ *
        ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t *
          finiteSumObj f (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 := by
  set W : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
  set traj := arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ
  have hsum := (convexOn_finiteSumObj hconv).map_sum_le (t := Finset.Icc 1 (sched.T s))
    (w := fun t ↦ W⁻¹ * sched.θ s t) (p := fun t ↦ (traj t).2)
    (fun t ht ↦ mul_nonneg (inv_nonneg.2 hθ_pos.le) (hθ_nn t ht))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hθ_pos.ne']) (fun _ _ ↦ mem_univ _)
  have hrew : ∑ t ∈ Finset.Icc 1 (sched.T s), (W⁻¹ * sched.θ s t) • (traj t).2 =
      (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 := by
    rw [arcsEpoch_snd, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul ..
  rw [hrew] at hsum
  exact hsum.trans_eq (by simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum])

end InnerSplittingAndFeasibility

/-- Total component gradient query oracle calls `∑_{s=1}^S (n + 2 * T_s)` over `S` epochs of
first-order `ARCS`. -/
def arcsGQOCalls (T : ℕ → ℕ) (n S : ℕ) : ℕ := ∑ s ∈ Finset.Icc 1 S, (n + 2 * T s)

/-- Definitional formula for `arcsGQOCalls`. -/
lemma arcsGQOCalls_def (T : ℕ → ℕ) (n S : ℕ) :
    arcsGQOCalls T n S = ∑ s ∈ Finset.Icc 1 S, (n + 2 * T s) := by rfl

/-- Total component function query oracle calls `2 * d * arcsGQOCalls T n S` over `S` epochs of
zeroth-order `ARCS` in dimension `d`. -/
def arcsFQOCalls (T : ℕ → ℕ) (n d S : ℕ) : ℕ := 2 * d * arcsGQOCalls T n S

/-- Definitional formula for `arcsFQOCalls`. -/
lemma arcsFQOCalls_def (T : ℕ → ℕ) (n d S : ℕ) :
    arcsFQOCalls T n d S = 2 * d * arcsGQOCalls T n S := by rfl

/-- Upper bound `∑_{s=1}^S ∑_{t=1}^{T_s} (condGStepsBound (sched.γ s) τ D (sched.η s t) + 1)` on
total linear optimization oracle calls over `S` epochs of `ARCS`. -/
def arcsLOCalls (sched : ArcsSchedule) (τ D : ℝ) (S : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 S, ∑ t ∈ Finset.Icc 1 (sched.T s),
    (condGStepsBound (sched.γ s) τ D (sched.η s t) + 1)

/-- Definitional formula for `arcsLOCalls`. -/
lemma arcsLOCalls_def (sched : ArcsSchedule) (τ D : ℝ) (S : ℕ) :
    arcsLOCalls sched τ D S =
      ∑ s ∈ Finset.Icc 1 S, ∑ t ∈ Finset.Icc 1 (sched.T s),
        (condGStepsBound (sched.γ s) τ D (sched.η s t) + 1) := by rfl

end ArcsAlgorithmAndMeasure

/-! ### Appendix D (``): Variance-Reduction Bounds for `arcsDelta` -/

section VarianceReduction

/-- Stochastic gradient residual
`arcsDelta gradComp gObj xTil xUnder i = katyushaGradEst gradComp xTil xUnder i - gObj xUnder`. -/
def arcsDelta {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (gradComp : Fin n → E → E) (gObj : E → E) (xTil xUnder : E) (i : Fin n) : E :=
  katyushaGradEst gradComp xTil xUnder i - gObj xUnder

/-- Definitional formula for `arcsDelta`. -/
lemma arcsDelta_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (gradComp : Fin n → E → E) (gObj : E → E) (xTil xUnder : E) (i : Fin n) :
    arcsDelta gradComp gObj xTil xUnder i =
      katyushaGradEst gradComp xTil xUnder i - gObj xUnder := by rfl

/-- Evaluation of `arcsDelta`. -/
@[simp]
lemma arcsDelta_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (gradComp : Fin n → E → E) (gObj : E → E) (xTil xUnder : E) (i : Fin n) :
    arcsDelta gradComp gObj xTil xUnder i =
      katyushaGradEst gradComp xTil xUnder i - gObj xUnder := by rfl

/-- First-order unbiasedness: for `0 < n`, the uniform average of
`arcsDelta g (finiteSumGrad g) xTil xUnder` over `i : Fin n` is `0`. -/
theorem arcsDelta_fo_avg_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) (g : Fin n → E → E) (xTil xUnder : E) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, arcsDelta g (finiteSumGrad g) xTil xUnder i = 0 := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [arcsDelta_apply, katyushaGradEst_def, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_sub, smul_sub, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, inv_mul_cancel₀ hnR, one_smul, one_smul]
  simp only [finiteSumGrad_def]; abel

/-- First-order variance-reduction bound: for `0 < n` and convex `L`-smooth components `f i`,
`n⁻¹ * ∑ i, ‖arcsDelta g (finiteSumGrad g) xTil xUnder i‖ ^ 2 ≤
2 * L * (finiteSumObj f xTil - linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil)`. -/
theorem arcsDelta_fo_var_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) (xTil xUnder : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖arcsDelta g (finiteSumGrad g) xTil xUnder i‖ ^ 2 ≤
      2 * L * (finiteSumObj f xTil -
        linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil) := by
  have hvar := katyushaGradEst_variance_le hn hconv hsmooth xTil xUnder
  have hcongr : ∑ i : Fin n, ‖arcsDelta g (finiteSumGrad g) xTil xUnder i‖ ^ 2 =
      ∑ i : Fin n, ‖finiteSumGrad g xUnder - katyushaGradEst g xTil xUnder i‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [arcsDelta_apply, norm_sub_rev]
  rw [hcongr, linApprox_apply]; linarith

/-- Zeroth-order conditional expectation of `arcsDelta`: for `0 < n`, the uniform average of
`arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder` equals
`centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder`. -/
theorem arcsDelta_zo_avg_eq {n d : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (xTil xUnder : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder i =
      centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [arcsDelta_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [smul_sub, katyushaGradEst_avg_eq hn (arcsZOGrad f μ) xTil xUnder,
    arcsZOGrad_finiteSumGrad_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hnR, one_smul]

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [parallelogram_law_with_norm ℝ u v, sq_nonneg ‖u - v‖]

private lemma avg_norm_sub_avg_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (W : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W i - (n : ℝ)⁻¹ • ∑ j : Fin n, W j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set m : E := (n : ℝ)⁻¹ • ∑ j : Fin n, W j
  have hsum_W : ∑ i : Fin n, W i = (n : ℝ) • m := by
    simp only [m, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hexp : ∑ i : Fin n, ‖W i - m‖ ^ 2 = (∑ i : Fin n, ‖W i‖ ^ 2) - (n : ℝ) * ‖m‖ ^ 2 := by
    simp_rw [fun i ↦ norm_sub_sq_real (W i) m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, hsum_W, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn_pos.le)
  rw [hexp]; linarith [mul_nonneg hn_pos.le (sq_nonneg ‖m‖)]

/-- Sharp zeroth-order variance-reduction bound: for `0 < n`, `0 < μ`, and convex `L`-smooth
components `f i`, the conditional variance of `arcsDelta (arcsZOGrad f μ) (finiteSumGrad g)` is at
most `4 * L * (finiteSumObj f xTil - linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil) +
2 * μ ^ 2 * L ^ 2 * d`. -/
theorem arcsDelta_zo_var_le_sharp {n d : ℕ} (hn : 0 < n) {L μ : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    (xTil xUnder : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder i -
          (centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder)‖ ^ 2 ≤
      4 * L * (finiteSumObj f xTil -
        linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil) +
        2 * μ ^ 2 * L ^ 2 * (d : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let W : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ centralDiffGrad (f i) μ xUnder - centralDiffGrad (f i) μ xTil
  have hW_avg : (n : ℝ)⁻¹ • ∑ j : Fin n, W j =
      centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad (arcsZOGrad f μ) xTil := by
    simp only [W, Finset.sum_sub_distrib, smul_sub, ← arcsZOGrad_finiteSumGrad_eq]; rfl
  have hcongr : ∑ i : Fin n,
        ‖arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder i -
          (centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder)‖ ^ 2 =
      ∑ i : Fin n, ‖W i - (n : ℝ)⁻¹ • ∑ j : Fin n, W j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hW_avg, arcsDelta_apply, katyushaGradEst_def, arcsZOGrad_apply, arcsZOGrad_apply]
      dsimp only [W]; congr 2; abel
  rw [hcongr]
  refine (avg_norm_sub_avg_sq_le hn W).trans ?_
  have hW_pw : ∀ i : Fin n,
      ‖W i‖ ^ 2 ≤ 2 * ‖g i xTil - g i xUnder‖ ^ 2 + 2 * (μ ^ 2 * L ^ 2 * (d : ℝ)) := fun i ↦ by
    let A := g i xUnder - g i xTil
    let Z := (centralDiffGrad (f i) μ xUnder - g i xUnder) -
      (centralDiffGrad (f i) μ xTil - g i xTil)
    have hsplit : W i = A + Z := by dsimp only [W, A, Z]; abel
    have h1 := norm_add_sq_le_two_mul A Z
    have h2 := norm_add_sq_le_two_mul (centralDiffGrad (f i) μ xUnder - g i xUnder)
      (-(centralDiffGrad (f i) μ xTil - g i xTil))
    rw [← sub_eq_add_neg, norm_neg] at h2
    rw [hsplit]; rw [show ‖A‖ = ‖g i xTil - g i xUnder‖ from norm_sub_rev _ _] at h1
    linarith [norm_centralDiffGrad_sub_sq_le_quarter (hsmooth i) hμ xUnder,
      norm_centralDiffGrad_sub_sq_le_quarter (hsmooth i) hμ xTil]
  have havg_W : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖W i‖ ^ 2 ≤
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xTil - g i xUnder‖ ^ 2) +
        2 * μ ^ 2 * L ^ 2 * (d : ℝ) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hW_pw i)
      (inv_nonneg.2 hn_pos.le)).trans_eq (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne'])
  have hbreg := avg_norm_grad_sub_sq_le hn hconv hsmooth xTil xUnder
  rw [linApprox_apply]; linarith

/-- Zeroth-order variance-reduction bound with constants `8 * L` and `12 * μ ^ 2 * L ^ 2 * d`. -/
theorem arcsDelta_zo_var_le {n d : ℕ} (hn : 0 < n) {L μ : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    (xTil xUnder : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder i -
          (centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder)‖ ^ 2 ≤
      8 * L * (finiteSumObj f xTil -
        linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil) +
        12 * μ ^ 2 * L ^ 2 * (d : ℝ) := by
  have hsharp := arcsDelta_zo_var_le_sharp hn hμ hconv hsmooth xTil xUnder
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have htan := (convexOn_finiteSumObj hconv).add_inner_le_of_hasFDerivAt
    ((hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt xUnder) xTil
  have hB_nn : 0 ≤ finiteSumObj f xTil -
      linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil := by
    rw [linApprox_apply]; linarith
  have hμLd_nn : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) := by positivity
  nlinarith

end VarianceReduction

/-! ### Appendix A (`` and ``): Fundamental Descent Lemmas -/

section FundamentalLemmas

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Deterministic subproblem descent inequality for any `CondG` output `xCurr` with `0 ≤ γ`,
`0 ≤ τ`, and feasible comparator `x ∈ C`. -/
theorem arcs_lemma1 {C : Set E} (fObj : E → ℝ) (gObj : E → E) {G xPrev xUnder xCurr x : E}
    {γ τ η : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hout : IsCondGOutput C G xPrev xUnder γ τ η xCurr) (hx : x ∈ C) :
    γ * (linApprox fObj gObj xUnder xCurr - linApprox fObj gObj xUnder x) ≤
      γ * τ / 2 * ‖x - xUnder‖ ^ 2 + 1 / 2 * ‖x - xPrev‖ ^ 2 -
        (1 + γ * τ) / 2 * ‖x - xCurr‖ ^ 2 -
        (1 + γ * τ) / 2 * ‖xCurr - arcsPlus τ γ xPrev xUnder‖ ^ 2 -
        γ * ⟪G - gObj xUnder, xCurr - x⟫ + η := by
  have hstrong := hout.strong_obj_sub_le hx
  simp only [condGObj_apply] at hstrong
  have hinner_G : ⟪G, xCurr⟫ - ⟪G, x⟫ =
      (linApprox fObj gObj xUnder xCurr - linApprox fObj gObj xUnder x) +
        ⟪G - gObj xUnder, xCurr - x⟫ := by
    rw [← inner_sub_right, linApprox_sub_linApprox fObj gObj xUnder xCurr x, inner_sub_left]; ring
  set c : ℝ := γ * τ
  have hc_nn : 0 ≤ c := mul_nonneg hγ hτ
  have h1c_pos : 0 < 1 + c := by linarith
  set a : E := xCurr - xPrev; set b : E := xCurr - xUnder
  have hdiff_plus : xCurr - arcsPlus τ γ xPrev xUnder = (1 + c)⁻¹ • (a + c • b) := by
    rw [arcsPlus_def, show 1 + τ * γ = 1 + c by simp only [c]; ring,
      show τ * γ = c by simp only [c]; ring,
      ← inv_smul_smul₀ h1c_pos.ne' xCurr, ← smul_sub]
    congr 1; simp only [a, b]; module
  have hquad_plus : (1 + c) / 2 * ‖xCurr - arcsPlus τ γ xPrev xUnder‖ ^ 2 ≤
      c / 2 * ‖b‖ ^ 2 + 1 / 2 * ‖a‖ ^ 2 := by
    rw [hdiff_plus, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1c_pos.le), mul_pow]
    have hident : 2 * (1 + c) * (c / 2 * ‖b‖ ^ 2 + 1 / 2 * ‖a‖ ^ 2 -
          (1 + c) / 2 * (((1 + c)⁻¹) ^ 2 * ‖a + c • b‖ ^ 2)) = c * ‖a - b‖ ^ 2 := by
      have h1 : 2 * (1 + c) * ((1 + c) / 2 * (((1 + c)⁻¹) ^ 2 * ‖a + c • b‖ ^ 2)) =
          ‖a + c • b‖ ^ 2 := by field_simp [h1c_pos.ne']
      have h2 : 2 * (1 + c) * (c / 2 * ‖b‖ ^ 2 + 1 / 2 * ‖a‖ ^ 2) =
          (1 + c) * (‖a‖ ^ 2 + c * ‖b‖ ^ 2) := by ring
      rw [mul_sub, h1, h2, norm_add_sq_real a (c • b), norm_smul, Real.norm_of_nonneg hc_nn,
        mul_pow, real_inner_smul_right, norm_sub_sq_real a b]; ring
    have hnn : 0 ≤ c * ‖a - b‖ ^ 2 := mul_nonneg hc_nn (sq_nonneg _)
    rw [← hident] at hnn
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 2 * (1 + c)))
  have hstep1 : γ * (⟪G, xCurr⟫ - ⟪G, x⟫) + (c / 2 * ‖b‖ ^ 2 + 1 / 2 * ‖a‖ ^ 2) ≤
      γ * τ / 2 * ‖x - xUnder‖ ^ 2 + 1 / 2 * ‖x - xPrev‖ ^ 2 -
        (1 + c) / 2 * ‖x - xCurr‖ ^ 2 + η := by dsimp only [a, b, c] at hstrong ⊢; linarith
  rw [hinner_G] at hstep1; dsimp only [c] at hquad_plus hstep1; linarith

private lemma young_inner_sub_quad_le {A γ : ℝ} (hA : 0 < A) (u v : E) :
    -γ * ⟪u, v⟫ - A / 2 * ‖v‖ ^ 2 ≤ γ ^ 2 / (2 * A) * ‖u‖ ^ 2 := by
  have hnn : 0 ≤ A / 2 * ‖v + (γ / A) • u‖ ^ 2 := by positivity
  have hnorm : ‖(γ / A) • u‖ ^ 2 = (γ / A) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_add_sq_real v ((γ / A) • u), hnorm, real_inner_smul_right, real_inner_comm u v] at hnn
  have hexp : A / 2 * (‖v‖ ^ 2 + 2 * (γ / A * ⟪u, v⟫) + (γ / A) ^ 2 * ‖u‖ ^ 2) =
      A / 2 * ‖v‖ ^ 2 + γ * ⟪u, v⟫ + γ ^ 2 / (2 * A) * ‖u‖ ^ 2 := by field_simp [hA.ne']
  linarith

private lemma arcs_step_expected_general_le {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ γ α p η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p) (gradComp : Fin n → E → E)
    (xBarPrev xTil : E) {xPrev x : E} (hxPrev : xPrev ∈ C) (hx : x ∈ C) {b : E}
    (hb : (n : ℝ)⁻¹ • ∑ i : Fin n, arcsDelta gradComp (finiteSumGrad g) xTil
      (arcsUnder τ γ α p xBarPrev xPrev xTil) i = b) :
    let xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
    let st := fun i : Fin n ↦ arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (st i).2 - finiteSumObj f x)) +
        (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        γ / α * (p * linApprox (finiteSumObj f) (finiteSumGrad g) xUnder xTil -
          p * finiteSumObj f x) +
        γ ^ 2 / (2 * (1 + τ * γ - L * α * γ)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖arcsDelta gradComp (finiteSumGrad g) xTil xUnder i - b‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (-γ * ⟪b, (st i).1 - x⟫) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hfs.n_pos
  set F := finiteSumObj f; set G := finiteSumGrad g; set A : ℝ := 1 + τ * γ - L * α * γ
  set xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
  set xPlus := arcsPlus τ γ xPrev xUnder
  set st := fun i : Fin n ↦ arcsInnerStep C D τ γ α p η gradComp xTil i xPrev xBarPrev
  set δ := fun i : Fin n ↦ arcsDelta gradComp G xTil xUnder i
  have hFsmooth := hfs.hasLipschitzGrad
  have h1τγ : 0 < 1 + τ * γ := by positivity
  have h1τγα : 0 < 1 + τ * γ * (1 - α) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hτ hγ.le) (sub_nonneg.2 hα1))
  have hpw : ∀ i : Fin n,
      γ / α * (F (st i).2 - F x) + (1 + τ * γ) / 2 * ‖x - (st i).1‖ ^ 2 ≤
        (γ * (1 - α - p) / α * (F xBarPrev - F x) + 1 / 2 * ‖x - xPrev‖ ^ 2 + η +
          γ / α * (p * linApprox F G xUnder xTil - p * F x)) +
          γ ^ 2 / (2 * A) * ‖δ i - b‖ ^ 2 + (-γ * ⟪b, (st i).1 - x⟫) +
          (-γ * ⟪δ i - b, xPlus - x⟫) := fun i ↦ by
    have hout : IsCondGOutput C (katyushaGradEst gradComp xTil xUnder i) xPrev xUnder γ τ η
        (st i).1 := condGSolve_isCondGOutput hC _ hxPrev xUnder (by linarith) hη
    have hsnd : (st i).2 = (1 - α - p) • xBarPrev + α • (st i).1 + p • xTil := rfl
    have hsub_u : (st i).2 - xUnder = α • ((st i).1 - xPlus) :=
      arcsBar_sub_arcsUnder h1τγ.ne' h1τγα.ne' xBarPrev xPrev (st i).1 xTil
    have hdesc : F (st i).2 ≤ linApprox F G xUnder (st i).2 +
        L / 2 * (α ^ 2 * ‖(st i).1 - xPlus‖ ^ 2) := by
      have hd := hFsmooth.apply_le_add_inner_add_div_norm_sq xUnder (st i).2
      rw [hsub_u, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow,
        show ⟪G xUnder, α • ((st i).1 - xPlus)⟫ = ⟪G xUnder, (st i).2 - xUnder⟫ by
          rw [hsub_u]] at hd
      simpa [F, G, linApprox_apply, add_assoc] using hd
    have haff : linApprox F G xUnder (st i).2 =
        (1 - α - p) * linApprox F G xUnder xBarPrev + α * linApprox F G xUnder (st i).1 +
          p * linApprox F G xUnder xTil := by
      rw [hsnd]; exact linApprox_affine_comb F G xUnder xBarPrev (st i).1 xTil (by ring)
    rw [haff] at hdesc
    have hdesc_s : γ / α * F (st i).2 ≤
        γ * (1 - α - p) / α * linApprox F G xUnder xBarPrev + γ * linApprox F G xUnder (st i).1 +
          γ / α * (p * linApprox F G xUnder xTil) +
          L * α * γ / 2 * ‖(st i).1 - xPlus‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ γ / α)).trans_eq ?_
      field_simp [hα0.ne']
    have hl1 := arcs_lemma1 F G hγ.le hτ hout hx
    change _ ≤ _ - _ - γ * ⟪δ i, (st i).1 - x⟫ + η at hl1
    have hbar_le : γ * (1 - α - p) / α * linApprox F G xUnder xBarPrev ≤
        γ * (1 - α - p) / α * F xBarPrev := mul_le_mul_of_nonneg_left
      (by rw [linApprox_apply]
          exact hfs.convexOn.add_inner_le_of_hasFDerivAt (hFsmooth.hasFDerivAt xUnder) xBarPrev)
      (by positivity)
    have hx_le : γ * linApprox F G xUnder x + γ * τ / 2 * ‖x - xUnder‖ ^ 2 ≤ γ * F x := by
      have hm := mul_le_mul_of_nonneg_left
        (hstrong.add_inner_add_half_le_of_hasFDerivAt (hFsmooth.hasFDerivAt xUnder) x) hγ.le
      rw [linApprox_apply]; linarith
    have hFx_split : γ / α * F x =
        γ * (1 - α - p) / α * F x + γ * F x + γ / α * (p * F x) := by
      field_simp [hα0.ne']; ring
    have hyoung := young_inner_sub_quad_le (γ := γ) hden (δ i - b) ((st i).1 - xPlus)
    have hsplit_in : ⟪δ i, (st i).1 - x⟫ =
        ⟪δ i - b, (st i).1 - xPlus⟫ + ⟪δ i - b, xPlus - x⟫ + ⟪b, (st i).1 - x⟫ := by
      have hd : δ i = (δ i - b) + b := by abel
      have hx_s : (st i).1 - x = ((st i).1 - xPlus) + (xPlus - x) := by abel
      calc ⟪δ i, (st i).1 - x⟫ = ⟪(δ i - b) + b, (st i).1 - x⟫ := by rw [← hd]
        _ = ⟪δ i - b, (st i).1 - x⟫ + ⟪b, (st i).1 - x⟫ := inner_add_left ..
        _ = ⟪δ i - b, ((st i).1 - xPlus) + (xPlus - x)⟫ + ⟪b, (st i).1 - x⟫ := by rw [← hx_s]
        _ = ⟪δ i - b, (st i).1 - xPlus⟫ + ⟪δ i - b, xPlus - x⟫ + ⟪b, (st i).1 - x⟫ := by
            rw [inner_add_right]
    have hτγ : (1 + γ * τ) / 2 * ‖x - (st i).1‖ ^ 2 =
        (1 + τ * γ) / 2 * ‖x - (st i).1‖ ^ 2 := by ring
    have hplus_norm : (1 + γ * τ) / 2 * ‖(st i).1 - arcsPlus τ γ xPrev xUnder‖ ^ 2 =
        (1 + τ * γ) / 2 * ‖(st i).1 - xPlus‖ ^ 2 := by
      change (1 + γ * τ) / 2 * ‖(st i).1 - xPlus‖ ^ 2 = _; ring
    have hquad_comb : (1 + γ * τ) / 2 * ‖(st i).1 - arcsPlus τ γ xPrev xUnder‖ ^ 2 -
        L * α * γ / 2 * ‖(st i).1 - xPlus‖ ^ 2 =
        (1 + τ * γ - L * α * γ) / 2 * ‖(st i).1 - xPlus‖ ^ 2 := by
      rw [hplus_norm]; ring
    have hlin_sub : γ * (linApprox F G xUnder (st i).1 - linApprox F G xUnder x) =
        γ * linApprox F G xUnder (st i).1 - γ * linApprox F G xUnder x := by ring
    have hγin : -γ * ⟪δ i, (st i).1 - x⟫ =
        -γ * ⟪δ i - b, (st i).1 - xPlus⟫ + (-γ * ⟪δ i - b, xPlus - x⟫) +
          (-γ * ⟪b, (st i).1 - x⟫) := by
      rw [hsplit_in]; ring
    rw [hlin_sub, hτγ, hplus_norm] at hl1
    rw [show γ * ⟪δ i, (st i).1 - x⟫ =
        γ * ⟪δ i - b, (st i).1 - xPlus⟫ + γ * ⟪δ i - b, xPlus - x⟫ + γ * ⟪b, (st i).1 - x⟫ by
          rw [hsplit_in]; ring] at hl1
    dsimp only [A] at *
    linarith
  have hsum_zero : ∑ i : Fin n, ⟪δ i - b, xPlus - x⟫ = 0 := by
    have hsum_δb : ∑ i : Fin n, (δ i - b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, show ∑ i : Fin n, δ i = (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i, δ i) by
          rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul], hb, sub_self]
    rw [← sum_inner, hsum_δb, inner_zero_left]
  have havg_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    hpw i) (inv_nonneg.2 hn_pos.le)
  refine (le_of_eq ?_).trans (havg_le.trans_eq ?_)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring

/-- One-step first-order conditional expectation bound for `arcsInnerStep`: under
`HasBoundedDiam`, `IsConvexSmoothFiniteSum`, and `StrongConvexOn univ τ (finiteSumObj f)`
(`0 ≤ τ`), when `0 < 1 + τ * γ - L * α * γ`, `0 ≤ 1 - α - p`, and
`0 ≤ p - L * α * γ / (1 + τ * γ - L * α * γ)`, the uniform expectation over `i : Fin n` satisfies
the recursive `ARCS` potential inequality. -/
theorem arcs_lemma2_fo {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ γ α p η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 ≤ p - L * α * γ / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : E) {xPrev x : E} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η := by
  set F := finiteSumObj f; set G := finiteSumGrad g; set A : ℝ := 1 + τ * γ - L * α * γ
  set xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
  have hexp := arcs_step_expected_general_le hC hfs hτ hstrong hα0 hα1 hγ hη hden h1αp g
    xBarPrev xTil hxPrev hx (arcsDelta_fo_avg_eq_zero hfs.n_pos g xTil xUnder)
  simp only [sub_zero, inner_zero_left, mul_zero, Finset.sum_const_zero, add_zero] at hexp
  have hvar := mul_le_mul_of_nonneg_left
    (arcsDelta_fo_var_le hfs.n_pos hfs.convex_comp hfs.smooth_comp xTil xUnder)
    (by positivity : 0 ≤ γ ^ 2 / (2 * A))
  have htan_til : linApprox F G xUnder xTil ≤ F xTil := by
    rw [linApprox_apply]
    exact hfs.convexOn.add_inner_le_of_hasFDerivAt (hfs.hasLipschitzGrad.hasFDerivAt xUnder) xTil
  have halg : γ / α * (p * linApprox F G xUnder xTil - p * F x) +
        γ ^ 2 / (2 * A) * (2 * L * (F xTil - linApprox F G xUnder xTil)) =
      γ * p / α * (F xTil - F x) -
        γ / α * (p - L * α * γ / A) * (F xTil - linApprox F G xUnder xTil) := by
    field_simp [hα0.ne', hden.ne']; ring
  have hnn : 0 ≤ γ / α * (p - L * α * γ / A) * (F xTil - linApprox F G xUnder xTil) :=
    mul_nonneg (mul_nonneg (by positivity) hp_cond) (sub_nonneg.2 htan_til)
  dsimp only [F, G, A, xUnder] at hexp ⊢; linarith

/-- Strict-inequality variant of `arcs_lemma2_fo` under
`0 < p - L * α * γ / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma2_fo_strict {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ γ α p η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 < p - L * α * γ / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : E) {xPrev x : E} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η :=
  arcs_lemma2_fo hC hfs hτ hstrong hα0 hα1 hγ hη hden h1αp hp_cond.le xBarPrev xTil hxPrev hx

end GeneralInnerProduct

section ZerothOrderStep

/-- Sharp one-step zeroth-order conditional expectation bound for `arcsInnerStep` on
`EuclideanSpace ℝ (Fin d)` under `0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ)`, yielding the
sharp smoothing error `γ ^ 2 * μ ^ 2 * L ^ 2 * d / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma2_zo_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ γ α p η μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hμ : 0 < μ)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : EuclideanSpace ℝ (Fin d))
    {xPrev x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f
          (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (-γ * ⟪centralDiffGrad (finiteSumObj f) μ
              (arcsUnder τ γ α p xBarPrev xPrev xTil) -
            finiteSumGrad g (arcsUnder τ γ α p xBarPrev xPrev xTil),
            (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1 - x⟫) +
        γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by
  set F := finiteSumObj f; set G := finiteSumGrad g; set A : ℝ := 1 + τ * γ - L * α * γ
  set xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
  have hexp := arcs_step_expected_general_le hC hfs hτ hstrong hα0 hα1 hγ hη hden h1αp
    (arcsZOGrad f μ) xBarPrev xTil hxPrev hx
    (arcsDelta_zo_avg_eq hfs.n_pos f g μ xTil xUnder)
  have hvar := mul_le_mul_of_nonneg_left
    (arcsDelta_zo_var_le_sharp hfs.n_pos hμ hfs.convex_comp hfs.smooth_comp xTil xUnder)
    (by positivity : 0 ≤ γ ^ 2 / (2 * A))
  have htan_til : linApprox F G xUnder xTil ≤ F xTil := by
    rw [linApprox_apply]
    exact hfs.convexOn.add_inner_le_of_hasFDerivAt (hfs.hasLipschitzGrad.hasFDerivAt xUnder) xTil
  have halg : γ / α * (p * linApprox F G xUnder xTil - p * F x) +
        γ ^ 2 / (2 * A) * (4 * L * (F xTil - linApprox F G xUnder xTil) +
          2 * μ ^ 2 * L ^ 2 * (d : ℝ)) =
      γ * p / α * (F xTil - F x) + γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / A -
        γ / α * (p - 2 * α * γ * L / A) * (F xTil - linApprox F G xUnder xTil) := by
    field_simp [hα0.ne', hden.ne']; ring
  have hnn : 0 ≤ γ / α * (p - 2 * α * γ * L / A) * (F xTil - linApprox F G xUnder xTil) :=
    mul_nonneg (mul_nonneg (by positivity) hp_cond) (sub_nonneg.2 htan_til)
  dsimp only [F, G, A, xUnder] at hexp ⊢; linarith

/-- One-step zeroth-order conditional expectation bound with the weaker constant `6` and strict
parameter condition `0 < p - 4 * α * γ * L / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma2_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ γ α p η μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hμ : 0 < μ)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 < p - 4 * α * γ * L / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : EuclideanSpace ℝ (Fin d))
    {xPrev x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f
          (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (-γ * ⟪centralDiffGrad (finiteSumObj f) μ
              (arcsUnder τ γ α p xBarPrev xPrev xTil) -
            finiteSumGrad g (arcsUnder τ γ α p xBarPrev xPrev xTil),
            (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1 - x⟫) +
        6 * γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by
  have hL : 0 < L := hfs.L_pos
  have hpos : 0 < α * γ * L / (1 + τ * γ - L * α * γ) := by positivity
  have hp_sharp : 0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ) := by
    have h24 : 2 * α * γ * L / (1 + τ * γ - L * α * γ) ≤
        4 * α * γ * L / (1 + τ * γ - L * α * γ) := by
      rw [show 2 * α * γ * L / (1 + τ * γ - L * α * γ) =
          2 * (α * γ * L / (1 + τ * γ - L * α * γ)) by ring,
        show 4 * α * γ * L / (1 + τ * γ - L * α * γ) =
          4 * (α * γ * L / (1 + τ * γ - L * α * γ)) by ring]; linarith
    linarith
  have hsharp := arcs_lemma2_zo_sharp hC hfs hτ hstrong hα0 hα1 hγ hη hμ hden h1αp hp_sharp
    xBarPrev xTil hxPrev hx
  have herr_nn : 0 ≤ γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by positivity
  have h6 : 6 * γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) =
      6 * (γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ)) := by ring
  linarith

end ZerothOrderStep

end FundamentalLemmas

end Papers.arxiv_2109_08858
