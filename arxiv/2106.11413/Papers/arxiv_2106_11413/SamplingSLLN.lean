module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "A Note on the
   Interpretation of Distributed Delay Equations", arXiv:2106.11413,
   https://arxiv.org/abs/2106.11413. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DistributedDelay.BieleckiWellPosedness
public import PaperLib.Dynamics.DistributedDelay.DelayContinuity
public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import PaperLib.Dynamics.DistributedDelay.MeasureLinear
public import PaperLib.Probability.Independence.IIDSample
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.StrongLaw

/-!
# Sampling DDEs with a Random Delay and Strong Law Convergence

This module formalizes Section 1 and Section 1.1 of Philip Doldo and Jamol Pender,
*"A Note on the Interpretation of Distributed Delay Equations"* (`arXiv:2106.11413v1`), under
standard Lean axioms.

## Mathematical overview

1. **Random-delay DDE realizations** (`randomDelaySol`): Given a linear feedback coefficient
   $\alpha \in \mathbb{R}$, an initial history $\phi : \mathbb{R} \to E$ into a real Banach space
   $E$, and a random delay $\Delta : \Omega \to \mathbb{R}$, each sample point $\omega \in \Omega$
   determines the trajectory $v(\omega, t) = v_{\Delta(\omega)}(t)$ solving
   $\dot{v}(t) = \alpha \cdot v(t - \Delta(\omega))$ whenever $\Delta(\omega) \ge 0$
   (`isConstantDelaySol_randomDelaySol`, `ae_isConstantDelaySol_randomDelaySol`).
2. **Empirical sample mean** (`sampledMeanSol`) **and mean trajectory**
   (`expectedRandomDelaySol`): Given an independent and identically distributed sequence
   $\Delta_0, \Delta_1, \dots$ with common nonnegative delay distribution $\mu$
   (`μ (Set.Iio 0) = 0`), the $M$-sample empirical mean
   $$v_{R_M}(\omega, t) := \frac{1}{M} \sum_{i=0}^{M-1} v_{\Delta_i(\omega)}(t)$$
   converges almost surely as $M \to \infty$ to the Bochner expectation
   $$v_R(t) := \mathbb{E}[v_\Delta(t)] = \int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta),$$
   both pointwise for each $t \in \mathbb{R}$ (`tendsto_sampledMeanSol_ae`) and **simultaneously
   for all $t \in \mathbb{R}$** on a single full-measure event
   (`tendsto_sampledMeanSol_forall_ae`) via delay-uniform Volterra Lipschitz bounds on compact
   intervals.
3. **Probability density representation and distributed-delay model**: When $\mu$ admits a
   nonnegative density $f_\Delta$ on $(0, \infty)$ (in particular for any
   `Dynamics.IsTimeDelayKernel`), $v_R(t) = \int_0^\infty f_\Delta(\delta) \cdot v_\delta(t)\,
   \mathrm{d}\delta$ (`expectedRandomDelaySol_eq_pdf`,
   `expectedRandomDelaySol_eq_pdf_of_density`). By contrast, the distributed-delay trajectory
   `distributedDelaySol α μ φ` solves the deterministic functional differential equation
   $\dot{u}(t) = \alpha \cdot \int u(t - \tau)\,\mathrm{d}\mu(\tau) =
   \alpha \cdot \mathbb{E}[u(t - \Delta)]$ (`isMeasureDelaySol_distributedDelaySol_of_bounded`,
   `hasDerivWithinAt_distributedDelaySol_expectation`). Canonical product-measure witnesses
   (`isIIDSample_canonicalDelaySample`) verify non-vacuity of the i.i.d. sampling hypotheses for
   every delay probability distribution $\mu$.
-/

public section

namespace Papers.arxiv_2106_11413

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Private measurability and Lipschitz helpers -/

private lemma ae_nonneg_of_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ δ : ℝ ∂μ, 0 ≤ δ := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hμ

private lemma ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {Δ : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : HasLaw Δ μ P) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, 0 ≤ Δ ω := by
  rw [ae_iff]
  simpa only [not_le] using (hΔ.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio).trans hμ

private lemma ae_forall_nonneg_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ Δ i ω :=
  ae_all_iff.mpr fun i ↦ ae_nonneg_of_hasLaw (hΔ.hasLaw i) hμ

private lemma norm_constantDelaySol_le_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) {T r : ℝ} (hT0 : 0 ≤ T) (hrT : r ≤ T) :
    ‖constantDelaySol α δ φ r‖ ≤ C * Real.exp (|α| * T) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [(isConstantDelaySol_constantDelaySol hδ hφ_cont).eq_history hr0]
    calc
      ‖φ r‖ ≤ C := hC r hr0
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Real.exp (|α| * T) := by
        gcongr
        exact Real.one_le_exp (mul_nonneg (abs_nonneg α) hT0)
  · calc
      ‖constantDelaySol α δ φ r‖ ≤ C * Real.exp (|α| * r) :=
        norm_constantDelaySol_le hδ hφ_cont hC0 hC hr0.le
      _ ≤ C * Real.exp (|α| * T) := by gcongr

private lemma norm_constantDelaySol_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) {T t q : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hq0 : 0 ≤ q) (hqT : q ≤ T) :
    ‖constantDelaySol α δ φ t - constantDelaySol α δ φ q‖ ≤
      |α| * (C * Real.exp (|α| * T)) * |t - q| := by
  have hT0 : 0 ≤ T := ht0.trans htT
  have hv : IsConstantDelaySol α δ φ (constantDelaySol α δ φ) :=
    isConstantDelaySol_constantDelaySol hδ hφ_cont
  have hf_cont : Continuous (fun s : ℝ ↦ constantDelaySol α δ φ (s - δ)) :=
    hv.continuous.comp (continuous_id.sub continuous_const)
  have hadj : (∫ s in (0 : ℝ)..t, constantDelaySol α δ φ (s - δ)) -
      (∫ s in (0 : ℝ)..q, constantDelaySol α δ φ (s - δ)) =
      ∫ s in q..t, constantDelaySol α δ φ (s - δ) := by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 q) (hf_cont.intervalIntegrable q t)]
  have hsub : constantDelaySol α δ φ t - constantDelaySol α δ φ q =
      α • ∫ s in q..t, constantDelaySol α δ φ (s - δ) := by
    rw [hv.eq_integral ht0, hv.eq_integral hq0, add_sub_add_left_eq_sub, ← smul_sub, hadj]
  rw [hsub, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  have hsT : s ≤ T :=
    (Set.mem_uIoc.mp hs).elim (fun h ↦ h.2.trans htT) (fun h ↦ h.2.trans hqT)
  exact norm_constantDelaySol_le_of_le hδ hφ_cont hC0 hC hT0 (by linarith)

/-! ### Random-delay DDE realizations -/

section RandomDelay

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sample-path realization $v(\omega, t) = v_{\Delta(\omega)}(t)$ of the linear delay
differential equation $\dot{v}(t) = \alpha \cdot v(t - \Delta(\omega))$ with initial history
$\phi$ and random delay $\Delta : \Omega \to \mathbb{R}$. -/
noncomputable def randomDelaySol (α : ℝ) (φ : ℝ → E) (Δ : Ω → ℝ) (ω : Ω) (t : ℝ) : E :=
  constantDelaySol α (Δ ω) φ t

/-- Unapplied definitional unfolding of `randomDelaySol`. -/
theorem randomDelaySol_def (α : ℝ) (φ : ℝ → E) (Δ : Ω → ℝ) :
    randomDelaySol α φ Δ = fun ω t ↦ constantDelaySol α (Δ ω) φ t := by
  rfl

/-- Sample-trajectory unfolding of `randomDelaySol` at a fixed outcome `ω : Ω`. -/
theorem randomDelaySol_traj_eq (α : ℝ) (φ : ℝ → E) (Δ : Ω → ℝ) (ω : Ω) :
    randomDelaySol α φ Δ ω = constantDelaySol α (Δ ω) φ := by
  rfl

/-- Pointwise evaluation of `randomDelaySol` at outcome `ω` and time `t`. -/
@[simp, grind =]
theorem randomDelaySol_apply (α : ℝ) (φ : ℝ → E) (Δ : Ω → ℝ) (ω : Ω) (t : ℝ) :
    randomDelaySol α φ Δ ω t = constantDelaySol α (Δ ω) φ t := by
  rfl

/-- Whenever a sample realization satisfies $\Delta(\omega) \ge 0$ and the history $\phi$ is
continuous on $(-\infty, 0]$, the sample trajectory `randomDelaySol α φ Δ ω` solves the
constant-delay equation with lag $\Delta(\omega)$. -/
theorem isConstantDelaySol_randomDelaySol [CompleteSpace E] {α : ℝ} {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {Δ : Ω → ℝ} {ω : Ω} (hΔ : 0 ≤ Δ ω) :
    IsConstantDelaySol α (Δ ω) φ (randomDelaySol α φ Δ ω) := by
  rw [randomDelaySol_traj_eq]
  exact isConstantDelaySol_constantDelaySol hΔ hφ_cont

/-- If $\Delta$ has law $\mu$ supported on $[0, \infty)$ (`μ (Set.Iio 0) = 0`) and $\phi$ is
continuous on $(-\infty, 0]$, then almost every realization `randomDelaySol α φ Δ ω` solves the
constant-delay DDE with lag $\Delta(\omega)$. -/
theorem ae_isConstantDelaySol_randomDelaySol [MeasurableSpace Ω] [CompleteSpace E]
    {α : ℝ} {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {Δ : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : HasLaw Δ μ P) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, IsConstantDelaySol α (Δ ω) φ (randomDelaySol α φ Δ ω) := by
  filter_upwards [ae_nonneg_of_hasLaw hΔ hμ] with ω hω
  exact isConstantDelaySol_randomDelaySol hφ_cont hω

/-- Almost-sure constant-delay solution property for every coordinate of an i.i.d. delay sample
supported on $[0, \infty)$. -/
theorem ae_isConstantDelaySol_randomDelaySol_iid [MeasurableSpace Ω] [CompleteSpace E]
    {α : ℝ} {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) (i : ℕ) :
    ∀ᵐ ω ∂P, IsConstantDelaySol α (Δ i ω) φ (randomDelaySol α φ (Δ i) ω) :=
  ae_isConstantDelaySol_randomDelaySol hφ_cont (hΔ.hasLaw i) hμ

/-! ### Empirical sample mean and expected trajectory -/

/-- Empirical sample mean $v_{R_M}(\omega, t) = M^{-1} \sum_{i=0}^{M-1} v^{(i)}(\omega, t)$ of $M$
random-delay DDE realizations associated with delay samples $\Delta_0, \dots, \Delta_{M-1}$. -/
noncomputable def sampledMeanSol (α : ℝ) (φ : ℝ → E) (Δ : ℕ → Ω → ℝ)
    (M : ℕ) (ω : Ω) (t : ℝ) : E :=
  (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t

/-- Unapplied definitional unfolding of `sampledMeanSol`. -/
theorem sampledMeanSol_def (α : ℝ) (φ : ℝ → E) (Δ : ℕ → Ω → ℝ) :
    sampledMeanSol α φ Δ = fun (M : ℕ) ω t ↦
      (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t := by
  rfl

/-- Pointwise evaluation of `sampledMeanSol`. -/
@[simp, grind =]
theorem sampledMeanSol_apply (α : ℝ) (φ : ℝ → E) (Δ : ℕ → Ω → ℝ)
    (M : ℕ) (ω : Ω) (t : ℝ) :
    sampledMeanSol α φ Δ M ω t =
      (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t := by
  rfl

/-- With zero samples, `sampledMeanSol` evaluates to `0`. -/
theorem sampledMeanSol_zero_samples (α : ℝ) (φ : ℝ → E) (Δ : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    sampledMeanSol α φ Δ 0 ω t = 0 := by
  simp [sampledMeanSol_apply]

/-- Division-form rewriting `(1 / M) • ∑ ...` of `sampledMeanSol` in any real normed space, and
exact scalar quotient rewriting in `sampledMeanSol_real_eq_div`. -/
theorem sampledMeanSol_eq_div (α : ℝ) (φ : ℝ → E) (Δ : ℕ → Ω → ℝ)
    (M : ℕ) (ω : Ω) (t : ℝ) :
    sampledMeanSol α φ Δ M ω t =
      (1 / (M : ℝ)) • ∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t := by
  rw [sampledMeanSol_apply, one_div]

/-- For scalar trajectories ($E = \mathbb{R}$), `sampledMeanSol` equals the arithmetic mean
$\left(\sum_{i=0}^{M-1} v^{(i)}(\omega, t)\right) / M$. -/
theorem sampledMeanSol_real_eq_div (α : ℝ) (φ : ℝ → ℝ) (Δ : ℕ → Ω → ℝ)
    (M : ℕ) (ω : Ω) (t : ℝ) :
    sampledMeanSol α φ Δ M ω t =
      (∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t) / (M : ℝ) := by
  rw [sampledMeanSol_apply, smul_eq_mul, inv_mul_eq_div]

/-- Mean random-delay trajectory $v_R(t) := \int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta)$
obtained by averaging the deterministic constant-delay solutions $v_\delta(t)$ against the delay
distribution $\mu$. -/
noncomputable def expectedRandomDelaySol (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) (t : ℝ) : E :=
  ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ

/-- Unapplied definitional unfolding of `expectedRandomDelaySol`. -/
theorem expectedRandomDelaySol_def (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) :
    expectedRandomDelaySol α μ φ = fun t ↦ ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ := by
  rfl

/-- Pointwise evaluation of `expectedRandomDelaySol`. -/
@[simp, grind =]
theorem expectedRandomDelaySol_apply (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) (t : ℝ) :
    expectedRandomDelaySol α μ φ t = ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ := by
  rfl

/-- On the past $(-\infty, 0]$, `expectedRandomDelaySol α μ φ` coincides with the initial history
$\phi$ for any probability measure $\mu$ supported on $[0, \infty)$. -/
theorem expectedRandomDelaySol_eq_history [CompleteSpace E] (α : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : t ≤ 0) :
    expectedRandomDelaySol α μ φ t = φ t := by
  rw [expectedRandomDelaySol_apply]
  have hae : (fun δ : ℝ ↦ constantDelaySol α δ φ t) =ᵐ[μ] fun _ ↦ φ t := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
    exact (isConstantDelaySol_constantDelaySol hδ hφ_cont).eq_history ht
  rw [integral_congr_ae hae]
  simp [integral_const]

/-! ### Integrability and expectation identities -/

/-- For any finite Borel measure $\mu$ supported on $[0, \infty)$ and any bounded continuous
initial history $\phi$ on $(-\infty, 0]$, the delay-indexed map $\delta \mapsto v_\delta(t)$ is
Bochner integrable with respect to $\mu$ at every time $t \in \mathbb{R}$. -/
theorem integrable_constantDelaySol_measure [CompleteSpace E] (α : ℝ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) (t : ℝ) :
    Integrable (fun δ : ℝ ↦ constantDelaySol α δ φ t) μ := by
  obtain ⟨C, hC⟩ := hφ_bdd
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ : ∀ s ≤ 0, ‖φ s‖ ≤ C₀ := fun s hs ↦ (hC s hs).trans (le_max_left C 0)
  refine Integrable.of_bound (aestronglyMeasurable_constantDelaySol_delay α hμ hφ_cont t)
    (C₀ * Real.exp (|α| * max t 0)) ?_
  filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
  exact norm_constantDelaySol_le_of_le hδ hφ_cont hC₀_nonneg hC₀ (le_max_right t 0)
    (le_max_left t 0)

/-- If $\Delta : \Omega \to \mathbb{R}$ has finite law $\mu$ supported on $[0, \infty)$, then
$\omega \mapsto v_{\Delta(\omega)}(t)$ is Bochner integrable under $P$. -/
theorem integrable_randomDelaySol_of_hasLaw [MeasurableSpace Ω] [CompleteSpace E]
    (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {P : Measure Ω}
    (hΔ : HasLaw Δ μ P) (hμ : μ (Set.Iio 0) = 0) (t : ℝ) :
    Integrable (fun ω ↦ randomDelaySol α φ Δ ω t) P :=
  hΔ.integrable_fun_comp (integrable_constantDelaySol_measure α hμ hφ_cont hφ_bdd t)

/-- If $\Delta : \Omega \to \mathbb{R}$ has law $\mu$ supported on $[0, \infty)$, the expectation
$\mathbb{E}[v_\Delta(t)]$ equals $\int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta)$. -/
theorem integral_randomDelaySol_eq_of_hasLaw [MeasurableSpace Ω] [CompleteSpace E]
    (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {Δ : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : HasLaw Δ μ P) (hμ : μ (Set.Iio 0) = 0) (t : ℝ) :
    ∫ ω, randomDelaySol α φ Δ ω t ∂P = ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ :=
  hΔ.integral_comp (aestronglyMeasurable_constantDelaySol_delay α hμ hφ_cont t)

/-- Every sample trajectory $\omega \mapsto v_{\Delta_i(\omega)}(t)$ in an i.i.d. nonnegative
delay family is Bochner integrable under $P$. -/
theorem integrable_randomDelaySol [MeasurableSpace Ω] [CompleteSpace E] (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) (i : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ randomDelaySol α φ (Δ i) ω t) P := by
  have _ : IsProbabilityMeasure μ := hΔ.isProbabilityMeasure_right
  exact integrable_randomDelaySol_of_hasLaw α hφ_cont hφ_bdd (hΔ.hasLaw i) hμ t

/-- Every sample trajectory $\omega \mapsto v_{\Delta_i(\omega)}(t)$ in an i.i.d. nonnegative
delay family has expectation $\int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta)$. -/
theorem integral_randomDelaySol_eq [MeasurableSpace Ω] [CompleteSpace E] (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) (i : ℕ) (t : ℝ) :
    ∫ ω, randomDelaySol α φ (Δ i) ω t ∂P = ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ :=
  integral_randomDelaySol_eq_of_hasLaw α hφ_cont (hΔ.hasLaw i) hμ t

/-! ### Strong Law of Large Numbers (pointwise and simultaneous in time) -/

/-- **Pointwise Strong Law of Large Numbers for sampled random-delay DDEs**: for each fixed time
$t \in \mathbb{R}$, the $M$-sample empirical mean `sampledMeanSol α φ Δ M ω t` converges almost
surely as $M \to \infty$ to $\int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta)$. -/
theorem tendsto_sampledMeanSol_ae [MeasurableSpace Ω] [CompleteSpace E] (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω t) atTop
      (𝓝 (∫ δ : ℝ, constantDelaySol α δ φ t ∂μ)) := by
  have _ : IsProbabilityMeasure μ := hΔ.isProbabilityMeasure_right
  let g : ℝ → E := fun δ ↦ constantDelaySol α (max δ 0) φ t
  have hg_cont : Continuous g := continuous_constantDelaySol_max_delay α hφ_cont t
  have hg_ae : g =ᵐ[μ] fun δ : ℝ ↦ constantDelaySol α δ φ t := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
    simp [g, max_eq_left hδ]
  have hg_int_μ : Integrable g μ :=
    (integrable_constantDelaySol_measure α hμ hφ_cont hφ_bdd t).congr hg_ae.symm
  let Y : ℕ → Ω → E := fun i ↦ g ∘ Δ i
  have hY0_int : Integrable (Y 0) P := (hΔ.hasLaw 0).integrable_comp hg_int_μ
  have hY0_exp : ∫ ω, Y 0 ω ∂P = ∫ δ : ℝ, constantDelaySol α δ φ t ∂μ := by
    rw [(hΔ.hasLaw 0).integral_comp hg_cont.aestronglyMeasurable]
    exact integral_congr_ae hg_ae
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M, Y i ω)
      atTop (𝓝 (∫ ω, Y 0 ω ∂P)) := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    have hY_iid : IsIIDSample Y (Measure.map g μ) P := hΔ.comp_measurable hg_cont.measurable
    exact strong_law_ae Y hY0_int (fun _ _ hij ↦ hY_iid.iIndepFun.indepFun hij)
      (fun i ↦ hY_iid.identDistrib i 0)
  rw [hY0_exp] at hslln
  filter_upwards [hslln, ae_forall_nonneg_of_isIIDSample hΔ hμ] with ω hω_lim hω_nn
  refine hω_lim.congr fun M ↦ ?_
  simp only [sampledMeanSol_apply, randomDelaySol_apply, Y, Function.comp_apply, g]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [max_eq_left (hω_nn i)]

private lemma norm_sampledMeanSol_sub_le [CompleteSpace E] {α : ℝ} {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) {Δ : ℕ → Ω → ℝ} {ω : Ω} (hω : ∀ i : ℕ, 0 ≤ Δ i ω)
    (M : ℕ) {T t q : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hq0 : 0 ≤ q) (hqT : q ≤ T) :
    ‖sampledMeanSol α φ Δ M ω t - sampledMeanSol α φ Δ M ω q‖ ≤
      |α| * (C * Real.exp (|α| * T)) * |t - q| := by
  have hT0 : 0 ≤ T := ht0.trans htT
  let L : ℝ := |α| * (C * Real.exp (|α| * T))
  have hL0 : 0 ≤ L := by positivity
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [sampledMeanSol_zero_samples, sub_self, norm_zero]
    exact mul_nonneg hL0 (abs_nonneg (t - q))
  · have hsub : sampledMeanSol α φ Δ M ω t - sampledMeanSol α φ Δ M ω q =
        (M : ℝ)⁻¹ • ∑ i ∈ Finset.range M,
          (constantDelaySol α (Δ i ω) φ t - constantDelaySol α (Δ i ω) φ q) := by
      simp only [sampledMeanSol_apply, randomDelaySol_apply, ← smul_sub, Finset.sum_sub_distrib]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
    calc
      (M : ℝ)⁻¹ * ‖∑ i ∈ Finset.range M,
          (constantDelaySol α (Δ i ω) φ t - constantDelaySol α (Δ i ω) φ q)‖
        ≤ (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M,
            ‖constantDelaySol α (Δ i ω) φ t - constantDelaySol α (Δ i ω) φ q‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (M : ℝ)⁻¹ * ∑ _i ∈ Finset.range M, (L * |t - q|) := by
          gcongr with i
          exact norm_constantDelaySol_sub_le (hω i) hφ_cont hC0 hC ht0 htT hq0 hqT
      _ = L * |t - q| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM), one_mul]

private lemma norm_expectedRandomDelaySol_sub_le [CompleteSpace E] {α : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) {T t q : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hq0 : 0 ≤ q) (hqT : q ≤ T) :
    ‖expectedRandomDelaySol α μ φ t - expectedRandomDelaySol α μ φ q‖ ≤
      |α| * (C * Real.exp (|α| * T)) * |t - q| := by
  let L : ℝ := |α| * (C * Real.exp (|α| * T))
  have hbdd : ∃ B, ∀ s ≤ 0, ‖φ s‖ ≤ B := ⟨C, hC⟩
  have hint_t := integrable_constantDelaySol_measure α hμ hφ_cont hbdd t
  have hint_q := integrable_constantDelaySol_measure α hμ hφ_cont hbdd q
  rw [expectedRandomDelaySol_apply, expectedRandomDelaySol_apply, ← integral_sub hint_t hint_q]
  calc
    ‖∫ δ : ℝ, (constantDelaySol α δ φ t - constantDelaySol α δ φ q) ∂μ‖
      ≤ ∫ δ : ℝ, ‖constantDelaySol α δ φ t - constantDelaySol α δ φ q‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (L * |t - q|) ∂μ := by
        refine integral_mono_ae (hint_t.sub hint_q).norm (integrable_const _) ?_
        filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
        exact norm_constantDelaySol_sub_le hδ hφ_cont hC0 hC ht0 htT hq0 hqT
    _ = L * |t - q| := by simp [integral_const]

/-- **Simultaneous Strong Law of Large Numbers for sampled random-delay DDEs**: there exists a
single full-measure event of $\Omega$ on which `sampledMeanSol α φ Δ M ω t` converges as
$M \to \infty$ to $\int_{\mathbb{R}} v_\delta(t)\,\mathrm{d}\mu(\delta)$ simultaneously for
**every** time $t \in \mathbb{R}$. -/
theorem tendsto_sampledMeanSol_forall_ae [MeasurableSpace Ω] [CompleteSpace E]
    (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω t) atTop
      (𝓝 (∫ δ : ℝ, constantDelaySol α δ φ t ∂μ)) := by
  have _ : IsProbabilityMeasure μ := hΔ.isProbabilityMeasure_right
  obtain ⟨C, hC⟩ := hφ_bdd
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ : ∀ s ≤ 0, ‖φ s‖ ≤ C₀ := fun s hs ↦ (hC s hs).trans (le_max_left C 0)
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω (q : ℝ)) atTop
      (𝓝 (∫ δ : ℝ, constantDelaySol α δ φ (q : ℝ) ∂μ)) :=
    ae_all_iff.mpr fun q : ℚ ↦
      tendsto_sampledMeanSol_ae α hφ_cont ⟨C, hC⟩ hΔ hμ (q : ℝ)
  filter_upwards [ae_forall_nonneg_of_isIIDSample hΔ hμ, hrat] with ω hω_nn hω_rat t
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [← expectedRandomDelaySol_apply, expectedRandomDelaySol_eq_history α hμ hφ_cont ht0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t = (M : ℝ) • φ t := by
      have hterm : ∀ i ∈ Finset.range M, randomDelaySol α φ (Δ i) ω t = φ t := fun i _ ↦ by
        rw [randomDelaySol_apply]
        exact (isConstantDelaySol_constantDelaySol (hω_nn i) hφ_cont).eq_history ht0
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [sampledMeanSol_apply, hsum, smul_smul, inv_mul_cancel₀ hM0, one_smul]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let T : ℝ := t + 1
    let L : ℝ := |α| * (C₀ * Real.exp (|α| * T))
    have hL0 : 0 ≤ L := by positivity
    let η : ℝ := ε / (3 * (L + 1))
    have hη : 0 < η := by positivity
    obtain ⟨q, hqt, hq_upper⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hη)
      (lt_add_one t))
    have hq0 : 0 ≤ (q : ℝ) := ht0.le.trans hqt.le
    have hqT : (q : ℝ) ≤ T := (hq_upper.trans_le (min_le_right _ _)).le
    have htq : |t - (q : ℝ)| < η := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]
      exact sub_lt_iff_lt_add'.mpr (hq_upper.trans_le (min_le_left _ _))
    have hLip_lt : L * |t - (q : ℝ)| < ε / 3 := by
      calc
        L * |t - (q : ℝ)| ≤ (L + 1) * |t - (q : ℝ)| := by
          gcongr
          linarith
        _ < (L + 1) * η := by gcongr
        _ = ε / 3 := by
          dsimp [η]
          field_simp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω_rat q) (ε / 3) (by positivity)
    refine ⟨N, fun M hM ↦ ?_⟩
    have hd1 : dist (sampledMeanSol α φ Δ M ω t) (sampledMeanSol α φ Δ M ω (q : ℝ)) ≤
        L * |t - (q : ℝ)| := by
      rw [dist_eq_norm]
      exact norm_sampledMeanSol_sub_le hφ_cont hC₀_nonneg hC₀ hω_nn M
        ht0.le (by linarith) hq0 hqT
    have hd2 : dist (sampledMeanSol α φ Δ M ω (q : ℝ))
        (∫ δ : ℝ, constantDelaySol α δ φ (q : ℝ) ∂μ) < ε / 3 := hN M hM
    have hd3 : dist (∫ δ : ℝ, constantDelaySol α δ φ (q : ℝ) ∂μ)
        (∫ δ : ℝ, constantDelaySol α δ φ t ∂μ) ≤ L * |t - (q : ℝ)| := by
      rw [dist_comm, dist_eq_norm, ← expectedRandomDelaySol_apply, ← expectedRandomDelaySol_apply]
      exact norm_expectedRandomDelaySol_sub_le hμ hφ_cont hC₀_nonneg hC₀
        ht0.le (by linarith) hq0 hqT
    calc
      dist (sampledMeanSol α φ Δ M ω t) (∫ δ : ℝ, constantDelaySol α δ φ t ∂μ)
        ≤ dist (sampledMeanSol α φ Δ M ω t) (sampledMeanSol α φ Δ M ω (q : ℝ)) +
            dist (sampledMeanSol α φ Δ M ω (q : ℝ))
              (∫ δ : ℝ, constantDelaySol α δ φ (q : ℝ) ∂μ) +
            dist (∫ δ : ℝ, constantDelaySol α δ φ (q : ℝ) ∂μ)
              (∫ δ : ℝ, constantDelaySol α δ φ t ∂μ) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- Reformulation of `tendsto_sampledMeanSol_forall_ae` with limit written directly as
`expectedRandomDelaySol α μ φ t`. -/
theorem tendsto_sampledMeanSol_forall_ae_expectedRandomDelaySol [MeasurableSpace Ω]
    [CompleteSpace E] (α : ℝ)
    {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ μ P) (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω t) atTop
      (𝓝 (expectedRandomDelaySol α μ φ t)) :=
  tendsto_sampledMeanSol_forall_ae α hφ_cont hφ_bdd hΔ hμ

/-- Global continuity of the mean random-delay trajectory `expectedRandomDelaySol α μ φ` on
$\mathbb{R}$ when $\mu$ is a probability measure supported on $[0, \infty)$ and $\phi$ is bounded
and continuous on $(-\infty, 0]$. -/
theorem continuous_expectedRandomDelaySol [CompleteSpace E] (α : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    Continuous (expectedRandomDelaySol α μ φ) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ : ∀ s ≤ 0, ‖φ s‖ ≤ C₀ := fun s hs ↦ (hC s hs).trans (le_max_left C 0)
  have hIic : ContinuousOn (expectedRandomDelaySol α μ φ) (Set.Iic 0) :=
    hφ_cont.congr fun t ht ↦ expectedRandomDelaySol_eq_history α hμ hφ_cont ht
  have hIci : ContinuousOn (expectedRandomDelaySol α μ φ) (Set.Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    let T : ℝ := t + 1
    let L : ℝ := |α| * (C₀ * Real.exp (|α| * T))
    refine ⟨min 1 (ε / (L + 1)), by positivity, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst
    have hsT : s ≤ T := by
      have h1 : |s - t| < 1 := hst.trans_le (min_le_left _ _)
      linarith [(abs_lt.mp h1).2]
    have h2 : |s - t| < ε / (L + 1) := hst.trans_le (min_le_right _ _)
    have hL0 : 0 ≤ L := by positivity
    rw [dist_eq_norm]
    calc
      ‖expectedRandomDelaySol α μ φ s - expectedRandomDelaySol α μ φ t‖
        ≤ L * |s - t| :=
          norm_expectedRandomDelaySol_sub_le hμ hφ_cont hC₀_nonneg hC₀ hs hsT ht (by linarith)
      _ ≤ (L + 1) * |s - t| := by
          gcongr
          linarith
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := by field_simp
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici

/-! ### Probability density representation and distributed-delay comparison -/

/-- When the delay measure $\mu$ is given by a measurable nonnegative density $f$ on $(0, \infty)$
with respect to Lebesgue measure, the mean random-delay trajectory satisfies
$v_R(t) = \int_0^\infty f(\delta) \cdot v_\delta(t)\,\mathrm{d}\delta$. -/
theorem expectedRandomDelaySol_eq_pdf_of_density (α : ℝ) {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ f δ)
    (hμ : μ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun δ ↦ ENNReal.ofReal (f δ)))
    (φ : ℝ → E) (t : ℝ) :
    expectedRandomDelaySol α μ φ t =
      ∫ δ in Set.Ioi (0 : ℝ), f δ • constantDelaySol α δ φ t := by
  subst hμ
  rw [expectedRandomDelaySol_apply]
  have hmeas : Measurable (fun δ : ℝ ↦ ENNReal.ofReal (f δ)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hlt : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ENNReal.ofReal (f δ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with δ hδ
  rw [ENNReal.toReal_ofReal hδ]

/-- For any probability density kernel `f` (`Dynamics.IsTimeDelayKernel f`), the mean
random-delay trajectory under the induced delay law equals
$\int_0^\infty f(\delta) \cdot v_\delta(t)\,\mathrm{d}\delta$. -/
theorem expectedRandomDelaySol_eq_pdf (α : ℝ) {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsTimeDelayKernel f]
    (hμ : μ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun δ ↦ ENNReal.ofReal (f δ)))
    (φ : ℝ → E) (t : ℝ) :
    expectedRandomDelaySol α μ φ t =
      ∫ δ in Set.Ioi (0 : ℝ), f δ • constantDelaySol α δ φ t := by
  refine expectedRandomDelaySol_eq_pdf_of_density α IsTimeDelayKernel.measurable ?_ hμ φ t
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with δ hδ
  exact IsTimeDelayKernel.nonneg δ hδ.le

/-- Scalar PDF representation
$v_R(t) = \int_0^\infty v_\delta(t) f_\Delta(\delta)\,\mathrm{d}\delta$ for real-valued
trajectories under a time-delay probability density kernel $f_\Delta$. -/
theorem expectedRandomDelaySol_real_eq_pdf (α : ℝ) {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsTimeDelayKernel f]
    (hμ : μ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun δ ↦ ENNReal.ofReal (f δ)))
    (φ : ℝ → ℝ) (t : ℝ) :
    expectedRandomDelaySol α μ φ t =
      ∫ δ in Set.Ioi (0 : ℝ), constantDelaySol α δ φ t * f δ := by
  rw [expectedRandomDelaySol_eq_pdf α hμ φ t]
  refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Simultaneous almost-sure convergence of the sampled empirical mean $v_{R_M}(\omega, t)$ to the
PDF integral $\int_0^\infty f(\delta) \cdot v_\delta(t)\,\mathrm{d}\delta$ when the i.i.d. delays
follow a `Dynamics.IsTimeDelayKernel` density $f$. -/
theorem tendsto_sampledMeanSol_forall_ae_pdf [MeasurableSpace Ω] [CompleteSpace E]
    (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} {f : ℝ → ℝ} [IsTimeDelayKernel f]
    (hΔ : IsIIDSample Δ μ P)
    (hμ : μ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun δ ↦ ENNReal.ofReal (f δ))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω t) atTop
      (𝓝 (∫ δ in Set.Ioi (0 : ℝ), f δ • constantDelaySol α δ φ t)) := by
  have hIio : μ (Set.Iio 0) = 0 := by
    rw [hμ]
    exact isTimeDelayKernel_measure_Iio_eq_zero f
  filter_upwards [tendsto_sampledMeanSol_forall_ae_expectedRandomDelaySol
    α hφ_cont hφ_bdd hΔ hIio] with ω hω t
  rw [← expectedRandomDelaySol_eq_pdf α hμ φ t]
  exact hω t

/-- Solution trajectory $u_\mu$ of the deterministic distributed-delay differential equation
$\dot{u}(t) = \alpha \cdot \int_{\mathbb{R}} u(t - \tau)\,\mathrm{d}\mu(\tau)$ with initial
history $\phi$. -/
noncomputable def distributedDelaySol (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) : ℝ → E :=
  measureDelaySol α μ φ

/-- Unapplied definitional unfolding of `distributedDelaySol`. -/
theorem distributedDelaySol_def (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) :
    distributedDelaySol α μ φ = measureDelaySol α μ φ := by
  rfl

/-- Pointwise evaluation of `distributedDelaySol`. -/
@[simp, grind =]
theorem distributedDelaySol_apply (α : ℝ) (μ : Measure ℝ) (φ : ℝ → E) (t : ℝ) :
    distributedDelaySol α μ φ t = measureDelaySol α μ φ t := by
  rfl

/-- For any finite Borel measure $\mu$ supported on $[0, \infty)$ and any bounded continuous
initial history $\phi$ on $(-\infty, 0]$, `distributedDelaySol α μ φ` solves the distributed-delay
differential equation `IsMeasureDelaySol α μ φ`. -/
theorem isMeasureDelaySol_distributedDelaySol_of_bounded [CompleteSpace E] {α : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C) :
    IsMeasureDelaySol α μ φ (distributedDelaySol α μ φ) := by
  rw [distributedDelaySol_def]
  exact isMeasureDelaySol_measureDelaySol_of_bounded hμ hφ_cont hφ_bdd

/-- For any compactly supported finite Borel measure $\mu$ on $[0, R]$ and any continuous initial
history $\phi$ on $(-\infty, 0]$, `distributedDelaySol α μ φ` solves `IsMeasureDelaySol α μ φ`
without boundedness assumptions on $\phi$. -/
theorem isMeasureDelaySol_distributedDelaySol_of_bddSupport [CompleteSpace E] {α : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hsupp : ∃ R ≥ 0, μ (Set.Ioi R) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    IsMeasureDelaySol α μ φ (distributedDelaySol α μ φ) := by
  rw [distributedDelaySol_def]
  exact isMeasureDelaySol_measureDelaySol_of_bddSupport hμ hsupp hφ_cont

/-- Right-hand derivative characterization $\dot{u}(t) = \alpha \cdot \mathbb{E}[u(t - \Delta)]$
for $t \ge 0$ of the distributed-delay trajectory `distributedDelaySol α μ φ` whenever the random
delay $\Delta$ has finite law $\mu$ supported on $[0, \infty)$. -/
theorem hasDerivWithinAt_distributedDelaySol_expectation [MeasurableSpace Ω]
    [CompleteSpace E] {α : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    {Δ : Ω → ℝ} {P : Measure Ω} (hΔ : HasLaw Δ μ P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (distributedDelaySol α μ φ)
      (α • ∫ ω : Ω, distributedDelaySol α μ φ (t - Δ ω) ∂P) (Set.Ici 0) t := by
  have hu := isMeasureDelaySol_distributedDelaySol_of_bounded (α := α) hμ hφ_cont hφ_bdd
  have hshift_meas : AEStronglyMeasurable
      (fun τ : ℝ ↦ distributedDelaySol α μ φ (t - τ)) μ :=
    (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_eq : (∫ ω : Ω, distributedDelaySol α μ φ (t - Δ ω) ∂P) =
      ∫ τ : ℝ, distributedDelaySol α μ φ (t - τ) ∂μ :=
    hΔ.integral_comp hshift_meas
  rw [hint_eq]
  exact hu.hasDerivWithinAt_Ici ht

/-! ### Canonical product-space i.i.d. witness -/

/-- Coordinate projection $\Delta_i(\omega) = \omega(i)$ on the countable sample path space
$\mathbb{N} \to \mathbb{R}$. -/
def canonicalDelaySample (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω i

/-- Unapplied definitional unfolding of `canonicalDelaySample`. -/
theorem canonicalDelaySample_def :
    canonicalDelaySample = fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i := by
  rfl

/-- Pointwise evaluation of `canonicalDelaySample`. -/
@[simp, grind =]
theorem canonicalDelaySample_apply (i : ℕ) (ω : ℕ → ℝ) :
    canonicalDelaySample i ω = ω i := by
  rfl

/-- Canonical infinite product probability measure $\mu^{\otimes \mathbb{N}}$ on
$\mathbb{N} \to \mathbb{R}$ for i.i.d. delay sampling. -/
noncomputable def canonicalSamplingMeasure (μ : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (Function.const ℕ μ)

/-- Definitional unfolding of `canonicalSamplingMeasure`. -/
theorem canonicalSamplingMeasure_def (μ : Measure ℝ) :
    canonicalSamplingMeasure μ = Measure.infinitePi (Function.const ℕ μ) := by
  rfl

/-- For every Borel probability measure $\mu$ on $\mathbb{R}$, the coordinate projections
`canonicalDelaySample` form an `IsIIDSample` with marginal law $\mu$ under
`Measure.infinitePi (Function.const ℕ μ)`. -/
theorem isIIDSample_canonicalDelaySample (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsIIDSample canonicalDelaySample μ (Measure.infinitePi (Function.const ℕ μ)) :=
  isIIDSample_eval_infinitePi μ

/-- Unconditional simultaneous SLLN convergence on the canonical product probability space
$(\mathbb{N} \to \mathbb{R}, \mu^{\otimes \mathbb{N}})$ for any probability measure $\mu$
supported on $[0, \infty)$. -/
theorem tendsto_sampledMeanSol_canonicalDelaySample_forall_ae [CompleteSpace E] (α : ℝ)
    {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi (Function.const ℕ μ)), ∀ t : ℝ,
      Tendsto (fun M : ℕ ↦ sampledMeanSol α φ canonicalDelaySample M ω t) atTop
        (𝓝 (expectedRandomDelaySol α μ φ t)) :=
  tendsto_sampledMeanSol_forall_ae_expectedRandomDelaySol α hφ_cont hφ_bdd
    (isIIDSample_canonicalDelaySample μ) hμ

/-- Concrete intended-domain non-vacuity witness: the unit-mean exponential kernel
`erlangKernel 1 1 1` induces a Borel probability measure supported on $(0, \infty)$ whose
canonical product measure carries an i.i.d. sequence with distinct coordinates and almost-sure
simultaneous SLLN convergence to the continuous PDF integral. -/
theorem exists_exponential_iidSample_convergence :
    ∃ (μ : Measure ℝ) (P : Measure (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ μ (Set.Iio 0) = 0 ∧
      canonicalDelaySample 0 ≠ canonicalDelaySample 1 ∧
      IsIIDSample canonicalDelaySample μ P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ,
        Tendsto (fun M : ℕ ↦ sampledMeanSol 1 (fun _ : ℝ ↦ (1 : ℝ)) canonicalDelaySample M ω t)
          atTop
          (𝓝 (∫ δ in Set.Ioi (0 : ℝ),
            constantDelaySol 1 δ (fun _ : ℝ ↦ (1 : ℝ)) t * erlangKernel 1 1 1 δ)) := by
  let _ : IsTimeDelayKernel (erlangKernel 1 1 1) :=
    isTimeDelayKernel_erlangKernel le_rfl le_rfl zero_lt_one
  let μ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun δ ↦ ENNReal.ofReal (erlangKernel 1 1 1 δ))
  have _ : IsProbabilityMeasure μ :=
    isTimeDelayKernel_measure_isProbabilityMeasure (erlangKernel 1 1 1)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ μ)
  have hiid : IsIIDSample canonicalDelaySample μ P := isIIDSample_canonicalDelaySample μ
  have _ : IsProbabilityMeasure P := hiid.isProbabilityMeasure_left
  refine ⟨μ, P, inferInstance, inferInstance,
    isTimeDelayKernel_measure_Iio_eq_zero (erlangKernel 1 1 1),
    eval_ne_eval_of_ne Nat.zero_ne_one, hiid, ?_⟩
  filter_upwards [tendsto_sampledMeanSol_forall_ae_pdf (φ := fun _ : ℝ ↦ (1 : ℝ)) 1
    continuousOn_const ⟨1, fun _ _ ↦ by norm_num⟩ hiid rfl] with ω hω t
  have hcomm : (∫ δ in Set.Ioi (0 : ℝ),
      erlangKernel 1 1 1 δ • constantDelaySol 1 δ (fun _ : ℝ ↦ (1 : ℝ)) t) =
      ∫ δ in Set.Ioi (0 : ℝ),
        constantDelaySol 1 δ (fun _ : ℝ ↦ (1 : ℝ)) t * erlangKernel 1 1 1 δ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [← hcomm]
  exact hω t

end RandomDelay

end Papers.arxiv_2106_11413
