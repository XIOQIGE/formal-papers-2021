module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Papers.arxiv_2109_12198.MetricProperties

/-!
# Reflected SDEs, Standing Assumptions, Reflection Coupling Algebra, and Contraction Claim

Formalizes the Hilbert-space Brownian motion and reflected SDE (RSDE) definitions, Euler projection
step, one-sided drift growth condition, generator and Foster–Lyapunov assumptions,
reflection-coupling algebraic identities, and the literal Part 2 Wasserstein contraction claim from
Section 3 and the Appendix of Lekang and Lamperski, *Wasserstein Contraction Bounds on Closed
Convex Domains with Applications to Stochastic Adaptive Control* (`arXiv:2109.12198v1`).

## Main declarations

* `Papers.arxiv_2109_12198.IsStdHilbertBrownianMotion`,
  `Papers.arxiv_2109_12198.IsReflectedSDESolution`,
  `Papers.arxiv_2109_12198.normalCone_univ_eq_singleton_zero`,
  `Papers.arxiv_2109_12198.reflDir_eq_zero_of_univ`,
  `Papers.arxiv_2109_12198.reflIntegral_eq_zero_of_univ`,
  `sde_integral_of_univ`: Brownian motion, RSDE solutions, and `Set.univ` reflection vanishing.
* `Papers.arxiv_2109_12198.projectedEulerStep`,
  `Papers.arxiv_2109_12198.projectedEulerStep_mem`,
  `Papers.arxiv_2109_12198.HasOneSidedGrowth`, `Papers.arxiv_2109_12198.IsGeneratorAt`,
  `Papers.arxiv_2109_12198.HasFosterLyapunovGen`: Euler step (`general.tex:31`), one-sided
  growth, and generator Foster–Lyapunov.
* `Papers.arxiv_2109_12198.householderReflect`,
  `Papers.arxiv_2109_12198.householderReflect_eq_orthogonal_reflection`,
  `Papers.arxiv_2109_12198.perpRankOne_comp_rankOne_eq_zero`,
  `Papers.arxiv_2109_12198.trace_perpRankOne_mul_eq_zero`,
  `Papers.arxiv_2109_12198.normalCone_reflection_dissipation`,
  `Papers.arxiv_2109_12198.unit_normalCone_reflection_dissipation`: coupling algebra on
  `InnerProductSpace.rankOne ℝ` and normal-cone dissipation (`appendixGen.tex:42–77`).
* `Papers.arxiv_2109_12198.GenContractionWassersteinClaim`,
  `Papers.arxiv_2109_12198.metricWassersteinOneEDist_init_lt_top_of_section3`: literal Part 2
  contraction claim (`\label{thm:genContraction}`, `general.tex:124–133`) and initial finiteness.

## Source correspondence

* `general.tex`, Section 3.A–3.D (`\label{diffX}`, lines 21–70, 124–133) and `appendixGen.tex`
  (lines 42–46, 70–77).

## Formalization Notes

`GenContractionWassersteinClaim` states the literal Part 2 exponential $W_{\rho}$-contraction
claim from `general.tex:124–133` (`arXiv:2109.12198v1`), which fails under the Section 3
hypotheses; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Standard Hilbert Brownian motion and reflected SDE solutions -/

section BrownianAndRSDE

/-- Standard Hilbert-space Brownian motion `W : ℝ≥0 → Ω → H` on a probability space `(Ω, P)`:
starts at `0` almost surely, has continuous sample paths almost surely, has independent
increments, projects along every unit vector `u` to a real Brownian motion, and has covariance
`cov[⟪u, W s⟫, ⟪v, W t⟫] = min s t * ⟪u, v⟫` (`general.tex:25`). -/
structure IsStdHilbertBrownianMotion {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → H) (P : Measure Ω) : Prop where
  /-- Underlying measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Each marginal `W t` is `P`-almost-everywhere measurable. -/
  aemeas : ∀ t : ℝ≥0, AEMeasurable (W t) P
  /-- `W 0 = 0` almost surely. -/
  init_zero : ∀ᵐ ω ∂P, W 0 ω = 0
  /-- Sample paths `t ↦ W t ω` are continuous almost surely. -/
  cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W t ω)
  /-- Every unit-vector projection `t ↦ ⟪u, W t ω⟫_ℝ` is a standard 1D Brownian motion. -/
  proj_isBrownian : ∀ u : H, ‖u‖ = 1 →
    ProbabilityTheory.IsBrownianReal (fun t ω ↦ ⟪u, W t ω⟫_ℝ) P
  /-- `W` has independent increments under `P`. -/
  indep_incr : ProbabilityTheory.HasIndepIncrements W P
  /-- Covariance bilinear identity `cov[⟪u, W s⟫, ⟪v, W t⟫; P] = min s t * ⟪u, v⟫`. -/
  cov_eq : ∀ (s t : ℝ≥0) (u v : H),
    cov[fun ω ↦ ⟪u, W s ω⟫_ℝ, fun ω ↦ ⟪v, W t ω⟫_ℝ; P] = min (s : ℝ) (t : ℝ) * ⟪u, v⟫_ℝ

/-- Solution to the reflected stochastic differential equation
`dX_t = H(X_t) dt + G dW_t - v_t dμ(t)` on a domain `𝒳 ⊆ H` (`general.tex:22–27`,
Eq. `\label{diffX}`), witnessed by a pathwise locally finite normal-cone reflection measure and
unit/zero reflection direction. -/
structure IsReflectedSDESolution {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [MeasurableSpace Ω]
    (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H)
    (W : ℝ≥0 → Ω → H) (P : Measure Ω) (X : ℝ≥0 → Ω → H) : Prop where
  /-- Trajectory remains inside `𝒳` for all `t : ℝ≥0`, almost surely. -/
  mem_domain : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ 𝒳
  /-- Each marginal `X t` is `P`-almost-everywhere measurable. -/
  aemeas : ∀ t : ℝ≥0, AEMeasurable (X t) P
  /-- Sample paths `t ↦ X t ω` are continuous almost surely. -/
  cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω)
  /-- Drift `s ↦ Hdrift (X s ω)` is interval integrable on `[0, t]` almost surely. -/
  drift_integrable : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ ↦ Hdrift (X s.toNNReal ω)) volume 0 (t : ℝ)
  /-- Existence of a locally finite pathwise reflection measure `μ` and normal-cone direction `v`
  with `‖v_t‖ ∈ {0, 1}` satisfying the reflected SDE integral equation almost surely. -/
  exists_reflection : ∃ (reflMeasure : Ω → Measure ℝ≥0) (reflDir : ℝ≥0 → Ω → H),
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, reflMeasure ω (Set.Iic t) < ⊤) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, reflDir t ω ∈ Optimization.normalCone 𝒳 (X t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖reflDir t ω‖ = 0 ∨ ‖reflDir t ω‖ = 1) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ≥0 ↦ reflDir s ω) (Set.Iic t) (reflMeasure ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), Hdrift (X s.toNNReal ω)) +
        G (W t ω) - ∫ s in Set.Ioc 0 t, reflDir s ω ∂(reflMeasure ω))

/-- On the whole space `Set.univ`, the normal cone at any point `y : H` is `{0}`. -/
theorem normalCone_univ_eq_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    Optimization.normalCone (Set.univ : Set H) y = {0} := by
  ext v
  rw [Set.mem_singleton_iff, Optimization.mem_normalCone_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv := h.2 (y + v) (Set.mem_univ _)
    rw [add_sub_cancel_left, real_inner_self_nonpos] at hv; exact hv
  · rintro rfl; exact ⟨Set.mem_univ _, fun _ _ ↦ by simp⟩

/-- Any normal-cone reflection direction on the unconstrained domain `𝒳 = Set.univ` vanishes
identically for all `t : ℝ≥0` almost surely. -/
theorem reflDir_eq_zero_of_univ {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω} {X reflDir : ℝ≥0 → Ω → H}
    (hcone : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, reflDir t ω ∈ Optimization.normalCone Set.univ (X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, reflDir t ω = 0 := by
  filter_upwards [hcone] with ω hω t
  have ht := hω t; rw [normalCone_univ_eq_singleton_zero, Set.mem_singleton_iff] at ht; exact ht

/-- For any normal-cone reflection direction on `𝒳 = Set.univ`, the reflection integral
vanishes identically for all `t : ℝ≥0` almost surely. -/
theorem reflIntegral_eq_zero_of_univ {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
    {X reflDir : ℝ≥0 → Ω → H} (reflMeasure : Ω → Measure ℝ≥0)
    (hcone : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, reflDir t ω ∈ Optimization.normalCone Set.univ (X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∫ s in Set.Ioc 0 t, reflDir s ω ∂(reflMeasure ω)) = 0 := by
  filter_upwards [reflDir_eq_zero_of_univ hcone] with ω hω t; simp [hω]

/-- On `𝒳 = Set.univ`, every `IsReflectedSDESolution` satisfies the unconstrained SDE integral
identity almost surely. -/
theorem sde_integral_of_univ {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [MeasurableSpace Ω]
    {Hdrift : H → H} {G : H ≃L[ℝ] H} {W : ℝ≥0 → Ω → H} {P : Measure Ω} {X : ℝ≥0 → Ω → H}
    (hX : IsReflectedSDESolution Set.univ Hdrift G W P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), Hdrift (X s.toNNReal ω)) + G (W t ω) := by
  rcases hX.exists_reflection with ⟨μ, v, -, hcone, -, -, hsde⟩
  filter_upwards [hsde, reflIntegral_eq_zero_of_univ μ hcone] with ω hω hv t
  rw [hω t, hv t, sub_zero]

end BrownianAndRSDE

/-! ### 2. Projected Euler step, one-sided growth, and Foster–Lyapunov generator -/

section Assumptions

/-- Projected Euler discretization step `Π_𝒳(x + η H(x) + G Δw)` (`general.tex:31`). -/
def projectedEulerStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (η : ℝ) (x Δw : H) : H :=
  Optimization.metricProj 𝒳 (x + η • Hdrift x + G Δw)

theorem projectedEulerStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (η : ℝ) :
    projectedEulerStep 𝒳 Hdrift G η =
      fun x Δw ↦ Optimization.metricProj 𝒳 (x + η • Hdrift x + G Δw) := by rfl

@[simp]
theorem projectedEulerStep_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (η : ℝ) (x Δw : H) :
    projectedEulerStep 𝒳 Hdrift G η x Δw =
      Optimization.metricProj 𝒳 (x + η • Hdrift x + G Δw) := by rfl

/-- The projected Euler step lands in `𝒳` whenever `𝒳` is nonempty, closed, and convex. -/
theorem projectedEulerStep_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {𝒳 : Set H} (hne : 𝒳.Nonempty) (hclosed : IsClosed 𝒳)
    (hconv : Convex ℝ 𝒳) (Hdrift : H → H) (G : H ≃L[ℝ] H) (η : ℝ) (x Δw : H) :
    projectedEulerStep 𝒳 Hdrift G η x Δw ∈ 𝒳 :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- One-sided drift growth condition (`general.tex:37–41`, Eq. `\label{eq:oneSided}`):
`α ≥ 0`, `κ ≥ 0` on `(0, ∞)` with `s * κ s` locally interval integrable on `[0, ∞)`, and
`⟪x - y, H(x) - H(y)⟫ ≤ κ ‖x - y‖ * ‖x - y‖² + α * ‖x - y‖ * (‖x‖ + ‖y‖)` on `𝒳`. -/
def HasOneSidedGrowth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (𝒳 : Set H) (Hdrift : H → H) (κ : ℝ → ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ (∀ s > 0, 0 ≤ κ s) ∧ (∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) ∧
    ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
      ⟪x - y, Hdrift x - Hdrift y⟫_ℝ ≤ κ ‖x - y‖ * ‖x - y‖ ^ 2 + α * ‖x - y‖ * (‖x‖ + ‖y‖)

theorem HasOneSidedGrowth_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (𝒳 : Set H) (Hdrift : H → H) (κ : ℝ → ℝ) (α : ℝ) :
    HasOneSidedGrowth 𝒳 Hdrift κ α =
      (0 ≤ α ∧ (∀ s > 0, 0 ≤ κ s) ∧ (∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) ∧
        ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
          ⟪x - y, Hdrift x - Hdrift y⟫_ℝ ≤
            κ ‖x - y‖ * ‖x - y‖ ^ 2 + α * ‖x - y‖ * (‖x‖ + ‖y‖)) := by rfl

theorem HasOneSidedGrowth_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (𝒳 : Set H) (Hdrift : H → H) (κ : ℝ → ℝ) (α : ℝ) :
    HasOneSidedGrowth 𝒳 Hdrift κ α ↔
      0 ≤ α ∧ (∀ s > 0, 0 ≤ κ s) ∧ (∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r) ∧
        ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
          ⟪x - y, Hdrift x - Hdrift y⟫_ℝ ≤
            κ ‖x - y‖ * ‖x - y‖ ^ 2 + α * ‖x - y‖ * (‖x‖ + ‖y‖) := by exact Iff.rfl

/-- Infinitesimal generator evaluation `(𝒜 g)(x) = Lgx`, defined as the right-hand limit
`lim_{h ↓ 0} h⁻¹ * (E[g(X_h)] - g(x))` (`general.tex:47`). -/
def IsGeneratorAt {H Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → H) (g : H → ℝ) (x : H) (Lgx : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ * ((∫ ω, g (X h.toNNReal ω) ∂P) - g x)) (𝓝[>] 0) (𝓝 Lgx)

theorem IsGeneratorAt_def {H Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → H) (g : H → ℝ) (x : H) (Lgx : ℝ) :
    IsGeneratorAt P X g x Lgx =
      Tendsto (fun h : ℝ ↦ h⁻¹ * ((∫ ω, g (X h.toNNReal ω) ∂P) - g x)) (𝓝[>] 0) (𝓝 Lgx) := by
  rfl

/-- Foster–Lyapunov drift condition (`general.tex:50–54`, Eq. `\label{eq:fosterLyap}`):
`λ > 0`, `C > 0`, `V` is `C²` and nonnegative on `𝒳`, and for every RSDE solution starting a.s.
at `x ∈ 𝒳`, the generator `(𝒜 V)(x)` exists and satisfies `(𝒜 V)(x) ≤ C - λ V(x)`. -/
def HasFosterLyapunovGen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H]
    (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (V : H → ℝ) (lam C : ℝ) : Prop :=
  0 < lam ∧ 0 < C ∧ ContDiff ℝ 2 V ∧ (∀ x ∈ 𝒳, 0 ≤ V x) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (W : ℝ≥0 → Ω → H) (P : Measure Ω) (X : ℝ≥0 → Ω → H),
      IsStdHilbertBrownianMotion W P → IsReflectedSDESolution 𝒳 Hdrift G W P X →
      ∀ x ∈ 𝒳, (∀ᵐ ω ∂P, X 0 ω = x) →
        ∃ AVx : ℝ, IsGeneratorAt P X V x AVx ∧ AVx ≤ C - lam * V x

theorem HasFosterLyapunovGen_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H]
    (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (V : H → ℝ) (lam C : ℝ) :
    HasFosterLyapunovGen 𝒳 Hdrift G V lam C =
      (0 < lam ∧ 0 < C ∧ ContDiff ℝ 2 V ∧ (∀ x ∈ 𝒳, 0 ≤ V x) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (W : ℝ≥0 → Ω → H) (P : Measure Ω) (X : ℝ≥0 → Ω → H),
          IsStdHilbertBrownianMotion W P → IsReflectedSDESolution 𝒳 Hdrift G W P X →
          ∀ x ∈ 𝒳, (∀ᵐ ω ∂P, X 0 ω = x) →
            ∃ AVx : ℝ, IsGeneratorAt P X V x AVx ∧ AVx ≤ C - lam * V x) := by rfl

end Assumptions

/-! ### 3. Reflection-coupling algebra and normal-cone dissipation -/

section ReflectionCouplingAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Householder reflection operator `I - 2 u u⋆` using `InnerProductSpace.rankOne ℝ`
(`appendixGen.tex:45`). -/
def householderReflect (u : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (2 : ℝ) • InnerProductSpace.rankOne ℝ u u

theorem householderReflect_def (u : H) :
    householderReflect u =
      ContinuousLinearMap.id ℝ H - (2 : ℝ) • InnerProductSpace.rankOne ℝ u u := by rfl

@[simp]
theorem householderReflect_apply (u v : H) :
    householderReflect u v = v - (2 * ⟪u, v⟫_ℝ) • u := by
  simp [householderReflect_def, mul_smul]

/-- For any unit vector `u : H`, `householderReflect u` agrees pointwise with Mathlib's orthogonal
reflection `(ℝ ∙ u)ᗮ.reflection : H ≃ₗᵢ[ℝ] H`. -/
theorem householderReflect_eq_orthogonal_reflection {u : H} (hu : ‖u‖ = 1) (v : H) :
    householderReflect u v = (ℝ ∙ u)ᗮ.reflection v := by
  rw [householderReflect_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hu]
  simp only [neg_sub, two_smul, ← two_smul ℝ, smul_smul]; module

/-- Reflecting a unit vector `u` flips its sign: `householderReflect u u = -u`. -/
theorem householderReflect_self {u : H} (hu : ‖u‖ = 1) : householderReflect u u = -u := by
  rw [householderReflect_apply, real_inner_self_eq_norm_sq, hu]
  simp only [one_pow, mul_one]; module

/-- Vectors orthogonal to `u` are fixed by `householderReflect u`. -/
theorem householderReflect_orthogonal {u v : H} (huv : ⟪u, v⟫_ℝ = 0) :
    householderReflect u v = v := by simp [householderReflect_apply, huv]

/-- `householderReflect u` is an isometry whenever `‖u‖ = 1`. -/
theorem norm_householderReflect {u : H} (hu : ‖u‖ = 1) (v : H) :
    ‖householderReflect u v‖ = ‖v‖ := by
  have hsq : ‖householderReflect u v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [householderReflect_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs]
    have hinner : ⟪v, (2 * ⟪u, v⟫_ℝ) • u⟫_ℝ = 2 * ⟪u, v⟫_ℝ ^ 2 := by
      rw [real_inner_smul_right, real_inner_comm v u]; ring
    rw [hinner, mul_pow, sq_abs, hu, one_pow, mul_one]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `householderReflect u` is involutive whenever `‖u‖ = 1`. -/
theorem householderReflect_comp_self {u : H} (hu : ‖u‖ = 1) (v : H) :
    householderReflect u (householderReflect u v) = v := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hinner : ⟪u, householderReflect u v⟫_ℝ = -⟪u, v⟫_ℝ := by
    rw [householderReflect_apply, inner_sub_right, real_inner_smul_right, hu2]; ring
  rw [householderReflect_apply, hinner, householderReflect_apply]; module

/-- Operator identity `(I - u u⋆)(4 u u⋆ T u u⋆) = 0` for `‖u‖ = 1` (`appendixGen.tex:71`). -/
theorem perpRankOne_comp_rankOne_eq_zero {u : H} (hu : ‖u‖ = 1) (T : H →L[ℝ] H) :
    (ContinuousLinearMap.id ℝ H - InnerProductSpace.rankOne ℝ u u).comp
      ((4 : ℝ) • (InnerProductSpace.rankOne ℝ u u).comp
        (T.comp (InnerProductSpace.rankOne ℝ u u))) = 0 := by
  ext x
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    InnerProductSpace.rankOne_apply, zero_apply, real_inner_smul_right, hu2, mul_one]; module

/-- Trace vanishing `tr((I - u u⋆)(4 u u⋆ G G⋆ u u⋆)) = 0` for `‖u‖ = 1`
(`appendixGen.tex:70–71`). -/
theorem trace_perpRankOne_mul_eq_zero [CompleteSpace H] {u : H} (hu : ‖u‖ = 1)
    (G_clm : H →L[ℝ] H) :
    LinearMap.trace ℝ H (((ContinuousLinearMap.id ℝ H - InnerProductSpace.rankOne ℝ u u).comp
      ((4 : ℝ) • (InnerProductSpace.rankOne ℝ u u).comp
        (G_clm.comp ((ContinuousLinearMap.adjoint G_clm).comp
          (InnerProductSpace.rankOne ℝ u u))))).toLinearMap) = 0 := by
  rw [← ContinuousLinearMap.comp_assoc G_clm, perpRankOne_comp_rankOne_eq_zero hu,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.map_zero]

/-- Normal-cone dissipation inequality for two points `x, y ∈ 𝒳`:
`⟪x - y, vy - vx⟫_ℝ ≤ 0` (`appendixGen.tex:77`). -/
theorem normalCone_reflection_dissipation {𝒳 : Set H} {x y vx vy : H} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳)
    (hvx : vx ∈ Optimization.normalCone 𝒳 x) (hvy : vy ∈ Optimization.normalCone 𝒳 y) :
    ⟪x - y, vy - vx⟫_ℝ ≤ 0 := by
  have h1 : ⟪x - y, vy⟫_ℝ ≤ 0 := (mem_normalCone_iff_inner_sub_le_zero hy).mp hvy x hx
  have h2 : ⟪y - x, vx⟫_ℝ ≤ 0 := (mem_normalCone_iff_inner_sub_le_zero hx).mp hvx y hy
  have h3 : -⟪x - y, vx⟫_ℝ ≤ 0 := by
    rw [← inner_neg_left, show -(x - y) = y - x by abel]; exact h2
  rw [inner_sub_right]; linarith

/-- Unit-direction normal-cone dissipation inequalities (`appendixGen.tex:77`):
`⟪u, vy⟫_ℝ ≤ 0` and `-⟪u, vx⟫_ℝ ≤ 0` for `u = ‖x - y‖⁻¹ • (x - y)`. -/
theorem unit_normalCone_reflection_dissipation {𝒳 : Set H} {x y vx vy : H}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hvx : vx ∈ Optimization.normalCone 𝒳 x)
    (hvy : vy ∈ Optimization.normalCone 𝒳 y) :
    ⟪‖x - y‖⁻¹ • (x - y), vy⟫_ℝ ≤ 0 ∧ -⟪‖x - y‖⁻¹ • (x - y), vx⟫_ℝ ≤ 0 := by
  have hinv : 0 ≤ ‖x - y‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have h1 : ⟪x - y, vy⟫_ℝ ≤ 0 := (mem_normalCone_iff_inner_sub_le_zero hy).mp hvy x hx
  have h2 : ⟪y - x, vx⟫_ℝ ≤ 0 := (mem_normalCone_iff_inner_sub_le_zero hx).mp hvx y hy
  have h3 : 0 ≤ ⟪x - y, vx⟫_ℝ := by
    have : -⟪x - y, vx⟫_ℝ = ⟪y - x, vx⟫_ℝ := by
      rw [← inner_neg_left, show -(x - y) = y - x by abel]
    linarith
  rw [real_inner_smul_left, real_inner_smul_left]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hinv h1, neg_nonpos.mpr (mul_nonneg hinv h3)⟩

end ReflectionCouplingAlgebra

/-! ### 4. Literal Part 2 Wasserstein contraction claim and metricity bridges -/

section ContractionClaim

/-- Literal universal statement of Theorem `\label{thm:genContraction}` Part 2
(`general.tex:124–133`): exponential `W_ρ`-contraction at rate `a` for any two RSDE solutions under
the full Section 3 hypotheses. (Refuted in `Counterexamples.lean`.) -/
def GenContractionWassersteinClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    (𝒳 : Set H) (Hdrift : H → H) (G : H ≃L[ℝ] H) (V : H → ℝ) (phi κ : ℝ → ℝ)
    (α lam C M : ℝ),
    𝒳.Nonempty → IsClosed 𝒳 → Convex ℝ 𝒳 →
    (∃ L : ℝ≥0, LipschitzWith L Hdrift) →
    HasOneSidedGrowth 𝒳 Hdrift κ α →
    HasFosterLyapunovGen 𝒳 Hdrift G V lam C →
    StrictMono phi → (∀ x, V x = phi ‖x‖) →
    0 < M → lyapunovPairDiam 𝒳 V lam C ≤ M →
    (∀ x ∈ 𝒳, M ≤ ‖x‖ →
      max ((2 / lam) * (α * ‖x‖ + C)) ((4 * C / lam) * (2 * ‖x‖ + 1)) ≤ V x) →
    0 < lyapunovPairDiam 𝒳 V lam C → 0 < ballPairDiam 𝒳 M →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (W₁ : ℝ≥0 → Ω₁ → H) (P₁ : Measure Ω₁) (X : ℝ≥0 → Ω₁ → H),
      IsStdHilbertBrownianMotion W₁ P₁ → IsReflectedSDESolution 𝒳 Hdrift G W₁ P₁ X →
      ∀ (Ω₂ : Type) [MeasurableSpace Ω₂] (W₂ : ℝ≥0 → Ω₂ → H) (P₂ : Measure Ω₂) (Y : ℝ≥0 → Ω₂ → H),
        IsStdHilbertBrownianMotion W₂ P₂ → IsReflectedSDESolution 𝒳 Hdrift G W₂ P₂ Y →
        Integrable V (P₁.map (X 0)) → Integrable V (P₂.map (Y 0)) →
        ∀ t : ℝ≥0,
          metricWassersteinOneEDist (paperMetric (MonotoneEquation.minSingularValue (G : H →L[ℝ] H))
            α M (lyapunovPairDiam 𝒳 V lam C) (ballPairDiam 𝒳 M) C κ V phi)
            (P₁.map (X t)) (P₂.map (Y t)) ≤
          ENNReal.ofReal (Real.exp (-(contractionRate
            (MonotoneEquation.minSingularValue (G : H →L[ℝ] H)) α M
            (lyapunovPairDiam 𝒳 V lam C) (ballPairDiam 𝒳 M) lam κ) * (t : ℝ))) *
            metricWassersteinOneEDist (paperMetric
              (MonotoneEquation.minSingularValue (G : H →L[ℝ] H)) α M
              (lyapunovPairDiam 𝒳 V lam C) (ballPairDiam 𝒳 M) C κ V phi)
              (P₁.map (X 0)) (P₂.map (Y 0))

private lemma phi_radius_nonneg_of_ballPairDiam_pos {H : Type*} [NormedAddCommGroup H]
    {𝒳 : Set H} {V : H → ℝ} {phi : ℝ → ℝ} {M : ℝ} (hV : ∀ x ∈ 𝒳, 0 ≤ V x)
    (hphi_mono : StrictMono phi) (hV_phi : ∀ x, V x = phi ‖x‖) (hR₂ : 0 < ballPairDiam 𝒳 M) :
    0 ≤ phi M := by
  by_contra hlt; push Not at hlt
  have h_empty : ((fun p : H × H ↦ ‖p.1 - p.2‖) ''
      {p : H × H | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨p, ⟨hp1, -, hp1M, -⟩, rfl⟩
    have hle : phi ‖p.1‖ ≤ phi M := hphi_mono.monotone hp1M
    have hpV : 0 ≤ phi ‖p.1‖ := hV_phi p.1 ▸ hV p.1 hp1
    linarith
  rw [ballPairDiam_def, h_empty, Real.sSup_empty] at hR₂; exact lt_irrefl 0 hR₂

/-- Under the Section 3 hypotheses, initial laws with finite `V`-integral have finite
`1`-Wasserstein distance `W_ρ(P₀, Q₀) < ∞` (`general.tex:128`). -/
theorem metricWassersteinOneEDist_init_lt_top_of_section3 {H Ω₁ Ω₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {𝒳 : Set H} {Hdrift : H → H} {G : H ≃L[ℝ] H} {V : H → ℝ} {phi κ : ℝ → ℝ} {α lam C M : ℝ}
    (hclosed : IsClosed 𝒳) (hgrow : HasOneSidedGrowth 𝒳 Hdrift κ α)
    (hfly : HasFosterLyapunovGen 𝒳 Hdrift G V lam C) (hphi_mono : StrictMono phi)
    (hV_phi : ∀ x, V x = phi ‖x‖) (hM : 0 ≤ M) (hR₁ : 0 < lyapunovPairDiam 𝒳 V lam C)
    (hR₂ : 0 < ballPairDiam 𝒳 M) {W₁ : ℝ≥0 → Ω₁ → H} {P₁ : Measure Ω₁} {X : ℝ≥0 → Ω₁ → H}
    (hW₁ : IsStdHilbertBrownianMotion W₁ P₁) (hX : IsReflectedSDESolution 𝒳 Hdrift G W₁ P₁ X)
    {W₂ : ℝ≥0 → Ω₂ → H} {P₂ : Measure Ω₂} {Y : ℝ≥0 → Ω₂ → H}
    (hW₂ : IsStdHilbertBrownianMotion W₂ P₂) (hY : IsReflectedSDESolution 𝒳 Hdrift G W₂ P₂ Y)
    (hVP₁ : Integrable V (P₁.map (X 0))) (hVP₂ : Integrable V (P₂.map (Y 0))) :
    metricWassersteinOneEDist (paperMetric (MonotoneEquation.minSingularValue (G : H →L[ℝ] H))
      α M (lyapunovPairDiam 𝒳 V lam C) (ballPairDiam 𝒳 M) C κ V phi)
      (P₁.map (X 0)) (P₂.map (Y 0)) < ⊤ := by
  have : IsProbabilityMeasure (P₁.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.aemeas 0)).mpr hW₁.isProb
  have : IsProbabilityMeasure (P₂.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.aemeas 0)).mpr hW₂.isProb
  have hsupp₁ : ∀ᵐ x ∂(P₁.map (X 0)), x ∈ 𝒳 := by
    change 𝒳 ∈ ae (P₁.map (X 0)); rw [mem_ae_map_iff (hX.aemeas 0) hclosed.measurableSet]
    exact hX.mem_domain.mono fun _ hω ↦ hω 0
  have hsupp₂ : ∀ᵐ y ∂(P₂.map (Y 0)), y ∈ 𝒳 := by
    change 𝒳 ∈ ae (P₂.map (Y 0)); rw [mem_ae_map_iff (hY.aemeas 0) hclosed.measurableSet]
    exact hY.mem_domain.mono fun _ hω ↦ hω 0
  exact metricWassersteinOneEDist_paperMetric_lt_top hgrow.1 hM hR₁ hR₂ hfly.2.1
    hgrow.2.1 hgrow.2.2.1 hfly.2.2.2.1
    (phi_radius_nonneg_of_ballPairDiam_pos hfly.2.2.2.1 hphi_mono hV_phi hR₂)
    hsupp₁ hsupp₂ hVP₁ hVP₂

end ContractionClaim

end Papers.arxiv_2109_12198
