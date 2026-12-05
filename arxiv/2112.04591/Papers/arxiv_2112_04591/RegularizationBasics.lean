module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Abstract Regularization, Risk Minimization, and the Radon Transform

This module formalizes Section 2 of Martin Burger, *"Variational Regularization in Inverse
Problems and Machine Learning"* (`arXiv:2112.04591v1`, `main.tex`,
lines 116--278):

1. **Abstract regularization operators and stability (Section 2.1)**: degenerate pseudodistance
   measures (`Papers.arxiv_2112_04591.IsPseudoDist`), set-valued stability estimates
   (`Papers.arxiv_2112_04591.IsSetValuedStable`), range conditions
   (`Papers.arxiv_2112_04591.InRegRange`, `Papers.arxiv_2112_04591.InPosRegRange`), the
   repaired error bound (`Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inRegRange`,
   `Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inPosRegRange`), and a compiling
   counterexample
   (`Papers.arxiv_2112_04591.erratum_abstract_stability_omitted_noise_counterexample`)
   for the omitted data-noise term in the printed stability inequality.
2. **Learning and risk minimization (Section 2.2)**: empirical risk
   (`Papers.arxiv_2112_04591.empiricalRisk`), population risk
   (`Papers.arxiv_2112_04591.populationRisk`), function-class risk
   (`Papers.arxiv_2112_04591.functionRisk`), generalization error
   (`Papers.arxiv_2112_04591.generalizationError`), regularized empirical risk
   (`Papers.arxiv_2112_04591.regEmpiricalRisk`), variational regularization operators on parameter
   and function spaces (`Papers.arxiv_2112_04591.regRiskArgMinParam`,
   `Papers.arxiv_2112_04591.regRiskArgMinFun`), and the empirical distribution
   (`Papers.arxiv_2112_04591.empiricalMeasure`) with its expectation identity
   (`Papers.arxiv_2112_04591.populationRisk_empiricalMeasure_eq_empiricalRisk`).
3. **Risk minimization for inverse problems and the Radon transform (Section 2.3)**: continuum
   data measures (`Papers.arxiv_2112_04591.continuumDataMeasure`), the planar Radon transform on
   `EuclideanSpace ℝ (Fin 2)` (`Papers.arxiv_2112_04591.radonLinePoint`,
   `Papers.arxiv_2112_04591.radonTransform`, `Papers.arxiv_2112_04591.radonRectangle`), the
   repaired Gaussian-noise population risk expansion
   (`Papers.arxiv_2112_04591.radon_population_risk_eq`), the empirical Radon risk formula
   (`Papers.arxiv_2112_04591.radon_empirical_risk_eq`), and a standard-Gaussian counterexample
   (`Papers.arxiv_2112_04591.erratum_radonexample_factor_half_counterexample`).

## Main declarations

- `Papers.arxiv_2112_04591.IsPseudoDist`, `Papers.arxiv_2112_04591.isPseudoDist_dist`,
  `Papers.arxiv_2112_04591.isPseudoDist_comap`, `Papers.arxiv_2112_04591.IsSetValuedStable`,
  `Papers.arxiv_2112_04591.InRegRange`, `Papers.arxiv_2112_04591.InPosRegRange`,
  `Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inRegRange`,
  `Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inPosRegRange`,
  `Papers.arxiv_2112_04591.erratum_abstract_stability_omitted_noise_counterexample`,
  `Papers.arxiv_2112_04591.preimageOp`, `Papers.arxiv_2112_04591.selectedInverse`,
  `Papers.arxiv_2112_04591.selectedInverse_mem_preimageOp`,
  `Papers.arxiv_2112_04591.dataDiscrepancy`, `Papers.arxiv_2112_04591.varRegFunctional`.
- `Papers.arxiv_2112_04591.empiricalRisk`, `Papers.arxiv_2112_04591.populationRisk`,
  `Papers.arxiv_2112_04591.functionRisk`, `Papers.arxiv_2112_04591.generalizationError`,
  `Papers.arxiv_2112_04591.regEmpiricalRisk`, `Papers.arxiv_2112_04591.regRiskArgMinParam`,
  `Papers.arxiv_2112_04591.regRiskArgMinFun`, `Papers.arxiv_2112_04591.empiricalMeasure`,
  `Papers.arxiv_2112_04591.instIsProbabilityMeasureEmpiricalMeasure`,
  `Papers.arxiv_2112_04591.integral_empiricalMeasure`,
  `Papers.arxiv_2112_04591.populationRisk_empiricalMeasure_eq_empiricalRisk`.
- `Papers.arxiv_2112_04591.continuumDataMeasure`,
  `Papers.arxiv_2112_04591.populationRisk_continuumDataMeasure_eq_integral`,
  `Papers.arxiv_2112_04591.empiricalMeasure_additive_noise_eq_sum_prod`,
  `Papers.arxiv_2112_04591.radonLinePoint`, `Papers.arxiv_2112_04591.radonTransform`,
  `Papers.arxiv_2112_04591.radonTransform_gaussian`,
  `Papers.arxiv_2112_04591.radonRectangle`, `Papers.arxiv_2112_04591.volume_radonRectangle`,
  `Papers.arxiv_2112_04591.memLp_of_continuous_radonRectangle`,
  `Papers.arxiv_2112_04591.memLp_radonTransform_gaussian`,
  `Papers.arxiv_2112_04591.radon_population_risk_eq`,
  `Papers.arxiv_2112_04591.radon_empirical_risk_eq`,
  `Papers.arxiv_2112_04591.erratum_radonexample_factor_half_counterexample`.

## Source correspondence

From `main.tex` (Section 2, lines 116--278):
- Section 2.1 (Eq. (2.2), preimage/selection operators, discrepancy and
  variational functionals, range condition, and stability estimate):
  `IsPseudoDist`, `isPseudoDist_comap`, `IsSetValuedStable`, `InRegRange`, `InPosRegRange`,
  `dist_le_of_isSetValuedStable_of_inRegRange`, `dist_le_of_isSetValuedStable_of_inPosRegRange`,
  `erratum_abstract_stability_omitted_noise_counterexample`, `preimageOp`, `selectedInverse`,
  `selectedInverse_mem_preimageOp`, `dataDiscrepancy`, `varRegFunctional`.
- Section 2.2 (learning risk functionals, empirical measure $\mathbb{P}^N$, and $\Phi_\alpha$):
  `empiricalRisk`, `populationRisk`, `functionRisk`, `generalizationError`, `regEmpiricalRisk`,
  `regRiskArgMinParam`, `regRiskArgMinFun`, `empiricalMeasure`,
  `instIsProbabilityMeasureEmpiricalMeasure`, `integral_empiricalMeasure`,
  `populationRisk_empiricalMeasure_eq_empiricalRisk`.
- Section 2.3 (continuum data distribution, additive-noise empirical measure, and
  Example 2.2):
  `continuumDataMeasure`, `populationRisk_continuumDataMeasure_eq_integral`,
  `empiricalMeasure_additive_noise_eq_sum_prod`, `radonLinePoint`, `radonTransform`,
  `radonRectangle`, `volume_radonRectangle`, `radon_population_risk_eq`,
  `radon_empirical_risk_eq`, `erratum_radonexample_factor_half_counterexample`.

## Formalization notes

Two statement discrepancies in Section 2 of `arXiv:2112.04591v1` are repaired and documented:
1. **Omitted data-noise term in abstract stability bound (Section 2.1, `main.tex` line 187)**:
   Combining $u_n \in \Phi_{\alpha_n}(v_n)$ and $u^* \in \Phi_{\alpha_n}(v_{\alpha_n}^*)$ with
   Eq. (2.2) yields $d_U(u^*, u_n) \le C_{\alpha_n} d_V(v_{\alpha_n}^*, v_n)
   \le C_{\alpha_n}(d_V(v_{\alpha_n}^*, v^*) + d_V(v^*, v_n))$. Line 187 prints
   $d_U(u^*, u_n) \le C_{\alpha_n} d_V(v_{\alpha_n}^*, v^*)$, omitting $d_V(v^*, v_n)$; on
   $\mathbb{R}$ with $\Phi_\alpha(v) = \{v\}$, $C_\alpha = 1$, $u^* = v^* = 0$, and
   $v_n = 1/(n+1)$, the printed inequality fails (`1/(n+1) \le 0` is false).
2. **Factor of $1/2$ in Radon population risk (Section 2.3, Example 2.2, `main.tex`
   line 270)**:
   Integrating the constant noise second moment $\int_{\mathbb{R}} n^2 \, dG_\sigma(n)$ over
   $[0, \pi) \times [0, L]$ of area $L\pi$ and multiplying by the prefactor $\frac{1}{2L\pi}$
   yields $\frac{1}{2} \int_{\mathbb{R}} n^2 \, dG_\sigma(n)$ rather than
   $\int_{\mathbb{R}} n^2 \, dG_\sigma(n)$; for $G_\sigma = \mathcal{N}(0, 1)$, $L = 1$, and
   $\theta = \theta^* = 0$, the left-hand side equals $1/2$ while the printed right-hand side
   equals $1$.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Section 2.1: Abstract Regularization Operators and Stability -/

section AbstractRegularization

/-- A possibly degenerate distance measure $d : \alpha \times \alpha \to \mathbb{R}$, satisfying
nonnegativity, vanishing on the diagonal, symmetry, and the triangle inequality without requiring
definiteness ($d(x, y) = 0$ may occur for $x \neq y$). -/
def IsPseudoDist {α : Type*} (d : α → α → ℝ) : Prop :=
  (∀ x y : α, 0 ≤ d x y) ∧ (∀ x : α, d x x = 0) ∧
    (∀ x y : α, d x y = d y x) ∧ (∀ x y z : α, d x z ≤ d x y + d y z)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.IsPseudoDist`. -/
lemma isPseudoDist_def {α : Type*} (d : α → α → ℝ) :
    IsPseudoDist d = ((∀ x y : α, 0 ≤ d x y) ∧ (∀ x : α, d x x = 0) ∧
      (∀ x y : α, d x y = d y x) ∧ (∀ x y z : α, d x z ≤ d x y + d y z)) := rfl

/-- Characterization of `Papers.arxiv_2112_04591.IsPseudoDist` by its four axioms. -/
@[simp, grind =]
lemma isPseudoDist_iff {α : Type*} {d : α → α → ℝ} :
    IsPseudoDist d ↔ (∀ x y : α, 0 ≤ d x y) ∧ (∀ x : α, d x x = 0) ∧
      (∀ x y : α, d x y = d y x) ∧ (∀ x y z : α, d x z ≤ d x y + d y z) := Iff.rfl

/-- Every pseudodistance is nonnegative. -/
lemma IsPseudoDist.nonneg {α : Type*} {d : α → α → ℝ} (hd : IsPseudoDist d) (x y : α) :
    0 ≤ d x y := hd.1 x y

/-- Every pseudodistance vanishes on equal arguments. -/
lemma IsPseudoDist.self {α : Type*} {d : α → α → ℝ} (hd : IsPseudoDist d) (x : α) :
    d x x = 0 := hd.2.1 x

/-- Every pseudodistance is symmetric. -/
lemma IsPseudoDist.symm {α : Type*} {d : α → α → ℝ} (hd : IsPseudoDist d) (x y : α) :
    d x y = d y x := hd.2.2.1 x y

/-- Every pseudodistance satisfies the triangle inequality. -/
lemma IsPseudoDist.triangle {α : Type*} {d : α → α → ℝ} (hd : IsPseudoDist d) (x y z : α) :
    d x z ≤ d x y + d y z := hd.2.2.2 x y z

/-- On any pseudometric space, the metric distance `dist` is a pseudodistance. -/
theorem isPseudoDist_dist {α : Type*} [PseudoMetricSpace α] :
    IsPseudoDist (dist : α → α → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, dist_self, dist_comm, dist_triangle⟩

/-- Pulling back a pseudodistance `d` along a map `f : β → α` yields a possibly degenerate
pseudodistance `(u₁, u₂) ↦ d (f u₁) (f u₂)` that vanishes whenever `f u₁ = f u₂`. -/
theorem isPseudoDist_comap {α β : Type*} {d : α → α → ℝ} (hd : IsPseudoDist d) (f : β → α) :
    IsPseudoDist (fun u₁ u₂ : β ↦ d (f u₁) (f u₂)) :=
  ⟨fun u₁ u₂ ↦ hd.nonneg (f u₁) (f u₂), fun u ↦ hd.self (f u),
    fun u₁ u₂ ↦ hd.symm (f u₁) (f u₂), fun u₁ u₂ u₃ ↦ hd.triangle (f u₁) (f u₂) (f u₃)⟩

/-- Quantitative stability estimate for a set-valued regularization map
$\Phi : \mathcal{V} \to \mathcal{P}(\mathcal{U})$ with constant $C \ge 0$ relative to distance
measures $d_U$ on $\mathcal{U}$ and $d_V$ on $\mathcal{V}$:
$d_U(u_1, u_2) \le C \, d_V(v_1, v_2)$ for all $u_1 \in \Phi(v_1)$ and $u_2 \in \Phi(v_2)$. -/
def IsSetValuedStable {𝒱 𝒰 : Type*} (dU : 𝒰 → 𝒰 → ℝ) (dV : 𝒱 → 𝒱 → ℝ)
    (C : ℝ) (Φ : 𝒱 → Set 𝒰) : Prop :=
  ∀ ⦃v₁ v₂ : 𝒱⦄ ⦃u₁ u₂ : 𝒰⦄, u₁ ∈ Φ v₁ → u₂ ∈ Φ v₂ → dU u₁ u₂ ≤ C * dV v₁ v₂

/-- Definitional unfolding of `Papers.arxiv_2112_04591.IsSetValuedStable`. -/
lemma isSetValuedStable_def {𝒱 𝒰 : Type*} (dU : 𝒰 → 𝒰 → ℝ) (dV : 𝒱 → 𝒱 → ℝ)
    (C : ℝ) (Φ : 𝒱 → Set 𝒰) :
    IsSetValuedStable dU dV C Φ =
      (∀ ⦃v₁ v₂ : 𝒱⦄ ⦃u₁ u₂ : 𝒰⦄, u₁ ∈ Φ v₁ → u₂ ∈ Φ v₂ → dU u₁ u₂ ≤ C * dV v₁ v₂) := rfl

/-- Characterization of `Papers.arxiv_2112_04591.IsSetValuedStable`. -/
@[simp, grind =]
lemma isSetValuedStable_iff {𝒱 𝒰 : Type*} {dU : 𝒰 → 𝒰 → ℝ} {dV : 𝒱 → 𝒱 → ℝ}
    {C : ℝ} {Φ : 𝒱 → Set 𝒰} :
    IsSetValuedStable dU dV C Φ ↔
      ∀ ⦃v₁ v₂ : 𝒱⦄ ⦃u₁ u₂ : 𝒰⦄, u₁ ∈ Φ v₁ → u₂ ∈ Φ v₂ → dU u₁ u₂ ≤ C * dV v₁ v₂ := Iff.rfl

/-- Application of set-valued stability to two image points. -/
lemma IsSetValuedStable.le {𝒱 𝒰 : Type*} {dU : 𝒰 → 𝒰 → ℝ} {dV : 𝒱 → 𝒱 → ℝ}
    {C : ℝ} {Φ : 𝒱 → Set 𝒰} (hΦ : IsSetValuedStable dU dV C Φ)
    {v₁ v₂ : 𝒱} {u₁ u₂ : 𝒰} (hu₁ : u₁ ∈ Φ v₁) (hu₂ : u₂ ∈ Φ v₂) :
    dU u₁ u₂ ≤ C * dV v₁ v₂ := hΦ hu₁ hu₂

/-- An element $u \in \mathcal{U}$ satisfies the range condition for the family of regularization
operators $\Phi : A \to \mathcal{V} \to \mathcal{P}(\mathcal{U})$ if for every parameter
$\alpha \in A$ there exists $v \in \mathcal{V}$ with $u \in \Phi_\alpha(v)$. -/
def InRegRange {𝒱 𝒰 A : Type*} (Φ : A → 𝒱 → Set 𝒰) (u : 𝒰) : Prop :=
  ∀ α : A, ∃ v : 𝒱, u ∈ Φ α v

/-- Definitional unfolding of `Papers.arxiv_2112_04591.InRegRange`. -/
lemma inRegRange_def {𝒱 𝒰 A : Type*} (Φ : A → 𝒱 → Set 𝒰) (u : 𝒰) :
    InRegRange Φ u = (∀ α : A, ∃ v : 𝒱, u ∈ Φ α v) := rfl

/-- Characterization of `Papers.arxiv_2112_04591.InRegRange`. -/
@[simp, grind =]
lemma inRegRange_iff {𝒱 𝒰 A : Type*} {Φ : A → 𝒱 → Set 𝒰} {u : 𝒰} :
    InRegRange Φ u ↔ ∀ α : A, ∃ v : 𝒱, u ∈ Φ α v := Iff.rfl

/-- An element $u \in \mathcal{U}$ satisfies the positive-parameter range condition for
$\Phi : \mathbb{R} \to \mathcal{V} \to \mathcal{P}(\mathcal{U})$ if for every $\alpha > 0$
there exists $v \in \mathcal{V}$ with $u \in \Phi_\alpha(v)$. -/
def InPosRegRange {𝒱 𝒰 : Type*} (Φ : ℝ → 𝒱 → Set 𝒰) (u : 𝒰) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ v : 𝒱, u ∈ Φ α v

/-- Definitional unfolding of `Papers.arxiv_2112_04591.InPosRegRange`. -/
lemma inPosRegRange_def {𝒱 𝒰 : Type*} (Φ : ℝ → 𝒱 → Set 𝒰) (u : 𝒰) :
    InPosRegRange Φ u = (∀ α : ℝ, 0 < α → ∃ v : 𝒱, u ∈ Φ α v) := rfl

/-- Characterization of `Papers.arxiv_2112_04591.InPosRegRange`. -/
@[simp, grind =]
lemma inPosRegRange_iff {𝒱 𝒰 : Type*} {Φ : ℝ → 𝒱 → Set 𝒰} {u : 𝒰} :
    InPosRegRange Φ u ↔ ∀ α : ℝ, 0 < α → ∃ v : 𝒱, u ∈ Φ α v :=
  Iff.rfl

/-- Unconditional range membership implies positive-parameter range membership. -/
lemma InRegRange.inPosRegRange {𝒱 𝒰 : Type*} {Φ : ℝ → 𝒱 → Set 𝒰} {u : 𝒰}
    (hu : InRegRange Φ u) : InPosRegRange Φ u :=
  fun α _ ↦ hu α

/-- Quantitative reconstruction error bound under set-valued stability and the range condition:
if $d_U, d_V$ are pseudodistances, $C_n \ge 0$, $\Phi_{\alpha_n}$ is set-valued stable with
constant $C_n$, $u^*$ lies in the regularization range of $\Phi$, and
$u_n \in \Phi_{\alpha_n}(v_n)$, then there exists $v_\alpha \in \mathcal{V}$ with
$u^* \in \Phi_{\alpha_n}(v_\alpha)$, $d_U(u^*, u_n) \le C_n \, d_V(v_\alpha, v_n)$, and
$d_U(u^*, u_n) \le C_n \, (d_V(v_\alpha, v^*) + d_V(v^*, v_n))$. -/
theorem dist_le_of_isSetValuedStable_of_inRegRange
    {𝒱 𝒰 A : Type*} {dU : 𝒰 → 𝒰 → ℝ} {dV : 𝒱 → 𝒱 → ℝ}
    {C : ℕ → ℝ} {Φ : A → 𝒱 → Set 𝒰} {α : ℕ → A}
    {u : ℕ → 𝒰} {v : ℕ → 𝒱} {u_star : 𝒰} (v_star : 𝒱) (n : ℕ)
    (hdU : IsPseudoDist dU) (hdV : IsPseudoDist dV)
    (hC : 0 ≤ C n) (hstab : IsSetValuedStable dU dV (C n) (Φ (α n)))
    (hrange : InRegRange Φ u_star) (hu : u n ∈ Φ (α n) (v n)) :
    ∃ v_alpha : 𝒱,
      u_star ∈ Φ (α n) v_alpha ∧
        dU u_star (u n) ≤ C n * dV v_alpha (v n) ∧
        dU u_star (u n) ≤ C n * (dV v_alpha v_star + dV v_star (v n)) := by
  rcases hrange (α n) with ⟨v_alpha, hv_alpha⟩
  have h1 : dU (u n) u_star ≤ C n * dV (v n) v_alpha := hstab hu hv_alpha
  rw [hdU.symm (u n) u_star, hdV.symm (v n) v_alpha] at h1
  have h2 : dU u_star (u n) ≤ C n * (dV v_alpha v_star + dV v_star (v n)) :=
    h1.trans (mul_le_mul_of_nonneg_left (hdV.triangle v_alpha v_star (v n)) hC)
  exact ⟨v_alpha, hv_alpha, h1, h2⟩

/-- Positive-parameter variant of
`Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inRegRange` for regularization
operators indexed by $\alpha \in \mathbb{R}$ with $0 < \alpha_n$. -/
theorem dist_le_of_isSetValuedStable_of_inPosRegRange
    {𝒱 𝒰 : Type*} {dU : 𝒰 → 𝒰 → ℝ} {dV : 𝒱 → 𝒱 → ℝ}
    {C : ℕ → ℝ} {Φ : ℝ → 𝒱 → Set 𝒰} {α : ℕ → ℝ}
    {u : ℕ → 𝒰} {v : ℕ → 𝒱} {u_star : 𝒰} (v_star : 𝒱) (n : ℕ)
    (hdU : IsPseudoDist dU) (hdV : IsPseudoDist dV)
    (hα : 0 < α n) (hC : 0 ≤ C n)
    (hstab : IsSetValuedStable dU dV (C n) (Φ (α n)))
    (hrange : InPosRegRange Φ u_star) (hu : u n ∈ Φ (α n) (v n)) :
    ∃ v_alpha : 𝒱,
      u_star ∈ Φ (α n) v_alpha ∧
        dU u_star (u n) ≤ C n * dV v_alpha (v n) ∧
        dU u_star (u n) ≤ C n * (dV v_alpha v_star + dV v_star (v n)) := by
  rcases hrange (α n) hα with ⟨v_alpha, hv_alpha⟩
  have h1 : dU (u n) u_star ≤ C n * dV (v n) v_alpha := hstab hu hv_alpha
  rw [hdU.symm (u n) u_star, hdV.symm (v n) v_alpha] at h1
  have h2 : dU u_star (u n) ≤ C n * (dV v_alpha v_star + dV v_star (v n)) :=
    h1.trans (mul_le_mul_of_nonneg_left (hdV.triangle v_alpha v_star (v n)) hC)
  exact ⟨v_alpha, hv_alpha, h1, h2⟩

/-- Counterexample showing that the data-noise term $d_V(v^*, v_n)$ cannot be omitted from the
abstract stability estimate: on $\mathbb{R}$ with $\Phi_\alpha(v) = \{v\}$, $C_\alpha = 1$,
$u^* = v^* = 0$, and $v_n = u_n = 1/(n+1)$, all stability, convergence, and range hypotheses hold,
yet for every $n \in \mathbb{N}$ and every $v_\alpha$ with $0 \in \Phi_{\alpha_n}(v_\alpha)$,
the bound $d_U(0, u_n) \le C_n \, d_V(v_\alpha, 0)$ fails. -/
theorem erratum_abstract_stability_omitted_noise_counterexample :
    let Φ : ℝ → ℝ → Set ℝ := fun _ v ↦ {v}
    let C : ℕ → ℝ := fun _ ↦ 1
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let v : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    IsPseudoDist (dist : ℝ → ℝ → ℝ) ∧
      (∀ n : ℕ, 0 < α n) ∧
      Filter.Tendsto α Filter.atTop (nhds 0) ∧
      Filter.Tendsto v Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ C n) ∧
      (∀ n : ℕ, IsSetValuedStable dist dist (C n) (Φ (α n))) ∧
      InRegRange Φ 0 ∧
      (∀ n : ℕ, u n ∈ Φ (α n) (v n)) ∧
      (∀ n : ℕ, ∀ v_alpha : ℝ, (0 : ℝ) ∈ Φ (α n) v_alpha →
        ¬ dist (0 : ℝ) (u n) ≤ C n * dist v_alpha 0) := by
  dsimp only
  refine ⟨isPseudoDist_dist, fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun _ ↦ zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro n v₁ v₂ u₁ u₂ hu₁ hu₂
    rw [Set.mem_singleton_iff] at hu₁ hu₂
    rw [hu₁, hu₂, one_mul]
  · intro a
    exact ⟨0, Set.mem_singleton 0⟩
  · intro n
    exact Set.mem_singleton _
  · intro n v_alpha hv_alpha hle
    rw [Set.mem_singleton_iff] at hv_alpha
    subst hv_alpha
    rw [dist_self, mul_zero, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at hle
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Set-valued preimage operator $\Phi_0(v) = F^{-1}(\{v\})$ associated with a forward map
$F : \mathcal{U} \to \mathcal{V}$. -/
def preimageOp {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (v : 𝒱) : Set 𝒰 :=
  F ⁻¹' {v}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.preimageOp`. -/
lemma preimageOp_def {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (v : 𝒱) :
    preimageOp F v = F ⁻¹' {v} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.preimageOp`. -/
@[simp, grind =]
lemma mem_preimageOp_iff {𝒱 𝒰 : Type*} {F : 𝒰 → 𝒱} {v : 𝒱} {u : 𝒰} :
    u ∈ preimageOp F v ↔ F u = v := Iff.rfl

/-- Single-valued generalized inverse $\Phi = \Sigma \circ \Phi_0$ obtained by composing the
preimage map $\Phi_0(v) = F^{-1}(\{v\})$ with a selection operator
$\Sigma : \mathcal{P}(\mathcal{U}) \to \mathcal{U}$. -/
def selectedInverse {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (sel : Set 𝒰 → 𝒰) (v : 𝒱) : 𝒰 :=
  sel (preimageOp F v)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.selectedInverse`. -/
lemma selectedInverse_def {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (sel : Set 𝒰 → 𝒰) :
    selectedInverse F sel = fun v ↦ sel (preimageOp F v) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.selectedInverse`. -/
@[simp, grind =]
lemma selectedInverse_apply {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (sel : Set 𝒰 → 𝒰) (v : 𝒱) :
    selectedInverse F sel v = sel (preimageOp F v) := rfl

/-- If $\Sigma$ selects an element from every nonempty subset and $v \in F(\mathcal{U})$, then
$\Phi(v) = (\Sigma \circ \Phi_0)(v)$ satisfies $\Phi(v) \in \Phi_0(v)$ and $F(\Phi(v)) = v$. -/
theorem selectedInverse_mem_preimageOp {𝒱 𝒰 : Type*} (F : 𝒰 → 𝒱) (sel : Set 𝒰 → 𝒰)
    (hsel : ∀ S : Set 𝒰, S.Nonempty → sel S ∈ S) {v : 𝒱} (hv : v ∈ Set.range F) :
    selectedInverse F sel v ∈ preimageOp F v ∧ F (selectedInverse F sel v) = v := by
  rcases hv with ⟨u, rfl⟩
  have hne : (preimageOp F (F u)).Nonempty := ⟨u, rfl⟩
  have hmem : selectedInverse F sel (F u) ∈ preimageOp F (F u) := hsel _ hne
  exact ⟨hmem, hmem⟩

/-- Data discrepancy functional $D(u) = L(F(u), v)$ measuring predicted data $F(u)$ against
measured data $v$ under a data distance/likelihood
$L : \mathcal{V} \times \mathcal{V} \to \mathbb{R}$. -/
def dataDiscrepancy {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (v : 𝒱) (u : 𝒰) : ℝ :=
  L (F u) v

/-- Definitional unfolding of `Papers.arxiv_2112_04591.dataDiscrepancy`. -/
lemma dataDiscrepancy_def {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (v : 𝒱) :
    dataDiscrepancy L F v = fun u ↦ L (F u) v := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.dataDiscrepancy`. -/
@[simp, grind =]
lemma dataDiscrepancy_apply {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (v : 𝒱) (u : 𝒰) :
    dataDiscrepancy L F v u = L (F u) v := rfl

/-- General variational regularization functional $D_\alpha(u) = L(F(u), v) + \alpha J(u)$
with data discrepancy $L$, regularization functional $J$, and parameter $\alpha \in \mathbb{R}$. -/
def varRegFunctional {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (J : 𝒰 → ℝ)
    (α : ℝ) (v : 𝒱) (u : 𝒰) : ℝ :=
  dataDiscrepancy L F v u + α * J u

/-- Definitional unfolding of `Papers.arxiv_2112_04591.varRegFunctional`. -/
lemma varRegFunctional_def {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (J : 𝒰 → ℝ)
    (α : ℝ) (v : 𝒱) :
    varRegFunctional L F J α v = fun u ↦ dataDiscrepancy L F v u + α * J u := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.varRegFunctional`. -/
@[simp, grind =]
lemma varRegFunctional_apply {𝒱 𝒰 : Type*} (L : 𝒱 → 𝒱 → ℝ) (F : 𝒰 → 𝒱) (J : 𝒰 → ℝ)
    (α : ℝ) (v : 𝒱) (u : 𝒰) :
    varRegFunctional L F J α v u = dataDiscrepancy L F v u + α * J u := rfl

end AbstractRegularization

/-! ### Section 2.2: Learning and Risk Minimization -/

section LearningAndRisk

/-- Empirical risk $\hat{R}(\theta) = \frac{1}{N} \sum_{i=1}^N \ell(f_\theta(x_i), y_i)$ of a
parametrized model $f : \Theta \to \mathcal{X} \to \mathcal{Y}$ on samples
$(x_i, y_i)_{i=1}^N$ with respect to a loss
$\ell : \mathcal{Y} \times \mathcal{Y} \to \mathbb{R}$. -/
noncomputable def empiricalRisk {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f θ (x i)) (y i)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.empiricalRisk`. -/
lemma empiricalRisk_def {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    empiricalRisk ℓ f x y = fun θ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f θ (x i)) (y i) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.empiricalRisk`. -/
@[simp, grind =]
lemma empiricalRisk_apply {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) :
    empiricalRisk ℓ f x y θ =
      (1 / (N : ℝ)) * ∑ i : Fin N, ℓ (f θ (x i)) (y i) := rfl

/-- Population risk $R(\theta) = \mathbb{E}_{(x, y) \sim \mathbb{P}}(\ell(f_\theta(x), y))$ of a
parametrized model $f : \Theta \to \mathcal{X} \to \mathcal{Y}$ under a data measure $\mathbb{P}$
on $\mathcal{X} \times \mathcal{Y}$. -/
noncomputable def populationRisk {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) : ℝ :=
  ∫ p : 𝒳 × 𝒴, ℓ (f θ p.1) p.2 ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.populationRisk`. -/
lemma populationRisk_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    populationRisk ℓ f ℙ = fun θ ↦ ∫ p : 𝒳 × 𝒴, ℓ (f θ p.1) p.2 ∂ℙ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.populationRisk`. -/
@[simp, grind =]
lemma populationRisk_apply {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) :
    populationRisk ℓ f ℙ θ = ∫ p : 𝒳 × 𝒴, ℓ (f θ p.1) p.2 ∂ℙ := rfl

/-- Function-space population risk $S(g) = \mathbb{E}_{(x, y) \sim \mathbb{P}}(\ell(g(x), y))$
for a predictor $g : \mathcal{X} \to \mathcal{Y}$. -/
noncomputable def functionRisk {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (g : 𝒳 → 𝒴) : ℝ :=
  ∫ p : 𝒳 × 𝒴, ℓ (g p.1) p.2 ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.functionRisk`. -/
lemma functionRisk_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    functionRisk ℓ ℙ = fun g : 𝒳 → 𝒴 ↦ ∫ p : 𝒳 × 𝒴, ℓ (g p.1) p.2 ∂ℙ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.functionRisk`. -/
@[simp, grind =]
lemma functionRisk_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (g : 𝒳 → 𝒴) :
    functionRisk ℓ ℙ g = ∫ p : 𝒳 × 𝒴, ℓ (g p.1) p.2 ∂ℙ := rfl

/-- Compatibility $R(\theta) = S(f_\theta)$ between parametric and function-space population
risks. -/
theorem populationRisk_eq_functionRisk {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) (θ : Θ) :
    populationRisk ℓ f ℙ θ = functionRisk ℓ ℙ (f θ) := rfl

/-- Generalization error $G(\theta) = R(\theta) - \hat{R}(\theta)$ between population risk and
empirical risk. -/
noncomputable def generalizationError {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) : ℝ :=
  populationRisk ℓ f ℙ θ - empiricalRisk ℓ f x y θ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.generalizationError`. -/
lemma generalizationError_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    generalizationError ℓ f ℙ x y =
      fun θ ↦ populationRisk ℓ f ℙ θ - empiricalRisk ℓ f x y θ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.generalizationError`. -/
@[simp, grind =]
lemma generalizationError_apply {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) :
    generalizationError ℓ f ℙ x y θ =
      populationRisk ℓ f ℙ θ - empiricalRisk ℓ f x y θ := rfl

/-- Variationally regularized empirical risk $D_\alpha(\theta) = \hat{R}(\theta) + \alpha J(\theta)$
with regularization functional $J : \Theta \to \mathbb{R}$ and parameter $\alpha \in \mathbb{R}$. -/
noncomputable def regEmpiricalRisk {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (J : Θ → ℝ)
    (α : ℝ) (θ : Θ) : ℝ :=
  empiricalRisk ℓ f x y θ + α * J θ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.regEmpiricalRisk`. -/
lemma regEmpiricalRisk_def {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (J : Θ → ℝ) (α : ℝ) :
    regEmpiricalRisk ℓ f x y J α = fun θ ↦ empiricalRisk ℓ f x y θ + α * J θ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.regEmpiricalRisk`. -/
@[simp, grind =]
lemma regEmpiricalRisk_apply {𝒳 𝒴 Θ : Type*} {N : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (J : Θ → ℝ) (α : ℝ) (θ : Θ) :
    regEmpiricalRisk ℓ f x y J α θ = empiricalRisk ℓ f x y θ + α * J θ := rfl

/-- Parameter-space variational regularization operator mapping a data measure $\mu$ on
$\mathcal{X} \times \mathcal{Y}$ to the set of global minimizers
$\arg\min_{\theta \in \Theta} \bigl(R_{\mu}(\theta) + \alpha J(\theta)\bigr)$. -/
def regRiskArgMinParam {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) : Set Θ :=
  {θ : Θ | ∀ θ' : Θ,
    populationRisk ℓ f μ θ + α * J θ ≤ populationRisk ℓ f μ θ' + α * J θ'}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.regRiskArgMinParam`. -/
lemma regRiskArgMinParam_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    regRiskArgMinParam ℓ f J α μ =
      {θ : Θ | ∀ θ' : Θ,
        populationRisk ℓ f μ θ + α * J θ ≤ populationRisk ℓ f μ θ' + α * J θ'} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.regRiskArgMinParam`. -/
@[simp, grind =]
lemma mem_regRiskArgMinParam_iff {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒴 → ℝ} {f : Θ → 𝒳 → 𝒴} {J : Θ → ℝ} {α : ℝ}
    {μ : MeasureTheory.Measure (𝒳 × 𝒴)} {θ : Θ} :
    θ ∈ regRiskArgMinParam ℓ f J α μ ↔
      ∀ θ' : Θ, populationRisk ℓ f μ θ + α * J θ ≤ populationRisk ℓ f μ θ' + α * J θ' :=
  Iff.rfl

/-- At $\alpha = 0$, `Papers.arxiv_2112_04591.regRiskArgMinParam` reduces to the set of
unregularized population-risk minimizers $\arg\min_{\theta \in \Theta} R(\theta)$. -/
theorem regRiskArgMinParam_zero_eq {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ)
    (ℙ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    regRiskArgMinParam ℓ f J 0 ℙ =
      {θ : Θ | ∀ θ' : Θ, populationRisk ℓ f ℙ θ ≤ populationRisk ℓ f ℙ θ'} := by
  ext θ
  simp

/-- Function-space variational regularization operator mapping a data measure $\mu$ on
$\mathcal{X} \times \mathcal{Y}$ to the image
$\{ f_\theta \mid \theta \in \arg\min_\theta (R_{\mu}(\theta) + \alpha J(\theta)) \}$. -/
def regRiskArgMinFun {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) : Set (𝒳 → 𝒴) :=
  f '' regRiskArgMinParam ℓ f J α μ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.regRiskArgMinFun`. -/
lemma regRiskArgMinFun_def {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (μ : MeasureTheory.Measure (𝒳 × 𝒴)) :
    regRiskArgMinFun ℓ f J α μ = f '' regRiskArgMinParam ℓ f J α μ := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.regRiskArgMinFun`. -/
@[simp, grind =]
lemma mem_regRiskArgMinFun_iff {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒴 → ℝ} {f : Θ → 𝒳 → 𝒴} {J : Θ → ℝ} {α : ℝ}
    {μ : MeasureTheory.Measure (𝒳 × 𝒴)} {g : 𝒳 → 𝒴} :
    g ∈ regRiskArgMinFun ℓ f J α μ ↔
      ∃ θ ∈ regRiskArgMinParam ℓ f J α μ, f θ = g := Iff.rfl

/-- Empirical probability distribution $\mathbb{P}^N = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i, y_i)}$
associated with $N$ sample pairs $(x_i, y_i) \in \mathcal{X} \times \mathcal{Y}$. -/
noncomputable def empiricalMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → 𝒴) : MeasureTheory.Measure (𝒳 × 𝒴) :=
  (1 / (N : ℝ≥0∞)) • ∑ i : Fin N, MeasureTheory.Measure.dirac (x i, y i)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.empiricalMeasure`. -/
lemma empiricalMeasure_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {N : ℕ} (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    empiricalMeasure x y =
      (1 / (N : ℝ≥0∞)) • ∑ i : Fin N, MeasureTheory.Measure.dirac (x i, y i) := rfl

/-- When $N \neq 0$, the empirical measure $\mathbb{P}^N$ is a probability measure on
$\mathcal{X} \times \mathcal{Y}$. -/
instance instIsProbabilityMeasureEmpiricalMeasure {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {N : ℕ} [NeZero N]
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    MeasureTheory.IsProbabilityMeasure (empiricalMeasure x y) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [empiricalMeasure_def, smul_apply, sum_apply]
    simp only [MeasureTheory.measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel hN0 hNtop

/-- Expectation with respect to `Papers.arxiv_2112_04591.empiricalMeasure` reduces to the finite
sample average $\frac{1}{N} \sum_{i=1}^N g(x_i, y_i)$. -/
theorem integral_empiricalMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (g : 𝒳 × 𝒴 → ℝ) :
    ∫ p : 𝒳 × 𝒴, g p ∂empiricalMeasure x y =
      (1 / (N : ℝ)) * ∑ i : Fin N, g (x i, y i) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      MeasureTheory.Integrable g (MeasureTheory.Measure.dirac (x i, y i)) :=
    fun i _ ↦ MeasureTheory.integrable_dirac (by simp)
  rw [empiricalMeasure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure hint]
  simp only [MeasureTheory.integral_dirac, smul_eq_mul, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Evaluating the population risk at the empirical distribution $\mathbb{P}^N$ recovers the
empirical risk $\hat{R}(\theta)$. -/
theorem populationRisk_empiricalMeasure_eq_empiricalRisk
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) :
    populationRisk ℓ f (empiricalMeasure x y) θ = empiricalRisk ℓ f x y θ := by
  rw [populationRisk_apply, integral_empiricalMeasure, empiricalRisk_apply]

/-- Generalization error equals the difference between the population risk under $\mathbb{P}$ and
the population risk under the empirical measure $\mathbb{P}^N$. -/
theorem generalizationError_eq_populationRisk_sub_empiricalMeasure
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (ℙ : MeasureTheory.Measure (𝒳 × 𝒴))
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) (θ : Θ) :
    generalizationError ℓ f ℙ x y θ =
      populationRisk ℓ f ℙ θ - populationRisk ℓ f (empiricalMeasure x y) θ := by
  rw [generalizationError_apply, populationRisk_empiricalMeasure_eq_empiricalRisk]

/-- Evaluating `Papers.arxiv_2112_04591.regRiskArgMinParam` at `empiricalMeasure x y` gives
the set of global minimizers of `Papers.arxiv_2112_04591.regEmpiricalRisk`. -/
theorem regRiskArgMinParam_empiricalMeasure_eq
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    regRiskArgMinParam ℓ f J α (empiricalMeasure x y) =
      {θ : Θ | ∀ θ' : Θ,
        regEmpiricalRisk ℓ f x y J α θ ≤ regEmpiricalRisk ℓ f x y J α θ'} := by
  ext θ
  simp only [mem_regRiskArgMinParam_iff, populationRisk_empiricalMeasure_eq_empiricalRisk,
    regEmpiricalRisk_apply, Set.mem_ofPred_eq]

/-- Evaluating `Papers.arxiv_2112_04591.regRiskArgMinFun` at `empiricalMeasure x y` gives
$\{ f_\theta \mid \theta \in \arg\min_\theta D_\alpha(\theta) \}$. -/
theorem regRiskArgMinFun_empiricalMeasure_eq
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] {N : ℕ}
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : Θ → 𝒳 → 𝒴) (J : Θ → ℝ) (α : ℝ)
    (x : Fin N → 𝒳) (y : Fin N → 𝒴) :
    regRiskArgMinFun ℓ f J α (empiricalMeasure x y) =
      {g : 𝒳 → 𝒴 | ∃ θ : Θ,
        (∀ θ' : Θ, regEmpiricalRisk ℓ f x y J α θ ≤ regEmpiricalRisk ℓ f x y J α θ') ∧
          f θ = g} := by
  ext g
  simp [regRiskArgMinFun_def, regRiskArgMinParam_empiricalMeasure_eq]

end LearningAndRisk

/-! ### Section 2.3: Risk Minimization Formulation of Inverse Problems -/

section InverseProblemsAndRadon

/-- Continuum data measure $\mathcal{P} = \mu \, \delta_{v(x)}$ on $\mathcal{X} \times \mathcal{Y}$,
defined as the pushforward of a base measure $\mu$ on $\mathcal{X}$ along $x \mapsto (x, v(x))$. -/
noncomputable def continuumDataMeasure {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : MeasureTheory.Measure 𝒳) (v : 𝒳 → 𝒴) : MeasureTheory.Measure (𝒳 × 𝒴) :=
  MeasureTheory.Measure.map (fun x : 𝒳 ↦ (x, v x)) μ

/-- Definitional unfolding of `Papers.arxiv_2112_04591.continuumDataMeasure`. -/
lemma continuumDataMeasure_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : MeasureTheory.Measure 𝒳) (v : 𝒳 → 𝒴) :
    continuumDataMeasure μ v = MeasureTheory.Measure.map (fun x : 𝒳 ↦ (x, v x)) μ := rfl

/-- Under the continuum data measure $\mathcal{P} = \mu \, \delta_{v(x)}$, the population risk
equals $\int_{\mathcal{X}} \ell(F(\theta)(x), v(x)) \, d\mu(x)$. -/
theorem populationRisk_continuumDataMeasure_eq_integral
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (F : Θ → 𝒳 → 𝒴) (μ : MeasureTheory.Measure 𝒳)
    (v : 𝒳 → 𝒴) (θ : Θ) (hv : Measurable v)
    (hℓ : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (F θ p.1) p.2)) :
    populationRisk ℓ F (continuumDataMeasure μ v) θ =
      ∫ x : 𝒳, ℓ (F θ x) (v x) ∂μ := by
  rw [populationRisk_apply, continuumDataMeasure_def]
  exact MeasureTheory.integral_map (f := fun p : 𝒳 × 𝒴 ↦ ℓ (F θ p.1) p.2)
    (φ := fun x : 𝒳 ↦ (x, v x)) (measurable_id.prodMk hv).aemeasurable
    hℓ.aestronglyMeasurable

/-- Specialization of `Papers.arxiv_2112_04591.populationRisk_continuumDataMeasure_eq_integral`
to the restricted Lebesgue measure $\mathcal{L}_\Omega$ on a domain
$\Omega \subseteq \mathcal{X}$. -/
theorem populationRisk_continuumDataMeasure_restrict_eq_setIntegral
    {𝒳 𝒴 Θ : Type*} [MeasureTheory.MeasureSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (F : Θ → 𝒳 → 𝒴) (Ω : Set 𝒳)
    (v : 𝒳 → 𝒴) (θ : Θ) (hv : Measurable v)
    (hℓ : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (F θ p.1) p.2)) :
    populationRisk ℓ F (continuumDataMeasure (MeasureTheory.volume.restrict Ω) v) θ =
      ∫ x in Ω, ℓ (F θ x) (v x) :=
  populationRisk_continuumDataMeasure_eq_integral ℓ F (MeasureTheory.volume.restrict Ω) v θ hv hℓ

/-- Under additive noise $y_i = F(\theta^*)(x_i) + n_i$, the empirical distribution
$\mathbb{P}^N = \frac{1}{N} \sum_{i=1}^N \delta_{x_i} \otimes \delta_{F(\theta^*)(x_i) + n_i}$
coincides with `Papers.arxiv_2112_04591.empiricalMeasure`. -/
theorem empiricalMeasure_additive_noise_eq_sum_prod
    {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Add 𝒴] {N : ℕ}
    (F : Θ → 𝒳 → 𝒴) (θ_star : Θ) (x : Fin N → 𝒳) (n : Fin N → 𝒴) :
    empiricalMeasure x (fun i ↦ F θ_star (x i) + n i) =
      (1 / (N : ℝ≥0∞)) • ∑ i : Fin N,
        (MeasureTheory.Measure.dirac (x i)).prod
          (MeasureTheory.Measure.dirac (F θ_star (x i) + n i)) := by
  rw [empiricalMeasure_def]
  simp only [MeasureTheory.Measure.dirac_prod_dirac]

/-- Point $(s \cos \varphi - t \sin \varphi,\; s \sin \varphi + t \cos \varphi)$ in
`EuclideanSpace ℝ (Fin 2)` along the line at angle $\varphi$ and signed distance $s$ from the
origin, parametrized by arclength $t \in \mathbb{R}$. -/
noncomputable def radonLinePoint (φ s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s * Real.cos φ - t * Real.sin φ, s * Real.sin φ + t * Real.cos φ]

/-- Definitional unfolding of `Papers.arxiv_2112_04591.radonLinePoint`. -/
lemma radonLinePoint_def (φ s t : ℝ) :
    radonLinePoint φ s t =
      WithLp.toLp 2 ![s * Real.cos φ - t * Real.sin φ, s * Real.sin φ + t * Real.cos φ] := rfl

/-- First coordinate of `Papers.arxiv_2112_04591.radonLinePoint`. -/
@[simp, grind =]
lemma radonLinePoint_apply_zero (φ s t : ℝ) :
    radonLinePoint φ s t 0 = s * Real.cos φ - t * Real.sin φ := rfl

/-- Second coordinate of `Papers.arxiv_2112_04591.radonLinePoint`. -/
@[simp, grind =]
lemma radonLinePoint_apply_one (φ s t : ℝ) :
    radonLinePoint φ s t 1 = s * Real.sin φ + t * Real.cos φ := rfl

/-- Squared Euclidean norm $\| \gamma_{\varphi, s}(t) \|^2 = s^2 + t^2$ along a Radon line. -/
theorem norm_sq_radonLinePoint (φ s t : ℝ) :
    ‖radonLinePoint φ s t‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [radonLinePoint_apply_zero, radonLinePoint_apply_one, Real.norm_eq_abs, sq_abs]
  linear_combination (s ^ 2 + t ^ 2) * Real.cos_sq_add_sin_sq φ

/-- Two-dimensional Radon transform
$F(\theta)(\varphi, s) = \int_{\mathbb{R}} \theta(\gamma_{\varphi, s}(t)) \, dt$
of a planar density $\theta : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2) \to \mathbb{R}$
evaluated at angle-distance coordinates $x = (\varphi, s)$. -/
noncomputable def radonTransform (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ t : ℝ, θ (radonLinePoint x.1 x.2 t)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.radonTransform`. -/
lemma radonTransform_def (θ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    radonTransform θ = fun x : ℝ × ℝ ↦ ∫ t : ℝ, θ (radonLinePoint x.1 x.2 t) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.radonTransform`. -/
@[simp, grind =]
lemma radonTransform_apply (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ × ℝ) :
    radonTransform θ x = ∫ t : ℝ, θ (radonLinePoint x.1 x.2 t) := rfl

/-- The Radon transform of the zero density vanishes identically. -/
theorem radonTransform_zero (x : ℝ × ℝ) : radonTransform 0 x = 0 := by
  simp [radonTransform_apply]

/-- Standard Radon parameter rectangle
$[0, \pi) \times [0, L] \subseteq \mathbb{R} \times \mathbb{R}$ of angles $\varphi \in [0, \pi)$
and distances $s \in [0, L]$. -/
noncomputable def radonRectangle (L : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico 0 Real.pi ×ˢ Set.Icc 0 L

/-- Definitional unfolding of `Papers.arxiv_2112_04591.radonRectangle`. -/
lemma radonRectangle_def (L : ℝ) :
    radonRectangle L = Set.Ico 0 Real.pi ×ˢ Set.Icc 0 L := rfl

/-- Measurability of the Radon parameter rectangle $[0, \pi) \times [0, L]$. -/
theorem measurableSet_radonRectangle (L : ℝ) : MeasurableSet (radonRectangle L) :=
  measurableSet_Ico.prod measurableSet_Icc

/-- Two-dimensional Lebesgue measure $\mathrm{vol}([0, \pi) \times [0, L]) = \pi L$ of the Radon
parameter rectangle. -/
theorem volume_radonRectangle (L : ℝ) :
    MeasureTheory.volume (radonRectangle L) = ENNReal.ofReal (Real.pi * L) := by
  rw [radonRectangle_def, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ico, Real.volume_Icc, sub_zero, sub_zero, ← ENNReal.ofReal_mul Real.pi_pos.le]

/-- Real-valued Lebesgue measure $\mathrm{vol}_{\mathbb{R}}([0, \pi) \times [0, L]) = \pi L$ for
$L \ge 0$. -/
theorem volume_real_radonRectangle {L : ℝ} (hL : 0 ≤ L) :
    MeasureTheory.volume.real (radonRectangle L) = Real.pi * L := by
  rw [MeasureTheory.measureReal_def, volume_radonRectangle,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hL)]

/-- Any continuous function on $\mathbb{R} \times \mathbb{R}$ belongs to
$L^2([0, \pi) \times [0, L])$. -/
theorem memLp_of_continuous_radonRectangle {f : ℝ × ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (radonRectangle L)) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : radonRectangle L ⊆ Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) L :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Subset.rfl
  have hint_sq : MeasureTheory.IntegrableOn (fun x : ℝ × ℝ ↦ f x ^ 2)
      (radonRectangle L) MeasureTheory.volume :=
    ((hf.pow 2).continuousOn.integrableOn_compact hcomp).mono_set hsub
  exact (MeasureTheory.memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hint_sq

/-- The Radon transform of the standard planar Gaussian density
$\theta(v) = \exp(-\lVert v \rVert^2)$ on $\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$
is $F(\theta)(\varphi, s) = \sqrt{\pi} \exp(-s^2)$. -/
theorem radonTransform_gaussian (x : ℝ × ℝ) :
    radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖v‖ ^ 2)) x =
      Real.sqrt Real.pi * Real.exp (-x.2 ^ 2) := by
  rw [radonTransform_apply]
  have hpt : (fun t : ℝ ↦ Real.exp (-‖radonLinePoint x.1 x.2 t‖ ^ 2)) =
      fun t : ℝ ↦ Real.exp (-x.2 ^ 2) * Real.exp (-t ^ 2) := by
    ext t
    rw [norm_sq_radonLinePoint, neg_add, Real.exp_add]
  have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hpt, MeasureTheory.integral_const_mul, hg, mul_comm]

/-- For any $L \in \mathbb{R}$, the Radon transform of the planar Gaussian density
$\theta(v) = \exp(-\lVert v \rVert^2)$ belongs to $L^2([0, \pi) \times [0, L])$. -/
theorem memLp_radonTransform_gaussian (L : ℝ) :
    MeasureTheory.MemLp
      (radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖v‖ ^ 2)))
      2 (MeasureTheory.volume.restrict (radonRectangle L)) := by
  have heq : radonTransform (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖v‖ ^ 2)) =
      fun x : ℝ × ℝ ↦ Real.sqrt Real.pi * Real.exp (-x.2 ^ 2) :=
    funext radonTransform_gaussian
  rw [heq]
  exact memLp_of_continuous_radonRectangle (by fun_prop) L

private lemma integrable_id_of_integrable_sq {G : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure G]
    (hvar : MeasureTheory.Integrable (fun n : ℝ ↦ n ^ 2) G) :
    MeasureTheory.Integrable (fun n : ℝ ↦ n) G := by
  refine ((MeasureTheory.integrable_const (1 : ℝ)).add hvar).mono'
    aestronglyMeasurable_id (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs n, sq_nonneg (|n| - 1)]

private lemma inner_noise_sq_integral {G : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure G]
    (hmean : ∫ n : ℝ, n ∂G = 0)
    (hvar : MeasureTheory.Integrable (fun n : ℝ ↦ n ^ 2) G) (a : ℝ) :
    ∫ n : ℝ, (a - n) ^ 2 ∂G = a ^ 2 + ∫ n : ℝ, n ^ 2 ∂G := by
  have hid : MeasureTheory.Integrable (fun n : ℝ ↦ n) G := integrable_id_of_integrable_sq hvar
  have h1 : MeasureTheory.Integrable (fun _ : ℝ ↦ a ^ 2) G := MeasureTheory.integrable_const _
  have h2 : MeasureTheory.Integrable (fun n : ℝ ↦ 2 * a * n) G := hid.const_mul (2 * a)
  have hsub : MeasureTheory.Integrable (fun n : ℝ ↦ a ^ 2 - 2 * a * n) G := h1.sub h2
  have hexp : (fun n : ℝ ↦ (a - n) ^ 2) = fun n : ℝ ↦ a ^ 2 - 2 * a * n + n ^ 2 := by
    ext n
    ring
  rw [hexp, MeasureTheory.integral_add hsub hvar, MeasureTheory.integral_sub h1 h2,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, hmean, mul_zero, sub_zero]

/-- Repaired population risk identity for planar Radon inversion under additive zero-mean
finite-variance noise $G_\sigma$: for $L > 0$ and square-integrable Radon transforms
$F(\theta), F(\theta_0) \in L^2([0, \pi) \times [0, L])$,
$$\frac{1}{2L\pi} \int_{[0,\pi)\times[0,L]} \int_{\mathbb{R}}
  (F(\theta)(x) - F(\theta_0)(x) - n)^2 \, dG_\sigma(n) \, dx
  = \left(\frac{1}{2L\pi} \int_{[0,\pi)\times[0,L]} (F(\theta)(x) - F(\theta_0)(x))^2 \, dx\right)
  + \frac{1}{2} \int_{\mathbb{R}} n^2 \, dG_\sigma(n).$$ -/
theorem radon_population_risk_eq {L : ℝ} (hL : 0 < L)
    {G_σ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure G_σ]
    (hmean : ∫ n : ℝ, n ∂G_σ = 0)
    (hvar : MeasureTheory.Integrable (fun n : ℝ ↦ n ^ 2) G_σ)
    (θ θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ : MeasureTheory.MemLp (radonTransform θ) 2
      (MeasureTheory.volume.restrict (radonRectangle L)))
    (hθ₀ : MeasureTheory.MemLp (radonTransform θ₀) 2
      (MeasureTheory.volume.restrict (radonRectangle L))) :
    (1 / (2 * L * Real.pi)) *
        ∫ x in radonRectangle L,
          ∫ n : ℝ, (radonTransform θ x - radonTransform θ₀ x - n) ^ 2 ∂G_σ =
      ((1 / (2 * L * Real.pi)) *
        ∫ x in radonRectangle L, (radonTransform θ x - radonTransform θ₀ x) ^ 2) +
        (1 / 2 : ℝ) * ∫ n : ℝ, n ^ 2 ∂G_σ := by
  have hdiff : MeasureTheory.MemLp (fun x : ℝ × ℝ ↦ radonTransform θ x - radonTransform θ₀ x) 2
      (MeasureTheory.volume.restrict (radonRectangle L)) := hθ.sub hθ₀
  have hsq : MeasureTheory.IntegrableOn
      (fun x : ℝ × ℝ ↦ (radonTransform θ x - radonTransform θ₀ x) ^ 2)
      (radonRectangle L) MeasureTheory.volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff
  have hfin : MeasureTheory.volume (radonRectangle L) < ⊤ := by
    rw [volume_radonRectangle]
    exact ENNReal.ofReal_lt_top
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ × ℝ ↦ ∫ n : ℝ, n ^ 2 ∂G_σ)
      (radonRectangle L) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const hfin.ne
  simp_rw [inner_noise_sq_integral hmean hvar]
  rw [MeasureTheory.integral_add hsq hconst, MeasureTheory.setIntegral_const,
    volume_real_radonRectangle hL.le, smul_eq_mul, mul_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hL0 : L ≠ 0 := hL.ne'
  congr 1
  field_simp

/-- Empirical risk formula for planar Radon inversion with half-squared error loss
$\ell(y_1, y_2) = \frac{1}{2}(y_1 - y_2)^2$:
$\hat{R}(\theta) = \frac{1}{2N} \sum_{i=1}^N (F(\theta)(x_i) - y_i)^2$. -/
theorem radon_empirical_risk_eq {N : ℕ}
    (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    empiricalRisk (fun y₁ y₂ : ℝ ↦ (1 / 2 : ℝ) * (y₁ - y₂) ^ 2) radonTransform x y θ =
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (radonTransform θ (x i) - y i) ^ 2 := by
  rw [empiricalRisk_apply, ← Finset.mul_sum, ← mul_assoc]
  ring

/-- Counterexample using the standard normal distribution $G_\sigma = \mathcal{N}(0, 1)$, $L = 1$,
and $\theta = \theta_0 = 0$: all zero-mean, finite-variance, and $L^2$-regularity hypotheses hold,
yet the left-hand side of the Radon population risk equals $1/2$ whereas omitting the factor of
$1/2$ on $\int_{\mathbb{R}} n^2 \, dG_\sigma(n)$ gives $1$. -/
theorem erratum_radonexample_factor_half_counterexample :
    let G_σ := ProbabilityTheory.gaussianReal 0 1
    let L : ℝ := 1
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    0 < L ∧
      (∫ n : ℝ, n ∂G_σ = 0) ∧
      MeasureTheory.Integrable (fun n : ℝ ↦ n ^ 2) G_σ ∧
      MeasureTheory.MemLp (radonTransform θ) 2
        (MeasureTheory.volume.restrict (radonRectangle L)) ∧
      (1 / (2 * L * Real.pi)) *
          ∫ x in radonRectangle L,
            ∫ n : ℝ, (radonTransform θ x - radonTransform θ₀ x - n) ^ 2 ∂G_σ ≠
        ((1 / (2 * L * Real.pi)) *
          ∫ x in radonRectangle L, (radonTransform θ x - radonTransform θ₀ x) ^ 2) +
          ∫ n : ℝ, n ^ 2 ∂G_σ := by
  dsimp only
  have hmean : ∫ n : ℝ, n ∂ProbabilityTheory.gaussianReal 0 1 = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  have hvar : MeasureTheory.Integrable (fun n : ℝ ↦ n ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (MeasureTheory.memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hrad0 : radonTransform (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
    ext x
    exact radonTransform_zero x
  have hθ : MeasureTheory.MemLp (radonTransform (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) 2
      (MeasureTheory.volume.restrict (radonRectangle 1)) := by
    rw [hrad0]
    exact MeasureTheory.MemLp.zero
  have hvar_eq : ∫ n : ℝ, n ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  refine ⟨zero_lt_one, hmean, hvar, hθ, ?_⟩
  rw [radon_population_risk_eq zero_lt_one hmean hvar 0 0 hθ hθ, hvar_eq]
  simp only [radonTransform_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, MeasureTheory.integral_const, smul_eq_mul, mul_zero, zero_add, mul_one]
  norm_num

end InverseProblemsAndRadon

end Papers.arxiv_2112_04591
