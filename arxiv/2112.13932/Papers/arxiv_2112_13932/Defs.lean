module

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Analysis.Matrix.Sqrt

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Definitions for Distributionally Robust Bootstrap Optimization

Formalizes Section II (A Data and Decision-Making Interface) of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

## Main definitions

- `linearRegressionData`, `olsMatrix`, `olsEstimator`, `estimatedResiduals`:
  linear regression model (1), ordinary least squares estimator (2), and estimated residuals.
- `AlphaSubExpNoiseAssumption`: Assumption 1, i.i.d. mean-zero
  variance-$\sigma^2$ residuals with $\alpha$-sub-exponential tails ($\alpha > 2$) and finite
  Orlicz norm $\|\varepsilon_{ni}\|_{\Psi_\alpha}$.
- `IsOriginalFeasible`, `IsCertaintyEquivalentFeasible`, `IsDRRiskFeasible`:
  constrained optimization problems (3), (4), and (5) with parameter-dependent affine safety
  constraints.
- `vectorMean`, `centerVector`, `centeredEstimatedResiduals`, `empiricalResidualDist`,
  `centeredEmpiricalResidualDist`, `iidResidualVecDist`, `paramDist`, `bootstrapData`,
  `bootstrapParamEstimate`, `empiricalBootstrapParamDist`:
  bootstrapping regression models (6)–(7) and residual/parameter distributions
  $F, F_n, \hat{F}_n, \Phi(F), \Phi(F_n), \Phi(\hat{F}_n), \Phi_k^*(\hat{F}_n)$.
- `wassersteinDist`, `bootstrapAmbiguitySet`:
  $q$-Wasserstein distance (8) and bootstrap-based ambiguity set (9).
- `projMatrix`, `onesMatrix`, `residualDiscrepancyMatrix`, `residualDiscrepancySqrt`,
  `olsSpectralNorm`, `residualSqrtSpectralNorm`, `bootstrapRadius1`, `bootstrapRadius2`,
  `bootstrapRadius3`:
  spectral norm constants $L, \bar{L}$ and Wasserstein radii $\epsilon_1, \epsilon_2, \epsilon_3$
  from Theorem 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix ChanceConstrained
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Section II.A: Statistical Estimation with Linear Regression -/

/-- Linear regression model equation (1): $y_n = X_n \beta + \varepsilon_n$. -/
def linearRegressionData {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X *ᵥ β.ofLp + ε.ofLp)

lemma linearRegressionData_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    linearRegressionData X β ε = WithLp.toLp 2 (X *ᵥ β.ofLp + ε.ofLp) := by rfl

@[simp]
lemma linearRegressionData_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (linearRegressionData X β ε).ofLp i = (X *ᵥ β.ofLp) i + ε.ofLp i := by rfl

/-- Assumption 1: the residual components
$\varepsilon_{n1}, \dots, \varepsilon_{nn}$ are i.i.d. with common distribution
$F \in \mathcal{M}(\mathbb{R})$ having mean zero, variance $\sigma^2$, and
$\alpha$-sub-exponential tails with $\alpha > 2$ and $K > 0$ such that
$P(|\varepsilon_{ni}| > t) \le 2 \exp(-t^\alpha / K^\alpha)$ for all $t \ge 0$,
and finite Orlicz norm $\|\varepsilon_{ni}\|_{\Psi_\alpha} < \infty$. -/
structure AlphaSubExpNoiseAssumption {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (ε : Fin n → Ω → ℝ) (F : Measure ℝ) (σ α K : ℝ) : Prop where
  isProb_F : IsProbabilityMeasure F
  indep : iIndepFun ε P
  hasLaw : ∀ i : Fin n, HasLaw (ε i) F P
  integrable_F : Integrable id F
  memLp_two_F : MemLp id 2 F
  mean_zero : ∫ x : ℝ, x ∂F = 0
  sigma_nonneg : 0 ≤ σ
  variance_eq : variance id F = σ ^ 2
  two_lt_alpha : 2 < α
  zero_lt_K : 0 < K
  subExp_tail : ∀ (i : Fin n) (t : ℝ), 0 ≤ t →
    P.real {ω | t ≤ |ε i ω|} ≤ 2 * Real.exp (-(t ^ α / K ^ α))
  memOrliczPsi : ∀ i : Fin n, MemOrliczPsi α (ε i) P

/-- Under Assumption 1, each residual component has strict tail bound
$P(|\varepsilon_{ni}| > t) \le 2 \exp(-t^\alpha / K^\alpha)$. -/
theorem AlphaSubExpNoiseAssumption.strict_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |ε i ω|} ≤ 2 * Real.exp (-(t ^ α / K ^ α)) := by
  have hsub : {ω | t < |ε i ω|} ⊆ {ω | t ≤ |ε i ω|} :=
    fun _ hω ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hω))
  exact (measureReal_mono hsub).trans (hA.subExp_tail i t ht)

/-- Under Assumption 1, each residual component has expectation zero:
$\mathbf{E}[\varepsilon_{ni}] = 0$. -/
theorem AlphaSubExpNoiseAssumption.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (i : Fin n) :
    ∫ ω, ε i ω ∂P = 0 := by
  have hmap := (hA.hasLaw i).map_eq
  have hint : Integrable id (P.map (ε i)) := by
    rw [hmap]; exact hA.integrable_F
  have h := integral_map (hA.hasLaw i).aemeasurable hint.aestronglyMeasurable
  simpa [hmap, hA.mean_zero] using h.symm

/-- Under Assumption 1, each residual component has second moment
$\mathbf{E}[\varepsilon_{ni}^2] = \sigma^2$. -/
theorem AlphaSubExpNoiseAssumption.integral_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (i : Fin n) :
    ∫ ω, (ε i ω) ^ 2 ∂P = σ ^ 2 := by
  have : IsProbabilityMeasure F := hA.isProb_F
  have hvarF : variance id F = ∫ x : ℝ, x ^ 2 ∂F := by
    rw [variance_eq_integral aemeasurable_id]
    simp [hA.mean_zero]
  have hmap := (hA.hasLaw i).map_eq
  have hsqF : Integrable (fun x : ℝ ↦ x ^ 2) (P.map (ε i)) := by
    rw [hmap]; exact hA.memLp_two_F.integrable_sq
  have h := integral_map (hA.hasLaw i).aemeasurable hsqF.aestronglyMeasurable
  rw [← h, hmap, ← hvarF, hA.variance_eq]

/-- Under Assumption 1, distinct residual components are orthogonal in $L^2(P)$:
$\mathbf{E}[\varepsilon_{ni} \varepsilon_{nj}] = 0$ for $i \ne j$. -/
theorem AlphaSubExpNoiseAssumption.integral_mul_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, ε i ω * ε j ω ∂P = 0 := by
  have hind : IndepFun (ε i) (ε j) P := hA.indep.indepFun hij
  have hint_i : Integrable (ε i) P :=
    (hA.memOrliczPsi i).integrable (by linarith [hA.two_lt_alpha])
      (hA.hasLaw i).aemeasurable.aestronglyMeasurable
  have hint_j : Integrable (ε j) P :=
    (hA.memOrliczPsi j).integrable (by linarith [hA.two_lt_alpha])
      (hA.hasLaw j).aemeasurable.aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hint_i.aestronglyMeasurable
    hint_j.aestronglyMeasurable, hA.integral_eq_zero i, zero_mul]

/-- The pseudo-inverse regression matrix $(X_n^T X_n)^{-1} X_n^T \in \mathbb{R}^{p \times n}$
mapping data vectors in $\mathbb{R}^n$ to parameter estimates in $\mathbb{R}^p$. -/
def olsMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (gramMatrix X)⁻¹ * Xᵀ

lemma olsMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    olsMatrix X = (gramMatrix X)⁻¹ * Xᵀ := by rfl

/-- Ordinary least squares estimate (2): $\hat{\beta}_n = (X_n^T X_n)^{-1} X_n^T y_n$. -/
def olsEstimator {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (multipleOlsEstimate X y.ofLp)

lemma olsEstimator_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    olsEstimator X y = WithLp.toLp 2 (multipleOlsEstimate X y.ofLp) := by rfl

@[simp]
lemma olsEstimator_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    (olsEstimator X y).ofLp j = multipleOlsEstimate X y.ofLp j := by rfl

lemma olsEstimator_eq_toEuclideanLin_olsMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    olsEstimator X y = (olsMatrix X).toEuclideanLin y := by
  ext j
  simp [olsEstimator_def, multipleOlsEstimate_def, olsMatrix_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Under invertible Gram matrix $X_n^T X_n$, the ordinary least squares estimator applied to
$y_n = X_n \beta + \varepsilon_n$ decomposes as
$\hat{\beta}_n = \beta + (X_n^T X_n)^{-1} X_n^T \varepsilon_n$. -/
theorem olsEstimator_linearRegressionData {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    olsEstimator X (linearRegressionData X β ε) =
      β + (olsMatrix X).toEuclideanLin ε := by
  ext j
  rw [olsEstimator_apply, linearRegressionData_def, WithLp.ofLp_toLp,
    multipleOlsEstimate_mulVec_add hX, WithLp.ofLp_add, Pi.add_apply,
    ← olsEstimator_apply X ε j, olsEstimator_eq_toEuclideanLin_olsMatrix]
  rfl

/-! ### Section II.B: Optimization with Data-Dependent Safety Constraints -/

/-- Affine safety constraint evaluation $a_j(\beta)^T x - b_j(\beta)$ from problems (3)–(5). -/
def affineSafetyViolation {p d : ℕ} (a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (a β).ofLp ⬝ᵥ x.ofLp - b β

lemma affineSafetyViolation_def {p d : ℕ}
    (a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) :
    affineSafetyViolation a b β x = (a β).ofLp ⬝ᵥ x.ofLp - b β := by rfl

@[simp]
lemma affineSafetyViolation_apply {p d : ℕ}
    (a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) :
    affineSafetyViolation a b β x = (a β).ofLp ⬝ᵥ x.ofLp - b β := by rfl

/-- Feasibility for the original optimization problem (3):
$a_j(\beta)^T x \le b_j(\beta)$ for all $j = 1, \dots, m$. -/
def IsOriginalFeasible {m p d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin m, affineSafetyViolation (a j) (b j) β x ≤ 0

lemma isOriginalFeasible_def {m p d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    IsOriginalFeasible a b β x ↔
      ∀ j : Fin m, affineSafetyViolation (a j) (b j) β x ≤ 0 := Iff.rfl

@[simp]
lemma isOriginalFeasible_iff {m p d : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin d)} :
    IsOriginalFeasible a b β x ↔
      ∀ j : Fin m, affineSafetyViolation (a j) (b j) β x ≤ 0 := Iff.rfl

/-- Feasibility for the certainty-equivalent optimization problem (4):
$a_j(\hat{\beta}_n)^T x \le b_j(\hat{\beta}_n)$ for all $j = 1, \dots, m$. -/
def IsCertaintyEquivalentFeasible {m p d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOriginalFeasible a b βHat x

lemma isCertaintyEquivalentFeasible_def {m p d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    IsCertaintyEquivalentFeasible a b βHat x ↔
      ∀ j : Fin m, affineSafetyViolation (a j) (b j) βHat x ≤ 0 := Iff.rfl

/-- Feasibility for the distributionally robust risk-constrained optimization problem (5):
for each constraint $j = 1, \dots, m$ and every distribution $Q \in \mathcal{P}$ in the ambiguity
set, the risk functional $\rho_Q(a_j(\hat{\beta}_n)^T x - b_j(\hat{\beta}_n)) \le \Delta_j$. -/
def IsDRRiskFeasible {m p d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (amb : Set (Measure (EuclideanSpace ℝ (Fin p))))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (j : Fin m) (Q : Measure (EuclideanSpace ℝ (Fin p))), Q ∈ amb →
    ρ Q (fun β ↦ affineSafetyViolation (a j) (b j) β x) ≤ Δ j

lemma isDRRiskFeasible_def {m p d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (amb : Set (Measure (EuclideanSpace ℝ (Fin p))))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsDRRiskFeasible ρ amb a b Δ x ↔
      ∀ (j : Fin m) (Q : Measure (EuclideanSpace ℝ (Fin p))), Q ∈ amb →
        ρ Q (fun β ↦ affineSafetyViolation (a j) (b j) β x) ≤ Δ j := Iff.rfl

@[simp]
lemma isDRRiskFeasible_iff {m p d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ}
    {amb : Set (Measure (EuclideanSpace ℝ (Fin p)))}
    {a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    {b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ}
    {Δ : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsDRRiskFeasible ρ amb a b Δ x ↔
      ∀ (j : Fin m) (Q : Measure (EuclideanSpace ℝ (Fin p))), Q ∈ amb →
        ρ Q (fun β ↦ affineSafetyViolation (a j) (b j) β x) ≤ Δ j := Iff.rfl

/-- An optimizer of the distributionally robust risk-constrained optimization problem (5):
a feasible decision $x^*$ minimizing the objective function $f$ over all DR-feasible decisions. -/
def IsDRRiskOptimal {m p d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (amb : Set (Measure (EuclideanSpace ℝ (Fin p))))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (Δ : Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsDRRiskFeasible ρ amb a b Δ xStar ∧
    ∀ x : EuclideanSpace ℝ (Fin d), IsDRRiskFeasible ρ amb a b Δ x → f xStar ≤ f x

lemma isDRRiskOptimal_def {m p d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (amb : Set (Measure (EuclideanSpace ℝ (Fin p))))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (Δ : Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsDRRiskOptimal f ρ amb a b Δ xStar ↔
      IsDRRiskFeasible ρ amb a b Δ xStar ∧
        ∀ x : EuclideanSpace ℝ (Fin d), IsDRRiskFeasible ρ amb a b Δ x → f xStar ≤ f x := Iff.rfl

/-! ### Section II.C: Bootstrapping Regression Models -/

/-- Estimated residuals $\hat{\varepsilon}_n = y_n - X_n \hat{\beta}_n$. -/
def estimatedResiduals {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (multipleOlsResidual X y.ofLp)

lemma estimatedResiduals_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    estimatedResiduals X y = WithLp.toLp 2 (multipleOlsResidual X y.ofLp) := by rfl

@[simp]
lemma estimatedResiduals_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (estimatedResiduals X y).ofLp i = y.ofLp i - (X *ᵥ (olsEstimator X y).ofLp) i := by rfl

/-- Sample mean $\frac{1}{n} \sum_{i=1}^n v_i$ of a vector $v \in \mathbb{R}^n$. -/
def vectorMean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, v.ofLp i

lemma vectorMean_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    vectorMean v = (n : ℝ)⁻¹ * ∑ i : Fin n, v.ofLp i := by rfl

/-- Centered vector with components $v_i - \frac{1}{n} \sum_{j=1}^n v_j$. -/
def centerVector {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ v.ofLp i - vectorMean v)

lemma centerVector_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    centerVector v = WithLp.toLp 2 (fun i ↦ v.ofLp i - vectorMean v) := by rfl

@[simp]
lemma centerVector_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (centerVector v).ofLp i = v.ofLp i - vectorMean v := by rfl

/-- Centered estimated residuals
$\hat{\varepsilon}_{ni} - \frac{1}{n} \sum_{j=1}^n \hat{\varepsilon}_{nj}$. -/
def centeredEstimatedResiduals {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  centerVector (estimatedResiduals X y)

lemma centeredEstimatedResiduals_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    centeredEstimatedResiduals X y = centerVector (estimatedResiduals X y) := by rfl

/-- Empirical distribution $F_n \in \mathcal{M}(\mathbb{R})$ of a residual vector
$\varepsilon_n \in \mathbb{R}^n$. -/
def empiricalResidualDist {n : ℕ} (ε : EuclideanSpace ℝ (Fin n)) : Measure ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure ε.ofLp : Measure ℝ)

lemma empiricalResidualDist_def {n : ℕ} (ε : EuclideanSpace ℝ (Fin n)) :
    empiricalResidualDist ε =
      (TauCeti.Probability.empiricalFiniteMeasure ε.ofLp : Measure ℝ) := by rfl

/-- Centered empirical distribution $\hat{F}_n \in \mathcal{M}(\mathbb{R})$ of the estimated
residuals $\hat{\varepsilon}_n = y_n - X_n \hat{\beta}_n$. -/
def centeredEmpiricalResidualDist {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measure ℝ :=
  empiricalResidualDist (centeredEstimatedResiduals X y)

lemma centeredEmpiricalResidualDist_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    centeredEmpiricalResidualDist X y =
      empiricalResidualDist (centeredEstimatedResiduals X y) := by rfl

/-- Product distribution $G^{\otimes n}$ on $\mathbb{R}^n$ of an $n$-vector with i.i.d.
components drawn from $G \in \mathcal{M}(\mathbb{R})$. -/
def iidResidualVecDist (n : ℕ) (G : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ G).map (WithLp.toLp 2)

lemma iidResidualVecDist_def (n : ℕ) (G : Measure ℝ) :
    iidResidualVecDist n G = (Measure.pi fun _ : Fin n ↦ G).map (WithLp.toLp 2) := by rfl

/-- The parameter-estimate distribution $\Phi_{\beta_0}(G) \in \mathcal{M}(\mathbb{R}^p)$, namely
the distribution of $\beta_0 + (X_n^T X_n)^{-1} X_n^T \varepsilon$ when $\varepsilon$ has i.i.d.
components from $G \in \mathcal{M}(\mathbb{R})$. -/
def paramDist {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (G : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (iidResidualVecDist n G).map (fun ε ↦ β₀ + (olsMatrix X).toEuclideanLin ε)

lemma paramDist_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (G : Measure ℝ) :
    paramDist X β₀ G =
      (iidResidualVecDist n G).map (fun ε ↦ β₀ + (olsMatrix X).toEuclideanLin ε) := by rfl

/-- Bootstrap fake data (6): $y_n^{*i} = X_n \hat{\beta}_n + \varepsilon_n^{*i}$. -/
def bootstrapData {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (εStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  linearRegressionData X βHat εStar

lemma bootstrapData_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (εStar : EuclideanSpace ℝ (Fin n)) :
    bootstrapData X βHat εStar = linearRegressionData X βHat εStar := by rfl

/-- Bootstrap parameter estimate (7): $\hat{\beta}_n^{*i} = (X_n^T X_n)^{-1} X_n^T y_n^{*i}$. -/
def bootstrapParamEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (εStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) :=
  olsEstimator X (bootstrapData X βHat εStar)

lemma bootstrapParamEstimate_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) (εStar : EuclideanSpace ℝ (Fin n)) :
    bootstrapParamEstimate X βHat εStar = olsEstimator X (bootstrapData X βHat εStar) := by rfl

/-- Empirical distribution $\Phi_k^*(\hat{F}_n) \in \mathcal{M}(\mathbb{R}^p)$ of $k$ bootstrap
parameter estimates $\hat{\beta}_n^{*1}, \dots, \hat{\beta}_n^{*k}$. -/
def empiricalBootstrapParamDist {k p : ℕ}
    (βStar : Fin k → EuclideanSpace ℝ (Fin p)) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (TauCeti.Probability.empiricalFiniteMeasure βStar : Measure (EuclideanSpace ℝ (Fin p)))

lemma empiricalBootstrapParamDist_def {k p : ℕ}
    (βStar : Fin k → EuclideanSpace ℝ (Fin p)) :
    empiricalBootstrapParamDist βStar =
      (TauCeti.Probability.empiricalFiniteMeasure βStar : Measure (EuclideanSpace ℝ (Fin p))) := by
  rfl

/-! ### Section II.D: Bootstrap-Based Ambiguity Sets and Radii -/

/-- Real-valued $q$-Wasserstein distance $d_q(\mu, \nu)$ on a pseudo-metric measurable space. -/
def wassersteinDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (q : ℝ≥0∞) (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist q μ ν).toReal

lemma wassersteinDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (q : ℝ≥0∞) (μ ν : Measure X) :
    wassersteinDist q μ ν = (TauCeti.wassersteinEDist q μ ν).toReal := by rfl

/-- Bootstrap Wasserstein ambiguity set (9):
$\mathcal{P} = \{ \mu \in \mathcal{M}(\mathbb{R}^p) \mid
d_q(\Phi_k^*(\hat{F}_n), \mu) \le \epsilon \}$. -/
def bootstrapAmbiguitySet {k p : ℕ} (q : ℝ≥0∞)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p)) (ε : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin p))) :=
  ChanceConstrained.empiricalWassersteinBall q Set.univ βStar ε

lemma bootstrapAmbiguitySet_def {k p : ℕ} (q : ℝ≥0∞)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p)) (ε : ℝ) :
    bootstrapAmbiguitySet q βStar ε =
      ChanceConstrained.empiricalWassersteinBall q Set.univ βStar ε := by rfl

@[simp]
lemma mem_bootstrapAmbiguitySet_iff {k p : ℕ} {q : ℝ≥0∞}
    {βStar : Fin k → EuclideanSpace ℝ (Fin p)} {ε : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} :
    μ ∈ bootstrapAmbiguitySet q βStar ε ↔
      IsProbabilityMeasure μ ∧
        TauCeti.wassersteinEDist q μ (empiricalBootstrapParamDist βStar) ≤ ENNReal.ofReal ε := by
  simp [bootstrapAmbiguitySet_def, empiricalBootstrapParamDist_def]

/-- Orthogonal projection matrix $\Pi = X_n (X_n^T X_n)^{-1} X_n^T \in \mathbb{R}^{n \times n}$
onto the column space of $X_n$. -/
def projMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * (gramMatrix X)⁻¹ * Xᵀ

lemma projMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    projMatrix X = X * (gramMatrix X)⁻¹ * Xᵀ := by rfl

/-- The all-ones matrix $\mathbf{1}\mathbf{1}^T \in \mathbb{R}^{n \times n}$. -/
def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma onesMatrix_def (n : ℕ) : onesMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
lemma onesMatrix_apply (n : ℕ) (i j : Fin n) : onesMatrix n i j = 1 := by rfl

/-- The combined residual-discrepancy matrix
$M_n = \frac{1}{n} \mathbf{1}\mathbf{1}^T + \Pi \in \mathbb{R}^{n \times n}$ from Lemmas 3–4. -/
def residualDiscrepancyMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • onesMatrix n + projMatrix X

lemma residualDiscrepancyMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    residualDiscrepancyMatrix X = (n : ℝ)⁻¹ • onesMatrix n + projMatrix X := by rfl

/-- The matrix square root $(\frac{1}{n} \mathbf{1}\mathbf{1}^T + \Pi)^{1/2}$ from Lemmas 3–4
and Proposition 1. -/
def residualDiscrepancySqrt {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (residualDiscrepancyMatrix X)

lemma residualDiscrepancySqrt_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    residualDiscrepancySqrt X = CFC.sqrt (residualDiscrepancyMatrix X) := by rfl

/-- Spectral norm constant $L = \|(X_n^T X_n)^{-1} X_n^T\|$ from Theorem 1. -/
def olsSpectralNorm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ‖olsMatrix X‖

lemma olsSpectralNorm_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    olsSpectralNorm X = ‖olsMatrix X‖ := by rfl

/-- Spectral norm constant
$\bar{L} = \frac{1}{\sqrt{n}} \|(\frac{1}{n}\mathbf{1}\mathbf{1}^T + \Pi)^{1/2}\|$
from Theorem 1 and Proposition 1. -/
def residualSqrtSpectralNorm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ‖residualDiscrepancySqrt X‖

lemma residualSqrtSpectralNorm_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    residualSqrtSpectralNorm X =
      (Real.sqrt n)⁻¹ * ‖residualDiscrepancySqrt X‖ := by rfl

/-- First radius component $\epsilon_1$ from Theorem 1:
$$\epsilon_1 = \begin{cases}
  \left(\frac{\ln(3 c_1 \delta^{-1})}{c_2 k}\right)^{1/\max(p,2)} &
    \text{if } k \ge \frac{\ln(3 c_1 \delta^{-1})}{c_2}, \\
  \left(\frac{\ln(3 c_1 \delta^{-1})}{c_2 k}\right)^{1/\alpha} &
    \text{if } k < \frac{\ln(3 c_1 \delta^{-1})}{c_2}.
\end{cases}$$ -/
def bootstrapRadius1 (p k : ℕ) (α c₁ c₂ δ : ℝ) : ℝ :=
  if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
    (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / ((max p 2 : ℕ) : ℝ))
  else
    (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / α)

lemma bootstrapRadius1_def (p k : ℕ) (α c₁ c₂ δ : ℝ) :
    bootstrapRadius1 p k α c₁ c₂ δ =
      if Real.log (3 * c₁ * δ⁻¹) / c₂ ≤ (k : ℝ) then
        (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / ((max p 2 : ℕ) : ℝ))
      else
        (Real.log (3 * c₁ * δ⁻¹) / (c₂ * (k : ℝ))) ^ (1 / α) := by rfl

/-- Second radius component $\epsilon_2$ from Theorem 1, as printed in
the second unnumbered display (line 289) of the paper:
$$\epsilon_2 = \sqrt{n} L \left(\frac{\bar{L} \|\varepsilon_{n1}\|_{\Psi_\alpha}
  \ln(6 \delta^{-1})}{c}\right)^{1/\alpha} + \sqrt{n} L \sigma \sqrt{\frac{p+1}{n}}.$$ -/
def bootstrapRadius2Printed (n p : ℕ) (L Lbar psiNorm α c σ δ : ℝ) : ℝ :=
  Real.sqrt n * L * ((Lbar * psiNorm * Real.log (6 * δ⁻¹)) / c) ^ (1 / α) +
    Real.sqrt n * L * σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))

lemma bootstrapRadius2Printed_def (n p : ℕ) (L Lbar psiNorm α c σ δ : ℝ) :
    bootstrapRadius2Printed n p L Lbar psiNorm α c σ δ =
      Real.sqrt n * L * ((Lbar * psiNorm * Real.log (6 * δ⁻¹)) / c) ^ (1 / α) +
        Real.sqrt n * L * σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) := by rfl

/-- Exact second radius component $\epsilon_2$ obtained by inverting Proposition 1,
$2 \exp(-c t^\alpha / (\bar{L}^\alpha \|\varepsilon_{n1}\|_{\Psi_\alpha}^\alpha)) = \delta / 3$:
$$\epsilon_2 = \sqrt{n} L \left(\bar{L} \|\varepsilon_{n1}\|_{\Psi_\alpha}
  \left(\frac{\ln(6 \delta^{-1})}{c}\right)^{1/\alpha} + \sigma \sqrt{\frac{p+1}{n}}\right).$$ -/
def bootstrapRadius2 (n p : ℕ) (L Lbar psiNorm α c σ δ : ℝ) : ℝ :=
  Real.sqrt n * L * (Lbar * psiNorm * (Real.log (6 * δ⁻¹) / c) ^ (1 / α)) +
    Real.sqrt n * L * σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ))

lemma bootstrapRadius2_def (n p : ℕ) (L Lbar psiNorm α c σ δ : ℝ) :
    bootstrapRadius2 n p L Lbar psiNorm α c σ δ =
      Real.sqrt n * L * (Lbar * psiNorm * (Real.log (6 * δ⁻¹) / c) ^ (1 / α)) +
        Real.sqrt n * L * σ * Real.sqrt (((p : ℝ) + 1) / (n : ℝ)) := by rfl

/-- Third radius component $\epsilon_3$ from Theorem 1, as printed in
the third unnumbered display (lines 290–293) of the paper:
$$\epsilon_3 = \sqrt{n} L \begin{cases}
  \frac{\ln(3 c_3 \delta^{-1})}{c_4 n} & \text{if } n \ge \frac{\ln(3 c_3 \delta^{-1})}{c_4}, \\
  \left(\frac{\ln(3 c_3 \delta^{-1})}{c_3 n}\right)^{2/\alpha} &
    \text{if } n < \frac{\ln(3 c_3 \delta^{-1})}{c_4}.
\end{cases}$$ -/
def bootstrapRadius3Printed (n : ℕ) (L α c₃ c₄ δ : ℝ) : ℝ :=
  Real.sqrt n * L *
    (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
      Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
    else
      (Real.log (3 * c₃ * δ⁻¹) / (c₃ * (n : ℝ))) ^ (2 / α))

lemma bootstrapRadius3Printed_def (n : ℕ) (L α c₃ c₄ δ : ℝ) :
    bootstrapRadius3Printed n L α c₃ c₄ δ =
      Real.sqrt n * L *
        (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
          Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
        else
          (Real.log (3 * c₃ * δ⁻¹) / (c₃ * (n : ℝ))) ^ (2 / α)) := by rfl

/-- Exact third radius component $\epsilon_3$ obtained by inverting Theorem 6
(`\label{thm:wassconc2}`, equation (25)):
$$\epsilon_3 = \sqrt{n} L \begin{cases}
  \frac{\ln(3 c_3 \delta^{-1})}{c_4 n} & \text{if } n \ge \frac{\ln(3 c_3 \delta^{-1})}{c_4}, \\
  \left(\frac{\ln(3 c_3 \delta^{-1})}{c_4 n}\right)^{2/\alpha} &
    \text{if } n < \frac{\ln(3 c_3 \delta^{-1})}{c_4}.
\end{cases}$$ -/
def bootstrapRadius3 (n : ℕ) (L α c₃ c₄ δ : ℝ) : ℝ :=
  Real.sqrt n * L *
    (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
      Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
    else
      (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) ^ (2 / α))

lemma bootstrapRadius3_def (n : ℕ) (L α c₃ c₄ δ : ℝ) :
    bootstrapRadius3 n L α c₃ c₄ δ =
      Real.sqrt n * L *
        (if Real.log (3 * c₃ * δ⁻¹) / c₄ ≤ (n : ℝ) then
          Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))
        else
          (Real.log (3 * c₃ * δ⁻¹) / (c₄ * (n : ℝ))) ^ (2 / α)) := by rfl

end Papers.arxiv_2112_13932
