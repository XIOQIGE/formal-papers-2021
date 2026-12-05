module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2103_13115.PreconditionedMetric
public import TauCeti.Probability.Independence.CondExp

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic GNEP Model, Distributed RISFBF Algorithm, Filtrations, and Variance Bounds

Formalizes the expectation-valued smooth payoff model, mini-batch pseudogradient estimator,
batch-size Standing Assumption 6, stochastic forward operator $\hat{V}_k$ and stochastic error
$\varepsilon_k$, the distributed relaxed-inertial stochastic forward-backward-forward (`RISFBF`)
recursion and its `SFBF` specialization, natural filtrations $\mathcal{F}_k$ and $\mathcal{G}_k$,
conditional unbiasedness and variance Standing Assumption 7, $L^2$ propagation along the iterates,
and sufficient i.i.d. mini-batch conditions for Standing Assumption 7 from Sections II.C, III, and
V.A of Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl,
*"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.expectedSmoothCost`,
  `Papers.arxiv_2103_13115.miniBatchGradEstimator`,
  `Papers.arxiv_2103_13115.miniBatchPseudogradient`,
  `Papers.arxiv_2103_13115.IsStandingAssumption6`,
  `Papers.arxiv_2103_13115.stochasticForwardOp`, `Papers.arxiv_2103_13115.stochasticError`.
- `Papers.arxiv_2103_13115.risfbfStatePair`, `Papers.arxiv_2103_13115.risfbfX`,
  `Papers.arxiv_2103_13115.risfbfPrev`, `Papers.arxiv_2103_13115.risfbfZ`,
  `Papers.arxiv_2103_13115.risfbfA`, `Papers.arxiv_2103_13115.risfbfY`,
  `Papers.arxiv_2103_13115.risfbfB`, `Papers.arxiv_2103_13115.risfbfR`,
  `Papers.arxiv_2103_13115.primalProj_risfbfY`, `Papers.arxiv_2103_13115.auxProj_risfbfY`,
  `Papers.arxiv_2103_13115.dualProj_risfbfY`, `Papers.arxiv_2103_13115.risfbfX_succ_of_sfbf`.
- `Papers.arxiv_2103_13115.risfbfSigmaF`, `Papers.arxiv_2103_13115.risfbfSigmaG`,
  `Papers.arxiv_2103_13115.risfbfFiltrationF`, `Papers.arxiv_2103_13115.risfbfFiltrationG`,
  `Papers.arxiv_2103_13115.IsStandingAssumption7`,
  `Papers.arxiv_2103_13115.isStandingAssumption7_deterministic`,
  `Papers.arxiv_2103_13115.memLp_risfbfX`,
  `Papers.arxiv_2103_13115.isStandingAssumption7_of_iid_miniBatch`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Section II.C (Eq. (9), Eq. (10), Standing Assumption 6, Eq. (12),
  Standing Assumption 7, Remark 1, lines 702–748): `expectedSmoothCost`, `miniBatchGradEstimator`,
  `miniBatchPseudogradient`, `IsStandingAssumption6`, `stochasticForwardOp`, `stochasticError`,
  `IsStandingAssumption7`, `isStandingAssumption7_of_iid_miniBatch`.
- Section III (Algorithm 1, Eq. (17), Remark 2, lines 753–835):
  `risfbfStatePair`, `risfbfX`, `risfbfPrev`, `risfbfZ`, `risfbfA`, `risfbfY`, `risfbfB`,
  `risfbfR`, Step (1)–(3) block decompositions, `risfbfZ_of_alpha_zero`, `risfbfX_succ_of_sfbf`,
  `isStandingAssumption7_deterministic`.
- Section V.A (line 1003): `risfbfSigmaF`, `risfbfSigmaG`, `risfbfFiltrationF`,
  `risfbfFiltrationG`, adaptedness and $L^2$ propagation of `risfbfX`, `risfbfZ`, `risfbfY`.

## Formalization notes

In `arXiv:2103.13115v1`, the Algorithm 1 display (lines 762–783) has notation/sign discrepancies
relative to the analyzed operator recursion Eq. (17) (lines 794–798): Step (1) writes
$\alpha$ for $\alpha_k$; Step (2) writes $\lambda_{i,k}$ for $\lambda^{\mathrm{in}}_{i,k}$,
$+\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{j,k} - \lambda^{\mathrm{md}}_{i,k})$ for
$-\sigma_i \sum_j w_{i,j}(\lambda^{\mathrm{in}}_{i,k} - \lambda^{\mathrm{in}}_{j,k})$, and
$\tau$ for $\tau_i$; Step (3) flips the signs of
$\tau_i D_i(u^{\mathrm{md}}_{i,k} - u^{\mathrm{in}}_{i,k})$ and $\tau_i \sum_j
w_{i,j}[(\mu^{\mathrm{md}}_{i,k} - \mu^{\mathrm{md}}_{j,k}) - (\mu^{\mathrm{in}}_{i,k} -
\mu^{\mathrm{in}}_{j,k})]$. The recursion here follows Eq. (17) (see
`ErrataCounterexamples.lean` and `README.md#formalization-notes`). In line 1003,
$W_k = \mathcal{B}_k - \mathbb{E}[\mathcal{B}_k \mid \mathcal{G}_k]$ is conditioned on
$\mathcal{G}_k$ (hence also centered given $\mathcal{F}_k \subseteq \mathcal{G}_k$).
-/

public section

namespace Papers.arxiv_2103_13115

open MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped InnerProductSpace NNReal

/-! ### Stochastic GNEP model, mini-batch estimator, and Standing Assumption 6 -/

section StochasticModel

section Estimators
variable {N : ℕ} {d : Fin N → ℕ} {Ξ : Fin N → Type*}

/-- Expectation-valued smooth cost
$f_i(\mathbf{u}) = \int \hat{f}_i(\mathbf{u}, z)\,\mathrm{d}\mu_i(z)$ of agent $i$. -/
noncomputable def expectedSmoothCost [∀ i, MeasurableSpace (Ξ i)]
    (fHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → ℝ)
    (μ : ∀ i : Fin N, Measure (Ξ i)) (i : Fin N) (u : CollectivePrimalSpace d) : ℝ :=
  ∫ z, fHat i u z ∂(μ i)

/-- Definitional unfolding of `expectedSmoothCost`. -/
theorem expectedSmoothCost_def [∀ i, MeasurableSpace (Ξ i)]
    (fHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → ℝ)
    (μ : ∀ i : Fin N, Measure (Ξ i)) (i : Fin N) (u : CollectivePrimalSpace d) :
    expectedSmoothCost fHat μ i u = ∫ z, fHat i u z ∂(μ i) := by rfl

/-- Stacked mini-batch gradient estimator $\hat{F}(\mathbf{u}, \xi)$ of batch size `S`. -/
noncomputable def miniBatchGradEstimator
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ)
    (u : CollectivePrimalSpace d) (sample : ∀ i : Fin N, Fin S → Ξ i) : CollectivePrimalSpace d :=
  WithLp.toLp 2 (fun i ↦ (1 / (S : ℝ)) • ∑ t : Fin S, gradHat i u (sample i t))

/-- Definitional unfolding of `miniBatchGradEstimator`. -/
theorem miniBatchGradEstimator_def
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ)
    (u : CollectivePrimalSpace d) (sample : ∀ i : Fin N, Fin S → Ξ i) :
    miniBatchGradEstimator gradHat S u sample =
      WithLp.toLp 2 (fun i ↦ (1 / (S : ℝ)) • ∑ t : Fin S, gradHat i u (sample i t)) := by rfl

@[simp, grind =]
theorem miniBatchGradEstimator_apply
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ)
    (u : CollectivePrimalSpace d) (sample : ∀ i : Fin N, Fin S → Ξ i) (i : Fin N) :
    miniBatchGradEstimator gradHat S u sample i =
      (1 / (S : ℝ)) • ∑ t : Fin S, gradHat i u (sample i t) := by rfl

/-- Round-indexed mini-batch pseudogradient estimator $\hat{F}_k(\mathbf{u}, \xi_k)$. -/
noncomputable def miniBatchPseudogradient
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ → ℕ) (k : ℕ) :
    CollectivePrimalSpace d → (∀ i : Fin N, Fin (S k) → Ξ i) → CollectivePrimalSpace d :=
  miniBatchGradEstimator gradHat (S k)

/-- Definitional unfolding of `miniBatchPseudogradient`. -/
theorem miniBatchPseudogradient_def
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ → ℕ) (k : ℕ) :
    miniBatchPseudogradient gradHat S k = miniBatchGradEstimator gradHat (S k) := by rfl

@[simp, grind =]
theorem miniBatchPseudogradient_apply
    (gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i) (S : ℕ → ℕ) (k : ℕ)
    (u : CollectivePrimalSpace d) (sample : ∀ i : Fin N, Fin (S k) → Ξ i) (i : Fin N) :
    miniBatchPseudogradient gradHat S k u sample i =
      (1 / (S k : ℝ)) • ∑ t : Fin (S k), gradHat i u (sample i t) := by rfl

end Estimators

/-- **Standing Assumption 6**: positive, monotone batch sizes $S_k \ge 1$ with
$\sum_{k=0}^\infty 1 / S_k < \infty$. -/
def IsStandingAssumption6 (S : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ S k) ∧ Monotone S ∧ Summable (fun k : ℕ ↦ (1 : ℝ) / (S k : ℝ))

/-- Definitional unfolding of `IsStandingAssumption6`. -/
theorem isStandingAssumption6_def (S : ℕ → ℕ) :
    IsStandingAssumption6 S =
      ((∀ k : ℕ, 1 ≤ S k) ∧ Monotone S ∧ Summable (fun k : ℕ ↦ (1 : ℝ) / (S k : ℝ))) := by rfl

@[simp, grind =]
theorem isStandingAssumption6_iff {S : ℕ → ℕ} :
    IsStandingAssumption6 S ↔
      (∀ k : ℕ, 1 ≤ S k) ∧ Monotone S ∧ Summable (fun k : ℕ ↦ (1 : ℝ) / (S k : ℝ)) := by rfl

/-- Lower bound $1 \le S_k$ from `IsStandingAssumption6`. -/
theorem IsStandingAssumption6.one_le {S : ℕ → ℕ} (h : IsStandingAssumption6 S) (k : ℕ) :
    1 ≤ S k := h.1 k

/-- Monotonicity of $S$ from `IsStandingAssumption6`. -/
theorem IsStandingAssumption6.monotone {S : ℕ → ℕ} (h : IsStandingAssumption6 S) :
    Monotone S := h.2.1

/-- Summability of $(1 / S_k)_{k \in \mathbb{N}}$ from `IsStandingAssumption6`. -/
theorem IsStandingAssumption6.summable_one_div {S : ℕ → ℕ} (h : IsStandingAssumption6 S) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (S k : ℝ)) := h.2.2

/-- Strict real positivity $0 < (S_k : \mathbb{R})$ from `IsStandingAssumption6`. -/
theorem IsStandingAssumption6.pos {S : ℕ → ℕ} (h : IsStandingAssumption6 S) (k : ℕ) :
    0 < (S k : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (h.one_le k)))

section StochasticOperators
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Θ : ℕ → Type*}
  (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
  (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d)
  (k : ℕ) (x : PrimalDualSpace d m) (θ : Θ k)

/-- Random distributed forward operator $\hat{V}_k(\mathbf{x}, \theta)$ substituting `fEst k` for
the exact pseudogradient in the primal block. -/
noncomputable def stochasticForwardOp : PrimalDualSpace d m :=
  mkPrimalDual (fEst k (primalProj d m x) θ + G.blockCouplingMap.adjoint (dualProj d m x))
    (tensorizedLaplacian W m (dualProj d m x))
    (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
      G.blockCouplingMap (primalProj d m x))

/-- Definitional unfolding of `stochasticForwardOp`. -/
theorem stochasticForwardOp_def :
    stochasticForwardOp G W fEst k x θ =
      mkPrimalDual (fEst k (primalProj d m x) θ + G.blockCouplingMap.adjoint (dualProj d m x))
        (tensorizedLaplacian W m (dualProj d m x))
        (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
          G.blockCouplingMap (primalProj d m x)) := by rfl

@[simp, grind =]
theorem primalProj_stochasticForwardOp :
    primalProj d m (stochasticForwardOp G W fEst k x θ) =
      fEst k (primalProj d m x) θ + G.blockCouplingMap.adjoint (dualProj d m x) := by
  simp [stochasticForwardOp_def]

@[simp, grind =]
theorem auxProj_stochasticForwardOp :
    auxProj d m (stochasticForwardOp G W fEst k x θ) =
      tensorizedLaplacian W m (dualProj d m x) := by
  simp [stochasticForwardOp_def]

@[simp, grind =]
theorem dualProj_stochasticForwardOp :
    dualProj d m (stochasticForwardOp G W fEst k x θ) =
      G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
        G.blockCouplingMap (primalProj d m x) := by
  simp [stochasticForwardOp_def]

/-- Stochastic operator error $\varepsilon_k(\mathbf{x}, \theta) = \hat{V}_k(\mathbf{x}, \theta) -
V(\mathbf{x})$. -/
noncomputable def stochasticError : PrimalDualSpace d m :=
  stochasticForwardOp G W fEst k x θ - distributedForwardOp G W x

/-- Definitional unfolding of `stochasticError`. -/
theorem stochasticError_def :
    stochasticError G W fEst k x θ =
      stochasticForwardOp G W fEst k x θ - distributedForwardOp G W x := by rfl

/-- Primal-block localization $\varepsilon_k(\mathbf{x}, \theta) = (\hat{F}_k(\mathbf{u}, \theta) -
F(\mathbf{u}), 0, 0)$. -/
theorem stochasticError_eq_mkPrimalDual :
    stochasticError G W fEst k x θ =
      mkPrimalDual (fEst k (primalProj d m x) θ - G.pseudogradient (primalProj d m x)) 0 0 := by
  apply primalDualSpace_ext <;> simp [stochasticError_def]

/-- Norm identity $\|\varepsilon_k(\mathbf{x}, \theta)\| = \|\hat{F}_k(\mathbf{u}, \theta) -
F(\mathbf{u})\|$. -/
theorem norm_stochasticError :
    ‖stochasticError G W fEst k x θ‖ =
      ‖fEst k (primalProj d m x) θ - G.pseudogradient (primalProj d m x)‖ := by
  have hsq : ‖stochasticError G W fEst k x θ‖ ^ 2 =
      ‖fEst k (primalProj d m x) θ - G.pseudogradient (primalProj d m x)‖ ^ 2 := by
    rw [stochasticError_eq_mkPrimalDual, norm_sq_primalDualSpace]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end StochasticOperators

end StochasticModel

/-! ### Distributed RISFBF recursion, agentwise updates, and SFBF specialization -/

section Algorithm1
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {Θ : ℕ → Type*}

section RecursionDefs
variable (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
  (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (α ρ : ℕ → ℝ)
  (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k)

/-- Coupled state-pair recursion $(X_k(\omega), X_{k-1}(\omega))$ of the distributed RISFBF scheme
initialized at $(X_0, X_{-1}) = (x_0, x_{\mathrm{prev},0})$. -/
noncomputable def risfbfStatePair : ℕ → Ω → PrimalDualSpace d m × PrimalDualSpace d m
  | 0 => fun ω ↦ (x₀ ω, xPrev₀ ω)
  | k + 1 => fun ω ↦
      let pair := risfbfStatePair k ω
      let zk := pair.1 + α k • (pair.1 - pair.2)
      let ak := stochasticForwardOp G W fEst k zk (ξ k ω)
      let yk := warpedResolvent G s (zk - invPrecondOp d m s ak)
      let bk := stochasticForwardOp G W fEst k yk (η k ω)
      ((1 - ρ k) • zk + ρ k • (yk - invPrecondOp d m s (bk - ak)), pair.1)

/-- Primary primal-dual iterate $X_k(\omega)$ of the distributed RISFBF recursion. -/
noncomputable def risfbfX (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  (risfbfStatePair G W s fEst α ρ x₀ xPrev₀ ξ η k ω).1

/-- Lagged primal-dual iterate $X_{k-1}(\omega)$ of the distributed RISFBF recursion. -/
noncomputable def risfbfPrev (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  (risfbfStatePair G W s fEst α ρ x₀ xPrev₀ ξ η k ω).2

/-- Extrapolated inertial iterate $Z_k(\omega) = X_k(\omega) + \alpha_k(X_k(\omega) -
X_{k-1}(\omega))$. -/
noncomputable def risfbfZ (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω +
    α k • (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
      risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω)

/-- First stochastic forward evaluation $\mathcal{A}_k(\omega) = \hat{V}_k(Z_k(\omega),
\xi_k(\omega))$. -/
noncomputable def risfbfA (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  stochasticForwardOp G W fEst k (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (ξ k ω)

/-- Midpoint iterate $Y_k(\omega) = \mathrm{J}_{\Psi^{-1} T}(Z_k(\omega) - \Psi^{-1}
\mathcal{A}_k(\omega))$. -/
noncomputable def risfbfY (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  warpedResolvent G s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
    invPrecondOp d m s (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω))

/-- Second stochastic forward evaluation $\mathcal{B}_k(\omega) = \hat{V}_k(Y_k(\omega),
\eta_k(\omega))$. -/
noncomputable def risfbfB (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  stochasticForwardOp G W fEst k (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (η k ω)

/-- Unrelaxed forward-backward-forward step $R_k(\omega) = Y_k(\omega) -
\Psi^{-1}(\mathcal{B}_k(\omega) - \mathcal{A}_k(\omega))$. -/
noncomputable def risfbfR (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
    invPrecondOp d m s
      (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω - risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω)

@[simp]
theorem risfbfX_zero (ω : Ω) : risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η 0 ω = x₀ ω := by rfl

@[simp]
theorem risfbfPrev_zero (ω : Ω) : risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η 0 ω = xPrev₀ ω := by rfl

@[simp]
theorem risfbfPrev_succ (k : ℕ) (ω : Ω) :
    risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω =
      risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω := by rfl

@[simp]
theorem risfbfZ_eq (k : ℕ) (ω : Ω) :
    risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω +
        α k • (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
          risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by rfl

/-- Definitional unfolding of `risfbfA`. -/
theorem risfbfA_eq (k : ℕ) (ω : Ω) :
    risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      stochasticForwardOp G W fEst k (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (ξ k ω) := by rfl

@[simp]
theorem risfbfY_eq (k : ℕ) (ω : Ω) :
    risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      warpedResolvent G s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
        invPrecondOp d m s (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) := by rfl

/-- Definitional unfolding of `risfbfB`. -/
theorem risfbfB_eq (k : ℕ) (ω : Ω) :
    risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      stochasticForwardOp G W fEst k (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (η k ω) := by rfl

@[simp]
theorem risfbfR_eq (k : ℕ) (ω : Ω) :
    risfbfR G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
        invPrecondOp d m s (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
          risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by rfl

/-- Additive form $R_k = Y_k + \Psi^{-1}(\mathcal{A}_k - \mathcal{B}_k)$ of `risfbfR`. -/
theorem risfbfR_eq_add (k : ℕ) (ω : Ω) :
    risfbfR G W s fEst α ρ x₀ xPrev₀ ξ η k ω =
      risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω +
        invPrecondOp d m s (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
          risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by
  rw [risfbfR_eq, sub_eq_add_neg, ← map_neg, neg_sub]

@[simp]
theorem risfbfX_succ (k : ℕ) (ω : Ω) :
    risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω =
      (1 - ρ k) • risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω +
        ρ k • (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
          invPrecondOp d m s (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
            risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) := by rfl

/-- Convex-combination form $X_{k+1} = (1 - \rho_k) Z_k + \rho_k R_k$ of `risfbfX`. -/
theorem risfbfX_succ_eq_risfbfR (k : ℕ) (ω : Ω) :
    risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω =
      (1 - ρ k) • risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω +
        ρ k • risfbfR G W s fEst α ρ x₀ xPrev₀ ξ η k ω := by rfl

/-- Agentwise primal inertial extrapolation formula for `risfbfZ`. -/
theorem primalProj_risfbfZ (k : ℕ) (ω : Ω) (i : Fin N) :
    primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      primalProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        α k • (primalProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
          primalProj d m (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i) := by
  simp [map_add, map_smul, map_sub]

/-- Agentwise auxiliary consensus inertial extrapolation formula for `risfbfZ`. -/
theorem auxProj_risfbfZ (k : ℕ) (ω : Ω) (i : Fin N) :
    auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      auxProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        α k • (auxProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
          auxProj d m (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i) := by
  simp [map_add, map_smul, map_sub]

/-- Agentwise dual multiplier inertial extrapolation formula for `risfbfZ`. -/
theorem dualProj_risfbfZ (k : ℕ) (ω : Ω) (i : Fin N) :
    dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      dualProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        α k • (dualProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
          dualProj d m (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i) := by
  simp [map_add, map_smul, map_sub]

/-- Agentwise primal relaxation update for `risfbfX (k + 1)`. -/
theorem primalProj_risfbfX_succ (k : ℕ) (ω : Ω) (i : Fin N) :
    primalProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω) i =
      (1 - ρ k) • primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        ρ k • (primalProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
          s.γ i • (fEst k (primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) (ξ k ω) i -
            fEst k (primalProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) (η k ω) i) +
          s.γ i • (G.couplingBlock i).adjoint
            (dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
              dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i)) := by
  rw [risfbfX_succ_eq_risfbfR, risfbfR_eq_add, risfbfA_eq, risfbfB_eq]
  simp only [map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    primalProj_invPrecondOp, primalProj_stochasticForwardOp,
    CoupledCompositeGame.blockCouplingMap_adjoint_apply]
  module

/-- Agentwise auxiliary consensus relaxation update for `risfbfX (k + 1)`. -/
theorem auxProj_risfbfX_succ (k : ℕ) (ω : Ω) (i : Fin N) :
    auxProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω) i =
      (1 - ρ k) • auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        ρ k • (auxProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
          s.σ i • ∑ j : Fin N, W i j •
            ((dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j) -
              (dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j))) := by
  rw [risfbfX_succ_eq_risfbfR, risfbfR_eq_add, risfbfA_eq, risfbfB_eq]
  simp only [map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    auxProj_invPrecondOp, auxProj_stochasticForwardOp, tensorizedLaplacian_apply_eq_sum_sub,
    ← Finset.sum_sub_distrib, ← smul_sub]

/-- Agentwise dual multiplier relaxation update for `risfbfX (k + 1)`. -/
theorem dualProj_risfbfX_succ (k : ℕ) (ω : Ω) (i : Fin N) :
    dualProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω) i =
      (1 - ρ k) • dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
        ρ k • (dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
          s.τ i • G.couplingBlock i
            (primalProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
              primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i) +
          s.τ i • ∑ j : Fin N, W i j •
            ((auxProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                auxProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j) -
              (auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j)) +
          s.τ i • ∑ j : Fin N, W i j •
            ((dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j) -
              (dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j))) := by
  ext r; rw [risfbfX_succ_eq_risfbfR, risfbfR_eq_add, risfbfA_eq, risfbfB_eq]
  set zk := risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω
  set yk := risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω
  simp only [map_add, map_smul, map_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    dualProj_invPrecondOp, dualProj_stochasticForwardOp,
    CoupledCompositeGame.stackedCouplingRhs_apply, CoupledCompositeGame.blockCouplingMap_apply,
    tensorizedLaplacian_apply_eq_sum_sub, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hlam : (∑ j : Fin N, W i j * (dualProj d m zk i r - dualProj d m zk j r)) -
      (∑ j : Fin N, W i j * (dualProj d m yk i r - dualProj d m yk j r)) =
      ∑ j : Fin N, W i j * ((dualProj d m zk i r - dualProj d m zk j r) -
        (dualProj d m yk i r - dualProj d m yk j r)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmu : (∑ j : Fin N, W i j * (auxProj d m yk i r - auxProj d m yk j r)) -
      (∑ j : Fin N, W i j * (auxProj d m zk i r - auxProj d m zk j r)) =
      ∑ j : Fin N, W i j * ((auxProj d m yk i r - auxProj d m yk j r) -
        (auxProj d m zk i r - auxProj d m zk j r)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination ρ k * s.τ i * hlam + ρ k * s.τ i * hmu

/-- Zero-inertia identity: when $\alpha_k = 0$, $Z_k = X_k$. -/
theorem risfbfZ_of_alpha_zero {k : ℕ} (hα : α k = 0) (ω : Ω) :
    risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω = risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω := by
  simp [hα]

/-- Unrelaxed non-inertial specialization (`SFBF`): when $\alpha_k = 0$ and $\rho_k = 1$,
$X_{k+1} = Y_k - \Psi^{-1}(\hat{V}_k(Y_k, \eta_k) - \hat{V}_k(X_k, \xi_k))$. -/
theorem risfbfX_succ_of_sfbf {k : ℕ} (hα : α k = 0) (hρ : ρ k = 1) (ω : Ω) :
    risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω =
      risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
        invPrecondOp d m s
          (stochasticForwardOp G W fEst k (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (η k ω) -
            stochasticForwardOp G W fEst k (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (ξ k ω)) := by
  rw [risfbfX_succ, hρ, sub_self, zero_smul, zero_add, one_smul, risfbfB_eq, risfbfA_eq,
    risfbfZ_of_alpha_zero G W s fEst α ρ x₀ xPrev₀ ξ η hα ω]

end RecursionDefs

/-- Agentwise primal proximal midpoint update for `risfbfY`. -/
theorem primalProj_risfbfY {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ)
    {s : AgentStepSizes N} (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (α ρ : ℕ → ℝ)
    (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (k : ℕ) (ω : Ω) (i : Fin N) :
    primalProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      VariationalAnalysis.proximalOp (G.nonsmoothCost i) ⟨s.γ i, (hs.γ_pos i).le⟩
        (primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
          s.γ i • (fEst k (primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) (ξ k ω) i +
            (G.couplingBlock i).adjoint
              (dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i))) := by
  rw [risfbfY_eq, primalProj_warpedResolvent h1 hs]
  simp only [risfbfA_eq, map_sub, PiLp.sub_apply, primalProj_invPrecondOp,
    primalProj_stochasticForwardOp, PiLp.add_apply,
    CoupledCompositeGame.blockCouplingMap_adjoint_apply]

/-- Agentwise auxiliary consensus midpoint update for `risfbfY`. -/
theorem auxProj_risfbfY {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ)
    {s : AgentStepSizes N} (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (α ρ : ℕ → ℝ)
    (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (k : ℕ) (ω : Ω) (i : Fin N) :
    auxProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
        s.σ i • ∑ j : Fin N, W i j •
          (dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
            dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j) := by
  rw [risfbfY_eq, auxProj_warpedResolvent h1 hs]
  simp only [risfbfA_eq, map_sub, PiLp.sub_apply, auxProj_invPrecondOp,
    auxProj_stochasticForwardOp, tensorizedLaplacian_apply_eq_sum_sub]

/-- Agentwise dual projection midpoint update for `risfbfY`. -/
theorem dualProj_risfbfY {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ)
    {s : AgentStepSizes N} (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (α ρ : ℕ → ℝ)
    (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (k : ℕ) (ω : Ω) (i : Fin N) :
    dualProj d m (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i =
      (ProperCone.nonnegOrthant (Fin m)).proj
        (dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i +
          s.τ i •
            (G.couplingBlock i (primalProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i) -
              G.couplingRhs i) +
          s.τ i • ∑ j : Fin N, W i j •
            ((auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                auxProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j) -
              (dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) i -
                dualProj d m (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) j))) := by
  rw [risfbfY_eq, dualProj_warpedResolvent h1 hs]; congr 1; ext r; rw [risfbfA_eq]
  set zk := risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω
  simp only [map_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dualProj_invPrecondOp,
    dualProj_stochasticForwardOp, CoupledCompositeGame.stackedCouplingRhs_apply,
    CoupledCompositeGame.blockCouplingMap_apply, tensorizedLaplacian_apply_eq_sum_sub,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hsum : (∑ j : Fin N, W i j * (auxProj d m zk i r - auxProj d m zk j r)) -
      (∑ j : Fin N, W i j * (dualProj d m zk i r - dualProj d m zk j r)) =
      ∑ j : Fin N, W i j * ((auxProj d m zk i r - auxProj d m zk j r) -
        (dualProj d m zk i r - dualProj d m zk j r)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination s.τ i * hsum

end Algorithm1

/-! ### Natural filtrations $\mathcal{F}_k, \mathcal{G}_k$ and adaptedness of RISFBF iterates -/

section Filtrations
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]

section SigmaAlgebras
variable (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k)

/-- Pre-sample sub-$\sigma$-algebra
$\mathcal{F}_k = \sigma((x_0, x_{-1}), \xi_0, \dots, \xi_{k-1}, \eta_0, \dots, \eta_{k-1})$. -/
@[instance_reducible]
def risfbfSigmaF : ℕ → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap (fun ω ↦ (x₀ ω, xPrev₀ ω)) inferInstance
  | k + 1 =>
      (risfbfSigmaF k ⊔ MeasurableSpace.comap (ξ k) inferInstance) ⊔
        MeasurableSpace.comap (η k) inferInstance

/-- Mid-iteration sub-$\sigma$-algebra
$\mathcal{G}_k = \sigma(\mathcal{F}_k \cup \sigma(\xi_k))$. -/
@[instance_reducible]
def risfbfSigmaG (k : ℕ) : MeasurableSpace Ω :=
  risfbfSigmaF x₀ xPrev₀ ξ η k ⊔ MeasurableSpace.comap (ξ k) inferInstance

@[simp]
theorem risfbfSigmaF_zero :
    risfbfSigmaF x₀ xPrev₀ ξ η 0 =
      MeasurableSpace.comap (fun ω ↦ (x₀ ω, xPrev₀ ω)) inferInstance := by rfl

@[simp]
theorem risfbfSigmaF_succ (k : ℕ) :
    risfbfSigmaF x₀ xPrev₀ ξ η (k + 1) =
      (risfbfSigmaF x₀ xPrev₀ ξ η k ⊔ MeasurableSpace.comap (ξ k) inferInstance) ⊔
        MeasurableSpace.comap (η k) inferInstance := by rfl

/-- Definitional unfolding of `risfbfSigmaG`. -/
theorem risfbfSigmaG_def (k : ℕ) :
    risfbfSigmaG x₀ xPrev₀ ξ η k =
      risfbfSigmaF x₀ xPrev₀ ξ η k ⊔ MeasurableSpace.comap (ξ k) inferInstance := by rfl

/-- Inclusion $\mathcal{F}_k \le \mathcal{G}_k$. -/
theorem risfbfSigmaF_le_G (k : ℕ) :
    risfbfSigmaF x₀ xPrev₀ ξ η k ≤ risfbfSigmaG x₀ xPrev₀ ξ η k := le_sup_left

/-- Inclusion $\mathcal{G}_k \le \mathcal{F}_{k+1}$. -/
theorem risfbfSigmaG_le_succ (k : ℕ) :
    risfbfSigmaG x₀ xPrev₀ ξ η k ≤ risfbfSigmaF x₀ xPrev₀ ξ η (k + 1) := le_sup_left

/-- Monotonicity of $(\mathcal{F}_k)_{k \in \mathbb{N}}$. -/
theorem monotone_risfbfSigmaF : Monotone (risfbfSigmaF x₀ xPrev₀ ξ η) :=
  monotone_nat_of_le_succ fun k ↦
    (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k).trans (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k)

/-- Monotonicity of $(\mathcal{G}_k)_{k \in \mathbb{N}}$. -/
theorem monotone_risfbfSigmaG : Monotone (risfbfSigmaG x₀ xPrev₀ ξ η) :=
  monotone_nat_of_le_succ fun k ↦
    (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k).trans (risfbfSigmaF_le_G x₀ xPrev₀ ξ η (k + 1))

end SigmaAlgebras

section BundledFiltrations
variable {mΩ : MeasurableSpace Ω} {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k}

/-- Ambient measurability bound $\mathcal{F}_k \le m_\Omega$. -/
theorem risfbfSigmaF_le (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) :
    ∀ k : ℕ, risfbfSigmaF x₀ xPrev₀ ξ η k ≤ mΩ
  | 0 => (hx₀.prodMk hxPrev₀).comap_le
  | k + 1 => sup_le (sup_le (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k) (hξ k).comap_le) (hη k).comap_le

/-- Ambient measurability bound $\mathcal{G}_k \le m_\Omega$. -/
theorem risfbfSigmaG_le (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) (k : ℕ) :
    risfbfSigmaG x₀ xPrev₀ ξ η k ≤ mΩ :=
  sup_le (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k) (hξ k).comap_le

/-- Pre-sample filtration $(\mathcal{F}_k)_{k \in \mathbb{N}}$ bundled as a `Filtration ℕ mΩ`. -/
def risfbfFiltrationF (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) : Filtration ℕ mΩ where
  seq := risfbfSigmaF x₀ xPrev₀ ξ η
  mono' := monotone_risfbfSigmaF x₀ xPrev₀ ξ η
  le' := risfbfSigmaF_le hx₀ hxPrev₀ hξ hη

@[simp]
theorem risfbfFiltrationF_apply (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) (k : ℕ) :
    risfbfFiltrationF hx₀ hxPrev₀ hξ hη k = risfbfSigmaF x₀ xPrev₀ ξ η k := by rfl

/-- Mid-iteration filtration $(\mathcal{G}_k)_{k \in \mathbb{N}}$ bundled as a `Filtration ℕ mΩ`. -/
def risfbfFiltrationG (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) : Filtration ℕ mΩ where
  seq := risfbfSigmaG x₀ xPrev₀ ξ η
  mono' := monotone_risfbfSigmaG x₀ xPrev₀ ξ η
  le' := risfbfSigmaG_le hx₀ hxPrev₀ hξ hη

@[simp]
theorem risfbfFiltrationG_apply (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) (k : ℕ) :
    risfbfFiltrationG hx₀ hxPrev₀ hξ hη k = risfbfSigmaG x₀ xPrev₀ ξ η k := by rfl

end BundledFiltrations

private lemma measurable_mkPrimalDual {α : Type*} {mα : MeasurableSpace α}
    {fu : α → CollectivePrimalSpace d} {fmu flam : α → CollectiveDualSpace N m}
    (hu : Measurable fu) (hmu : Measurable fmu) (hlam : Measurable flam) :
    Measurable (fun a ↦ mkPrimalDual (fu a) (fmu a) (flam a)) := by
  let : MeasurableSpace α := mα
  simp only [mkPrimalDual_def]
  exact (WithLp.measurable_toLp 2 _).comp
    (hu.prodMk ((WithLp.measurable_toLp 2 _).comp (hmu.prodMk hlam)))

private lemma measurable_stochasticForwardOp_of {mSub : MeasurableSpace Ω}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
    {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d} {k : ℕ}
    (hfEst : Measurable (Function.uncurry (fEst k))) {z : Ω → PrimalDualSpace d m} {θ : Ω → Θ k}
    (hz : Measurable[mSub] z) (hθ : Measurable[mSub] θ) :
    Measurable[mSub] (fun ω ↦ stochasticForwardOp G W fEst k (z ω) (θ ω)) := by
  let : MeasurableSpace Ω := mSub
  have hu : Measurable (fun ω ↦ primalProj d m (z ω)) :=
    (primalProj d m).continuous.measurable.comp hz
  have hmu : Measurable (fun ω ↦ auxProj d m (z ω)) := (auxProj d m).continuous.measurable.comp hz
  have hlam : Measurable (fun ω ↦ dualProj d m (z ω)) :=
    (dualProj d m).continuous.measurable.comp hz
  exact measurable_mkPrimalDual
    ((hfEst.comp (hu.prodMk hθ)).add (G.blockCouplingMap.adjoint.continuous.measurable.comp hlam))
    ((tensorizedLaplacian W m).continuous.measurable.comp hlam)
    ((measurable_const.add
      ((tensorizedLaplacian W m).continuous.measurable.comp (hlam.sub hmu))).sub
      (G.blockCouplingMap.continuous.measurable.comp hu))

private lemma measurable_z_step {mSub : MeasurableSpace Ω} (c : ℝ)
    {x xPrev : Ω → PrimalDualSpace d m} (hx : Measurable[mSub] x)
    (hPrev : Measurable[mSub] xPrev) : Measurable[mSub] (fun ω ↦ x ω + c • (x ω - xPrev ω)) := by
  let : MeasurableSpace Ω := mSub; exact hx.add ((hx.sub hPrev).const_smul c)

private lemma measurable_y_step {mSub : MeasurableSpace Ω} {G : CoupledCompositeGame N d m}
    {s : AgentStepSizes N} (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    {z aVal : Ω → PrimalDualSpace d m} (hz : Measurable[mSub] z) (ha : Measurable[mSub] aVal) :
    Measurable[mSub] (fun ω ↦ warpedResolvent G s (z ω - invPrecondOp d m s (aVal ω))) := by
  let : MeasurableSpace Ω := mSub
  exact (continuous_warpedResolvent h1 hs).measurable.comp
    (hz.sub ((invPrecondOp d m s).continuous.measurable.comp ha))

private lemma measurable_r_step {mSub : MeasurableSpace Ω} (s : AgentStepSizes N)
    {y bVal aVal : Ω → PrimalDualSpace d m} (hy : Measurable[mSub] y)
    (hb : Measurable[mSub] bVal) (ha : Measurable[mSub] aVal) :
    Measurable[mSub] (fun ω ↦ y ω - invPrecondOp d m s (bVal ω - aVal ω)) := by
  let : MeasurableSpace Ω := mSub
  exact hy.sub ((invPrecondOp d m s).continuous.measurable.comp (hb.sub ha))

private lemma measurable_x_step {mSub : MeasurableSpace Ω} (ρk : ℝ)
    {z r : Ω → PrimalDualSpace d m} (hz : Measurable[mSub] z) (hr : Measurable[mSub] r) :
    Measurable[mSub] (fun ω ↦ (1 - ρk) • z ω + ρk • r ω) := by
  let : MeasurableSpace Ω := mSub; exact (hz.const_smul (1 - ρk)).add (hr.const_smul ρk)

section Adaptedness
variable {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ) {s : AgentStepSizes N}
  {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d} (α ρ : ℕ → ℝ)
  (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k)

private lemma measurable_risfbfStatePair (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) :
    ∀ k : ℕ, Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k) ∧
      Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k)
  | 0 =>
      have h0 : Measurable[risfbfSigmaF x₀ xPrev₀ ξ η 0] (fun ω ↦ (x₀ ω, xPrev₀ ω)) :=
        comap_measurable _
      ⟨Measurable.comp measurable_fst h0, Measurable.comp measurable_snd h0⟩
  | k + 1 => by
      obtain ⟨hX, hPrev⟩ := measurable_risfbfStatePair h1 hs hfEst k
      have hZG := (measurable_z_step (α k) hX hPrev).mono (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) le_rfl
      have hξG : Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] (ξ k) :=
        (comap_measurable (ξ k)).mono le_sup_right le_rfl
      have hAG := measurable_stochasticForwardOp_of G W (hfEst k) hZG hξG
      have hYG := measurable_y_step h1 hs hZG hAG
      have hYF1 := hYG.mono (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl
      have hAF1 := hAG.mono (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl
      have hZF1 := hZG.mono (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl
      have hηF1 : Measurable[risfbfSigmaF x₀ xPrev₀ ξ η (k + 1)] (η k) :=
        (comap_measurable (η k)).mono le_sup_right le_rfl
      have hBF1 := measurable_stochasticForwardOp_of G W (hfEst k) hYF1 hηF1
      exact ⟨measurable_x_step (ρ k) hZF1 (measurable_r_step s hYF1 hBF1 hAF1),
        hX.mono ((risfbfSigmaF_le_G x₀ xPrev₀ ξ η k).trans
          (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k)) le_rfl⟩

/-- $\mathcal{F}_k$-measurability of $X_k$. -/
theorem measurable_risfbfX (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  (measurable_risfbfStatePair W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).1

/-- $\mathcal{F}_k$-measurability of $X_{k-1}$. -/
theorem measurable_risfbfPrev (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  (measurable_risfbfStatePair W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).2

/-- $\mathcal{F}_k$-measurability of the inertial extrapolate $Z_k$. -/
theorem measurable_risfbfZ (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  measurable_z_step (α k) (measurable_risfbfX W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    (measurable_risfbfPrev W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)

/-- $\mathcal{G}_k$-measurability of $\mathcal{A}_k = \hat{V}_k(Z_k, \xi_k)$. -/
theorem measurable_risfbfA (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  measurable_stochasticForwardOp_of G W (hfEst k)
    ((measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
      (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) le_rfl)
    ((comap_measurable (ξ k)).mono le_sup_right le_rfl)

/-- $\mathcal{G}_k$-measurability of the midpoint iterate $Y_k$. -/
theorem measurable_risfbfY (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  measurable_y_step h1 hs ((measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
    (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) le_rfl)
    (measurable_risfbfA W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)

/-- $\mathcal{F}_{k+1}$-measurability of $\mathcal{B}_k = \hat{V}_k(Y_k, \eta_k)$. -/
theorem measurable_risfbfB (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η (k + 1)] (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  measurable_stochasticForwardOp_of G W (hfEst k)
    ((measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
      (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl)
    ((comap_measurable (η k)).mono le_sup_right le_rfl)

/-- $\mathcal{F}_{k+1}$-measurability of $R_k$. -/
theorem measurable_risfbfR (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    (hfEst : ∀ k, Measurable (Function.uncurry (fEst k))) (k : ℕ) :
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η (k + 1)] (risfbfR G W s fEst α ρ x₀ xPrev₀ ξ η k) :=
  measurable_r_step s ((measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
      (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl)
    (measurable_risfbfB W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    ((measurable_risfbfA W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
      (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl)

end Adaptedness

end Filtrations

/-! ### Standing Assumption 7, $L^2$ propagation, and i.i.d. mini-batch verification -/

section VarianceAndMiniBatch

section SA7Defs
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]

/-- **Standing Assumption 7**: joint measurability of the initial states, sample streams, and
stochastic oracle together with conditional unbiasedness and $\sigma^2 / S_k$ conditional
second-moment bounds for both sample stages $\xi_k \mid \mathcal{F}_k$ and
$\eta_k \mid \mathcal{G}_k$. -/
def IsStandingAssumption7 (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
    (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (S : ℕ → ℕ)
    (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (P : Measure Ω) (σ : ℝ) :
    Prop :=
  0 < σ ∧ Measurable x₀ ∧ Measurable xPrev₀ ∧ (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (η k)) ∧
  (∀ k, Measurable (Function.uncurry (fEst k))) ∧
  (∀ (k : ℕ) (x : Ω → PrimalDualSpace d m),
    Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] x → MemLp x 2 P →
      MemLp (fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω)) 2 P ∧
      P[fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω) | risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖stochasticError G W fEst k (x ω) (ξ k ω)‖ ^ 2 |
        risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ)) ∧
  (∀ (k : ℕ) (y : Ω → PrimalDualSpace d m),
    Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] y → MemLp y 2 P →
      MemLp (fun ω ↦ stochasticError G W fEst k (y ω) (η k ω)) 2 P ∧
      P[fun ω ↦ stochasticError G W fEst k (y ω) (η k ω) | risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖stochasticError G W fEst k (y ω) (η k ω)‖ ^ 2 |
        risfbfSigmaG x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ))

/-- Definitional unfolding of `IsStandingAssumption7`. -/
theorem isStandingAssumption7_def (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ)
    (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (S : ℕ → ℕ)
    (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (P : Measure Ω) (σ : ℝ) :
    IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ =
      (0 < σ ∧ Measurable x₀ ∧ Measurable xPrev₀ ∧
      (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (η k)) ∧
      (∀ k, Measurable (Function.uncurry (fEst k))) ∧
      (∀ (k : ℕ) (x : Ω → PrimalDualSpace d m),
        Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] x → MemLp x 2 P →
          MemLp (fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω)) 2 P ∧
          P[fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω) |
            risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
          P[fun ω ↦ ‖stochasticError G W fEst k (x ω) (ξ k ω)‖ ^ 2 |
            risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ)) ∧
      (∀ (k : ℕ) (y : Ω → PrimalDualSpace d m),
        Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] y → MemLp y 2 P →
          MemLp (fun ω ↦ stochasticError G W fEst k (y ω) (η k ω)) 2 P ∧
          P[fun ω ↦ stochasticError G W fEst k (y ω) (η k ω) |
            risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
          P[fun ω ↦ ‖stochasticError G W fEst k (y ω) (η k ω)‖ ^ 2 |
            risfbfSigmaG x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ))) := by rfl

@[simp]
theorem isStandingAssumption7_iff {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ}
    {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d} {S : ℕ → ℕ}
    {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k} {P : Measure Ω} {σ : ℝ} :
    IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ ↔
      0 < σ ∧ Measurable x₀ ∧ Measurable xPrev₀ ∧
      (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (η k)) ∧
      (∀ k, Measurable (Function.uncurry (fEst k))) ∧
      (∀ (k : ℕ) (x : Ω → PrimalDualSpace d m),
        Measurable[risfbfSigmaF x₀ xPrev₀ ξ η k] x → MemLp x 2 P →
          MemLp (fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω)) 2 P ∧
          P[fun ω ↦ stochasticError G W fEst k (x ω) (ξ k ω) |
            risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
          P[fun ω ↦ ‖stochasticError G W fEst k (x ω) (ξ k ω)‖ ^ 2 |
            risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ)) ∧
      (∀ (k : ℕ) (y : Ω → PrimalDualSpace d m),
        Measurable[risfbfSigmaG x₀ xPrev₀ ξ η k] y → MemLp y 2 P →
          MemLp (fun ω ↦ stochasticError G W fEst k (y ω) (η k ω)) 2 P ∧
          P[fun ω ↦ stochasticError G W fEst k (y ω) (η k ω) |
            risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P] 0 ∧
          P[fun ω ↦ ‖stochasticError G W fEst k (y ω) (η k ω)‖ ^ 2 |
            risfbfSigmaG x₀ xPrev₀ ξ η k] ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ)) := by rfl

/-- Noise-free oracle specialization: when $\hat{F}_k(\mathbf{u}, \theta) = F(\mathbf{u})$
identically, `IsStandingAssumption7` holds for every $\sigma > 0$ under Standing Assumption 4 and
measurability of $x_0, x_{\mathrm{prev},0}, \xi, \eta$. -/
theorem isStandingAssumption7_deterministic {G : CoupledCompositeGame N d m}
    (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ) (S : ℕ → ℕ)
    {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k} (P : Measure Ω) {σ : ℝ}
    (hσ : 0 < σ) (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) :
    IsStandingAssumption7 G W (fun _ u _ ↦ G.pseudogradient u) S x₀ xPrev₀ ξ η P σ := by
  have herr : ∀ (k : ℕ) (x : PrimalDualSpace d m) (θ : Θ k),
      stochasticError G W (fun _ u _ ↦ G.pseudogradient u) k x θ = 0 := fun k x θ ↦ by
    rw [stochasticError_eq_mkPrimalDual, sub_self, mkPrimalDual_zero]
  refine ⟨hσ, hx₀, hxPrev₀, hξ, hη, fun _ ↦ h4.continuous.measurable.comp measurable_fst,
    fun k _ _ _ ↦ ?_, fun k _ _ _ ↦ ?_⟩ <;>
  · simp only [herr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine ⟨MemLp.zero, ?_, ?_⟩
    · simp only [Pi.zero_def.symm, condExp_zero]; rfl
    · simp only [Pi.zero_def.symm, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg σ) (Nat.cast_nonneg (S k))

end SA7Defs

private lemma memLp_mkPrimalDual {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {fu : Ω → CollectivePrimalSpace d}
    {fmu flam : Ω → CollectiveDualSpace N m} (hu : MemLp fu 2 P) (hmu : MemLp fmu 2 P)
    (hlam : MemLp flam 2 P) : MemLp (fun ω ↦ mkPrimalDual (fu ω) (fmu ω) (flam ω)) 2 P := by
  let eDual := WithLp.prodContinuousLinearEquiv 2 ℝ
    (CollectiveDualSpace N m) (CollectiveDualSpace N m)
  let eAll := WithLp.prodContinuousLinearEquiv 2 ℝ (CollectivePrimalSpace d)
    (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))
  have hcont : Continuous (fun p : CollectivePrimalSpace d ×
      (CollectiveDualSpace N m × CollectiveDualSpace N m) ↦ mkPrimalDual p.1 p.2.1 p.2.2) := by
    simp only [mkPrimalDual_def]
    exact eAll.symm.continuous.comp
      (continuous_fst.prodMk (eDual.symm.continuous.comp continuous_snd))
  have haesm : AEStronglyMeasurable (fun ω ↦ mkPrimalDual (fu ω) (fmu ω) (flam ω)) P :=
    hcont.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk (hmu.aestronglyMeasurable.prodMk hlam.aestronglyMeasurable))
  rw [memLp_two_iff_integrable_sq_norm haesm,
    show (fun ω ↦ ‖mkPrimalDual (fu ω) (fmu ω) (flam ω)‖ ^ 2) =
      fun ω ↦ ‖fu ω‖ ^ 2 + ‖fmu ω‖ ^ 2 + ‖flam ω‖ ^ 2 by ext ω; simp [norm_sq_primalDualSpace]]
  exact ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).add
    ((memLp_two_iff_integrable_sq_norm hmu.aestronglyMeasurable).mp hmu) |>.add
    ((memLp_two_iff_integrable_sq_norm hlam.aestronglyMeasurable).mp hlam)

private lemma memLp_comp_distributedForwardOp {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0}
    (h4 : G.IsStandingAssumption4 ℓ) {f : Ω → PrimalDualSpace d m} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ distributedForwardOp G W (f ω)) 2 P := by
  have hu := (primalProj d m).comp_memLp' hf
  have hmu := (auxProj d m).comp_memLp' hf
  have hlam := (dualProj d m).comp_memLp' hf
  have hlip := (CoupledCompositeGame.isStandingAssumption4_iff.mp h4).2
  have hF : MemLp (fun ω ↦ G.pseudogradient (primalProj d m (f ω))) 2 P :=
    ((memLp_const ‖G.pseudogradient 0‖).add (hu.norm.const_mul (ℓ : ℝ))).mono'
      (hlip.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        change ‖G.pseudogradient (primalProj d m (f ω))‖ ≤
          ‖G.pseudogradient 0‖ + (ℓ : ℝ) * ‖primalProj d m (f ω)‖
        have hd := hlip.dist_le_mul (primalProj d m (f ω)) 0
        simp only [dist_eq_norm, sub_zero] at hd
        have htri := norm_le_insert' (G.pseudogradient (primalProj d m (f ω))) (G.pseudogradient 0)
        linarith)
  simpa [distributedForwardOp_def] using memLp_mkPrimalDual
    (hF.add (G.blockCouplingMap.adjoint.comp_memLp' hlam))
    ((tensorizedLaplacian W m).comp_memLp' hlam)
    (((memLp_const G.stackedCouplingRhs).add
      ((tensorizedLaplacian W m).comp_memLp' (hlam.sub hmu))).sub
      (G.blockCouplingMap.comp_memLp' hu))

private lemma memLp_comp_warpedResolvent {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive)
    {f : Ω → PrimalDualSpace d m} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ warpedResolvent G s (f ω)) 2 P := by
  obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_precondOp (d := d) (m := m) hs
  have hsqrt : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  let c := Real.sqrt lMax / Real.sqrt lMin
  exact ((memLp_const ‖warpedResolvent G s 0‖).add (hf.norm.const_mul c)).mono'
    ((continuous_warpedResolvent h1 hs).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      change ‖warpedResolvent G s (f ω)‖ ≤ ‖warpedResolvent G s 0‖ + c * ‖f ω‖
      have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM
        (warpedResolvent G s (f ω) - warpedResolvent G s 0)
      have hnonexp := metricNorm_warpedResolvent_sub_le h1 hs (f ω) 0
      rw [sub_zero] at hnonexp
      have hupp := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM (f ω)
      have hsub : ‖warpedResolvent G s (f ω) - warpedResolvent G s 0‖ ≤ c * ‖f ω‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt, mul_comm]; linarith
      have htri := norm_le_insert' (warpedResolvent G s (f ω)) (warpedResolvent G s 0)
      linarith)

private lemma memLp_stochasticForwardOp_of {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Θ : ℕ → Type*}
    {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ}
    {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d}
    {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ) {k : ℕ}
    {z : Ω → PrimalDualSpace d m} {θ : Ω → Θ k} (hz : MemLp z 2 P)
    (herr : MemLp (fun ω ↦ stochasticError G W fEst k (z ω) (θ ω)) 2 P) :
    MemLp (fun ω ↦ stochasticForwardOp G W fEst k (z ω) (θ ω)) 2 P := by
  have heq : (fun ω ↦ stochasticForwardOp G W fEst k (z ω) (θ ω)) =
      fun ω ↦ distributedForwardOp G W (z ω) + stochasticError G W fEst k (z ω) (θ ω) := by
    ext ω; simp [stochasticError_def]
  exact heq ▸ (memLp_comp_distributedForwardOp W h4 hz).add herr

section L2Propagation
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
  {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
  {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d}
  (α ρ : ℕ → ℝ) {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k}

private lemma memLp_risfbfStatePair {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) :
    ∀ k : ℕ, MemLp (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P ∧
      MemLp (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P
  | 0 => ⟨hx₀_lp, hxPrev₀_lp⟩
  | k + 1 => by
      obtain ⟨hX, hPrev⟩ := memLp_risfbfStatePair h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
      have hfEst := h7.2.2.2.2.2.1
      have hZ : MemLp (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
        hX.add ((hX.sub hPrev).const_smul (α k))
      have hA : MemLp (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
        memLp_stochasticForwardOp_of h4 hZ
          (h7.2.2.2.2.2.2.1 k _ (measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k) hZ).1
      have hY : MemLp (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
        memLp_comp_warpedResolvent h1 hs (hZ.sub ((invPrecondOp d m s).comp_memLp' hA))
      have hB : MemLp (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
        memLp_stochasticForwardOp_of h4 hY
          (h7.2.2.2.2.2.2.2 k _ (measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k) hY).1
      exact ⟨(hZ.const_smul (1 - ρ k)).add
        ((hY.sub ((invPrecondOp d m s).comp_memLp' (hB.sub hA))).const_smul (ρ k)), hX⟩

/-- $L^2(P)$ propagation for the primary iterate $X_k$. -/
theorem memLp_risfbfX {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
  (memLp_risfbfStatePair α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).1

/-- $L^2(P)$ propagation for the lagged iterate $X_{k-1}$. -/
theorem memLp_risfbfPrev {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
  (memLp_risfbfStatePair α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).2

/-- $L^2(P)$ propagation for the inertial extrapolate $Z_k$. -/
theorem memLp_risfbfZ {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
  (memLp_risfbfX α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).add
    (((memLp_risfbfX α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).sub
      (memLp_risfbfPrev α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).const_smul (α k))

/-- $L^2(P)$ propagation for the midpoint iterate $Y_k$. -/
theorem memLp_risfbfY {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P := by
  have hZ := memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have hA : MemLp (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k) 2 P :=
    memLp_stochasticForwardOp_of h4 hZ
      (h7.2.2.2.2.2.2.1 k _ (measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs h7.2.2.2.2.2.1 k) hZ).1
  exact memLp_comp_warpedResolvent h1 hs (hZ.sub ((invPrecondOp d m s).comp_memLp' hA))

end L2Propagation

private lemma measurable_uncurry_miniBatchPseudogradient {N : ℕ} {d : Fin N → ℕ}
    {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i}
    (hgrad_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradHat i))) (S : ℕ → ℕ) (k : ℕ) :
    Measurable (Function.uncurry (miniBatchPseudogradient gradHat S k)) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    (Finset.measurable_sum Finset.univ fun t _ ↦
      (hgrad_meas i).comp (measurable_fst.prodMk
        ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd)))).const_smul
      (1 / (S k : ℝ)))

section MiniBatchHelpers
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {μ : ∀ i : Fin N, Measure (Ξ i)} {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ}
  {gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i}
  {S : ℕ → ℕ} {k : ℕ} {σ_agent : Fin N → ℝ} {σ : ℝ}

private lemma miniBatch_agent_var_le {u : CollectivePrimalSpace d} {i : Fin N}
    (hSk_pos : 0 < (S k : ℝ)) (hgrad_meas : Measurable (Function.uncurry (gradHat i)))
    (hgrad_var : ∫ z, ‖gradHat i u z - G.pseudogradient u i‖ ^ 2 ∂(μ i) ≤ σ_agent i ^ 2)
    {ζi : Ω → Fin (S k) → Ξ i} (hζ_meas : ∀ t : Fin (S k), Measurable (fun ω ↦ ζi ω t))
    (hζ_map : ∀ t : Fin (S k), P.map (fun ω ↦ ζi ω t) = μ i)
    (hζ_iid : iIndepFun (fun t : Fin (S k) ↦ fun ω ↦ ζi ω t) P)
    (hd_lp : ∀ t : Fin (S k), MemLp (fun ω ↦ gradHat i u (ζi ω t) - G.pseudogradient u i) 2 P)
    (hd_zero : ∀ t : Fin (S k), ∫ ω, (gradHat i u (ζi ω t) - G.pseudogradient u i) ∂P = 0) :
    ∫ ω, ‖(1 / (S k : ℝ)) • ∑ t : Fin (S k),
        (gradHat i u (ζi ω t) - G.pseudogradient u i)‖ ^ 2 ∂P ≤
      σ_agent i ^ 2 / (S k : ℝ) := by
  let dFun (t : Fin (S k)) (ω : Ω) : AgentSpace d i := gradHat i u (ζi ω t) - G.pseudogradient u i
  have hnorm_i : ∀ ω : Ω, ‖(1 / (S k : ℝ)) • ∑ t : Fin (S k), dFun t ω‖ ^ 2 =
      (1 / (S k : ℝ)) ^ 2 * ∑ r : Fin (d i), ∑ t₁ : Fin (S k), ∑ t₂ : Fin (S k),
        dFun t₁ ω r * dFun t₂ ω r := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; simp only [WithLp.ofLp_sum, Finset.sum_apply, sq]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  let cProj (r : Fin (d i)) : AgentSpace d i →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) r
  have hcoord_lp : ∀ (t : Fin (S k)) (r : Fin (d i)), MemLp (fun ω ↦ dFun t ω r) 2 P :=
    fun t r ↦ (cProj r).comp_memLp' (hd_lp t)
  have hmul_int : ∀ (r : Fin (d i)) (t₁ t₂ : Fin (S k)),
      Integrable (fun ω ↦ dFun t₁ ω r * dFun t₂ ω r) P :=
    fun r t₁ t₂ ↦ (hcoord_lp t₁ r).integrable_mul (hcoord_lp t₂ r)
  have hoff : ∀ (r : Fin (d i)) {t₁ t₂ : Fin (S k)}, t₁ ≠ t₂ →
      ∫ ω, dFun t₁ ω r * dFun t₂ ω r ∂P = 0 := fun r {t₁ t₂} hne ↦ by
    let φ : Ξ i → ℝ := fun z ↦ cProj r (gradHat i u z - G.pseudogradient u i)
    have hφ : Measurable φ := (cProj r).continuous.measurable.comp
      ((hgrad_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const)
    have hind : IndepFun (fun ω ↦ dFun t₁ ω r) (fun ω ↦ dFun t₂ ω r) P :=
      (hζ_iid.indepFun hne).comp hφ hφ
    rw [hind.integral_fun_mul_eq_mul_integral
      (hcoord_lp t₁ r).aestronglyMeasurable (hcoord_lp t₂ r).aestronglyMeasurable]
    have hz1 : ∫ ω, dFun t₁ ω r ∂P = 0 := by
      have hc := (cProj r).integral_comp_comm ((hd_lp t₁).integrable one_le_two)
      rw [hd_zero t₁, map_zero] at hc; exact hc
    rw [hz1, zero_mul]
  change ∫ ω, ‖(1 / (S k : ℝ)) • ∑ t : Fin (S k), dFun t ω‖ ^ 2 ∂P ≤ σ_agent i ^ 2 / (S k : ℝ)
  simp_rw [hnorm_i]; rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun t₁ _ ↦
      integrable_finsetSum Finset.univ fun t₂ _ ↦ hmul_int r t₁ t₂]
  have hdiag : (∑ r : Fin (d i), ∫ ω, ∑ t₁ : Fin (S k), ∑ t₂ : Fin (S k),
        dFun t₁ ω r * dFun t₂ ω r ∂P) = ∑ t : Fin (S k), ∫ ω, ‖dFun t ω‖ ^ 2 ∂P := by
    have hstep : ∀ r : Fin (d i), (∫ ω, ∑ t₁ : Fin (S k), ∑ t₂ : Fin (S k),
        dFun t₁ ω r * dFun t₂ ω r ∂P) = ∑ t : Fin (S k), ∫ ω, (dFun t ω r) ^ 2 ∂P := fun r ↦ by
      rw [integral_finsetSum Finset.univ fun t₁ _ ↦
        integrable_finsetSum Finset.univ fun t₂ _ ↦ hmul_int r t₁ t₂]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun t₂ _ ↦ hmul_int r t₁ t₂, Finset.sum_eq_single t₁]
      · simp only [sq]
      · exact fun _ _ ht₂ ↦ hoff r ht₂.symm
      · exact fun ht₁ ↦ False.elim (ht₁ (Finset.mem_univ t₁))
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← integral_finsetSum Finset.univ fun r _ ↦ by simpa [sq] using hmul_int r t t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hdiag]
  have ht_le : ∀ t : Fin (S k), ∫ ω, ‖dFun t ω‖ ^ 2 ∂P ≤ σ_agent i ^ 2 := fun t ↦ by
    have hg_meas : Measurable (fun z ↦ ‖gradHat i u z - G.pseudogradient u i‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp
        ((hgrad_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const)
    rw [show (fun ω ↦ ‖dFun t ω‖ ^ 2) = fun ω ↦ ‖gradHat i u (ζi ω t) - G.pseudogradient u i‖ ^ 2
        by rfl, ← integral_map (hζ_meas t).aemeasurable hg_meas.aestronglyMeasurable, hζ_map t]
    exact hgrad_var
  have hsum_le : (∑ t : Fin (S k), ∫ ω, ‖dFun t ω‖ ^ 2 ∂P) ≤ (S k : ℝ) * σ_agent i ^ 2 :=
    (Finset.sum_le_sum fun t _ ↦ ht_le t).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hSk_pos.ne'])

private lemma miniBatch_fixed_moments (hSk : 1 ≤ S k)
    (hσ_sum : (∑ i : Fin N, σ_agent i ^ 2) ≤ σ ^ 2)
    (hgrad_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradHat i)))
    (hgrad_lp : ∀ (i : Fin N) (u : CollectivePrimalSpace d), MemLp (fun z ↦ gradHat i u z) 2 (μ i))
    (hgrad_unbiased : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, gradHat i u z ∂(μ i) = G.pseudogradient u i)
    (hgrad_var : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, ‖gradHat i u z - G.pseudogradient u i‖ ^ 2 ∂(μ i) ≤ σ_agent i ^ 2)
    {ζ : Ω → ∀ i : Fin N, Fin (S k) → Ξ i}
    (hζ_meas : ∀ (i : Fin N) (t : Fin (S k)), Measurable (fun ω ↦ ζ ω i t))
    (hζ_map : ∀ (i : Fin N) (t : Fin (S k)), P.map (fun ω ↦ ζ ω i t) = μ i)
    (hζ_iid : ∀ i : Fin N, iIndepFun (fun t : Fin (S k) ↦ fun ω ↦ ζ ω i t) P)
    (xVal : PrimalDualSpace d m) :
    let errFun := fun ω ↦ stochasticError G W (miniBatchPseudogradient gradHat S) k xVal (ζ ω)
    MemLp errFun 2 P ∧ (∫ ω, errFun ω ∂P = 0) ∧ (∫ ω, ‖errFun ω‖ ^ 2 ∂P ≤ σ ^ 2 / (S k : ℝ)) := by
  intro errFun; set u := primalProj d m xVal
  have hSk_pos : 0 < (S k : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hSk))
  let dFun (i : Fin N) (t : Fin (S k)) (ω : Ω) : AgentSpace d i :=
    gradHat i u (ζ ω i t) - G.pseudogradient u i
  have hg0_meas : ∀ i : Fin N, Measurable (fun z ↦ gradHat i u z) :=
    fun i ↦ (hgrad_meas i).comp (measurable_const.prodMk measurable_id)
  have hg_lp : ∀ (i : Fin N) (t : Fin (S k)), MemLp (fun ω ↦ gradHat i u (ζ ω i t)) 2 P :=
    fun i t ↦ (memLp_map_measure_iff (hg0_meas i).aestronglyMeasurable
      (hζ_meas i t).aemeasurable).mp ((hζ_map i t).symm ▸ hgrad_lp i u)
  have hd_lp : ∀ (i : Fin N) (t : Fin (S k)), MemLp (dFun i t) 2 P :=
    fun i t ↦ (hg_lp i t).sub (memLp_const (G.pseudogradient u i))
  have hd_zero : ∀ (i : Fin N) (t : Fin (S k)), ∫ ω, dFun i t ω ∂P = 0 := fun i t ↦ by
    rw [integral_sub ((hg_lp i t).integrable one_le_two) (integrable_const _),
      ← integral_map (hζ_meas i t).aemeasurable (hg0_meas i).aestronglyMeasurable,
      hζ_map i t, hgrad_unbiased i u, integral_const, probReal_univ, one_smul, sub_self]
  have herr_coord : ∀ (ω : Ω) (i : Fin N),
      primalProj d m (errFun ω) i = (1 / (S k : ℝ)) • ∑ t : Fin (S k), dFun i t ω := fun ω i ↦ by
    simp only [errFun, stochasticError_eq_mkPrimalDual, primalProj_mkPrimalDual, PiLp.sub_apply,
      miniBatchPseudogradient_apply, dFun, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_sub, smul_smul, one_div_mul_cancel hSk_pos.ne', one_smul]
  have herr_i_lp : ∀ i : Fin N, MemLp (fun ω ↦ primalProj d m (errFun ω) i) 2 P := fun i ↦ by
    have hsum : MemLp (∑ t : Fin (S k), dFun i t) 2 P :=
      Finset.sum_induction (dFun i) (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb)
        MemLp.zero (fun t _ ↦ hd_lp i t)
    exact (show (fun ω ↦ primalProj d m (errFun ω) i) = (1 / (S k : ℝ)) • ∑ t : Fin (S k), dFun i t
      by ext ω r; simp [herr_coord]) ▸ hsum.const_smul (1 / (S k : ℝ))
  have herr_meas : Measurable errFun := by
    have hp : Measurable (fun ω ↦ miniBatchPseudogradient gradHat S k u (ζ ω) -
        G.pseudogradient u) :=
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
        (Finset.measurable_sum Finset.univ fun t _ ↦
          (hgrad_meas i).comp (measurable_const.prodMk (hζ_meas i t))).const_smul
          (1 / (S k : ℝ)))).sub measurable_const
    simpa [errFun, stochasticError_eq_mkPrimalDual] using
      measurable_mkPrimalDual hp measurable_const measurable_const
  have herr_norm_sq : ∀ ω : Ω, ‖errFun ω‖ ^ 2 =
      ∑ i : Fin N, ‖primalProj d m (errFun ω) i‖ ^ 2 := fun ω ↦ by
    rw [norm_stochasticError, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [errFun, stochasticError_eq_mkPrimalDual]
  have herr_lp : MemLp errFun 2 P := by
    rw [memLp_two_iff_integrable_sq_norm herr_meas.aestronglyMeasurable]; simp_rw [herr_norm_sq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq_norm (herr_i_lp i).aestronglyMeasurable).mp (herr_i_lp i)
  have herr_int_zero : ∫ ω, errFun ω ∂P = 0 := by
    have hint : Integrable errFun P := herr_lp.integrable one_le_two
    apply primalDualSpace_ext
    · rw [map_zero]; ext i r
      have hproj : ((PiLp.proj (𝕜 := ℝ) 2 (AgentSpace d) i).comp (primalProj d m))
          (∫ ω, errFun ω ∂P) = 0 := by
        rw [← ContinuousLinearMap.integral_comp_comm _ hint]
        simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, herr_coord, integral_smul]
        rw [integral_finsetSum Finset.univ fun t _ ↦ (hd_lp i t).integrable one_le_two]
        simp [hd_zero]
      exact congrArg (fun v : AgentSpace d i ↦ v r) hproj
    · rw [← (auxProj d m).integral_comp_comm hint]; simp [errFun, stochasticError_eq_mkPrimalDual]
    · rw [← (dualProj d m).integral_comp_comm hint]; simp [errFun, stochasticError_eq_mkPrimalDual]
  refine ⟨herr_lp, herr_int_zero, ?_⟩
  simp_rw [herr_norm_sq]; rw [integral_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (herr_i_lp i).aestronglyMeasurable).mp (herr_i_lp i)]
  have hvar_sum : (∑ i : Fin N, ∫ ω, ‖primalProj d m (errFun ω) i‖ ^ 2 ∂P) ≤
      ∑ i : Fin N, σ_agent i ^ 2 / (S k : ℝ) := Finset.sum_le_sum fun i _ ↦ by
    simp_rw [fun ω ↦ herr_coord ω i]
    exact miniBatch_agent_var_le hSk_pos (hgrad_meas i) (hgrad_var i u)
      (hζ_meas i) (hζ_map i) (hζ_iid i) (hd_lp i) (hd_zero i)
  exact hvar_sum.trans ((Finset.sum_div _ _ _).symm.trans_le
    (div_le_div_of_nonneg_right hσ_sum hSk_pos.le))

end MiniBatchHelpers

private lemma miniBatch_cond_step {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mSub mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i : Fin N, Measure (Ξ i)}
    {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0}
    {gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i}
    {S : ℕ → ℕ} {k : ℕ} {σ_agent : Fin N → ℝ} {σ : ℝ}
    (h4 : G.IsStandingAssumption4 ℓ) (hSk : 1 ≤ S k)
    (hσ_sum : (∑ i : Fin N, σ_agent i ^ 2) ≤ σ ^ 2)
    (hgrad_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradHat i)))
    (hgrad_lp : ∀ (i : Fin N) (u : CollectivePrimalSpace d), MemLp (fun z ↦ gradHat i u z) 2 (μ i))
    (hgrad_unbiased : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, gradHat i u z ∂(μ i) = G.pseudogradient u i)
    (hgrad_var : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, ‖gradHat i u z - G.pseudogradient u i‖ ^ 2 ∂(μ i) ≤ σ_agent i ^ 2)
    (hmSub : mSub ≤ mΩ) {ζ : Ω → ∀ i : Fin N, Fin (S k) → Ξ i}
    (hζ_meas : ∀ (i : Fin N) (t : Fin (S k)), Measurable (fun ω ↦ ζ ω i t))
    (hζ_map : ∀ (i : Fin N) (t : Fin (S k)), P.map (fun ω ↦ ζ ω i t) = μ i)
    (hζ_iid : ∀ i : Fin N, iIndepFun (fun t : Fin (S k) ↦ fun ω ↦ ζ ω i t) P)
    (hζ_indep : Indep (MeasurableSpace.comap ζ inferInstance) mSub P)
    {x : Ω → PrimalDualSpace d m} (hx_meas : Measurable[mSub] x) :
    MemLp (fun ω ↦ stochasticError G W (miniBatchPseudogradient gradHat S) k (x ω) (ζ ω)) 2 P ∧
    P[fun ω ↦ stochasticError G W (miniBatchPseudogradient gradHat S) k (x ω) (ζ ω) | mSub] =ᵐ[P]
      0 ∧
    P[fun ω ↦ ‖stochasticError G W (miniBatchPseudogradient gradHat S) k (x ω) (ζ ω)‖ ^ 2 | mSub]
      ≤ᵐ[P] fun _ ↦ σ ^ 2 / (S k : ℝ) := by
  have hζ : Measurable ζ := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ hζ_meas i t
  have hx : Measurable x := hx_meas.mono hmSub le_rfl
  let errPair : PrimalDualSpace d m × (∀ i : Fin N, Fin (S k) → Ξ i) → PrimalDualSpace d m :=
    fun p ↦ stochasticError G W (miniBatchPseudogradient gradHat S) k p.1 p.2
  have herrPair_meas : Measurable errPair := by
    have hu : Measurable (fun p : PrimalDualSpace d m × (∀ i : Fin N, Fin (S k) → Ξ i) ↦
        primalProj d m p.1) := (primalProj d m).continuous.measurable.comp measurable_fst
    have hp : Measurable (fun p : PrimalDualSpace d m × (∀ i : Fin N, Fin (S k) → Ξ i) ↦
        miniBatchPseudogradient gradHat S k (primalProj d m p.1) p.2 -
          G.pseudogradient (primalProj d m p.1)) :=
      ((measurable_uncurry_miniBatchPseudogradient hgrad_meas S k).comp
        (hu.prodMk measurable_snd)).sub (h4.continuous.measurable.comp hu)
    simpa [errPair, stochasticError_eq_mkPrimalDual] using
      measurable_mkPrimalDual hp measurable_const measurable_const
  let sqPair : PrimalDualSpace d m × (∀ i : Fin N, Fin (S k) → Ξ i) → ℝ := fun p ↦ ‖errPair p‖ ^ 2
  have hsqPair_meas : Measurable sqPair := (continuous_norm.pow 2).measurable.comp herrPair_meas
  have herrSlice : ∀ xVal, Measurable (fun y ↦ errPair (xVal, y)) :=
    fun _ ↦ herrPair_meas.comp (measurable_const.prodMk measurable_id)
  have hsqSlice : ∀ xVal, Measurable (fun y ↦ sqPair (xVal, y)) :=
    fun _ ↦ hsqPair_meas.comp (measurable_const.prodMk measurable_id)
  have hfixed := miniBatch_fixed_moments (G := G) (W := W) hSk hσ_sum hgrad_meas hgrad_lp
    hgrad_unbiased hgrad_var hζ_meas hζ_map hζ_iid
  have hprod : P.map (fun ω ↦ (x ω, ζ ω)) = (P.map x).prod (P.map ζ) := by
    simpa using TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      hmSub hx_meas hζ hζ_indep MeasurableSet.univ
  have : IsProbabilityMeasure (P.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map ζ) :=
    (Measure.isProbabilityMeasure_map_iff hζ.aemeasurable).mpr inferInstance
  have hsq_int_prod : Integrable sqPair ((P.map x).prod (P.map ζ)) := by
    rw [integrable_prod_iff hsqPair_meas.stronglyMeasurable.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun xVal ↦ ?_, ?_⟩
    · rw [integrable_map_measure (hsqSlice xVal).aestronglyMeasurable hζ.aemeasurable]
      exact (memLp_two_iff_integrable_sq_norm
        (hfixed xVal).1.aestronglyMeasurable).mp (hfixed xVal).1
    · refine (integrable_const (σ ^ 2 / (S k : ℝ))).mono'
        hsqPair_meas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun xVal ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [show ∀ y, ‖sqPair (xVal, y)‖ = sqPair (xVal, y) from
        fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
      rw [integral_map hζ.aemeasurable (hsqSlice xVal).aestronglyMeasurable]
      exact (hfixed xVal).2.2
  have hsq_int : Integrable (fun ω ↦ sqPair (x ω, ζ ω)) P :=
    (integrable_map_measure hsqPair_meas.aestronglyMeasurable (hx.prodMk hζ).aemeasurable).mp
      (hprod.symm ▸ hsq_int_prod)
  have herr_lp : MemLp (fun ω ↦ errPair (x ω, ζ ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (herrPair_meas.comp (hx.prodMk hζ)).aestronglyMeasurable).mpr hsq_int
  have hce1 := (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmSub hx_meas hζ hζ_indep herrPair_meas.stronglyMeasurable
    (herr_lp.integrable one_le_two)).trans (Filter.Eventually.of_forall fun ω ↦ by
      change (∫ y, errPair (x ω, y) ∂(P.map ζ)) = 0
      rw [integral_map hζ.aemeasurable (herrSlice (x ω)).aestronglyMeasurable]
      exact (hfixed (x ω)).2.1)
  have hce2 := (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmSub hx_meas hζ hζ_indep hsqPair_meas.stronglyMeasurable hsq_int).le.trans
    (Filter.Eventually.of_forall fun ω ↦ by
      change (∫ y, sqPair (x ω, y) ∂(P.map ζ)) ≤ σ ^ 2 / (S k : ℝ)
      rw [integral_map hζ.aemeasurable (hsqSlice (x ω)).aestronglyMeasurable]
      exact (hfixed (x ω)).2.2)
  exact ⟨herr_lp, hce1, hce2⟩

/-- Independent and identically distributed mini-batch samples with unbiased individual stochastic
gradients and uniform sample variances $\sigma_i^2$ satisfying $\sum_{i=1}^N \sigma_i^2 \le
\sigma^2$ satisfy `IsStandingAssumption7`. -/
theorem isStandingAssumption7_of_iid_miniBatch {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i : Fin N, Measure (Ξ i)}
    {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0}
    {gradHat : ∀ i : Fin N, CollectivePrimalSpace d → Ξ i → AgentSpace d i}
    {S : ℕ → ℕ} {x₀ xPrev₀ : Ω → PrimalDualSpace d m}
    {ξ η : (k : ℕ) → Ω → ∀ i : Fin N, Fin (S k) → Ξ i} {σ_agent : Fin N → ℝ} {σ : ℝ}
    (h4 : G.IsStandingAssumption4 ℓ) (hS : ∀ k : ℕ, 1 ≤ S k) (hσ_pos : 0 < σ)
    (hσ_sum : (∑ i : Fin N, σ_agent i ^ 2) ≤ σ ^ 2)
    (hgrad_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradHat i)))
    (hgrad_lp : ∀ (i : Fin N) (u : CollectivePrimalSpace d), MemLp (fun z ↦ gradHat i u z) 2 (μ i))
    (hgrad_unbiased : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, gradHat i u z ∂(μ i) = G.pseudogradient u i)
    (hgrad_var : ∀ (i : Fin N) (u : CollectivePrimalSpace d),
      ∫ z, ‖gradHat i u z - G.pseudogradient u i‖ ^ 2 ∂(μ i) ≤ σ_agent i ^ 2)
    (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ_meas : ∀ (k : ℕ) (i : Fin N) (t : Fin (S k)), Measurable (fun ω ↦ ξ k ω i t))
    (hη_meas : ∀ (k : ℕ) (i : Fin N) (t : Fin (S k)), Measurable (fun ω ↦ η k ω i t))
    (hξ_map : ∀ (k : ℕ) (i : Fin N) (t : Fin (S k)), P.map (fun ω ↦ ξ k ω i t) = μ i)
    (hη_map : ∀ (k : ℕ) (i : Fin N) (t : Fin (S k)), P.map (fun ω ↦ η k ω i t) = μ i)
    (hξ_iid : ∀ (k : ℕ) (i : Fin N), iIndepFun (fun t : Fin (S k) ↦ fun ω ↦ ξ k ω i t) P)
    (hη_iid : ∀ (k : ℕ) (i : Fin N), iIndepFun (fun t : Fin (S k) ↦ fun ω ↦ η k ω i t) P)
    (hξ_indep : ∀ k : ℕ,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (risfbfSigmaF x₀ xPrev₀ ξ η k) P)
    (hη_indep : ∀ k : ℕ,
      Indep (MeasurableSpace.comap (η k) inferInstance) (risfbfSigmaG x₀ xPrev₀ ξ η k) P) :
    IsStandingAssumption7 G W (miniBatchPseudogradient gradHat S) S x₀ xPrev₀ ξ η P σ := by
  have hξ_all : ∀ k, Measurable (ξ k) :=
    fun k ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ hξ_meas k i t
  have hη_all : ∀ k, Measurable (η k) :=
    fun k ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦ hη_meas k i t
  refine ⟨hσ_pos, hx₀, hxPrev₀, hξ_all, hη_all,
    measurable_uncurry_miniBatchPseudogradient hgrad_meas S,
    fun k x hx _ ↦ miniBatch_cond_step h4 (hS k) hσ_sum hgrad_meas hgrad_lp hgrad_unbiased
      hgrad_var (risfbfSigmaF_le hx₀ hxPrev₀ hξ_all hη_all k) (hξ_meas k) (hξ_map k) (hξ_iid k)
      (hξ_indep k) hx,
    fun k y hy _ ↦ miniBatch_cond_step h4 (hS k) hσ_sum hgrad_meas hgrad_lp hgrad_unbiased
      hgrad_var (risfbfSigmaG_le hx₀ hxPrev₀ hξ_all hη_all k) (hη_meas k) (hη_map k) (hη_iid k)
      (hη_indep k) hy⟩

end VarianceAndMiniBatch

end Papers.arxiv_2103_13115
