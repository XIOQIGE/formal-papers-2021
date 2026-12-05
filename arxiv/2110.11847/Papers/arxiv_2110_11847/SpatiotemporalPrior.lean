module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Krämer, Jonathan Schmidt, Philipp
   Hennig, "Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential
   Equations", arXiv:2110.11847, https://arxiv.org/abs/2110.11847. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_11847.Discretisation

import Mathlib.Analysis.Matrix.PosDef

/-!
# Spatiotemporal Prior Process, Kronecker SDE Representation, and Time-Discretisation

Formalization of Sections 4.1 and 4.3 of Krämer, Schmidt, and Hennig,
*Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations*
(`arXiv:2110.11847v1`):

1. **Separable spatiotemporal Gaussian process prior (`assumption:separable_prior_covariance`)**:
   Product kernel `separableKernel kt kx ((t, x), (t', x')) = kt t t' * kx x x'`, positive
   semidefiniteness `isCovarianceKernel_separableKernel` via `Matrix.PosSemidef.kronecker`, and
   `HasSeparablePriorCovariance`.
2. **State-space SDE conversion for discretised processes (`assumption:markov_sde`,
   `lem:sde_representation_discretised`)**:
   LTI Itô SDE representation for temporal kernels `IsMarkovSdeKernel`, spatial Kronecker lifting
   `kroneckerStateStack`, and `sde_representation_discretised` establishing the Kronecker-product
   Itô SDE with drift `A ⊗ₖ 1` and diffusion `B ⊗ₖ 1`, initial covariance `γ ^ 2 • (C₀ ⊗ₖ M)`,
   and separable spatiotemporal covariance `γ ^ 2 * kt s t * M a b`, together with the error
   covariance identity `spatiotemporal_error_kernel_eq` (`eq:sum_independent_gp` / Section 4.1).
3. **Exact matrix-exponential time-discretisation (`eq:discrete-time-transitions`,
   `eq:process-noise-covariances`)**:
   Transition matrices `temporalTransition` ($\breve{\Phi}(h) = \exp(A h)$) and
   `pnmolTransition` ($\Phi(h) = \breve{\Phi}(h) \otimes I$), process noise covariances
   `temporalProcessNoiseCov` ($\breve{\Sigma}(h)$), `stateProcessNoiseCov` ($\Sigma_U(h)$),
   and `errorProcessNoiseCov` ($\Sigma_\xi(h)$), semigroup identities, positive semidefiniteness,
   and discrete-time Gaussian transition laws `hasLaw_pnmolDiscreteStep`.

## Main declarations

- `Papers.«arxiv-2110.11847».separableKernel`,
  `Papers.«arxiv-2110.11847».isCovarianceKernel_separableKernel`,
  `Papers.«arxiv-2110.11847».HasSeparablePriorCovariance`
- `Papers.«arxiv-2110.11847».IsMarkovSdeKernel`,
  `Papers.«arxiv-2110.11847».kroneckerStateStack`,
  `Papers.«arxiv-2110.11847».sde_representation_discretised`,
  `Papers.«arxiv-2110.11847».spatiotemporal_error_kernel_eq`
- `Papers.«arxiv-2110.11847».temporalTransition`,
  `Papers.«arxiv-2110.11847».pnmolTransition`,
  `Papers.«arxiv-2110.11847».temporalProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».stateProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».errorProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».posSemidef_temporalProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».posSemidef_stateProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».posSemidef_errorProcessNoiseCov`,
  `Papers.«arxiv-2110.11847».hasLaw_pnmolDiscreteStep`

## Source correspondence

- `\label{assumption:separable_prior_covariance}` (`pnmol_paper.tex:310-316`):
  `separableKernel`, `isCovarianceKernel_separableKernel`, `HasSeparablePriorCovariance`.
- `\label{assumption:markov_sde}` (`pnmol_paper.tex:319-330`): `IsMarkovSdeKernel`.
- `\label{lem:sde_representation_discretised}` (`pnmol_paper.tex:337-366`):
  `kroneckerStateStack`, `sde_representation_discretised`, `spatiotemporal_error_kernel_eq`.
- `\label{eq:discrete-time-transitions}`, `\label{eq:process-noise-covariances}`
  (`pnmol_paper.tex:388-407`): `temporalTransition`, `pnmolTransition`,
  `temporalProcessNoiseCov`, `stateProcessNoiseCov`, `errorProcessNoiseCov`,
  `pnmolTransition_zero`, `pnmolTransition_add`, `posSemidef_temporalProcessNoiseCov`,
  `posSemidef_stateProcessNoiseCov`, `posSemidef_errorProcessNoiseCov`,
  `hasLaw_pnmolDiscreteStep`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped BigOperators Kronecker MatrixOrder NNReal

namespace Papers.arxiv_2110_11847

/-! ### 1. Separable Spatiotemporal Gaussian Process Prior (Assumption 1) -/

section SeparablePrior

variable {Ω_t Ω_x : Type*}

/-- Separable product covariance kernel
$(k_t \otimes k_x)((t, x), (t', x')) = k_t(t, t')\, k_x(x, x')$ on `Ω_t × Ω_x`. -/
def separableKernel (kt : Ω_t → Ω_t → ℝ) (kx : Ω_x → Ω_x → ℝ)
    (p q : Ω_t × Ω_x) : ℝ :=
  kt p.1 q.1 * kx p.2 q.2

/-- Definitional unfolding of `separableKernel`. -/
lemma separableKernel_def (kt : Ω_t → Ω_t → ℝ) (kx : Ω_x → Ω_x → ℝ)
    (p q : Ω_t × Ω_x) :
    separableKernel kt kx p q = kt p.1 q.1 * kx p.2 q.2 := rfl

/-- Evaluation of `separableKernel kt kx` at pairs `(t, x)` and `(t', x')`. -/
@[simp, grind =]
lemma separableKernel_apply (kt : Ω_t → Ω_t → ℝ) (kx : Ω_x → Ω_x → ℝ)
    (t t' : Ω_t) (x x' : Ω_x) :
    separableKernel kt kx (t, x) (t', x') = kt t t' * kx x x' := rfl

/-- If $k_t$ and $k_x$ are positive semidefinite covariance kernels (`IsCovarianceKernel`), then
their separable product kernel $k_t \otimes k_x$ is a positive semidefinite covariance kernel. -/
theorem isCovarianceKernel_separableKernel {kt : Ω_t → Ω_t → ℝ} {kx : Ω_x → Ω_x → ℝ}
    (hkt : IsCovarianceKernel kt) (hkx : IsCovarianceKernel kx) :
    IsCovarianceKernel (separableKernel kt kx) := by
  classical
  rw [isCovarianceKernel_iff]
  intro I
  let It : Finset Ω_t := I.image Prod.fst
  let Ix : Finset Ω_x := I.image Prod.snd
  have hKt : (Matrix.of fun i j : It ↦ kt i.1 j.1).PosSemidef := (isCovarianceKernel_iff.mp hkt) It
  have hKx : (Matrix.of fun i j : Ix ↦ kx i.1 j.1).PosSemidef := (isCovarianceKernel_iff.mp hkx) Ix
  have hKron := hKt.kronecker hKx
  let f : I → It × Ix := fun p ↦
    (⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩, ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩)
  have hsub : (Matrix.of fun p q : I ↦ separableKernel kt kx p.1 q.1) =
      ((Matrix.of fun i j : It ↦ kt i.1 j.1) ⊗ₖ
        (Matrix.of fun i j : Ix ↦ kx i.1 j.1)).submatrix f f := by
    ext p q
    simp [separableKernel_def, Matrix.kroneckerMap_apply, f]
  rw [hsub]
  exact hKron.submatrix f

/-- Scaled separable covariance kernel $(t, x), (t', x') \mapsto \gamma^2 k_t(t, t') k_x(x, x')$
is a positive semidefinite covariance kernel for every $\gamma \in \mathbb{R}$. -/
theorem isCovarianceKernel_smul_separableKernel (γ : ℝ) {kt : Ω_t → Ω_t → ℝ}
    {kx : Ω_x → Ω_x → ℝ} (hkt : IsCovarianceKernel kt) (hkx : IsCovarianceKernel kx) :
    IsCovarianceKernel (fun p q ↦ γ ^ 2 * separableKernel kt kx p q) :=
  (isCovarianceKernel_separableKernel hkt hkx).smul (sq_nonneg γ)

/-- **Assumption 1 (`assumption:separable_prior_covariance`)**: The spatiotemporal prior process
$u : (\Omega_t \times \Omega_x) \to \Omega \to \mathbb{R}$ is a zero-mean Gaussian process with
separable covariance $\gamma^2 (k_t \otimes k_x)$. -/
def HasSeparablePriorCovariance {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω_t × Ω_x → Ω → ℝ) (γ : ℝ) (kt : Ω_t → Ω_t → ℝ) (kx : Ω_x → Ω_x → ℝ)
    (P : Measure Ω) : Prop :=
  IsMeanCovGaussianProcess u 0 (fun p q ↦ γ ^ 2 * separableKernel kt kx p q) P

/-- Unfolding characterization of `HasSeparablePriorCovariance`. -/
@[simp, grind =]
lemma hasSeparablePriorCovariance_iff {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω_t × Ω_x → Ω → ℝ) (γ : ℝ) (kt : Ω_t → Ω_t → ℝ) (kx : Ω_x → Ω_x → ℝ)
    (P : Measure Ω) :
    HasSeparablePriorCovariance u γ kt kx P ↔
      IsMeanCovGaussianProcess u 0 (fun p q ↦ γ ^ 2 * separableKernel kt kx p q) P := Iff.rfl

end SeparablePrior

/-! ### 2. Kronecker SDE Representation of Discretised Processes (Assumption 2 & Lemma 3) -/

section KroneckerSDE

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {mΩ : MeasurableSpace Ω}

/-- **Assumption 2 (`assumption:markov_sde`)**: A temporal covariance kernel $k_t$ admits a
state-space LTI Itô SDE representation $(A, B, C_0)$ of state space `d` if, for every scale
$\gamma \in \mathbb{R}$, a scalar-driven state-derivative process
$\vec{\upsilon} : \mathbb{R}_{\ge 0} \to \Omega \to \mathrm{EuclideanSpace}\;\mathbb{R}\;d$
solves $\mathrm{d}\vec{\upsilon}(t) = A \vec{\upsilon}(t)\,\mathrm{d}t + \gamma B\,\mathrm{d}W_t$
from initial law $\vec{\upsilon}(0) \sim \mathcal{N}(0, \gamma^2 C_0)$ and induces marginal
covariance $\mathrm{cov}[\vec{\upsilon}_0(s), \vec{\upsilon}_0(t)] = \gamma^2 k_t(s, t)$. -/
def IsMarkovSdeKernel (kt : ℝ≥0 → ℝ≥0 → ℝ) (A : Matrix d d ℝ) (B : d → ℝ)
    (C₀ : Matrix d d ℝ) (i₀ : d) : Prop :=
  C₀.PosSemidef ∧
    ∀ (γ : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (hW : IsFilteredPreBrownianReal ℱ W P),
      ∃ (X₀ : Ω → EuclideanSpace ℝ d) (X : ℝ≥0 → Ω → EuclideanSpace ℝ d),
        HasLaw X₀ (multivariateGaussian 0 (γ ^ 2 • C₀)) P ∧
        IsLinearItoSDESolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW)
          (fun _ ↦ A) 0 0 (fun _ _ _ ↦ WithLp.toLp 2 (γ • B)) X₀ X ∧
        ∀ s t : ℝ≥0, cov[fun ω ↦ (X s ω).ofLp i₀, fun ω ↦ (X t ω).ofLp i₀; P] = γ ^ 2 * kt s t

/-- Spatially correlated state-derivative stack
$\vec{\varphi}(t) = (I_d \otimes L)\vec{\upsilon}(t)$ formed from independent temporal SDE copies
`X_indep : ι → ℝ≥0 → Ω → EuclideanSpace ℝ d` and a spatial matrix factor `L : Matrix ι ι ℝ`
satisfying $L L^\top = M$. -/
def kroneckerStateStack (L : Matrix ι ι ℝ)
    (X_indep : ι → ℝ≥0 → Ω → EuclideanSpace ℝ d) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (d × ι) :=
  WithLp.toLp 2 fun ij : d × ι ↦ ∑ r : ι, L ij.2 r * (X_indep r t ω).ofLp ij.1

omit [Fintype d] [DecidableEq d] [DecidableEq ι] in
/-- Coordinate `(i, j)` of `kroneckerStateStack L X_indep t ω`. -/
@[simp, grind =]
lemma kroneckerStateStack_apply (L : Matrix ι ι ℝ)
    (X_indep : ι → ℝ≥0 → Ω → EuclideanSpace ℝ d) (t : ℝ≥0) (ω : Ω) (i : d) (j : ι) :
    (kroneckerStateStack L X_indep t ω).ofLp (i, j) =
      ∑ r : ι, L j r * (X_indep r t ω).ofLp i := rfl

private lemma brownianIntegrable_zero_local
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) := by
  have hsp : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) := stronglyMeasurable_const
  refine ⟨hsp, fun T ↦ ?_⟩
  have hfn : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = fun _ : ℝ≥0 × Ω ↦ (0 : ℝ) := rfl
  rw [hfn]
  exact memLp_const 0

private lemma itoIntegral_zero_t_ae_eq
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) t =ᵐ[P] 0 := by
  have hsq : ∫ ω, (hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) t ω) ^ 2 ∂P = 0 := by
    rw [hW.integral_sq_itoIntegral hW_cont brownianIntegrable_zero_local t]
    simp
  have hint : Integrable (fun ω ↦ (hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) P :=
    (hW.memLp_itoIntegral hW_cont brownianIntegrable_zero_local t).integrable_sq
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hsq
  exact hae0.mono fun ω hω ↦ sq_eq_zero_iff.mp hω

omit [DecidableEq ι] in
private lemma isMultiItoProcess_zero_local
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω)) :
    IsMultiItoProcess ℱ W P hW 0 0 0 0 := by
  rw [isMultiItoProcess_iff]
  have hsp : IsStronglyPredictable ℱ (0 : ℝ≥0 → Ω → ℝ) := stronglyMeasurable_const
  refine ⟨stronglyMeasurable_const, memLp_const 0, hsp,
    Filter.Eventually.of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 0,
    brownianIntegrable_zero_local, fun _ ↦ brownianIntegrable_zero_local, fun t ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun s : ι ↦ itoIntegral_zero_t_ae_eq (hW s) (hW_cont s) t]
    with ω hω
  simp [hω]

omit [DecidableEq ι] in
private lemma isMultiItoProcess_congr_local
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    {X X' : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {a a' : ℝ≥0 → Ω → ℝ}
    {b b' : ι → ℝ≥0 → Ω → ℝ}
    (h : IsMultiItoProcess ℱ W P hW X X₀ a b)
    (hX : X = X') (hX₀ : X₀ = X₀') (ha : a = a') (hb : b = b') :
    IsMultiItoProcess ℱ W P hW X' X₀' a' b' := by
  subst hX hX₀ ha hb; exact h

omit [DecidableEq ι] in
private lemma isMultiItoProcess_add_local
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    {X₁ X₂ : ℝ≥0 → Ω → ℝ} {X₀₁ X₀₂ : Ω → ℝ} {a₁ a₂ : ℝ≥0 → Ω → ℝ}
    {b₁ b₂ : ι → ℝ≥0 → Ω → ℝ}
    (h₁ : IsMultiItoProcess ℱ W P hW X₁ X₀₁ a₁ b₁)
    (h₂ : IsMultiItoProcess ℱ W P hW X₂ X₀₂ a₂ b₂) :
    IsMultiItoProcess ℱ W P hW (X₁ + X₂) (X₀₁ + X₀₂) (a₁ + a₂) (b₁ + b₂) := by
  have hv₁ : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X₁ t ω)
      (fun ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X₀₁ ω)
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ a₁ t ω)
      (fun r t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ b₁ r t ω) := fun _ ↦ h₁
  have hv₂ : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X₂ t ω)
      (fun ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X₀₂ ω)
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ a₂ t ω)
      (fun r t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ b₂ r t ω) := fun _ ↦ h₂
  have hadd := (hv₁.add hW_cont hv₂) ()
  exact isMultiItoProcess_congr_local hadd
    (by ext t ω; rfl) (by ext ω; rfl) (by ext t ω; rfl) (by ext r t ω; rfl)

omit [DecidableEq ι] in
private lemma isMultiItoProcess_smul_local
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (h : IsMultiItoProcess ℱ W P hW X X₀ a b) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (c • X) (c • X₀) (c • a) (fun r ↦ c • b r) := by
  have hv : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X t ω)
      (fun ω ↦ WithLp.toLp 2 fun _ : Unit ↦ X₀ ω)
      (fun t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ a t ω)
      (fun r t ω ↦ WithLp.toLp 2 fun _ : Unit ↦ b r t ω) := fun _ ↦ h
  have hsmul := (hv.smul hW_cont c) ()
  exact isMultiItoProcess_congr_local hsmul
    (by ext t ω; rfl) (by ext ω; rfl) (by ext t ω; rfl) (by ext r t ω; rfl)

private lemma isMultiItoProcess_of_unitBrownian
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    (r : ι) {Y : ℝ≥0 → Ω → ℝ} {Y₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → ℝ}
    (hY : IsMultiItoProcess ℱ (fun _ : Unit ↦ W r) P (fun _ ↦ hW r) Y Y₀ a (fun _ ↦ b)) :
    IsMultiItoProcess ℱ W P hW Y Y₀ a (fun s t ω ↦ if s = r then b t ω else 0) := by
  rw [isMultiItoProcess_iff] at hY ⊢
  rcases hY with ⟨hY₀_meas, hY₀_mem, hY_pred, hY_cont, hY_mem, ha_bi, hb_bi, hae⟩
  refine ⟨hY₀_meas, hY₀_mem, hY_pred, hY_cont, hY_mem, ha_bi,
    fun s ↦ ?_,
    fun t ↦ ?_⟩
  · by_cases hsr : s = r
    · subst hsr
      simpa using hb_bi ()
    · simp only [hsr, ↓reduceIte]
      exact brownianIntegrable_zero_local
  · have hzero : ∀ s : ι, s ≠ r →
        (hW s).itoIntegral (fun u ω' ↦ if s = r then b u ω' else 0) t =ᵐ[P] 0 := by
      intro s hsr
      have hfn : (fun u ω' ↦ if s = r then b u ω' else 0) = (0 : ℝ≥0 → Ω → ℝ) := by
        ext u ω'; simp [hsr]
      rw [hfn]
      exact itoIntegral_zero_t_ae_eq (hW s) (hW_cont s) t
    have hzero_all : ∀ᵐ ω ∂P, ∀ s : ι, s ≠ r →
        (hW s).itoIntegral (fun u ω' ↦ if s = r then b u ω' else 0) t ω = 0 := by
      rw [ae_all_iff]
      intro s
      by_cases hsr : s = r
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hsr)
      · exact (hzero s hsr).mono fun ω hω _ ↦ hω
    filter_upwards [hae t, hzero_all] with ω hω hz
    have hsum : (∑ s : ι,
        (hW s).itoIntegral (fun u ω' ↦ if s = r then b u ω' else 0) t ω) =
        (hW r).itoIntegral b t ω := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; exact hz s hsr
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    rw [hsum]
    simpa using hω

omit [DecidableEq ι] in
private lemma isMultiItoProcess_finset_sum {κ : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    (s : Finset κ) {Y : κ → ℝ≥0 → Ω → ℝ} {Y₀ : κ → Ω → ℝ}
    {a : κ → ℝ≥0 → Ω → ℝ} {b : κ → ι → ℝ≥0 → Ω → ℝ}
    (hY : ∀ k ∈ s, IsMultiItoProcess ℱ W P hW (Y k) (Y₀ k) (a k) (b k)) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ ∑ k ∈ s, Y k t ω)
      (fun ω ↦ ∑ k ∈ s, Y₀ k ω)
      (fun t ω ↦ ∑ k ∈ s, a k t ω)
      (fun r t ω ↦ ∑ k ∈ s, b k r t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine isMultiItoProcess_congr_local
      (isMultiItoProcess_zero_local (ℱ := ℱ) (W := W) (P := P) (hW := hW) hW_cont)
      (by ext t ω; simp) (by ext ω; simp) (by ext t ω; simp) (by ext r t ω; simp)
  | @insert k s' hk ih =>
    have h1 := hY k (Finset.mem_insert_self k s')
    have h2 := ih fun m hm ↦ hY m (Finset.mem_insert_of_mem hm)
    have hadd := isMultiItoProcess_add_local hW_cont h1 h2
    refine isMultiItoProcess_congr_local hadd
      (by ext t ω; simp [Finset.sum_insert hk])
      (by ext ω; simp [Finset.sum_insert hk])
      (by ext t ω; simp [Finset.sum_insert hk])
      (by ext r t ω; simp [Finset.sum_insert hk])

/-- **Lemma 3 (`lem:sde_representation_discretised`)**: Let $M \in \mathbb{R}^{\iota \times \iota}$
be a symmetric positive semidefinite spatial covariance matrix with factor $L L^\top = M$, and
let `X_indep : ι → ℝ≥0 → Ω → EuclideanSpace ℝ d` be independent solutions of the temporal LTI
SDE $\mathrm{d}\vec{\upsilon}_r(t) = A \vec{\upsilon}_r(t)\,\mathrm{d}t + \gamma B\,
\mathrm{d}W^{(r)}_t$ driven by independent filtered Brownian motions $(W^{(r)})_{r \in \iota}$
with $\vec{\upsilon}_r(0) \sim \mathcal{N}(0, \gamma^2 C_0)$. Then the Kronecker state process
$\vec{\varphi}(t) = \mathrm{kroneckerStateStack}\;L\;\vec{\upsilon}(t)$ satisfies:
1. **Kronecker LTI Itô SDE**: $\mathrm{d}\vec{\varphi}(t) = (A \otimes I_\iota)\vec{\varphi}(t)\,
   \mathrm{d}t + (B \otimes I_\iota)\,\mathrm{d}\hat{W}(t)$ driven by
   $\hat{W}^{(r)}_t = \gamma \sum_s L_{r, s} W^{(s)}_t$;
2. **Initial Gaussian law**: $\vec{\varphi}(0) \sim \mathcal{N}(0, \gamma^2 (C_0 \otimes M))$;
3. **Separable spatiotemporal covariance**: if each channel $r$ has marginal covariance
   $\gamma^2 k_t(s, t)$ at index $i_0 \in d$, then
   $\mathrm{cov}[\vec{\varphi}_{i_0, a}(s), \vec{\varphi}_{i_0, b}(t)] =
   \gamma^2 k_t(s, t) M_{a, b}$. -/
theorem sde_representation_discretised
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ r : ι, IsFilteredPreBrownianReal ℱ (W r) P}
    (hW_cont : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t ↦ W r t ω))
    (A : Matrix d d ℝ) (B : d → ℝ) (C₀ : Matrix d d ℝ) (M L : Matrix ι ι ℝ) (γ : ℝ)
    (hC₀ : C₀.PosSemidef) (hM : M.PosSemidef) (hL : L * Lᵀ = M)
    (X₀_indep : ι → Ω → EuclideanSpace ℝ d)
    (X_indep : ι → ℝ≥0 → Ω → EuclideanSpace ℝ d)
    (hX₀_indep : iIndepFun X₀_indep P)
    (hX₀_law : ∀ r : ι, HasLaw (X₀_indep r) (multivariateGaussian 0 (γ ^ 2 • C₀)) P)
    (hSDE : ∀ r : ι, IsLinearItoSDESolution ℱ (fun _ : Unit ↦ W r) P (fun _ ↦ hW r)
      (fun _ ↦ A) 0 0 (fun _ _ _ ↦ WithLp.toLp 2 (γ • B)) (X₀_indep r) (X_indep r))
    (kt : ℝ≥0 → ℝ≥0 → ℝ) (i₀ : d)
    (hX_indep_time : ∀ s t : ℝ≥0,
      iIndepFun (fun r : ι ↦ fun ω ↦ ((X_indep r s ω).ofLp i₀, (X_indep r t ω).ofLp i₀)) P)
    (hX_cov : ∀ r : ι, ∀ s t : ℝ≥0,
      cov[fun ω ↦ (X_indep r s ω).ofLp i₀, fun ω ↦ (X_indep r t ω).ofLp i₀; P] =
        γ ^ 2 * kt s t) :
    IsLinearItoSDESolution ℱ W P hW
      (fun _ ↦ A ⊗ₖ (1 : Matrix ι ι ℝ)) 0 0
      (fun r _ _ ↦ WithLp.toLp 2 fun ij : d × ι ↦ γ * B ij.1 * L ij.2 r)
      (kroneckerStateStack L (fun r _ ↦ X₀_indep r) 0)
      (kroneckerStateStack L X_indep) ∧
    HasLaw (kroneckerStateStack L (fun r _ ↦ X₀_indep r) 0)
      (multivariateGaussian 0 (γ ^ 2 • (C₀ ⊗ₖ M))) P ∧
    ∀ (s t : ℝ≥0) (a b : ι),
      cov[fun ω ↦ (kroneckerStateStack L X_indep s ω).ofLp (i₀, a),
          fun ω ↦ (kroneckerStateStack L X_indep t ω).ofLp (i₀, b); P] =
        γ ^ 2 * kt s t * M a b := by
  have _ : (C₀ ⊗ₖ M).PosSemidef := hC₀.kronecker hM
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Kronecker LTI Itô SDE by linear superposition across `r ∈ Finset.univ`
    rw [isLinearItoSDESolution_iff]
    rintro ⟨i, j⟩
    have hterm : ∀ r : ι, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ L j r * (X_indep r t ω).ofLp i)
        (fun ω ↦ L j r * (X₀_indep r ω).ofLp i)
        (fun t ω ↦ L j r * (A *ᵥ (X_indep r t ω).ofLp) i)
        (fun s _ _ ↦ if s = r then L j r * (γ * B i) else 0) := by
      intro r
      have hi0 : IsMultiItoProcess ℱ (fun _ : Unit ↦ W r) P (fun _ ↦ hW r)
          (fun t ω ↦ (X_indep r t ω).ofLp i)
          (fun ω ↦ (X₀_indep r ω).ofLp i)
          (fun s ω ↦ (A *ᵥ (X_indep r s ω).ofLp) i +
            ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ d) s ω).ofLp i)
          (fun k s ω ↦ ((0 : Unit → ℝ≥0 → Matrix d d ℝ) k s *ᵥ (X_indep r s ω).ofLp) i +
            (WithLp.toLp 2 (γ • B)).ofLp i) :=
        (isLinearItoSDESolution_iff.mp (hSDE r)) i
      simp only [Pi.zero_apply, WithLp.ofLp_zero, add_zero, Matrix.zero_mulVec, zero_add] at hi0
      have hi := isMultiItoProcess_of_unitBrownian (hW := hW) hW_cont r hi0
      refine isMultiItoProcess_congr_local (isMultiItoProcess_smul_local hW_cont hi (L j r))
        (by ext t ω; simp [smul_eq_mul])
        (by ext ω; simp [smul_eq_mul])
        (by ext t ω; simp [smul_eq_mul])
        (by ext s t ω; simp [smul_eq_mul, mul_ite])
    have hsum := isMultiItoProcess_finset_sum hW_cont (Finset.univ : Finset ι)
      (fun r _ ↦ hterm r)
    refine isMultiItoProcess_congr_local hsum ?_ ?_ ?_ ?_
    · ext t ω; rfl
    · ext ω; rfl
    · ext t ω
      dsimp only [Pi.zero_apply]
      rw [WithLp.ofLp_zero, Pi.zero_apply, add_zero]
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
      calc ∑ r : ι, L j r * ∑ i' : d, A i i' * (X_indep r t ω).ofLp i'
          = ∑ i' : d, ∑ r : ι, (A i i' * L j r) * (X_indep r t ω).ofLp i' := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring
        _ = ∑ ij' : d × ι, (A i ij'.1 * if j = ij'.2 then 1 else 0) *
              (kroneckerStateStack L X_indep t ω).ofLp ij' := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            have hsum_j : (∑ j' : ι, (A i i' * if j = j' then 1 else 0) *
                (kroneckerStateStack L X_indep t ω).ofLp (i', j')) =
                ∑ r : ι, (A i i' * L j r) * (X_indep r t ω).ofLp i' := by
              rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte, mul_one, kroneckerStateStack_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ by ring
              · intro j' _ hj'
                split_ifs with h
                · exact absurd h.symm hj'
                · simp
              · intro hj; exact False.elim (hj (Finset.mem_univ j))
            exact hsum_j.symm
    · ext s t ω
      dsimp only [Pi.zero_apply]
      rw [Matrix.zero_mulVec, Pi.zero_apply, zero_add]
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro r _ hrs; simp [Ne.symm hrs]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
  · -- 2. Initial Gaussian law `multivariateGaussian 0 (γ ^ 2 • (C₀ ⊗ₖ M))`
    let term : ι → Ω → EuclideanSpace ℝ (d × ι) := fun r ω ↦
      WithLp.toLp 2 fun ij : d × ι ↦ L ij.2 r * (X₀_indep r ω).ofLp ij.1
    have hstack_eq : kroneckerStateStack L (fun r _ ↦ X₀_indep r) 0 = ∑ r : ι, term r := by
      ext ω ⟨i, j⟩
      simp [kroneckerStateStack_apply, term]
    let Mr : ι → Matrix (d × ι) d ℝ := fun r ↦
      Matrix.of fun (ij : d × ι) (i' : d) ↦ if ij.1 = i' then L ij.2 r else 0
    have hterm_eq : ∀ r : ι, term r = fun ω ↦ (Mr r).toEuclideanLin (X₀_indep r ω) := by
      intro r; ext ω ⟨i, j⟩
      simp [term, Mr, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hterm_law : ∀ r : ι, HasLaw (term r)
        (multivariateGaussian 0 (Mr r * (γ ^ 2 • C₀) * (Mr r)ᵀ)) P := by
      intro r
      rw [hterm_eq r]
      have hm : Measurable (Mr r).toEuclideanLin.toContinuousLinearMap :=
        ((Mr r).toEuclideanLin.toContinuousLinearMap).measurable
      refine ⟨hm.comp_aemeasurable (hX₀_law r).aemeasurable, ?_⟩
      have hmap_comp :=
        AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX₀_law r).aemeasurable
      calc P.map (fun ω ↦ (Mr r).toEuclideanLin (X₀_indep r ω))
          = (P.map (X₀_indep r)).map (Mr r).toEuclideanLin.toContinuousLinearMap :=
              hmap_comp.symm
        _ = multivariateGaussian 0 (Mr r * (γ ^ 2 • C₀) * (Mr r)ᵀ) := by
              rw [(hX₀_law r).map_eq]
              simpa using TauCeti.Probability.map_affine_multivariateGaussian
                (0 : EuclideanSpace ℝ d) (hC₀.smul (sq_nonneg γ)) (Mr r) 0
    have hterm_ind : iIndepFun term P := by
      have hg : ∀ r : ι, Measurable (Mr r).toEuclideanLin.toContinuousLinearMap := fun r ↦
        (Mr r).toEuclideanLin.toContinuousLinearMap.measurable
      have hcomp := hX₀_indep.comp (fun r ↦ (Mr r).toEuclideanLin.toContinuousLinearMap) hg
      convert hcomp using 1
      funext r; exact hterm_eq r
    have hcov_psd : ∀ r : ι, (Mr r * (γ ^ 2 • C₀) * (Mr r)ᵀ).PosSemidef := fun r ↦
      (hC₀.smul (sq_nonneg γ)).mul_mul_conjTranspose_same (Mr r)
    rw [hstack_eq]
    have hsum_law := hterm_ind.hasLaw_sum_multivariateGaussian_zero hterm_law hcov_psd
    have hcov_sum : (∑ r : ι, Mr r * (γ ^ 2 • C₀) * (Mr r)ᵀ) = γ ^ 2 • (C₀ ⊗ₖ M) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Mr, Matrix.of_apply, Matrix.kroneckerMap_apply]
      have hM_entry : M j₁ j₂ = ∑ r : ι, L j₁ r * L j₂ r := by
        have := congr_fun (congr_fun hL j₁) j₂
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this.symm
      rw [hM_entry]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single i₂]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i₁]
        · simp only [↓reduceIte]; ring
        · intro a _ ha; simp [ha.symm]
        · intro hi₁; exact False.elim (hi₁ (Finset.mem_univ i₁))
      · intro b _ hb; simp [hb.symm]
      · intro hi₂; exact False.elim (hi₂ (Finset.mem_univ i₂))
    rwa [hcov_sum] at hsum_law
  · -- 3. Separable spatiotemporal covariance `γ ^ 2 * kt s t * M a b`
    intro s t a b
    have hmem : ∀ r : ι, ∀ u : ℝ≥0,
        MemLp (fun ω ↦ (X_indep r u ω).ofLp i₀) 2 P := by
      intro r u
      have hvec : IsVectorMultiItoProcess ℱ (fun _ : Unit ↦ W r) P (fun _ ↦ hW r)
          (X_indep r) (X₀_indep r)
          (fun τ ω ↦ WithLp.toLp 2 (A *ᵥ (X_indep r τ ω).ofLp))
          (fun _ _ _ ↦ WithLp.toLp 2 (γ • B)) := by
        simpa using (isLinearItoSDESolution_iff_isVectorMultiItoProcess.mp (hSDE r))
      exact (memLp_two_euclidean_iff.mp (hvec.memLp u)) i₀
    have hcov_sum := covariance_fun_sum_fun_sum
      (μ := P)
      (X := fun r ω ↦ L a r * (X_indep r s ω).ofLp i₀)
      (Y := fun r' ω ↦ L b r' * (X_indep r' t ω).ofLp i₀)
      (fun r ↦ (hmem r s).const_mul (L a r))
      (fun r' ↦ (hmem r' t).const_mul (L b r'))
    have hlhs : (fun ω ↦ (kroneckerStateStack L X_indep s ω).ofLp (i₀, a)) =
        fun ω ↦ ∑ r : ι, L a r * (X_indep r s ω).ofLp i₀ := by
      ext ω; simp [kroneckerStateStack_apply]
    have hrhs : (fun ω ↦ (kroneckerStateStack L X_indep t ω).ofLp (i₀, b)) =
        fun ω ↦ ∑ r' : ι, L b r' * (X_indep r' t ω).ofLp i₀ := by
      ext ω; simp [kroneckerStateStack_apply]
    rw [hlhs, hrhs, hcov_sum]
    have hM_ab : M a b = ∑ r : ι, L a r * L b r := by
      have := congr_fun (congr_fun hL a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this.symm
    rw [hM_ab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · rw [covariance_const_mul_left, covariance_const_mul_right, hX_cov r s t]; ring
    · intro r' _ hrr'
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have hind_pair := (hX_indep_time s t).indepFun hrr'.symm
      have hind_coord : IndepFun (fun ω ↦ (X_indep r s ω).ofLp i₀)
          (fun ω ↦ (X_indep r' t ω).ofLp i₀) P := by
        simpa [Function.comp_def] using hind_pair.comp measurable_fst measurable_snd
      rw [hind_coord.covariance_eq_zero (hmem r s) (hmem r' t)]; ring
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Spatiotemporal kernel identity for the combined derivative approximation
$D u(t, \mathbb{X}) + \xi(t)$ (Section 4.1, Eq. 19):
$\gamma^2 (k_t \otimes [D k_x(\mathbb{X}, \mathbb{X}) D^\top + E]) =
\gamma^2 (k_t \otimes (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X}))$. -/
theorem spatiotemporal_error_kernel_eq {Ω_t Ω_x : Type*} (γ : ℝ) (kt : Ω_t → Ω_t → ℝ)
    (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (s t : Ω_t) (i j : ι) :
    γ ^ 2 * separableKernel kt
      (fun a b ↦ (pnDiffMatrix kx Dkx xs * kernelGramMatrix kx xs *
        (pnDiffMatrix kx Dkx xs)ᵀ + pnErrorCov kx Dkx D2kx xs) a b) (s, i) (t, j) =
      γ ^ 2 * separableKernel kt (fun a b ↦ kernelGramMatrix D2kx xs a b) (s, i) (t, j) := by
  simp only [separableKernel_apply, pnDiffMatrix_mul_add_pnErrorCov]

end KroneckerSDE

/-! ### 3. Discrete-Time Matrix-Exponential Transitions (Section 4.3) -/

section TimeDiscretisation

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

/-- Temporal transition matrix $\breve{\Phi}(h) = \exp(h A)$ for step size $h \in \mathbb{R}$. -/
def temporalTransition (A : Matrix d d ℝ) (h : ℝ) : Matrix d d ℝ :=
  NormedSpace.exp (h • A)

/-- Definitional unfolding of `temporalTransition`. -/
lemma temporalTransition_def (A : Matrix d d ℝ) (h : ℝ) :
    temporalTransition A h = NormedSpace.exp (h • A) := rfl

/-- Kronecker-product spatiotemporal transition matrix
$\Phi(h) = \breve{\Phi}(h) \otimes I_\iota = \exp(h A) \otimes I_\iota$. -/
def pnmolTransition (A : Matrix d d ℝ) (h : ℝ) : Matrix (d × ι) (d × ι) ℝ :=
  temporalTransition A h ⊗ₖ (1 : Matrix ι ι ℝ)

omit [Fintype ι] in
/-- Definitional unfolding of `pnmolTransition`. -/
lemma pnmolTransition_def (A : Matrix d d ℝ) (h : ℝ) :
    pnmolTransition (ι := ι) A h = temporalTransition A h ⊗ₖ (1 : Matrix ι ι ℝ) := rfl

/-- Identity transition at zero step size: $\breve{\Phi}(0) = I_d$. -/
@[simp]
lemma temporalTransition_zero (A : Matrix d d ℝ) : temporalTransition A 0 = 1 := by
  simp [temporalTransition_def, NormedSpace.exp_zero]

/-- Semigroup property $\breve{\Phi}(h_1 + h_2) = \breve{\Phi}(h_1) \breve{\Phi}(h_2)$. -/
theorem temporalTransition_add (A : Matrix d d ℝ) (h₁ h₂ : ℝ) :
    temporalTransition A (h₁ + h₂) = temporalTransition A h₁ * temporalTransition A h₂ := by
  rw [temporalTransition_def, add_smul]
  refine Matrix.exp_add_of_commute (h₁ • A) (h₂ • A) ?_
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm]

omit [Fintype ι] in
/-- Identity Kronecker transition at zero step size: $\Phi(0) = I_{d \times \iota}$. -/
@[simp]
lemma pnmolTransition_zero (A : Matrix d d ℝ) :
    pnmolTransition (ι := ι) A 0 = 1 := by
  simp [pnmolTransition_def]

/-- Semigroup property $\Phi(h_1 + h_2) = \Phi(h_1) \Phi(h_2)$ for the Kronecker transition. -/
theorem pnmolTransition_add (A : Matrix d d ℝ) (h₁ h₂ : ℝ) :
    pnmolTransition (ι := ι) A (h₁ + h₂) =
      pnmolTransition (ι := ι) A h₁ * pnmolTransition (ι := ι) A h₂ := by
  rw [pnmolTransition_def, pnmolTransition_def, pnmolTransition_def, temporalTransition_add,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Temporal process noise covariance matrix
$\breve{\Sigma}(h) = \int_0^h \breve{\Phi}(h - \tau)\, B B^\top\, \breve{\Phi}(h - \tau)^\top\,
\mathrm{d}\tau$. -/
def temporalProcessNoiseCov (A : Matrix d d ℝ) (B : d → ℝ) (h : ℝ) : Matrix d d ℝ :=
  Matrix.of fun i j ↦
    ∫ τ in (0 : ℝ)..h,
      (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
        (temporalTransition A (h - τ))ᵀ) i j

/-- Definitional unfolding of `temporalProcessNoiseCov`. -/
lemma temporalProcessNoiseCov_def (A : Matrix d d ℝ) (B : d → ℝ) (h : ℝ) :
    temporalProcessNoiseCov A B h =
      Matrix.of fun i j ↦
        ∫ τ in (0 : ℝ)..h,
          (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
            (temporalTransition A (h - τ))ᵀ) i j := rfl

/-- Entry `(i, j)` of `temporalProcessNoiseCov A B h`. -/
@[simp, grind =]
lemma temporalProcessNoiseCov_apply (A : Matrix d d ℝ) (B : d → ℝ) (h : ℝ) (i j : d) :
    temporalProcessNoiseCov A B h i j =
      ∫ τ in (0 : ℝ)..h,
        (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
          (temporalTransition A (h - τ))ᵀ) i j := rfl

/-- Zero process noise covariance at zero step size: $\breve{\Sigma}(0) = 0$. -/
@[simp]
lemma temporalProcessNoiseCov_zero (A : Matrix d d ℝ) (B : d → ℝ) :
    temporalProcessNoiseCov A B 0 = 0 := by
  ext i j; simp [temporalProcessNoiseCov_apply]

/-- State process noise covariance $\Sigma_U(h) = \breve{\Sigma}(h) \otimes k_x(\mathbb{X},
\mathbb{X})$. -/
def stateProcessNoiseCov {Ω_x : Type*} (A : Matrix d d ℝ) (B : d → ℝ)
    (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (h : ℝ) : Matrix (d × ι) (d × ι) ℝ :=
  temporalProcessNoiseCov A B h ⊗ₖ kernelGramMatrix kx xs

/-- Error process noise covariance $\Sigma_\xi(h) = \breve{\Sigma}(h) \otimes E$. -/
def errorProcessNoiseCov {Ω_x : Type*} (A : Matrix d d ℝ) (B : d → ℝ)
    (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (h : ℝ) : Matrix (d × ι) (d × ι) ℝ :=
  temporalProcessNoiseCov A B h ⊗ₖ pnErrorCov kx Dkx D2kx xs

private lemma continuous_temporalTransition_entry (A : Matrix d d ℝ) (i j : d) :
    Continuous fun t : ℝ ↦ temporalTransition A t i j := by
  open scoped Matrix.Norms.Operator in
  have hexp : Continuous (NormedSpace.exp ∘ fun t : ℝ ↦ t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (continuous_pi_iff.mp ((continuous_pi_iff.mp hexp) i)) j

private lemma continuous_finset_sum_local {α κ : Type*} [TopologicalSpace α]
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ r ∈ s, Continuous (f r)) :
    Continuous fun x ↦ ∑ r ∈ s, f r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s' hk ih =>
    have h1 := hf k (Finset.mem_insert_self k s')
    have h2 := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    have hadd : Continuous fun x ↦ f k x + ∑ r ∈ s', f r x := h1.add h2
    convert hadd using 1
    funext x; simp [Finset.sum_insert hk]

private lemma continuous_integrand_entry (A : Matrix d d ℝ) (B : d → ℝ) (h : ℝ) (i j : d) :
    Continuous fun τ : ℝ ↦
      (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
        (temporalTransition A (h - τ))ᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine continuous_finset_sum_local Finset.univ _ fun r _ ↦ ?_
  refine Continuous.mul ?_ ((continuous_temporalTransition_entry A j r).comp
    (continuous_sub_left h))
  refine continuous_finset_sum_local Finset.univ _ fun s _ ↦ ?_
  exact ((continuous_temporalTransition_entry A i s).comp (continuous_sub_left h)).mul
    continuous_const

/-- Symmetry of the temporal process noise covariance $\breve{\Sigma}(h)$. -/
theorem isSymm_temporalProcessNoiseCov (A : Matrix d d ℝ) (B : d → ℝ) (h : ℝ) :
    (temporalProcessNoiseCov A B h).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, temporalProcessNoiseCov_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsymm : (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
      (temporalTransition A (h - τ))ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_vecMulVec, Matrix.mul_assoc]
  exact congr_fun (congr_fun hsymm i) j

/-- Positive semidefiniteness of $\breve{\Sigma}(h)$ for every nonnegative step $h \ge 0$. -/
theorem posSemidef_temporalProcessNoiseCov (A : Matrix d d ℝ) (B : d → ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    (temporalProcessNoiseCov A B h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_temporalProcessNoiseCov A B h)) fun x ↦ ?_
  have hint : ∀ i j : d, IntegrableOn (fun τ : ℝ ↦
      x i * ((temporalTransition A (h - τ) * Matrix.vecMulVec B B *
        (temporalTransition A (h - τ))ᵀ) i j * x j)) (Set.Ioc 0 h) MeasureTheory.volume :=
    fun i j ↦
      ((continuous_const.mul ((continuous_integrand_entry A B h i j).mul
        continuous_const)).intervalIntegrable 0 h).1
  have hquad : star x ⬝ᵥ (temporalProcessNoiseCov A B h *ᵥ x) =
      ∫ τ in (0 : ℝ)..h,
        (dotProduct ((temporalTransition A (h - τ))ᵀ *ᵥ x) B) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, temporalProcessNoiseCov_apply,
      Finset.mul_sum, intervalIntegral.integral_of_le hh]
    have h1 : (∑ i : d, ∑ j : d, x i * ((∫ τ in Set.Ioc 0 h,
        (temporalTransition A (h - τ) * Matrix.vecMulVec B B *
          (temporalTransition A (h - τ))ᵀ) i j) * x j)) =
        ∫ τ in Set.Ioc 0 h, ∑ i : d, ∑ j : d,
          x i * ((temporalTransition A (h - τ) * Matrix.vecMulVec B B *
            (temporalTransition A (h - τ))ᵀ) i j * x j) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by ring
        · intro j _; exact hint i j
      · intro i _; exact integrable_finsetSum Finset.univ fun j _ ↦ hint i j
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      sq, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, j, 2, r]; rw [Finset.sum_comm]
    conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, s]; rw [Finset.sum_comm]
    conv_lhs => enter [2, s, 2, r]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, r, 2, s]; rw [Finset.sum_comm]
    conv_lhs => enter [2, r]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  exact intervalIntegral.integral_nonneg hh fun τ _ ↦ sq_nonneg _

omit [Fintype ι] [DecidableEq ι] in
/-- Positive semidefiniteness of $\Sigma_U(h) = \breve{\Sigma}(h) \otimes k_x(\mathbb{X},
\mathbb{X})$ for $h \ge 0$ and $k_x(\mathbb{X}, \mathbb{X}) \succeq 0$. -/
theorem posSemidef_stateProcessNoiseCov {Ω_x : Type*} [Finite ι] (A : Matrix d d ℝ) (B : d → ℝ)
    {kx : Ω_x → Ω_x → ℝ} (xs : ι → Ω_x) {h : ℝ} (hh : 0 ≤ h)
    (hkx : (kernelGramMatrix kx xs).PosSemidef) :
    (stateProcessNoiseCov A B kx xs h).PosSemidef :=
  (posSemidef_temporalProcessNoiseCov A B hh).kronecker hkx

/-- Positive semidefiniteness of $\Sigma_\xi(h) = \breve{\Sigma}(h) \otimes E$ for $h \ge 0$ and
$E \succeq 0$. -/
theorem posSemidef_errorProcessNoiseCov {Ω_x : Type*} (A : Matrix d d ℝ) (B : d → ℝ)
    {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) {h : ℝ} (hh : 0 ≤ h)
    (hE : (pnErrorCov kx Dkx D2kx xs).PosSemidef) :
    (errorProcessNoiseCov A B kx Dkx D2kx xs h).PosSemidef :=
  (posSemidef_temporalProcessNoiseCov A B hh).kronecker hE

/-- Discrete-time Gaussian state transition law (Eqs. 22a–22b):
if $\vec{X}_k \sim \mathcal{N}(\mu_k, \gamma^2 P_k)$ and $\eta_k \sim \mathcal{N}(0,
\gamma^2 (\breve{\Sigma}(h_k) \otimes M))$ are independent with $P_k, M \succeq 0$ and
$h_k \ge 0$, then $\vec{X}_{k+1} = \Phi(h_k)\vec{X}_k + \eta_k \sim \mathcal{N}(\Phi(h_k)\mu_k,
\gamma^2 (\Phi(h_k) P_k \Phi(h_k)^\top + \breve{\Sigma}(h_k) \otimes M))$. -/
theorem hasLaw_pnmolDiscreteStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix d d ℝ) (B : d → ℝ) {M : Matrix ι ι ℝ} {Pk : Matrix (d × ι) (d × ι) ℝ}
    (μk : EuclideanSpace ℝ (d × ι)) (γ hk : ℝ)
    (hhk : 0 ≤ hk) (hPk : Pk.PosSemidef) (hM : M.PosSemidef)
    {Xk ηk : Ω → EuclideanSpace ℝ (d × ι)} (hind : IndepFun Xk ηk P)
    (hXk : HasLaw Xk (multivariateGaussian μk (γ ^ 2 • Pk)) P)
    (hηk : HasLaw ηk
      (multivariateGaussian 0 (γ ^ 2 • (temporalProcessNoiseCov A B hk ⊗ₖ M))) P) :
    HasLaw (fun ω ↦ (pnmolTransition (ι := ι) A hk).toEuclideanLin (Xk ω) + ηk ω)
      (multivariateGaussian ((pnmolTransition (ι := ι) A hk).toEuclideanLin μk)
        (γ ^ 2 • (pnmolTransition (ι := ι) A hk * Pk * (pnmolTransition (ι := ι) A hk)ᵀ +
          temporalProcessNoiseCov A B hk ⊗ₖ M))) P := by
  set Φ := pnmolTransition (ι := ι) A hk
  set Q := temporalProcessNoiseCov A B hk ⊗ₖ M
  have hγ : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hΦX : HasLaw (fun ω ↦ Φ.toEuclideanLin (Xk ω))
      (multivariateGaussian (Φ.toEuclideanLin μk) (Φ * (γ ^ 2 • Pk) * Φᵀ)) P := by
    have hm : Measurable Φ.toEuclideanLin.toContinuousLinearMap :=
      (Φ.toEuclideanLin.toContinuousLinearMap).measurable
    refine ⟨hm.comp_aemeasurable hXk.aemeasurable, ?_⟩
    have hmap_comp := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hXk.aemeasurable
    calc P.map (fun ω ↦ Φ.toEuclideanLin (Xk ω))
        = (P.map Xk).map Φ.toEuclideanLin.toContinuousLinearMap := hmap_comp.symm
      _ = multivariateGaussian (Φ.toEuclideanLin μk) (Φ * (γ ^ 2 • Pk) * Φᵀ) := by
            rw [hXk.map_eq]
            simpa using TauCeti.Probability.map_affine_multivariateGaussian
              μk (hPk.smul hγ) Φ 0
  have hind' : IndepFun (fun ω ↦ Φ.toEuclideanLin (Xk ω)) ηk P :=
    hind.comp (Φ.toEuclideanLin.toContinuousLinearMap).measurable measurable_id
  have hsum := hind'.hasLaw_add_multivariateGaussian hΦX hηk
    ((hPk.smul hγ).mul_mul_conjTranspose_same Φ)
    (((posSemidef_temporalProcessNoiseCov A B hhk).kronecker hM).smul hγ)
  have hcov : Φ * (γ ^ 2 • Pk) * Φᵀ + γ ^ 2 • Q = γ ^ 2 • (Φ * Pk * Φᵀ + Q) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  have hsum' : HasLaw (fun ω ↦ Φ.toEuclideanLin (Xk ω) + ηk ω)
      (multivariateGaussian (Φ.toEuclideanLin μk + 0) (γ ^ 2 • (Φ * Pk * Φᵀ + Q))) P := by
    rwa [hcov] at hsum
  simpa only [add_zero] using hsum'

end TimeDiscretisation

end Papers.arxiv_2110_11847
