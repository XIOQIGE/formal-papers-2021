module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Pullback
public import TauCeti.Probability.Distributions.LogNormal.Basic

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Stochastic Field Expansions: Karhunen–Loève and Polynomial Chaos (`arXiv:2103.03316`, §2)

Formalization of Section 2 (Section 2.1, `main.tex` lines 77–125) of Ramakrishna Tipireddy,
Panos Stinis, and Alexandre M. Tartakovsky, *Time-dependent stochastic basis adaptation for
uncertainty quantification* (`arXiv:2103.03316v1`, 2021-03-04):
SPDE formulation (Eqs. (1)–(2)), log-normal coefficient laws,
truncated Karhunen–Loève expansions (Eqs. (3)–(5)),
and multivariate Hermite polynomial chaos (Eqs. (6)–(8)).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2103_03316

/-! ### General time-dependent SPDE formulation (`eq:spdeop`, `eq:spdebc`) -/

section SPDE

variable {T X Ω : Type*}

/-- Random field `u : T → X → Ω → ℝ` solving `\mathcal{L}(x, u; a) = f` on `D × Ω` with boundary
condition `\mathcal{B}(x, u; a) = b` on `bdyD × Ω` (equations `(1)`–`(2)`). -/
def IsSPDESolution
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D bdyD : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) : Prop :=
  (∀ ω t, ∀ x ∈ D, L x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = f t x ω) ∧
  (∀ ω t, ∀ x ∈ bdyD, B x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = b t x ω)

theorem isSPDESolution_def
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D bdyD : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) :
    IsSPDESolution L B D bdyD a f b u ↔
      (∀ ω t, ∀ x ∈ D, L x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = f t x ω) ∧
      (∀ ω t, ∀ x ∈ bdyD, B x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = b t x ω) := by
  rfl

@[simp, grind =]
theorem isSPDESolution_iff
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D bdyD : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) :
    IsSPDESolution L B D bdyD a f b u ↔
      (∀ ω t, ∀ x ∈ D, L x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = f t x ω) ∧
      (∀ ω t, ∀ x ∈ bdyD, B x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = b t x ω) := by
  rfl

/-- Specialization of `IsSPDESolution` to `bdyD = frontier D` in a topological space `X`. -/
def IsSPDESolutionOn [TopologicalSpace X]
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) : Prop :=
  IsSPDESolution L B D (frontier D) a f b u

theorem isSPDESolutionOn_def [TopologicalSpace X]
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) :
    IsSPDESolutionOn L B D a f b u ↔ IsSPDESolution L B D (frontier D) a f b u := by
  rfl

@[simp, grind =]
theorem isSPDESolutionOn_iff [TopologicalSpace X]
    (L : X → (T → X → ℝ) → (X → ℝ) → T → ℝ) (B : X → (T → X → ℝ) → (X → ℝ) → T → ℝ)
    (D : Set X) (a : X → Ω → ℝ) (f b : T → X → Ω → ℝ) (u : T → X → Ω → ℝ) :
    IsSPDESolutionOn L B D a f b u ↔
      (∀ ω t, ∀ x ∈ D, L x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = f t x ω) ∧
      (∀ ω t, ∀ x ∈ frontier D, B x (fun s y ↦ u s y ω) (fun y ↦ a y ω) t = b t x ω) := by
  rfl

/-- Log-normal random field `a(x, ω) = exp(g(x, ω))` induced by `g`. -/
noncomputable def lognormalField (g : X → Ω → ℝ) (x : X) (ω : Ω) : ℝ :=
  Real.exp (g x ω)

theorem lognormalField_def (g : X → Ω → ℝ) (x : X) (ω : Ω) :
    lognormalField g x ω = Real.exp (g x ω) := by
  rfl

@[simp]
theorem lognormalField_pos (g : X → Ω → ℝ) (x : X) (ω : Ω) :
    0 < lognormalField g x ω :=
  Real.exp_pos (g x ω)

/-- Pushforward law of `lognormalField g x` when `g x` has law `gaussianReal m v`. -/
theorem hasLaw_lognormalField [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {m : ℝ} {v : ℝ≥0} {x : X}
    (hg : HasLaw (fun ω ↦ g x ω) (gaussianReal m v) P) :
    HasLaw (lognormalField g x) (TauCeti.Probability.logNormalMeasure m v) P :=
  (⟨Real.measurable_exp.aemeasurable,
    (TauCeti.Probability.logNormalMeasure_map_exp m v).symm⟩ :
      HasLaw Real.exp (TauCeti.Probability.logNormalMeasure m v) (gaussianReal m v)).comp hg

/-- Pointwise log-normal law induced by a Gaussian process `g` with law `gaussianProcessLaw`. -/
theorem hasLaw_lognormalField_of_gaussianProcess [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {g₀ : X → ℝ} {C : X → X → ℝ} {hC : IsCovarianceKernel C}
    (hg : HasLaw (fun ω y ↦ g y ω) (gaussianProcessLaw g₀ C hC) P) (x : X) :
    HasLaw (lognormalField g x)
      (TauCeti.Probability.logNormalMeasure (g₀ x) (C x x).toNNReal) P :=
  hasLaw_lognormalField ((hasLaw_eval_gaussianProcessLaw g₀ C hC x).comp hg)

/-- Expectation of `lognormalField g x` when `g x` has law `gaussianReal m v`. -/
theorem integral_lognormalField [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {m : ℝ} {v : ℝ≥0} {x : X}
    (hg : HasLaw (fun ω ↦ g x ω) (gaussianReal m v) P) :
    ∫ ω, lognormalField g x ω ∂P = Real.exp (m + (v : ℝ) / 2) :=
  (hasLaw_lognormalField hg).integral_eq.trans
    (TauCeti.Probability.integral_id_logNormalMeasure m v)

/-- Variance of `lognormalField g x` when `g x` has law `gaussianReal m v`. -/
theorem variance_lognormalField [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {m : ℝ} {v : ℝ≥0} {x : X}
    (hg : HasLaw (fun ω ↦ g x ω) (gaussianReal m v) P) :
    Var[lognormalField g x; P] = (Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)) :=
  (hasLaw_lognormalField hg).variance_eq.trans
    (TauCeti.Probability.variance_id_logNormalMeasure m v)

private lemma memLp_two_of_hasLaw_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (TauCeti.Probability.logNormalMeasure m v) P) :
    MemLp Y 2 P := by
  have hInt : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.logNormalMeasure m v) :=
    TauCeti.Probability.integrable_pow_logNormalMeasure m v 2
  have hMem : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.logNormalMeasure m v) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hInt
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY.aemeasurable).mp
    (hY.map_eq ▸ hMem)

/-- Two-point covariance of a log-normal random field `a(x, ω) = exp(g(x, ω))` induced by any
Gaussian process `g` on `(Ω, P)`:
`cov[a(x₁), a(x₂); P] = E[a(x₁)] * E[a(x₂)] * (exp(cov[g(x₁), g(x₂); P]) - 1)`. -/
theorem covariance_lognormalField_of_isGaussianProcess [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} (hg : IsGaussianProcess g P) (x₁ x₂ : X) :
    cov[lognormalField g x₁, lognormalField g x₂; P] =
      (∫ ω, lognormalField g x₁ ω ∂P) * (∫ ω, lognormalField g x₂ ω ∂P) *
        (Real.exp cov[g x₁, g x₂; P] - 1) := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hg1 : HasGaussianLaw (g x₁) P := hg.hasGaussianLaw_eval x₁
  have hg2 : HasGaussianLaw (g x₂) P := hg.hasGaussianLaw_eval x₂
  have hg12 : HasGaussianLaw (fun ω ↦ g x₁ ω + g x₂ ω) P := hg.hasGaussianLaw_fun_add
  have hl1 : HasLaw (fun ω ↦ g x₁ ω) (gaussianReal (∫ ω, g x₁ ω ∂P) Var[g x₁; P].toNNReal) P :=
    ⟨hg1.aemeasurable, hg1.map_eq_gaussianReal⟩
  have hl2 : HasLaw (fun ω ↦ g x₂ ω) (gaussianReal (∫ ω, g x₂ ω ∂P) Var[g x₂; P].toNNReal) P :=
    ⟨hg2.aemeasurable, hg2.map_eq_gaussianReal⟩
  have hl12 : HasLaw (fun ω ↦ g x₁ ω + g x₂ ω)
      (gaussianReal (∫ ω, g x₁ ω + g x₂ ω ∂P) Var[fun ω ↦ g x₁ ω + g x₂ ω; P].toNNReal) P :=
    ⟨hg12.aemeasurable, hg12.map_eq_gaussianReal⟩
  have hm1 : MemLp (lognormalField g x₁) 2 P :=
    memLp_two_of_hasLaw_logNormal (hasLaw_lognormalField hl1)
  have hm2 : MemLp (lognormalField g x₂) 2 P :=
    memLp_two_of_hasLaw_logNormal (hasLaw_lognormalField hl2)
  rw [covariance_eq_sub hm1 hm2]
  have he1 : ∫ ω, lognormalField g x₁ ω ∂P =
      Real.exp ((∫ ω, g x₁ ω ∂P) + Var[g x₁; P] / 2) := by
    rw [integral_lognormalField hl1, Real.coe_toNNReal _ (variance_nonneg _ _)]
  have he2 : ∫ ω, lognormalField g x₂ ω ∂P =
      Real.exp ((∫ ω, g x₂ ω ∂P) + Var[g x₂; P] / 2) := by
    rw [integral_lognormalField hl2, Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hprod : ∫ ω, lognormalField g x₁ ω * lognormalField g x₂ ω ∂P =
      Real.exp ((∫ ω, g x₁ ω ∂P) + (∫ ω, g x₂ ω ∂P) +
        (Var[g x₁; P] + 2 * cov[g x₁, g x₂; P] + Var[g x₂; P]) / 2) := by
    have hfun : (fun ω ↦ lognormalField g x₁ ω * lognormalField g x₂ ω) =
        fun ω ↦ Real.exp (g x₁ ω + g x₂ ω) := by
      ext ω; simp [lognormalField, Real.exp_add]
    rw [hfun]
    have hexp := integral_lognormalField (g := fun _ : Unit ↦ fun ω ↦ g x₁ ω + g x₂ ω) (x := ())
      hl12
    simp only [lognormalField] at hexp
    rw [hexp, Real.coe_toNNReal _ (variance_nonneg _ _),
      integral_add hg1.integrable hg2.integrable,
      variance_fun_add hg1.memLp_two hg2.memLp_two]
  simp only [Pi.mul_apply]
  rw [hprod, he1, he2]
  have halg : Real.exp ((∫ ω, g x₁ ω ∂P) + (∫ ω, g x₂ ω ∂P) +
      (Var[g x₁; P] + 2 * cov[g x₁, g x₂; P] + Var[g x₂; P]) / 2) =
      Real.exp ((∫ ω, g x₁ ω ∂P) + Var[g x₁; P] / 2) *
        Real.exp ((∫ ω, g x₂ ω ∂P) + Var[g x₂; P] / 2) *
        Real.exp cov[g x₁, g x₂; P] := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [halg]; ring

/-- Two-point covariance of `lognormalField g` induced by a Gaussian process `g` with law
`gaussianProcessLaw g₀ C hC`. -/
theorem covariance_lognormalField_of_gaussianProcess [MeasurableSpace Ω] {P : Measure Ω}
    {g : X → Ω → ℝ} {g₀ : X → ℝ} {C : X → X → ℝ} {hC : IsCovarianceKernel C}
    (hg : HasLaw (fun ω y ↦ g y ω) (gaussianProcessLaw g₀ C hC) P) (x₁ x₂ : X) :
    cov[lognormalField g x₁, lognormalField g x₂; P] =
      Real.exp (g₀ x₁ + C x₁ x₁ / 2) * Real.exp (g₀ x₂ + C x₂ x₂ / 2) *
        (Real.exp (C x₁ x₂) - 1) := by
  have heval : IsGaussianProcess (fun y (f : X → ℝ) ↦ f y) (gaussianProcessLaw g₀ C hC) :=
    isGaussianProcess_eval_gaussianProcessLaw g₀ C hC
  have hgp : IsGaussianProcess g P := ⟨fun I ↦ by
    have hRestr : AEMeasurable (fun f : X → ℝ ↦ I.restrict f) (gaussianProcessLaw g₀ C hC) :=
      (measurable_pi_iff.mpr fun i : ↥I ↦ measurable_pi_apply i.1).aemeasurable
    have hLawI : HasLaw (fun ω ↦ I.restrict (g · ω))
        ((gaussianProcessLaw g₀ C hC).map (fun f : X → ℝ ↦ I.restrict f)) P :=
      (⟨hRestr, rfl⟩ : HasLaw (fun f : X → ℝ ↦ I.restrict f) _
        (gaussianProcessLaw g₀ C hC)).comp hg
    exact ⟨hLawI.aemeasurable, by rw [hLawI.map_eq]; exact (heval.hasGaussianLaw I).isGaussian_map⟩⟩
  have hl1 : HasLaw (fun ω ↦ g x₁ ω) (gaussianReal (g₀ x₁) (C x₁ x₁).toNNReal) P :=
    (hasLaw_eval_gaussianProcessLaw g₀ C hC x₁).comp hg
  have hl2 : HasLaw (fun ω ↦ g x₂ ω) (gaussianReal (g₀ x₂) (C x₂ x₂).toNNReal) P :=
    (hasLaw_eval_gaussianProcessLaw g₀ C hC x₂).comp hg
  have hcov_g : cov[g x₁, g x₂; P] = C x₁ x₂ := by
    have hm1 : AEStronglyMeasurable (fun f : X → ℝ ↦ f x₁) (P.map fun ω y ↦ g y ω) :=
      (measurable_pi_apply x₁).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun f : X → ℝ ↦ f x₂) (P.map fun ω y ↦ g y ω) :=
      (measurable_pi_apply x₂).aestronglyMeasurable
    have hmap := covariance_map_fun (μ := P) hm1 hm2 hg.aemeasurable
    rw [hg.map_eq, covariance_eval_gaussianProcessLaw] at hmap
    exact hmap.symm
  rw [covariance_lognormalField_of_isGaussianProcess hgp x₁ x₂,
    integral_lognormalField hl1, integral_lognormalField hl2, hcov_g,
    Real.coe_toNNReal _ (hC.diag_nonneg x₁), Real.coe_toNNReal _ (hC.diag_nonneg x₂)]

end SPDE

/-! ### Truncated Karhunen–Loève expansion (`eq:gkl`, `eq:eig`, `eq:ortho`) -/

section KarhunenLoeve

variable {X : Type*}

/-- Integral eigenvalue equation `\int_D C(x_1, x_2) g(x_2) dμ(x_2) = λ g(x_1)` on `D`
(equation `(4)`). -/
def IsCovarianceEigenpair [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (C : X → X → ℝ) (lam : ℝ) (g : X → ℝ) : Prop :=
  ∀ x₁ ∈ D, ∫ x₂ in D, C x₁ x₂ * g x₂ ∂μ = lam * g x₁

theorem isCovarianceEigenpair_def [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (C : X → X → ℝ) (lam : ℝ) (g : X → ℝ) :
    IsCovarianceEigenpair μ D C lam g ↔
      ∀ x₁ ∈ D, ∫ x₂ in D, C x₁ x₂ * g x₂ ∂μ = lam * g x₁ := by
  rfl

@[simp, grind =]
theorem isCovarianceEigenpair_iff [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (C : X → X → ℝ) (lam : ℝ) (g : X → ℝ) :
    IsCovarianceEigenpair μ D C lam g ↔
      ∀ x₁ ∈ D, ∫ x₂ in D, C x₁ x₂ * g x₂ ∂μ = lam * g x₁ := by
  rfl

/-- Spatial `L^2(D, μ)` orthonormality `\int_D g_i(x) g_j(x) dμ(x) = δ_{ij}` (equation `(5)`). -/
def IsSpatialOrthonormal [MeasurableSpace X] {ι : Type*} (μ : Measure X) (D : Set X)
    (g : ι → X → ℝ) : Prop :=
  ∀ i j, ∫ x in D, g i x * g j x ∂μ = by classical exact if i = j then 1 else 0

theorem isSpatialOrthonormal_def [MeasurableSpace X] {ι : Type*} (μ : Measure X) (D : Set X)
    (g : ι → X → ℝ) :
    IsSpatialOrthonormal μ D g ↔
      ∀ i j, ∫ x in D, g i x * g j x ∂μ = by classical exact if i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem isSpatialOrthonormal_iff [MeasurableSpace X] {ι : Type*} (μ : Measure X) (D : Set X)
    (g : ι → X → ℝ) :
    IsSpatialOrthonormal μ D g ↔
      ∀ i j, ∫ x in D, g i x * g j x ∂μ = by classical exact if i = j then 1 else 0 := by
  rfl

/-- Finite-rank Mercer covariance kernel `\sum_{i : Fin M} \lambda_i g_i(x_1) g_i(x_2)`. -/
def truncatedKLCovKernel {M : ℕ} (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (x₁ x₂ : X) : ℝ :=
  ∑ i : Fin M, lam i * g i x₁ * g i x₂

theorem truncatedKLCovKernel_def {M : ℕ} (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (x₁ x₂ : X) :
    truncatedKLCovKernel lam g x₁ x₂ = ∑ i : Fin M, lam i * g i x₁ * g i x₂ := by
  rfl

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨h_int, h_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hi : Integrable (f i) P := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]
  exact ⟨hi.add h_int, by rw [integral_add hi h_int, h_eq]⟩

/-- Spatial orthonormality implies each mode `(lam k, g k)` is an eigenpair of
`truncatedKLCovKernel lam g`. -/
theorem isCovarianceEigenpair_truncatedKLCovKernel [MeasurableSpace X] {M : ℕ}
    (μ : Measure X) (D : Set X) (lam : Fin M → ℝ) (g : Fin M → X → ℝ)
    (hOrth : IsSpatialOrthonormal μ D g)
    (hInt : ∀ i k : Fin M, IntegrableOn (fun x₂ ↦ g i x₂ * g k x₂) D μ) (k : Fin M) :
    IsCovarianceEigenpair μ D (truncatedKLCovKernel lam g) (lam k) (g k) := by
  intro x₁ _
  have hpt : (fun x₂ ↦ truncatedKLCovKernel lam g x₁ x₂ * g k x₂) =
      fun x₂ ↦ ∑ i : Fin M, (lam i * g i x₁) * (g i x₂ * g k x₂) := by
    ext x₂
    simp only [truncatedKLCovKernel_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt]
  obtain ⟨_, hsum⟩ := integrable_and_integral_finset_sum (μ.restrict D) Finset.univ
    (fun i x₂ ↦ (lam i * g i x₁) * (g i x₂ * g k x₂))
    (fun i _ ↦ (hInt i k).const_mul (lam i * g i x₁))
  rw [hsum]
  have horth_k : ∀ i : Fin M, ∫ x₂ in D, g i x₂ * g k x₂ ∂μ = if i = k then 1 else 0 := by
    intro i
    have h := hOrth i k
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte] at h ⊢ <;> exact h
  simp_rw [integral_const_mul, horth_k]
  simp

/-- Positive semi-definiteness of `truncatedKLCovKernel` for `λ_i ≥ 0`. -/
theorem isCovarianceKernel_truncatedKLCovKernel {M : ℕ}
    (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (hLam : ∀ i, 0 ≤ lam i) :
    IsCovarianceKernel (truncatedKLCovKernel lam g) := by
  let φ : X → EuclideanSpace ℝ (Fin M) := fun x ↦
    (WithLp.equiv 2 (Fin M → ℝ)).symm (fun i ↦ Real.sqrt (lam i) * g i x)
  have hEq : (fun x₁ x₂ ↦ ⟪φ x₁, φ x₂⟫) = truncatedKLCovKernel lam g := by
    ext x₁ x₂
    simp only [φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      truncatedKLCovKernel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hLam i)
    calc (Real.sqrt (lam i) * g i x₂) * (Real.sqrt (lam i) * g i x₁)
        = (Real.sqrt (lam i) * Real.sqrt (lam i)) * g i x₁ * g i x₂ := by ring
      _ = lam i * g i x₁ * g i x₂ := by rw [hsq]
  rw [← hEq]
  exact isCovarianceKernel_inner φ

/-- Truncated Karhunen–Loève expansion
`g_0(x) + \sum_{i : Fin M} \sqrt{\lambda_i} g_i(x) \xi_i` (equation `(3)`). -/
noncomputable def truncatedKL {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ)
    (g : Fin M → X → ℝ) (ξ : Fin M → ℝ) (x : X) : ℝ :=
  g₀ x + ∑ i : Fin M, Real.sqrt (lam i) * g i x * ξ i

theorem truncatedKL_def {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ)
    (g : Fin M → X → ℝ) (ξ : Fin M → ℝ) (x : X) :
    truncatedKL g₀ lam g ξ x = g₀ x + ∑ i : Fin M, Real.sqrt (lam i) * g i x * ξ i := by
  rfl

/-- Log-normal coefficient `\exp(\tilde{g}(x, \xi))` induced by a truncated KL expansion. -/
noncomputable def lognormalTruncatedKL {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ)
    (g : Fin M → X → ℝ) (ξ : Fin M → ℝ) (x : X) : ℝ :=
  Real.exp (truncatedKL g₀ lam g ξ x)

theorem lognormalTruncatedKL_def {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ)
    (g : Fin M → X → ℝ) (ξ : Fin M → ℝ) (x : X) :
    lognormalTruncatedKL g₀ lam g ξ x = Real.exp (truncatedKL g₀ lam g ξ x) := by
  rfl

@[simp]
theorem lognormalTruncatedKL_pos {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ)
    (g : Fin M → X → ℝ) (ξ : Fin M → ℝ) (x : X) :
    0 < lognormalTruncatedKL g₀ lam g ξ x :=
  Real.exp_pos _

/-- Expectation of a truncated KL expansion for integrable zero-mean `ξ_i`. -/
theorem integral_truncatedKL {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ)
    (ξ : Ω → Fin M → ℝ) (hInt : ∀ i, Integrable (fun ω ↦ ξ ω i) P)
    (hZero : ∀ i, ∫ ω, ξ ω i ∂P = 0) (x : X) :
    ∫ ω, truncatedKL g₀ lam g (ξ ω) x ∂P = g₀ x := by
  simp only [truncatedKL]
  obtain ⟨hsumInt, hsumEq⟩ := integrable_and_integral_finset_sum P Finset.univ
    (fun i ω ↦ Real.sqrt (lam i) * g i x * ξ ω i) (fun i _ ↦ (hInt i).const_mul _)
  rw [integral_add (integrable_const _) hsumInt, integral_const, probReal_univ, one_smul, hsumEq]
  simp only [integral_const_mul, hZero, mul_zero, Finset.sum_const_zero, add_zero]

/-- Two-point covariance of a truncated KL expansion for `MemLp 2` orthonormal `ξ_i`. -/
theorem cov_truncatedKL {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (ξ : Ω → Fin M → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (hMem : ∀ i, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hOrth : ∀ i j, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0) (x₁ x₂ : X) :
    ∫ ω, (truncatedKL g₀ lam g (ξ ω) x₁ - g₀ x₁) *
        (truncatedKL g₀ lam g (ξ ω) x₂ - g₀ x₂) ∂P =
      ∑ i : Fin M, lam i * g i x₁ * g i x₂ := by
  have hsub : ∀ ω, (truncatedKL g₀ lam g (ξ ω) x₁ - g₀ x₁) *
      (truncatedKL g₀ lam g (ξ ω) x₂ - g₀ x₂) =
      ∑ i : Fin M, ∑ j : Fin M,
        (Real.sqrt (lam i) * g i x₁ * (Real.sqrt (lam j) * g j x₂)) * (ξ ω i * ξ ω j) := by
    intro ω
    simp only [truncatedKL, add_sub_cancel_left, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsub]
  have hinner : ∀ i : Fin M,
      Integrable (fun ω ↦ ∑ j : Fin M,
        (Real.sqrt (lam i) * g i x₁ * (Real.sqrt (lam j) * g j x₂)) * (ξ ω i * ξ ω j)) P ∧
      ∫ ω, ∑ j : Fin M,
        (Real.sqrt (lam i) * g i x₁ * (Real.sqrt (lam j) * g j x₂)) * (ξ ω i * ξ ω j) ∂P =
      ∑ j : Fin M, ∫ ω,
        (Real.sqrt (lam i) * g i x₁ * (Real.sqrt (lam j) * g j x₂)) * (ξ ω i * ξ ω j) ∂P :=
    fun i ↦ integrable_and_integral_finset_sum P Finset.univ _
      (fun j _ ↦ ((hMem i).integrable_mul (hMem j)).const_mul _)
  obtain ⟨_, houter⟩ := integrable_and_integral_finset_sum P Finset.univ _ (fun i _ ↦ (hinner i).1)
  rw [houter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hinner i).2]
  simp only [integral_const_mul, hOrth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hLam i)
  calc Real.sqrt (lam i) * g i x₁ * (Real.sqrt (lam i) * g i x₂)
      = (Real.sqrt (lam i) * Real.sqrt (lam i)) * g i x₁ * g i x₂ := by ring
    _ = lam i * g i x₁ * g i x₂ := by rw [hsq]

/-- Pointwise variance of a truncated KL expansion for `MemLp 2` orthonormal `ξ_i`. -/
theorem var_truncatedKL {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (ξ : Ω → Fin M → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (hMem : ∀ i, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hOrth : ∀ i j, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0) (x : X) :
    ∫ ω, (truncatedKL g₀ lam g (ξ ω) x - g₀ x) ^ 2 ∂P =
      ∑ i : Fin M, lam i * (g i x) ^ 2 := by
  simp_rw [sq]
  rw [cov_truncatedKL g₀ lam g ξ hLam hMem hOrth x x]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end KarhunenLoeve

/-! ### Multivariate Hermite Polynomial Chaos expansion (`eq:pce_a`, `eq:pce_u`, `eq:innprod`) -/

section PolynomialChaos

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- Orthonormality of multivariate Hermite basis along a standard Gaussian vector `ξ`
(equation `(8)`). -/
theorem inner_gaussianVectorHermite_eq_delta {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (α β : ι → ℕ) :
    inner ℝ (HasLaw.gaussianVectorHermite hξ hmeas α)
      (HasLaw.gaussianVectorHermite hξ hmeas β) =
      by classical exact if α = β then 1 else 0 := by
  classical
  have horth := HasLaw.orthonormal_gaussianVectorHermite hξ hmeas
  by_cases h : α = β
  · subst h; simp [horth.1 α]
  · simp [h, horth.2 h]

/-- Bochner integral form of multivariate Hermite basis orthonormality (equation `(8)`). -/
theorem integral_gaussianVectorHermite_mul_eq_delta {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (α β : ι → ℕ) :
    ∫ ω, HasLaw.gaussianVectorHermite hξ hmeas α ω *
        HasLaw.gaussianVectorHermite hξ hmeas β ω ∂P =
      by classical exact if α = β then 1 else 0 := by
  have hinner := inner_gaussianVectorHermite_eq_delta hξ hmeas α β
  rw [L2.inner_def] at hinner
  simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinner

/-- Degree-0 multivariate Hermite basis element is a.e. equal to `1`. -/
theorem coeFn_gaussianVectorHermite_zero {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ) :
    ⇑(HasLaw.gaussianVectorHermite hξ hmeas (0 : ι → ℕ)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  filter_upwards [HasLaw.coeFn_gaussianVectorHermite hξ hmeas 0] with ω hω
  rw [hω]; simp [Polynomial.hermite_zero]

/-- Expectation of the degree-0 multivariate Hermite basis element is `1`. -/
theorem integral_gaussianVectorHermite_zero {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ) :
    ∫ ω, HasLaw.gaussianVectorHermite hξ hmeas (0 : ι → ℕ) ω ∂P = 1 := by
  have h00 := integral_gaussianVectorHermite_mul_eq_delta hξ hmeas 0 0
  simp only [↓reduceIte] at h00
  rw [← h00]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianVectorHermite_zero hξ hmeas] with ω hω
  rw [hω, mul_one]

/-- Every non-constant (`α ≠ 0`) multivariate Hermite basis element has mean `0`. -/
theorem integral_gaussianVectorHermite_of_ne_zero {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    {α : ι → ℕ} (hα : α ≠ 0) :
    ∫ ω, HasLaw.gaussianVectorHermite hξ hmeas α ω ∂P = 0 := by
  classical
  have h0 := integral_gaussianVectorHermite_mul_eq_delta hξ hmeas 0 α
  have hne : (0 : ι → ℕ) ≠ α := hα.symm
  simp only [hne, ↓reduceIte] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianVectorHermite_zero hξ hmeas] with ω hω
  rw [hω, one_mul]

private theorem coeFn_gaussianVectorHermite_single [DecidableEq ι] {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (i : ι) :
    ⇑(HasLaw.gaussianVectorHermite hξ hmeas (Pi.single i 1)) =ᵐ[P] fun ω ↦ ξ ω i := by
  filter_upwards [HasLaw.coeFn_gaussianVectorHermite hξ hmeas (Pi.single i 1)] with ω hω
  rw [hω, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, Polynomial.hermite_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Coordinate `ξ · i` of a standard Gaussian vector belongs to `L²(P)`. -/
theorem memLp_coord_of_hasLaw_pi_gaussianReal {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (i : ι) :
    MemLp (fun ω ↦ ξ ω i) 2 P := by
  classical
  exact (Lp.memLp (HasLaw.gaussianVectorHermite hξ hmeas (Pi.single i 1))).ae_eq
    (coeFn_gaussianVectorHermite_single hξ hmeas i)

/-- Coordinate `ξ · i` of a standard Gaussian vector has mean `0`. -/
theorem integral_coord_of_hasLaw_pi_gaussianReal {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (i : ι) :
    ∫ ω, ξ ω i ∂P = 0 := by
  classical
  have hne : (Pi.single i (1 : ℕ) : ι → ℕ) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  rw [integral_congr_ae (coeFn_gaussianVectorHermite_single hξ hmeas i).symm]
  exact integral_gaussianVectorHermite_of_ne_zero hξ hmeas hne

/-- Coordinates of a standard Gaussian vector satisfy `E[ξ_i ξ_j] = δ_{ij}`. -/
theorem integral_coord_mul_of_hasLaw_pi_gaussianReal [DecidableEq ι] {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (i j : ι) :
    ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0 := by
  have hae : (fun ω ↦ ξ ω i * ξ ω j) =ᵐ[P]
      fun ω ↦ HasLaw.gaussianVectorHermite hξ hmeas (Pi.single i 1) ω *
        HasLaw.gaussianVectorHermite hξ hmeas (Pi.single j 1) ω := by
    filter_upwards [coeFn_gaussianVectorHermite_single hξ hmeas i,
      coeFn_gaussianVectorHermite_single hξ hmeas j] with ω hi hj
    rw [hi, hj]
  rw [integral_congr_ae hae, integral_gaussianVectorHermite_mul_eq_delta hξ hmeas]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (Pi.single i (1 : ℕ) : ι → ℕ) ≠ Pi.single j 1 := by
      intro h
      have hi := congrFun h i
      simp [hij] at hi
    simp [hij, hne]

/-- Truncated multivariate Hermite polynomial chaos expansion in `L²(P)` (equations `(6)`–`(7)`).
-/
noncomputable def truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) : Lp ℝ 2 P :=
  ∑ α ∈ S, c α • HasLaw.gaussianVectorHermite hξ hmeas α

theorem truncatedPC_def {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    truncatedPC hξ hmeas S c = ∑ α ∈ S, c α • HasLaw.gaussianVectorHermite hξ hmeas α := by
  rfl

/-- Pointwise evaluation of a truncated multivariate Hermite polynomial chaos expansion
(equations `(6)`–`(7)`). -/
noncomputable def truncatedPCEval (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (ξ : ι → ℝ) : ℝ :=
  ∑ α ∈ S, c α * ∏ i : ι, aeval (ξ i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)

theorem truncatedPCEval_def (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (ξ : ι → ℝ) :
    truncatedPCEval S c ξ =
      ∑ α ∈ S, c α * ∏ i : ι, aeval (ξ i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) := by
  rfl

/-- A truncated PC expansion in `L²(P)` agrees a.e. with `ω ↦ truncatedPCEval S c (ξ ω)`. -/
theorem coeFn_truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    ⇑(truncatedPC hξ hmeas S c) =ᵐ[P] fun ω ↦ truncatedPCEval S c (ξ ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [truncatedPC, truncatedPCEval, Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 P
  | @insert α s hα ih =>
    have hsplit : truncatedPC hξ hmeas (insert α s) c =
        c α • HasLaw.gaussianVectorHermite hξ hmeas α + truncatedPC hξ hmeas s c := by
      simp only [truncatedPC, Finset.sum_insert hα]
    rw [hsplit]
    filter_upwards [Lp.coeFn_add (c α • HasLaw.gaussianVectorHermite hξ hmeas α)
      (truncatedPC hξ hmeas s c), Lp.coeFn_smul (c α) (HasLaw.gaussianVectorHermite hξ hmeas α),
      HasLaw.coeFn_gaussianVectorHermite hξ hmeas α, ih] with ω hadd hsmul hbase hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbase, hih,
      truncatedPCEval, truncatedPCEval, Finset.sum_insert hα]

/-- Orthogonal projection onto the multivariate Hermite polynomial chaos basis. -/
theorem inner_gaussianVectorHermite_truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (α : ι → ℕ) :
    inner ℝ (HasLaw.gaussianVectorHermite hξ hmeas α) (truncatedPC hξ hmeas S c) =
      by classical exact if α ∈ S then c α else 0 := by
  classical
  rw [truncatedPC, inner_sum]
  simp only [inner_smul_right, inner_gaussianVectorHermite_eq_delta hξ hmeas,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- Exact mean of a truncated polynomial chaos expansion containing `0 ∈ S`: `E[\tilde{u}] = c_0`.
-/
theorem integral_truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (h0 : (0 : ι → ℕ) ∈ S) :
    ∫ ω, truncatedPC hξ hmeas S c ω ∂P = c 0 := by
  classical
  have hinner :
      inner ℝ (HasLaw.gaussianVectorHermite hξ hmeas (0 : ι → ℕ)) (truncatedPC hξ hmeas S c) =
        ∫ ω, truncatedPC hξ hmeas S c ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianVectorHermite_zero hξ hmeas] with ω hω
    simp [RCLike.inner_apply, conj_trivial, hω]
  rw [← hinner, truncatedPC, inner_sum]
  simp only [inner_smul_right, inner_gaussianVectorHermite_eq_delta hξ hmeas,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, h0, ↓reduceIte]

/-- Parseval identity for a truncated polynomial chaos expansion:
`‖\tilde{u}‖_{L^2(P)}^2 = \sum_{\alpha \in S} c_\alpha^2`. -/
theorem norm_sq_truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    ‖truncatedPC hξ hmeas S c‖ ^ 2 = ∑ α ∈ S, (c α) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, truncatedPC, sum_inner]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [inner_sum]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_gaussianVectorHermite_eq_delta hξ hmeas, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hα, ↓reduceIte, sq]

/-- Exact variance of a truncated polynomial chaos expansion containing `0 ∈ S`:
`E[(\tilde{u} - c_0)^2] = \sum_{\alpha \in S \setminus \{0\}} c_\alpha^2`. -/
theorem variance_truncatedPC {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (h0 : (0 : ι → ℕ) ∈ S) :
    ∫ ω, (truncatedPC hξ hmeas S c ω - c 0) ^ 2 ∂P =
      ∑ α ∈ (by classical exact S.erase 0), (c α) ^ 2 := by
  classical
  have hsub :
      truncatedPC hξ hmeas S c - c 0 • HasLaw.gaussianVectorHermite hξ hmeas 0 =
        truncatedPC hξ hmeas (S.erase 0) c := by
    rw [truncatedPC, truncatedPC, ← Finset.add_sum_erase _ _ h0, add_sub_cancel_left]
  have hae : (fun ω ↦ (truncatedPC hξ hmeas S c ω - c 0) ^ 2) =ᵐ[P]
      fun ω ↦ (truncatedPC hξ hmeas (S.erase 0) c ω) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (truncatedPC hξ hmeas S c)
      (c 0 • HasLaw.gaussianVectorHermite hξ hmeas 0),
      Lp.coeFn_smul (c 0) (HasLaw.gaussianVectorHermite hξ hmeas 0),
      coeFn_gaussianVectorHermite_zero hξ hmeas] with ω hsubFn hsmulFn hω0
    rw [← hsub, hsubFn, Pi.sub_apply, hsmulFn, Pi.smul_apply, smul_eq_mul, hω0, mul_one]
  rw [integral_congr_ae hae, ← norm_sq_truncatedPC hξ hmeas (S.erase 0) c,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [sq]

/-- Pointwise evaluation of a random-field truncated polynomial chaos expansion
(equations `(6)`–`(7)`). -/
noncomputable def fieldTruncatedPCEval {X : Type*}
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (ξ : ι → ℝ) (x : X) : ℝ :=
  truncatedPCEval S (fun α ↦ c α x) ξ

theorem fieldTruncatedPCEval_def {X : Type*}
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (ξ : ι → ℝ) (x : X) :
    fieldTruncatedPCEval S c ξ x = truncatedPCEval S (fun α ↦ c α x) ξ := by
  rfl

/-- Random-field truncated polynomial chaos expansion in `L^2(P)` at each `x : X`
(equations `(6)`–`(7)`). -/
noncomputable def fieldTruncatedPC {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (x : X) : Lp ℝ 2 P :=
  truncatedPC hξ hmeas S (fun α ↦ c α x)

theorem fieldTruncatedPC_def {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (x : X) :
    fieldTruncatedPC hξ hmeas S c x = truncatedPC hξ hmeas S (fun α ↦ c α x) := by
  rfl

/-- At each `x : X`, `fieldTruncatedPC hξ hmeas S c x` agrees a.e. with `fieldTruncatedPCEval`.
-/
theorem coeFn_fieldTruncatedPC {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (x : X) :
    ⇑(fieldTruncatedPC hξ hmeas S c x) =ᵐ[P] fun ω ↦ fieldTruncatedPCEval S c (ξ ω) x :=
  coeFn_truncatedPC hξ hmeas S (fun α ↦ c α x)

/-- Exact mean of a field truncated polynomial chaos expansion containing `0 ∈ S`:
`E[\tilde{u}(x)] = c_0(x)`. -/
theorem integral_fieldTruncatedPC {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (h0 : (0 : ι → ℕ) ∈ S) (x : X) :
    ∫ ω, fieldTruncatedPC hξ hmeas S c x ω ∂P = c 0 x :=
  integral_truncatedPC hξ hmeas S (fun α ↦ c α x) h0

/-- Two-point covariance of a field truncated polynomial chaos expansion containing `0 ∈ S`. -/
theorem covariance_fieldTruncatedPC {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (h0 : (0 : ι → ℕ) ∈ S) (x₁ x₂ : X) :
    ∫ ω, (fieldTruncatedPC hξ hmeas S c x₁ ω - c 0 x₁) *
        (fieldTruncatedPC hξ hmeas S c x₂ ω - c 0 x₂) ∂P =
      ∑ α ∈ (by classical exact S.erase 0), c α x₁ * c α x₂ := by
  classical
  have hsub : ∀ x : X,
      fieldTruncatedPC hξ hmeas S c x - c 0 x • HasLaw.gaussianVectorHermite hξ hmeas 0 =
        fieldTruncatedPC hξ hmeas (S.erase 0) c x := by
    intro x
    rw [fieldTruncatedPC, truncatedPC, fieldTruncatedPC, truncatedPC,
      ← Finset.add_sum_erase _ _ h0, add_sub_cancel_left]
  have hae : (fun ω ↦ (fieldTruncatedPC hξ hmeas S c x₁ ω - c 0 x₁) *
      (fieldTruncatedPC hξ hmeas S c x₂ ω - c 0 x₂)) =ᵐ[P]
      fun ω ↦ fieldTruncatedPC hξ hmeas (S.erase 0) c x₁ ω *
        fieldTruncatedPC hξ hmeas (S.erase 0) c x₂ ω := by
    filter_upwards [Lp.coeFn_sub (fieldTruncatedPC hξ hmeas S c x₁)
      (c 0 x₁ • HasLaw.gaussianVectorHermite hξ hmeas 0),
      Lp.coeFn_smul (c 0 x₁) (HasLaw.gaussianVectorHermite hξ hmeas 0),
      Lp.coeFn_sub (fieldTruncatedPC hξ hmeas S c x₂)
        (c 0 x₂ • HasLaw.gaussianVectorHermite hξ hmeas 0),
      Lp.coeFn_smul (c 0 x₂) (HasLaw.gaussianVectorHermite hξ hmeas 0),
      coeFn_gaussianVectorHermite_zero hξ hmeas] with ω h1s h1m h2s h2m hω0
    rw [← hsub x₁, ← hsub x₂, h1s, h2s, Pi.sub_apply, Pi.sub_apply, h1m, h2m,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hω0, mul_one, mul_one]
  rw [integral_congr_ae hae]
  have hinner :
      inner ℝ (fieldTruncatedPC hξ hmeas (S.erase 0) c x₂)
        (fieldTruncatedPC hξ hmeas (S.erase 0) c x₁) =
      ∫ ω, fieldTruncatedPC hξ hmeas (S.erase 0) c x₁ ω *
        fieldTruncatedPC hξ hmeas (S.erase 0) c x₂ ω ∂P := by
    rw [L2.inner_def]; simp [RCLike.inner_apply, conj_trivial]
  rw [← hinner, fieldTruncatedPC, truncatedPC, fieldTruncatedPC, truncatedPC, sum_inner]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [inner_sum]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_gaussianVectorHermite_eq_delta hξ hmeas, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hα, ↓reduceIte]

/-- Pointwise variance of a field truncated polynomial chaos expansion containing `0 ∈ S`. -/
theorem variance_fieldTruncatedPC {X : Type*} {ξ : Ω → ι → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) (h0 : (0 : ι → ℕ) ∈ S) (x : X) :
    ∫ ω, (fieldTruncatedPC hξ hmeas S c x ω - c 0 x) ^ 2 ∂P =
      ∑ α ∈ (by classical exact S.erase 0), (c α x) ^ 2 :=
  variance_truncatedPC hξ hmeas S (fun α ↦ c α x) h0

omit [Fintype ι] in
/-- Positive semi-definiteness of the truncated polynomial chaos covariance kernel. -/
theorem isCovarianceKernel_fieldTruncatedPC {X : Type*}
    (S : Finset (ι → ℕ)) (c : (ι → ℕ) → X → ℝ) :
    IsCovarianceKernel (fun x₁ x₂ ↦ ∑ α ∈ S, c α x₁ * c α x₂) := by
  let φ : X → EuclideanSpace ℝ S := fun x ↦
    (WithLp.equiv 2 (S → ℝ)).symm (fun α : S ↦ c α.1 x)
  have hEq : (fun x₁ x₂ ↦ ⟪φ x₁, φ x₂⟫) = fun x₁ x₂ ↦ ∑ α ∈ S, c α x₁ * c α x₂ := by
    ext x₁ x₂
    simp only [φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_coe_sort S (fun α ↦ c α x₁ * c α x₂)]
    refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  rw [← hEq]
  exact isCovarianceKernel_inner φ

end PolynomialChaos

/-! ### Gaussian-vector KL moments, Gaussian process structure, and log-normal law -/

section KarhunenLoeveGaussian

variable {X Ω : Type*} [MeasurableSpace Ω]

private lemma hasLaw_finset_sum_pi_gaussianReal {M : ℕ} (a : Fin M → ℝ) (s : Finset (Fin M)) :
    HasLaw (fun y : Fin M → ℝ ↦ ∑ i ∈ s, a i * y i)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk ((a i) ^ 2) (sq_nonneg (a i))))
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) := by
  classical
  let μ : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let v : Fin M → ℝ≥0 := fun i ↦ NNReal.mk ((a i) ^ 2) (sq_nonneg (a i))
  change HasLaw (fun y : Fin M → ℝ ↦ ∑ i ∈ s, a i * y i) (gaussianReal 0 (∑ i ∈ s, v i)) μ
  have hindep : iIndepFun (fun (i : Fin M) (y : Fin M → ℝ) ↦ a i * y i) μ :=
    iIndepFun_pi fun i ↦ (measurable_const.mul measurable_id').aemeasurable
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    exact (gaussianReal_zero_var 0).symm
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    have hterm : HasLaw (fun y : Fin M → ℝ ↦ a i * y i) (gaussianReal 0 (v i)) μ := by
      have hcoord : HasLaw (fun y : Fin M → ℝ ↦ y i) (gaussianReal 0 1) μ :=
        (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0 1) i).hasLaw
      have hmul : HasLaw (fun x : ℝ ↦ a i * x) (gaussianReal (a i * 0) (v i * 1))
          (gaussianReal 0 1) :=
        ⟨(measurable_const.mul measurable_id').aemeasurable, gaussianReal_map_const_mul (a i)⟩
      have hcomp := hmul.comp hcoord
      simpa only [Function.comp_def, mul_zero, mul_one] using hcomp
    have hi_ind : IndepFun (fun y : Fin M → ℝ ↦ a i * y i) (fun y ↦ ∑ j ∈ t, a j * y j) μ :=
      (PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hindep
        (fun j ↦ (measurable_const.mul (measurable_pi_apply j)).aemeasurable) hit).symm
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hi_ind hterm ih
    refine ⟨hterm.aemeasurable.add ih.aemeasurable, ?_⟩
    simpa only [Pi.add_def, add_zero] using hadd

/-- Mean of a truncated KL expansion driven by a standard Gaussian vector `ξ`. -/
theorem integral_truncatedKL_gaussian {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) {ξ : Ω → Fin M → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (x : X) :
    ∫ ω, truncatedKL g₀ lam g (ξ ω) x ∂P = g₀ x := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  exact integral_truncatedKL g₀ lam g ξ
    (fun i ↦ (memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas i).integrable (by norm_num))
    (fun i ↦ integral_coord_of_hasLaw_pi_gaussianReal hξ hmeas i) x

/-- Covariance of a truncated KL expansion driven by a standard Gaussian vector `ξ` with
nonnegative eigenvalues `λ_i`. -/
theorem cov_truncatedKL_gaussian {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) {ξ : Ω → Fin M → ℝ}
    (hLam : ∀ i, 0 ≤ lam i)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (x₁ x₂ : X) :
    ∫ ω, (truncatedKL g₀ lam g (ξ ω) x₁ - g₀ x₁) *
        (truncatedKL g₀ lam g (ξ ω) x₂ - g₀ x₂) ∂P =
      ∑ i : Fin M, lam i * g i x₁ * g i x₂ :=
  cov_truncatedKL g₀ lam g ξ hLam
    (fun i ↦ memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas i)
    (fun i j ↦ integral_coord_mul_of_hasLaw_pi_gaussianReal hξ hmeas i j) x₁ x₂

/-- Pointwise variance of a truncated KL expansion driven by a standard Gaussian vector `ξ` with
nonnegative eigenvalues `λ_i`. -/
theorem var_truncatedKL_gaussian {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) {ξ : Ω → Fin M → ℝ}
    (hLam : ∀ i, 0 ≤ lam i)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (x : X) :
    ∫ ω, (truncatedKL g₀ lam g (ξ ω) x - g₀ x) ^ 2 ∂P =
      ∑ i : Fin M, lam i * (g i x) ^ 2 :=
  var_truncatedKL g₀ lam g ξ hLam
    (fun i ↦ memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas i)
    (fun i j ↦ integral_coord_mul_of_hasLaw_pi_gaussianReal hξ hmeas i j) x

/-- A truncated Karhunen–Loève expansion driven by a standard Gaussian vector `ξ` is a Gaussian
process (`ProbabilityTheory.IsGaussianProcess`). -/
theorem isGaussianProcess_truncatedKL {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) {ξ : Ω → Fin M → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P) :
    IsGaussianProcess (fun x ω ↦ truncatedKL g₀ lam g (ξ ω) x) P := by
  refine IsGaussianProcess.mk fun I ↦ ?_
  have hmeas_rest : AEMeasurable (fun ω (s : I) ↦ truncatedKL g₀ lam g (ξ ω) s) P := by
    refine AEMeasurable.of_eval fun s ↦ ?_
    simp only [truncatedKL]
    refine AEMeasurable.const_add ?_ _
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp_aemeasurable hξ.aemeasurable).const_mul _
  refine HasGaussianLaw.mk hmeas_rest (isGaussian_of_map_eq_gaussianReal fun L ↦ ?_)
  let c₀ : ℝ := L (fun s : I ↦ g₀ s)
  let a : Fin M → ℝ := fun i ↦ Real.sqrt (lam i) * L (fun s : I ↦ g i s)
  have hsum := (hasLaw_finset_sum_pi_gaussianReal a Finset.univ).comp hξ
  have hshift := gaussianReal_add_const hsum c₀
  have hcomp : L ∘ (fun ω (s : I) ↦ truncatedKL g₀ lam g (ξ ω) s) =
      fun ω ↦ (∑ i : Fin M, a i * ξ ω i) + c₀ := by
    ext ω
    have hvec : (fun s : I ↦ truncatedKL g₀ lam g (ξ ω) s) =
        (fun s : I ↦ g₀ s) + ∑ i : Fin M, (Real.sqrt (lam i) * ξ ω i) • (fun s : I ↦ g i s) := by
      ext s
      simp only [truncatedKL, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine congrArg (g₀ s + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    simp only [Function.comp_apply, hvec, map_add, map_sum, map_smul, smul_eq_mul, c₀, a]
    rw [add_comm c₀]
    refine congrArg (· + c₀) (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine ⟨0 + c₀, ∑ i : Fin M, (⟨(a i) ^ 2, sq_nonneg (a i)⟩ : ℝ≥0), ?_⟩
  change (P.map (fun ω (s : I) ↦ truncatedKL g₀ lam g (ξ ω) s)).map L = _
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmeas_rest, hcomp]
  exact hshift.map_eq

/-- Pointwise log-normal law of `lognormalTruncatedKL g₀ lam g (ξ ω) x` for standard Gaussian `ξ`
and nonnegative eigenvalues `λ_i`. -/
theorem hasLaw_lognormalTruncatedKL {M : ℕ} {P : Measure Ω}
    (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) {ξ : Ω → Fin M → ℝ}
    (hLam : ∀ i, 0 ≤ lam i)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    (x : X) :
    HasLaw (fun ω ↦ lognormalTruncatedKL g₀ lam g (ξ ω) x)
      (TauCeti.Probability.logNormalMeasure (g₀ x)
        (∑ i : Fin M, lam i * (g i x) ^ 2).toNNReal) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hgl : HasGaussianLaw (fun ω ↦ truncatedKL g₀ lam g (ξ ω) x) P :=
    (isGaussianProcess_truncatedKL g₀ lam g hξ).hasGaussianLaw_eval x
  have hmap : P.map (fun ω ↦ truncatedKL g₀ lam g (ξ ω) x) =
      gaussianReal (g₀ x) (∑ i : Fin M, lam i * (g i x) ^ 2).toNNReal := by
    rw [hgl.map_eq_gaussianReal, integral_truncatedKL_gaussian g₀ lam g hξ hmeas x,
      variance_eq_integral hgl.aemeasurable,
      integral_truncatedKL_gaussian g₀ lam g hξ hmeas x,
      var_truncatedKL_gaussian g₀ lam g hLam hξ hmeas x]
  exact hasLaw_lognormalField (g := fun x' ω' ↦ truncatedKL g₀ lam g (ξ ω') x') (x := x)
    ⟨hgl.aemeasurable, hmap⟩

end KarhunenLoeveGaussian

end Papers.arxiv_2103_03316
