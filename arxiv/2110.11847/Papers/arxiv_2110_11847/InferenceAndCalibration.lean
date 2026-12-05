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

public import PaperLib.Probability.Filtering.InnovationLikelihood
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2110_11847.Discretisation

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Information Operator, White-Noise Approximations, and Output-Scale Quasi-MLE Calibration

Formalization of Sections 4.2, 4.4, 4.5, Supplement C, and Supplement D of Krämer, Schmidt, and
Hennig, *Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations*
(`arXiv:2110.11847v1`):

1. **PDE information operator and white-noise approximations (Sections 4.2, 4.5, Supplement D)**:
   - Nonlinear PDE residual operator `pdeResidual` (`eq:discrete_likelihood`,
     `eq:information-operator-supplement`).
   - Semilinear PDE white-noise measurement model `semilinearResidualMean` and
     `hasLaw_semilinearWhiteNoiseResidual` (`eq:semilinear_pde`, `eq:white_noise_information`).
   - Linear PDE white-noise measurement model `linearPdeResidual` and
     `hasLaw_linearWhiteNoiseResidual` (`eq:linear-pde-residual` and Supplement D.1).
   - Fully nonlinear PDE vector field $\tilde{F}(t, U, \xi)$, exact Fréchet derivative Jacobian
     matrices $H_U = \mathrm{diag}(\partial_u F) + \mathrm{diag}(\partial_v F) D$ and
     $H_\xi = \mathrm{diag}(\partial_v F)$ (`hasFDerivAt_nonlinearVectorField`), and white-noise
     Gaussian residual law `hasLaw_nonlinearWhiteNoiseResidual`
     (`eq:linearised-pde-information-white`).
2. **Multiplicative $\gamma^2$-scaling of Kalman covariances (Supplement C, Claim (i))**:
   - Scaling initial covariance $\Pi_0$, process noise $\Theta_k$, and observation noise $R_k$ by
     $\gamma^2$ ($\gamma \ne 0$) scales every filtered covariance (`filteredCov_smul_sq`),
     predicted covariance (`predictedCov_smul_sq`), and innovation covariance
     (`seqInnovCov_smul_sq`) by $\gamma^2$ while leaving the Kalman gain invariant
     (`seqKalmanGain_smul_sq`).
3. **Quasi-maximum-likelihood estimation of the output scale $\gamma$ (Section 5 Eq. 32,
   Supplement C, Claim (ii))**:
   - Exact bridge between `pnmolQuasiNegLogLik` and `ProbabilityTheory.gaussianInnovLogLikelihood`
     (`pnmolQuasiNegLogLik_eq_neg_two_mul_innovLogLik`), global optimality of
     `quasiMleOutputScaleSq` (`pnmolQuasiNegLogLik_ge_quasiMle`,
     `pnmolQuasiNegLogLik_eq_iff_quasiMle`), and an explicit counterexample
     `exists_erratum_eq44_negLogLik_unbounded_below` showing that the minus-sign typo in
     Supplement C (`pnmol_paper.tex:845`) makes the negative log-likelihood unbounded below on
     $(0, \infty)$.

## Main declarations

- `Papers.«arxiv-2110.11847».pdeResidual`,
  `Papers.«arxiv-2110.11847».semilinearResidualMean`,
  `Papers.«arxiv-2110.11847».hasLaw_semilinearWhiteNoiseResidual`
- `Papers.«arxiv-2110.11847».linearPdeResidual`,
  `Papers.«arxiv-2110.11847».hasLaw_linearWhiteNoiseResidual`,
  `Papers.«arxiv-2110.11847».nonlinearVectorField`,
  `Papers.«arxiv-2110.11847».hasFDerivAt_nonlinearVectorField`,
  `Papers.«arxiv-2110.11847».linearisedPdeResidual`,
  `Papers.«arxiv-2110.11847».hasLaw_nonlinearWhiteNoiseResidual`
- `Papers.«arxiv-2110.11847».filteredCov_smul_sq`,
  `Papers.«arxiv-2110.11847».predictedCov_smul_sq`,
  `Papers.«arxiv-2110.11847».seqInnovCov_smul_sq`,
  `Papers.«arxiv-2110.11847».seqKalmanGain_smul_sq`
- `Papers.«arxiv-2110.11847».pnmolQuasiNegLogLik`,
  `Papers.«arxiv-2110.11847».quasiMleOutputScaleSq`,
  `Papers.«arxiv-2110.11847».pnmolQuasiNegLogLik_ge_quasiMle`,
  `Papers.«arxiv-2110.11847».pnmolQuasiNegLogLik_eq_iff_quasiMle`,
  `Papers.«arxiv-2110.11847».exists_erratum_eq44_negLogLik_unbounded_below`

## Source correspondence

- `\label{eq:discrete_likelihood}` (`pnmol_paper.tex:428-431`): `pdeResidual`.
- `\label{eq:semilinear_pde}`, `\label{eq:white_noise_information}` (`pnmol_paper.tex:513-523`):
  `semilinearResidualMean`, `hasLaw_semilinearWhiteNoiseResidual`.
- `\label{eq:linear-pde-residual}`, `\label{eq:linearised-pde-information-white}`
  (`pnmol_paper.tex:861-910`): `linearPdeResidual`, `hasLaw_linearWhiteNoiseResidual`,
  `nonlinearVectorField`, `hasFDerivAt_nonlinearVectorField`, `linearisedPdeResidual`,
  `hasLaw_nonlinearWhiteNoiseResidual`.
- `\label{eq:quasi_mle_output_scale}`, `\label{sec:output-scale-calibration}`
  (`pnmol_paper.tex:565-569`, `800-848`): `filteredCov_smul_sq`, `predictedCov_smul_sq`,
  `seqInnovCov_smul_sq`, `seqKalmanGain_smul_sq`, `pnmolQuasiNegLogLik`,
  `pnmolQuasiNegLogLik_eq_neg_two_mul_innovLogLik`, `quasiMleOutputScaleSq`,
  `pnmolQuasiNegLogLik_ge_quasiMle`, `pnmolQuasiNegLogLik_eq_iff_quasiMle`,
  `exists_erratum_eq44_negLogLik_unbounded_below`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability WithLp
open scoped BigOperators MatrixOrder NNReal

namespace Papers.arxiv_2110_11847

/-! ### 1. Information Operator and White-Noise Approximations (Sections 4.2, 4.5, Supplement D) -/

section WhiteNoiseInformation

variable {Ω_x ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PDE information operator / residual (Eqs. 17, 20, 33):
$r(t) = \dot{U}(t) - F(t, \mathbb{X}, U(t), D U(t) + \xi(t))$. -/
def pdeResidual (F : ℝ → Ω_x → ℝ → ℝ → ℝ) (xs : ι → Ω_x) (D : Matrix ι ι ℝ)
    (t : ℝ) (U Udot ξ : ι → ℝ) : ι → ℝ :=
  fun i ↦ Udot i - F t (xs i) (U i) ((D *ᵥ U + ξ) i)

omit [DecidableEq ι] in
/-- Coordinate evaluation of `pdeResidual`. -/
@[simp, grind =]
lemma pdeResidual_apply (F : ℝ → Ω_x → ℝ → ℝ → ℝ) (xs : ι → Ω_x) (D : Matrix ι ι ℝ)
    (t : ℝ) (U Udot ξ : ι → ℝ) (i : ι) :
    pdeResidual F xs D t U Udot ξ i = Udot i - F t (xs i) (U i) ((D *ᵥ U + ξ) i) := rfl

/-- Deterministic mean residual $\rho(\vec{U}(t)) = \dot{U}(t) - D U(t) - f(U(t))$ for the
semilinear PDE $F_{\mathrm{semi}}(t, x, u, \mathcal{D}u) = \mathcal{D}u + f(u)$
(Eqs. 27–28b). -/
def semilinearResidualMean (D : Matrix ι ι ℝ) (f : ℝ → ℝ)
    (U Udot : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Udot.ofLp i - (D *ᵥ U.ofLp) i - f (U.ofLp i)

omit [DecidableEq ι] in
/-- Coordinate evaluation of `semilinearResidualMean`. -/
@[simp, grind =]
lemma semilinearResidualMean_apply (D : Matrix ι ι ℝ) (f : ℝ → ℝ)
    (U Udot : EuclideanSpace ℝ ι) (i : ι) :
    (semilinearResidualMean D f U Udot).ofLp i = Udot.ofLp i - (D *ᵥ U.ofLp) i - f (U.ofLp i) := rfl

omit [DecidableEq ι] in
/-- For the semilinear PDE $F_{\mathrm{semi}}(t, x, u, v) = v + f(u)$, the residual splits as
$r(\vec{U}, \xi) = \rho(\vec{U}) - \xi$. -/
lemma pdeResidual_semilinear_eq (xs : ι → Ω_x) (D : Matrix ι ι ℝ) (f : ℝ → ℝ)
    (t : ℝ) (U Udot : EuclideanSpace ℝ ι) (ξ : ι → ℝ) :
    pdeResidual (fun _ _ u v ↦ v + f u) xs D t U.ofLp Udot.ofLp ξ =
      (semilinearResidualMean D f U Udot).ofLp - ξ := by
  ext i
  simp [pdeResidual_apply, semilinearResidualMean_apply]
  ring

/-- **Semilinear white-noise likelihood (Section 4.5, Eq. 28a)**:
Under the white-noise approximation $\xi \sim \mathcal{N}(0, \gamma^2 E)$ with $E \succeq 0$,
the semilinear PDE residual $r_{\mathrm{white}} = \dot{U} - F_{\mathrm{semi}}(\cdot, \mathbb{X},
U, D U + \xi) = \rho(\vec{U}) - \xi$ is distributed as $\mathcal{N}(\rho(\vec{U}), \gamma^2 E)$. -/
theorem hasLaw_semilinearWhiteNoiseResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (xs : ι → Ω_x) (D : Matrix ι ι ℝ) (f : ℝ → ℝ) (t : ℝ)
    (U Udot : EuclideanSpace ℝ ι) {E : Matrix ι ι ℝ} (hE : E.PosSemidef) (γ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (γ ^ 2 • E)) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2
        (pdeResidual (fun _ _ u v ↦ v + f u) xs D t U.ofLp Udot.ofLp (ξ ω).ofLp))
      (multivariateGaussian (semilinearResidualMean D f U Udot) (γ ^ 2 • E)) P := by
  have hcov_psd : (γ ^ 2 • E).PosSemidef := hE.smul (sq_nonneg γ)
  have heq : (fun ω ↦ WithLp.toLp 2
      (pdeResidual (fun _ _ u v ↦ v + f u) xs D t U.ofLp Udot.ofLp (ξ ω).ofLp)) =
      fun ω ↦ semilinearResidualMean D f U Udot + (-1 : ℝ) • ξ ω := by
    ext ω i
    simp [pdeResidual_apply, semilinearResidualMean_apply]
    ring
  rw [heq]
  have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hcov_psd (semilinearResidualMean D f U Udot) (-1 : ℝ)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦
      semilinearResidualMean D f U Udot + (-1 : ℝ) • z) := by fun_prop
  refine ⟨hmeas.comp_aemeasurable hξ.aemeasurable, ?_⟩
  have hmap_comp := AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hξ.aemeasurable
  have hmap : P.map (fun ω ↦ semilinearResidualMean D f U Udot + (-1 : ℝ) • ξ ω) =
      multivariateGaussian (semilinearResidualMean D f U Udot) (γ ^ 2 • E) := by
    calc P.map (fun ω ↦ semilinearResidualMean D f U Udot + (-1 : ℝ) • ξ ω)
        = (P.map ξ).map (fun z : EuclideanSpace ℝ ι ↦
            semilinearResidualMean D f U Udot + (-1 : ℝ) • z) := hmap_comp.symm
      _ = multivariateGaussian (semilinearResidualMean D f U Udot) (γ ^ 2 • E) := by
            rw [hξ.map_eq, haff]; simp
  exact hmap

/-- Linear PDE residual (Supplement D.1, Eq. 47) for
$F(t, x, u, \mathcal{D}u) = A u + B \mathcal{D}u$:
$r_{\mathrm{linear}} = \dot{U} - A U - B D U - B \xi$. -/
def linearPdeResidual (A B D : Matrix ι ι ℝ) (U Udot ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Udot.ofLp - A *ᵥ U.ofLp - B *ᵥ (D *ᵥ U.ofLp) - B *ᵥ ξ.ofLp)

/-- **Linear white-noise likelihood (Supplement D.1, Eq. 48)**:
If $\xi \sim \mathcal{N}(0, \gamma^2 E)$ with $E \succeq 0$, then the linear PDE white-noise
residual $r_{\mathrm{linear}}$ is Gaussian with mean $\dot{U} - A U - B D U$ and covariance
$\gamma^2 B E B^\top$ (reducing to $B E B^\top$ at $\gamma = 1$). -/
theorem hasLaw_linearWhiteNoiseResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B D : Matrix ι ι ℝ) (U Udot : EuclideanSpace ℝ ι)
    {E : Matrix ι ι ℝ} (hE : E.PosSemidef) (γ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (γ ^ 2 • E)) P) :
    HasLaw (fun ω ↦ linearPdeResidual A B D U Udot (ξ ω))
      (multivariateGaussian
        (WithLp.toLp 2 (Udot.ofLp - A *ᵥ U.ofLp - B *ᵥ (D *ᵥ U.ofLp)))
        (γ ^ 2 • (B * E * Bᵀ))) P := by
  let μ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Udot.ofLp - A *ᵥ U.ofLp - B *ᵥ (D *ᵥ U.ofLp))
  have heq : (fun ω ↦ linearPdeResidual A B D U Udot (ξ ω)) =
      fun ω ↦ (-B).toEuclideanLin (ξ ω) + μ₀ := by
    ext ω i
    simp [linearPdeResidual, μ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      sub_eq_add_neg, add_comm]
  rw [heq]
  have hcov_psd : (γ ^ 2 • E).PosSemidef := hE.smul (sq_nonneg γ)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦ (-B).toEuclideanLin z + μ₀) :=
    ((-B).toEuclideanLin.toContinuousLinearMap).measurable.add measurable_const
  have hmat : (-B) * (γ ^ 2 • E) * (-B)ᵀ = γ ^ 2 • (B * E * Bᵀ) := by
    simp
  refine ⟨hmeas.comp_aemeasurable hξ.aemeasurable, ?_⟩
  have hmap_comp := AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hξ.aemeasurable
  calc P.map (fun ω ↦ (-B).toEuclideanLin (ξ ω) + μ₀)
      = (P.map ξ).map (fun z : EuclideanSpace ℝ ι ↦ (-B).toEuclideanLin z + μ₀) := hmap_comp.symm
    _ = multivariateGaussian μ₀ (γ ^ 2 • (B * E * Bᵀ)) := by
          rw [hξ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian
            (0 : EuclideanSpace ℝ ι) hcov_psd (-B) μ₀, hmat, map_zero, zero_add]

/-- Discretised nonlinear PDE vector field $\tilde{F}(t, U, \xi)_i = F(t, x_i, U_i, (D U + \xi)_i)$
(Supplement D.2, Eq. 49). -/
def nonlinearVectorField (F : ℝ → Ω_x → ℝ → ℝ → ℝ) (xs : ι → Ω_x) (D : Matrix ι ι ℝ)
    (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i ↦ F t (xs i) (p.1 i) ((D *ᵥ p.1 + p.2) i)

/-- **Taylor-series linearisation of $\tilde{F}$ (Supplement D.2, Eq. 50)**:
If $x \mapsto F(t, x_i, x.1, x.2)$ has partial derivatives $\partial_u F_i$ and $\partial_v F_i$
at $(\eta_{U, i}, (D \eta_U + \eta_\xi)_i)$, then $\tilde{F}(t, \cdot, \cdot)$ is Fréchet
differentiable at $(\eta_U, \eta_\xi)$ with Jacobians
$H_U = \mathrm{diag}(\partial_u F) + \mathrm{diag}(\partial_v F) D$ and
$H_\xi = \mathrm{diag}(\partial_v F)$. -/
theorem hasFDerivAt_nonlinearVectorField (F : ℝ → Ω_x → ℝ → ℝ → ℝ) (xs : ι → Ω_x)
    (D : Matrix ι ι ℝ) (t : ℝ) (ηU ηξ : ι → ℝ) (dfu dfv : ι → ℝ)
    (hF : ∀ i : ι, HasFDerivAt (fun q : ℝ × ℝ ↦ F t (xs i) q.1 q.2)
      ((dfu i) • ContinuousLinearMap.fst ℝ ℝ ℝ + (dfv i) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ηU i, (D *ᵥ ηU + ηξ) i)) :
    let HU : Matrix ι ι ℝ := Matrix.diagonal dfu + Matrix.diagonal dfv * D
    let Hξ : Matrix ι ι ℝ := Matrix.diagonal dfv
    HasFDerivAt (nonlinearVectorField F xs D t)
      { toFun := fun δ : (ι → ℝ) × (ι → ℝ) ↦ HU *ᵥ δ.1 + Hξ *ᵥ δ.2
        map_add' := fun δ₁ δ₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]; abel
        map_smul' := fun (c : ℝ) δ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply, smul_add]
        cont := by fun_prop }
      (ηU, ηξ) := by
  intro HU Hξ
  let dg : ι → ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ × ℝ := fun i ↦
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).prod
      { toFun := fun δ : (ι → ℝ) × (ι → ℝ) ↦ (D *ᵥ δ.1 + δ.2) i
        map_add' := fun δ₁ δ₂ ↦ by simp [Matrix.mulVec_add]; ring
        map_smul' := fun (c : ℝ) δ ↦ by simp [Matrix.mulVec_smul]; ring
        cont := by fun_prop }
  let df : ι → ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ := fun i ↦
    ((dfu i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (dfv i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dg i)
  have hpi : HasFDerivAt (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i : ι ↦
      F t (xs i) (p.1 i) ((D *ᵥ p.1 + p.2) i)) (ContinuousLinearMap.pi df) (ηU, ηξ) := by
    rw [hasFDerivAt_pi]
    intro i
    let g_i : (ι → ℝ) × (ι → ℝ) → ℝ × ℝ := fun p ↦ (p.1 i, (D *ᵥ p.1 + p.2) i)
    have hg_i : HasFDerivAt g_i (dg i) (ηU, ηξ) := by
      refine HasFDerivAt.prodMk ?_ ?_
      · exact ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt
      · let L_i : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
          { toFun := fun δ : (ι → ℝ) × (ι → ℝ) ↦ (D *ᵥ δ.1 + δ.2) i
            map_add' := fun δ₁ δ₂ ↦ by simp [Matrix.mulVec_add]; ring
            map_smul' := fun (c : ℝ) δ ↦ by simp [Matrix.mulVec_smul]; ring }
        exact L_i.toContinuousLinearMap.hasFDerivAt
    exact (hF i).comp (ηU, ηξ) hg_i
  convert hpi using 1
  · rfl
  · apply ContinuousLinearMap.ext
    rintro ⟨δU, δξ⟩
    funext i
    dsimp only [HU, Hξ]
    simp [df, dg, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    ring

/-- Linearised nonlinear PDE residual (Supplement D.2, Eq. 51):
$r_{\mathrm{nonlinear}} = \dot{U} - H_U U - H_\xi \xi - b$. -/
def linearisedPdeResidual (HU Hξ : Matrix ι ι ℝ) (b U Udot ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Udot.ofLp - HU *ᵥ U.ofLp - Hξ *ᵥ ξ.ofLp - b.ofLp)

/-- **Nonlinear white-noise likelihood (Supplement D.2, Eq. 52)**:
If $\xi \sim \mathcal{N}(0, \gamma^2 E)$ with $E \succeq 0$, then the linearised PDE white-noise
residual $r_{\mathrm{nonlinear}}$ is Gaussian with mean $\dot{U} - H_U U - b$ and covariance
$\gamma^2 H_\xi E H_\xi^\top$ (reducing to $H_\xi E H_\xi^\top$ at $\gamma = 1$). -/
theorem hasLaw_nonlinearWhiteNoiseResidual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (HU Hξ : Matrix ι ι ℝ) (b U Udot : EuclideanSpace ℝ ι)
    {E : Matrix ι ι ℝ} (hE : E.PosSemidef) (γ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian 0 (γ ^ 2 • E)) P) :
    HasLaw (fun ω ↦ linearisedPdeResidual HU Hξ b U Udot (ξ ω))
      (multivariateGaussian
        (WithLp.toLp 2 (Udot.ofLp - HU *ᵥ U.ofLp - b.ofLp))
        (γ ^ 2 • (Hξ * E * Hξᵀ))) P := by
  let μ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Udot.ofLp - HU *ᵥ U.ofLp - b.ofLp)
  have heq : (fun ω ↦ linearisedPdeResidual HU Hξ b U Udot (ξ ω)) =
      fun ω ↦ (-Hξ).toEuclideanLin (ξ ω) + μ₀ := by
    ext ω i
    simp [linearisedPdeResidual, μ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
    ring
  rw [heq]
  have hcov_psd : (γ ^ 2 • E).PosSemidef := hE.smul (sq_nonneg γ)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦ (-Hξ).toEuclideanLin z + μ₀) :=
    ((-Hξ).toEuclideanLin.toContinuousLinearMap).measurable.add measurable_const
  have hmat : (-Hξ) * (γ ^ 2 • E) * (-Hξ)ᵀ = γ ^ 2 • (Hξ * E * Hξᵀ) := by
    simp
  refine ⟨hmeas.comp_aemeasurable hξ.aemeasurable, ?_⟩
  have hmap_comp := AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hξ.aemeasurable
  calc P.map (fun ω ↦ (-Hξ).toEuclideanLin (ξ ω) + μ₀)
      = (P.map ξ).map (fun z : EuclideanSpace ℝ ι ↦ (-Hξ).toEuclideanLin z + μ₀) := hmap_comp.symm
    _ = multivariateGaussian μ₀ (γ ^ 2 • (Hξ * E * Hξᵀ)) := by
          rw [hξ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian
            (0 : EuclideanSpace ℝ ι) hcov_psd (-Hξ) μ₀, hmat, map_zero, zero_add]

end WhiteNoiseInformation

/-! ### 2. Multiplicative $\gamma^2$-Scaling of Kalman Covariances (Supplement C, Claim (i)) -/

section KalmanGammaScaling

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

private lemma matrix_inv_smul_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix n n ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · have hcM : IsUnit (c • M).det := by
      rw [Matrix.det_smul]
      exact (hc.isUnit.pow _).mul hM
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hM]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
      rintro ⟨_, hM'⟩
      exact hM (isUnit_iff_ne_zero.mpr hM')
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcM, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

omit [Fintype nz] [DecidableEq nx] [DecidableEq nz] in
/-- Single-step innovation covariance scales by $\gamma^2$:
$R_e(H, \gamma^2 R, \gamma^2 P) = \gamma^2 R_e(H, R, P)$. -/
theorem kalmanInnovCov_smul_sq (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ)
    (γ : ℝ) :
    kalmanInnovCov H (γ ^ 2 • R) (γ ^ 2 • P) = γ ^ 2 • kalmanInnovCov H R P := by
  simp only [kalmanInnovCov_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

omit [DecidableEq nx] in
/-- Single-step Kalman gain is invariant under $\gamma^2$-scaling ($\gamma \ne 0$):
$K^*(H, \gamma^2 R, \gamma^2 P) = K^*(H, R, P)$. -/
theorem kalmanFilterGain_smul_sq (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) :
    kalmanFilterGain H (γ ^ 2 • R) (γ ^ 2 • P) = kalmanFilterGain H R P := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
    kalmanInnovCov_smul_sq, matrix_inv_smul_of_ne_zero hγ2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hγ2, one_smul]

/-- Single-step measurement-update covariance scales by $\gamma^2$ ($\gamma \ne 0$):
$\mathcal{U}(H, \gamma^2 R, \gamma^2 P) = \gamma^2 \mathcal{U}(H, R, P)$. -/
theorem kalmanMeasUpdateCov_smul_sq (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) :
    kalmanMeasUpdateCov H (γ ^ 2 • R) (γ ^ 2 • P) = γ ^ 2 • kalmanMeasUpdateCov H R P := by
  rw [kalmanMeasUpdateCov_def, kalmanMeasUpdateCov_def, kalmanFilterGain_smul_sq H R P hγ,
    Matrix.mul_smul]

omit [DecidableEq nx] in
/-- Single-step time-update covariance scales by $\gamma^2$:
$\mathcal{T}(F, G, \gamma^2 \Theta, \gamma^2 P) = \gamma^2 \mathcal{T}(F, G, \Theta, P)$. -/
theorem kalmanTimeUpdateCov_smul_sq (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Θ : Matrix nw nw ℝ) (Pfilt : Matrix nx nx ℝ) (γ : ℝ) :
    kalmanTimeUpdateCov F G (γ ^ 2 • Θ) (γ ^ 2 • Pfilt) =
      γ ^ 2 • kalmanTimeUpdateCov F G Θ Pfilt := by
  simp only [kalmanTimeUpdateCov_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- **Supplement C, Claim (i) — Filtered covariance $\gamma^2$-scaling**:
For every step $k \in \mathbb{N}$ and $\gamma \ne 0$, scaling $\Pi_0, \Theta_k, R_k$ by $\gamma^2$
scales the filtered covariance $C_k = P_{k|k}$ by $\gamma^2$: $C_k = \gamma^2 \breve{C}_k$. -/
theorem filteredCov_smul_sq (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    filteredCov (γ ^ 2 • P₀) F G (fun j ↦ γ ^ 2 • Θ j) H (fun j ↦ γ ^ 2 • R j) k =
      γ ^ 2 • filteredCov P₀ F G Θ H R k := by
  induction k with
  | zero => simp [filteredCov_zero]
  | succ k ih =>
    rw [filteredCov_succ, filteredCov_succ, predictedCov_apply, predictedCov_apply, ih,
      kalmanTimeUpdateCov_smul_sq, kalmanMeasUpdateCov_smul_sq _ _ _ hγ]

/-- **Supplement C, Claim (i) — Predicted covariance $\gamma^2$-scaling**:
$P_{k+1|k} = \gamma^2 \breve{P}_{k+1|k}$ for all $k \in \mathbb{N}$ and $\gamma \ne 0$. -/
theorem predictedCov_smul_sq (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    predictedCov (γ ^ 2 • P₀) F G (fun j ↦ γ ^ 2 • Θ j) H (fun j ↦ γ ^ 2 • R j) k =
      γ ^ 2 • predictedCov P₀ F G Θ H R k := by
  rw [predictedCov_apply, predictedCov_apply, filteredCov_smul_sq P₀ F G Θ H R hγ k,
    kalmanTimeUpdateCov_smul_sq]

/-- **Supplement C, Claim (i) — Innovation covariance $\gamma^2$-scaling**:
$S_k = \gamma^2 \breve{S}_k$ for all $k \in \mathbb{N}$ and $\gamma \ne 0$
(Supplement C, line 837). -/
theorem seqInnovCov_smul_sq (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    seqInnovCov (γ ^ 2 • P₀) F G (fun j ↦ γ ^ 2 • Θ j) H (fun j ↦ γ ^ 2 • R j) k =
      γ ^ 2 • seqInnovCov P₀ F G Θ H R k := by
  rw [seqInnovCov_def, seqInnovCov_def]
  dsimp only
  rw [predictedCov_smul_sq P₀ F G Θ H R hγ k, kalmanInnovCov_smul_sq]

/-- **Supplement C, Claim (i) — Kalman gain $\gamma$-invariance**:
$K_k = \breve{K}_k$ for all $k \in \mathbb{N}$ and $\gamma \ne 0$. -/
theorem seqKalmanGain_smul_sq (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    seqKalmanGain (γ ^ 2 • P₀) F G (fun j ↦ γ ^ 2 • Θ j) H (fun j ↦ γ ^ 2 • R j) k =
      seqKalmanGain P₀ F G Θ H R k := by
  rw [seqKalmanGain_def, seqKalmanGain_def]
  dsimp only
  rw [predictedCov_smul_sq P₀ F G Θ H R hγ k, kalmanFilterGain_smul_sq _ _ _ hγ]

end KalmanGammaScaling

/-! ### 3. Quasi-Maximum-Likelihood Estimation of Output Scale $\gamma$ (Section 5 Eq. 32,
Supplement C) -/

section QuasiMleOutputScale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Corrected negative log-likelihood objective (up to additive $\gamma$-independent constants) for
output-scale calibration over $k = 0, \dots, K$ with unscaled innovation covariances $\breve{S}_k$
and innovation means $m_k = \mathbb{E}[r(t_k)]$:
$$\ell_{\mathrm{QMLE}}(\gamma) = \frac{1}{2} \left( \frac{1}{\gamma^2} \sum_{k=0}^K
m_k^\top \breve{S}_k^{-1} m_k + (K + 1)(N + 1) \log(\gamma^2) \right).$$ -/
def pnmolQuasiNegLogLik (K : ℕ) (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ)
    (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 / γ ^ 2) * (∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k)) +
      ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.log (γ ^ 2))

/-- Exact bridge between `pnmolQuasiNegLogLik` and `ProbabilityTheory.gaussianInnovLogLikelihood`
evaluated at $x = 0$, innovations $e_k = -m_k$, and scaled covariances $R_{e,k} = \gamma^2
\breve{S}_k$ when each $\breve{S}_k \succ 0$ and $\gamma \ne 0$. -/
theorem pnmolQuasiNegLogLik_eq_neg_two_mul_innovLogLik (K : ℕ) (S_breve : ℕ → Matrix ι ι ℝ)
    (m : ℕ → ι → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hS : ∀ k ∈ Finset.range (K + 1), (S_breve k).PosDef) :
    -2 * gaussianInnovLogLikelihood (K + 1) (fun k ↦ γ ^ 2 • S_breve k) (fun k ↦ -m k) =
      2 * pnmolQuasiNegLogLik K S_breve m γ +
        ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) +
        ∑ k ∈ Finset.range (K + 1), Real.log (S_breve k).det := by
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hγ2_ne : γ ^ 2 ≠ 0 := hγ2_pos.ne'
  rw [gaussianInnovLogLikelihood_eq_neg_half_mul, pnmolQuasiNegLogLik]
  have hterm : ∑ k ∈ Finset.range (K + 1),
      (Real.log (γ ^ 2 • S_breve k).det +
        dotProduct (-m k) ((γ ^ 2 • S_breve k)⁻¹ *ᵥ (-m k))) =
      ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.log (γ ^ 2) +
        ∑ k ∈ Finset.range (K + 1), Real.log (S_breve k).det +
        (1 / γ ^ 2) * ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k) := by
    have hcongr : ∀ k ∈ Finset.range (K + 1),
        Real.log (γ ^ 2 • S_breve k).det +
          dotProduct (-m k) ((γ ^ 2 • S_breve k)⁻¹ *ᵥ (-m k)) =
        (Fintype.card ι : ℝ) * Real.log (γ ^ 2) + Real.log (S_breve k).det +
          (1 / γ ^ 2) * dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k) := by
      intro k hk
      have hdet_pos : 0 < (S_breve k).det := (hS k hk).det_pos
      have hdet : Real.log (γ ^ 2 • S_breve k).det =
          (Fintype.card ι : ℝ) * Real.log (γ ^ 2) + Real.log (S_breve k).det := by
        rw [Matrix.det_smul, Real.log_mul (pow_ne_zero _ hγ2_ne) hdet_pos.ne', Real.log_pow]
      have hquad : dotProduct (-m k) ((γ ^ 2 • S_breve k)⁻¹ *ᵥ (-m k)) =
          (1 / γ ^ 2) * dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k) := by
        rw [matrix_inv_smul_of_ne_zero hγ2_ne, Matrix.smul_mulVec, Matrix.mulVec_neg,
          neg_dotProduct, dotProduct_smul, dotProduct_neg, smul_eq_mul]
        ring
      rw [hdet, hquad]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hterm]
  push_cast
  ring

/-- **Quasi-maximum-likelihood output-scale estimator $\hat{\gamma}^2$ (Section 5, Eq. 32)**:
$$\hat{\gamma}^2 := \frac{1}{(N+1)(K+1)} \sum_{k=0}^K \|\mathbb{E}[r(t_k)]\|_{\breve{S}_k^{-1}}^2.$$
(Here $\breve{S}_k$ is the unscaled innovation covariance so $S_k = \gamma^2 \breve{S}_k$, making
$\hat{\gamma}^2$ well-defined without circular dependence on $\gamma$.) -/
def quasiMleOutputScaleSq (K : ℕ) (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ) : ℝ :=
  (1 / ((Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ))) *
    ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k)

/-- Definitional unfolding of `quasiMleOutputScaleSq`. -/
lemma quasiMleOutputScaleSq_def (K : ℕ) (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ) :
    quasiMleOutputScaleSq K S_breve m =
      (1 / ((Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k) := rfl

/-- **Global optimality of $\hat{\gamma}^2$ (Section 5 Eq. 32 & Supplement C, Claim (ii))**:
When the grid `ι` is nonempty ($N + 1 \ge 1$) and the total Mahalanobis quadratic form
$Q = \sum_{k=0}^K m_k^\top \breve{S}_k^{-1} m_k > 0$, the quasi-MLE variance
$\hat{\gamma}^2 > 0$ globally minimizes `pnmolQuasiNegLogLik K S_breve m` over all $\gamma \ne 0$:
$$\ell_{\mathrm{QMLE}}(\gamma) \ge \ell_{\mathrm{QMLE}}\!\left(\sqrt{\hat{\gamma}^2}\right).$$ -/
theorem pnmolQuasiNegLogLik_ge_quasiMle [Nonempty ι] (K : ℕ)
    (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ)
    (hQ : 0 < ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k))
    {γ : ℝ} (hγ : γ ≠ 0) :
    pnmolQuasiNegLogLik K S_breve m (Real.sqrt (quasiMleOutputScaleSq K S_breve m)) ≤
      pnmolQuasiNegLogLik K S_breve m γ := by
  set Q := ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k)
  set D : ℝ := ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)
  have hD_pos : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos K))
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hγhat_pos : 0 < quasiMleOutputScaleSq K S_breve m := by
    rw [quasiMleOutputScaleSq]
    have hNK : (0 : ℝ) < (Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ) := by linarith
    exact mul_pos (one_div_pos.mpr hNK) hQ
  have hsq_hat : (Real.sqrt (quasiMleOutputScaleSq K S_breve m)) ^ 2 =
      quasiMleOutputScaleSq K S_breve m := Real.sq_sqrt hγhat_pos.le
  have hQ_eq : Q = D * quasiMleOutputScaleSq K S_breve m := by
    dsimp only [Q, D]
    rw [quasiMleOutputScaleSq]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hNK_eq : (Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ) = D := mul_comm _ _
    rw [hNK_eq]
    field_simp [hD_ne]
    ring
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  set r : ℝ := quasiMleOutputScaleSq K S_breve m / γ ^ 2
  have hr_pos : 0 < r := div_pos hγhat_pos hγ2_pos
  have hlog_ineq : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hlog_split : Real.log r =
      Real.log (quasiMleOutputScaleSq K S_breve m) - Real.log (γ ^ 2) :=
    Real.log_div hγhat_pos.ne' hγ2_pos.ne'
  rw [pnmolQuasiNegLogLik, pnmolQuasiNegLogLik, hsq_hat]
  change (1 / 2 : ℝ) * ((1 / quasiMleOutputScaleSq K S_breve m) * Q +
    D * Real.log (quasiMleOutputScaleSq K S_breve m)) ≤
    (1 / 2 : ℝ) * ((1 / γ ^ 2) * Q + D * Real.log (γ ^ 2))
  rw [hQ_eq]
  have h1 : (1 / quasiMleOutputScaleSq K S_breve m) *
      (D * quasiMleOutputScaleSq K S_breve m) = D := by
    field_simp [hγhat_pos.ne']
  have h2 : (1 / γ ^ 2) * (D * quasiMleOutputScaleSq K S_breve m) = D * r := by
    simp only [r]; ring
  rw [h1, h2]
  nlinarith

/-- **Uniqueness of the quasi-MLE variance $\hat{\gamma}^2$**:
Under the hypotheses of `pnmolQuasiNegLogLik_ge_quasiMle`, equality holds if and only if
$\gamma^2 = \hat{\gamma}^2$. -/
theorem pnmolQuasiNegLogLik_eq_iff_quasiMle [Nonempty ι] (K : ℕ)
    (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ)
    (hQ : 0 < ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k))
    {γ : ℝ} (hγ : γ ≠ 0) :
    pnmolQuasiNegLogLik K S_breve m γ =
      pnmolQuasiNegLogLik K S_breve m (Real.sqrt (quasiMleOutputScaleSq K S_breve m)) ↔
      γ ^ 2 = quasiMleOutputScaleSq K S_breve m := by
  set Q := ∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k)
  set D : ℝ := ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)
  have hD_pos : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos K))
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hγhat_pos : 0 < quasiMleOutputScaleSq K S_breve m := by
    rw [quasiMleOutputScaleSq]
    have hNK : (0 : ℝ) < (Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ) := by linarith
    exact mul_pos (one_div_pos.mpr hNK) hQ
  have hsq_hat : (Real.sqrt (quasiMleOutputScaleSq K S_breve m)) ^ 2 =
      quasiMleOutputScaleSq K S_breve m := Real.sq_sqrt hγhat_pos.le
  have hQ_eq : Q = D * quasiMleOutputScaleSq K S_breve m := by
    dsimp only [Q, D]
    rw [quasiMleOutputScaleSq]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hNK_eq : (Fintype.card ι : ℝ) * ((K + 1 : ℕ) : ℝ) = D := mul_comm _ _
    rw [hNK_eq]
    field_simp [hD_ne]
    ring
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  set r : ℝ := quasiMleOutputScaleSq K S_breve m / γ ^ 2
  have hr_pos : 0 < r := div_pos hγhat_pos hγ2_pos
  have hlog_split : Real.log r =
      Real.log (quasiMleOutputScaleSq K S_breve m) - Real.log (γ ^ 2) :=
    Real.log_div hγhat_pos.ne' hγ2_pos.ne'
  rw [pnmolQuasiNegLogLik, pnmolQuasiNegLogLik, hsq_hat]
  change (1 / 2 : ℝ) * ((1 / γ ^ 2) * Q + D * Real.log (γ ^ 2)) =
    (1 / 2 : ℝ) * ((1 / quasiMleOutputScaleSq K S_breve m) * Q +
      D * Real.log (quasiMleOutputScaleSq K S_breve m)) ↔ _
  rw [hQ_eq]
  have h1 : (1 / quasiMleOutputScaleSq K S_breve m) *
      (D * quasiMleOutputScaleSq K S_breve m) = D := by
    field_simp [hγhat_pos.ne']
  have h2 : (1 / γ ^ 2) * (D * quasiMleOutputScaleSq K S_breve m) = D * r := by
    simp only [r]; ring
  rw [h1, h2]
  constructor
  · intro heq
    have hlog_eq : Real.log r = r - 1 := by
      have hmul : D * (r - 1 - Real.log r) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with hD0 | hr0
      · exact False.elim (hD_pos.ne' hD0)
      · linarith
    have hr_one : r = 1 := by
      by_contra hr_ne
      have hlt := Real.log_lt_sub_one_of_pos hr_pos hr_ne
      linarith
    exact ((div_eq_one_iff_eq hγ2_pos.ne').mp hr_one).symm
  · intro hγ2_eq
    have hr_one : r = 1 := (div_eq_one_iff_eq hγ2_pos.ne').mpr hγ2_eq.symm
    have hlog_zero : Real.log r = 0 := by rw [hr_one, Real.log_one]
    have hlog_eq : Real.log (γ ^ 2) = Real.log (quasiMleOutputScaleSq K S_breve m) := by linarith
    rw [hr_one, hlog_eq]
    ring

/-- Literal formula written in Supplement C (`pnmol_paper.tex:845`), which erroneously carries a
minus sign `- (K + 1)(N + 1) \log \gamma^2` instead of `+ (K + 1)(N + 1) \log \gamma^2`. -/
def erratumEq44NegLogLik (K : ℕ) (S_breve : ℕ → Matrix ι ι ℝ) (m : ℕ → ι → ℝ)
    (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((1 / γ ^ 2) * (∑ k ∈ Finset.range (K + 1), dotProduct (m k) ((S_breve k)⁻¹ *ᵥ m k)) -
      ((K + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * Real.log (γ ^ 2))

/-- **Erratum counterexample for Supplement C (`pnmol_paper.tex:845`)**:
On the 1-point grid `Fin 1` ($N + 1 = 1$) with $K = 0$, $\breve{S}_0 = I_1 \succ 0$, and
$m_0 = (1)$, the literal formula `erratumEq44NegLogLik` with `- (K + 1)(N + 1) \log \gamma^2` is
unbounded below as $\gamma \to \infty$ (attaining values strictly below any $B \in \mathbb{R}$),
and therefore has no minimizer on $(0, \infty)$. -/
theorem exists_erratum_eq44_negLogLik_unbounded_below (B : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧
      erratumEq44NegLogLik 0 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ ↦ (1 : ℝ)) γ < B := by
  let γ : ℝ := Real.exp (|B| + 2)
  refine ⟨γ, Real.exp_pos _, ?_⟩
  have hγ_gt_one : 1 < γ := Real.one_lt_exp_iff.mpr (by linarith [abs_nonneg B])
  have hγ2_gt_one : 1 < γ ^ 2 := by nlinarith
  have hinv_lt_one : (γ ^ 2)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one (by linarith)).mpr hγ2_gt_one
  have hlog : Real.log (γ ^ 2) = 2 * (|B| + 2) := by
    rw [Real.log_pow, Real.log_exp]; ring
  have hquad : dotProduct (fun _ : Fin 1 ↦ (1 : ℝ))
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    simp [dotProduct, Matrix.mulVec]
  simp only [erratumEq44NegLogLik, hquad, Fintype.card_fin]
  rw [hlog]
  norm_num
  have h1 : (1 / 2 : ℝ) * ((γ ^ 2)⁻¹ - 2 * (|B| + 2)) <
      (1 / 2 : ℝ) * (1 - 2 * (|B| + 2)) := by linarith
  have h2 : (1 / 2 : ℝ) * (1 - 2 * (|B| + 2)) < B := by
    have hneg : -|B| ≤ B := neg_abs_le B
    linarith
  exact h1.trans h2

end QuasiMleOutputScale

end Papers.arxiv_2110_11847
