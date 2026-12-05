module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shourya Bose, Yu Zhang, "Load Restoration
   in Islanded Microgrids: Formulation and Solution Strategies", arXiv:2111.02054 (v4),
   https://arxiv.org/abs/2111.02054. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianKLHessian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Constrained Policy Optimization and QCQP Approximation for Microgrid Load Restoration

Formalization of Section IV (part 1), Proposition 1, Remark 1, and Table II of Shourya Bose and
Yu Zhang, *"Load Restoration in Islanded Microgrids: Formulation and Solution Strategies"*
(`arXiv:2111.02054v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **CMDP & Gaussian Policy**: `CMDP`, `cpoHorizonReward`, `cpoHorizonReward_discount_eq`,
  `choleskyCov`, `choleskyCov_posDef`, `choleskyCov_not_always_posDef`, `gaussianPolicyMeasure`,
  `gaussianPolicyDensity_eq_tauCetiPDF`, `gaussianKLDivergence_eq_toReal_klDiv`,
  `policyKLDivergence`, `FNNPolicyNetwork`.
- **Objectives & Convex QCQP**: `expectedRewardGaussian`, `expectedConstraintGaussian`,
  `IsExactCPOFeasible`, `IsQCQPFeasible`, `convex_qcqpFeasibleSet`.
- **Proposition 1 & Remark 1**: `mulVec_eq_kroneckerEpsId_vecMatrix`, `reparamAction`,
  `expectedRewardGaussian_eq_reparam`, `hasFDerivAt_expectedRewardGaussian`,
  `hasFDerivAt_expectedConstraintGaussian`, `fisherInformationMatrix`,
  `hasFDerivAt_policyKLDivergence_self`, `hasDerivAt_partial_policyKLDivergence_self`,
  `hasDerivAt_deriv_policyKLDivergence_dir`, `prop1_qcqp_parameters`, `prop1_nonvacuous_example`,
  `prop1_literal_cov_mismatch`, `qcqpGradientA_cov_term_eq_zero_of_const_grad`,
  `qcqpGradientA_cov_term_ne_zero_quadratic`.
- **Table II & Monte Carlo**: `CPOHyperparameters`, `table2CPOParams_36bus`,
  `table2CPOParams_141bus`, `monteCarloGradientA`, `monteCarloConstraintJacobianB`.

## Source correspondence (`arXiv:2111.02054v4`, `main.tex`)

- CMDP, Gaussian policy, FNN & QCLP (`main.tex:651–782`); Proposition 1 `\label{th:OptApprox}`
  (`main.tex:786–815`, `1096–1174`); Remark 1 (`main.tex:819–821`); Table II (`main.tex:985–1004`).

## Formalization notes

Case-1 discrepancies in `arXiv:2111.02054v4` are proved with counterexamples and repairs:
`choleskyCov_not_always_posDef` (`main.tex:706`), `prop1_literal_cov_mismatch`
(`main.tex:788–811,1120`), `qcqpGradientA_cov_term_eq_zero_of_const_grad` /
`qcqpGradientA_cov_term_ne_zero_quadratic` (`main.tex:820`), and `cpoHorizonReward_discount_eq`
(`main.tex:659,712`).
-/

public section

namespace Papers.arxiv_2111_02054

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Section 1: Constrained Markov Decision Process (CMDP) -/

/-- A Constrained Markov Decision Process (CMDP) 6-tuple $\{\mathcal{S}, \mathcal{A}, p, R,
\mathbf{C}, \gamma\}$ with $M$ scalar constraints and discount factor $\gamma \in (0, 1]$. -/
structure CMDP (S A : Type*) (M : ℕ) where
  /-- State transition kernel $p(\mathbf{s}' \mid \mathbf{s}, \mathbf{a}) \in [0, 1]$. -/
  p : S → A → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  p_nonneg : ∀ s a s', 0 ≤ p s a s'
  /-- Transition probabilities do not exceed $1$. -/
  p_le_one : ∀ s a s', p s a s' ≤ 1
  /-- Single-step or look-ahead reward function $R(\mathbf{s}, \mathbf{a}) \in \mathbb{R}$. -/
  R : S → A → ℝ
  /-- Vector-valued constraint function $\mathbf{C}(\mathbf{s}, \mathbf{a}) \in \mathbb{R}^M$. -/
  C : S → A → (Fin M → ℝ)
  /-- Discount factor $\gamma \in (0, 1]$. -/
  gamma : ℝ
  /-- The discount factor is strictly positive. -/
  gamma_pos : 0 < gamma
  /-- The discount factor is at most $1$. -/
  gamma_le_one : gamma ≤ 1

/-- Pointwise feasibility $\mathbf{C}(\mathbf{s}, \mathbf{a}) \le \mathbf{0}$ of an action. -/
def CMDP.IsActionFeasible {S A : Type*} {M : ℕ} (mdp : CMDP S A M) (s : S) (a : A) : Prop :=
  ∀ m : Fin M, mdp.C s a m ≤ 0
/-- Characterization of `CMDP.IsActionFeasible`. -/
@[simp, grind =]
theorem CMDP.isActionFeasible_iff {S A : Type*} {M : ℕ} (mdp : CMDP S A M) (s : S) (a : A) :
    mdp.IsActionFeasible s a ↔ ∀ m : Fin M, mdp.C s a m ≤ 0 := by rfl

/-- Discounted look-ahead reward over the $(\tilde{H} + 1)$-step window $[t, t + \tilde{H}]$:
$R(\mathbf{s}_t, \mathbf{a}_t) = -\sum_{k=0}^{\tilde{H}} \gamma^k (\sum_i \xi^{\mathrm{L}}_i
P^{\mathrm{L}}_{i,k} + \sum_j \xi^{\mathrm{MT}}_j P^{\mathrm{MT}}_{j,k})$. -/
def cpoHorizonReward {H nL nMT : ℕ} (gamma : ℝ) (xiL : Fin nL → ℝ) (xiMT : Fin nMT → ℝ)
    (PL : Fin (H + 1) → Fin nL → ℝ) (PMT : Fin (H + 1) → Fin nMT → ℝ) : ℝ :=
  -∑ k : Fin (H + 1), gamma ^ (k : ℕ) *
    ((∑ i : Fin nL, xiL i * PL k i) + (∑ j : Fin nMT, xiMT j * PMT k j))
/-- Unfolding lemma for `cpoHorizonReward`. -/
theorem cpoHorizonReward_def {H nL nMT : ℕ} (gamma : ℝ) (xiL : Fin nL → ℝ) (xiMT : Fin nMT → ℝ)
    (PL : Fin (H + 1) → Fin nL → ℝ) (PMT : Fin (H + 1) → Fin nMT → ℝ) :
    cpoHorizonReward gamma xiL xiMT PL PMT = -∑ k : Fin (H + 1), gamma ^ (k : ℕ) *
      ((∑ i : Fin nL, xiL i * PL k i) + (∑ j : Fin nMT, xiMT j * PMT k j)) := by rfl
/-- The look-ahead weight $\gamma^k$ equals the intended discounting $\gamma^{t' - t}$ for
$t' = t + k$ and is non-increasing in $k$ for $\gamma \in (0, 1]$. -/
theorem cpoHorizonReward_discount_eq {gamma : ℝ} (hpos : 0 < gamma) (hle : gamma ≤ 1)
    (t k : ℕ) : gamma ^ ((t + k) - t) = gamma ^ k ∧ gamma ^ (k + 1) ≤ gamma ^ k :=
  ⟨by simp, by rw [pow_succ]; nlinarith [pow_nonneg hpos.le k]⟩

/-! ### Section 2: Multivariate Gaussian Policy, Cholesky Parameterization & Canonical Bridges -/

private theorem dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
private theorem dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  have ⟨i₀, hi₀⟩ : ∃ i : n, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))
private theorem dotProduct_mulVec_symm {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (x y : n → ℝ) : dotProduct x (S.mulVec y) = dotProduct y (S.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
private theorem inner_toLp_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = dotProduct u (A.mulVec v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- Cholesky covariance map $h(\mathbf{L}) \triangleq \mathbf{L}\mathbf{L}^\top$. -/
def choleskyCov {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  L * L.transpose
/-- Unfolding lemma for `choleskyCov`. -/
theorem choleskyCov_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    choleskyCov L = L * L.transpose := by rfl
/-- Entrywise expansion of `choleskyCov`. -/
@[simp, grind =]
theorem choleskyCov_apply {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    choleskyCov L i j = ∑ k : Fin d, L i k * L j k := by simp [choleskyCov, Matrix.mul_apply]
/-- The covariance matrix $h(\mathbf{L}) = \mathbf{L}\mathbf{L}^\top$ equals its transpose. -/
@[simp]
theorem choleskyCov_transpose {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (choleskyCov L).transpose = choleskyCov L := by simp [choleskyCov, Matrix.transpose_mul]
/-- The covariance matrix $h(\mathbf{L}) = \mathbf{L}\mathbf{L}^\top$ is symmetric. -/
theorem choleskyCov_isSymm {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : (choleskyCov L).IsSymm :=
  choleskyCov_transpose L
/-- Quadratic form identity $\mathbf{x}^\top (\mathbf{L}\mathbf{L}^\top)\mathbf{x} =
(\mathbf{L}^\top \mathbf{x})^\top (\mathbf{L}^\top \mathbf{x})$. -/
theorem dotProduct_mulVec_choleskyCov {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dotProduct x ((choleskyCov L).mulVec x) =
      dotProduct (L.transpose.mulVec x) (L.transpose.mulVec x) := by
  rw [choleskyCov, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
/-- The covariance matrix $h(\mathbf{L}) = \mathbf{L}\mathbf{L}^\top$ is positive semidefinite. -/
theorem choleskyCov_posSemidef {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (choleskyCov L).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact choleskyCov_transpose L,
     fun x ↦ by
       simp only [star_trivial, dotProduct_mulVec_choleskyCov]; exact dotProduct_self_nonneg _⟩
/-- When $\det \mathbf{L} \neq 0$, $\mathbf{L}\mathbf{L}^\top$ is strictly positive definite. -/
theorem choleskyCov_posDef {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.det ≠ 0) :
    (choleskyCov L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact choleskyCov_transpose L, fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_choleskyCov]
  have hLt : IsUnit L.transpose.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hL
  refine dotProduct_self_pos fun hzero ↦ hx ?_
  have h1 : (L.transpose⁻¹ * L.transpose).mulVec x = 0 := by
    rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  rwa [Matrix.nonsing_inv_mul _ hLt, Matrix.one_mulVec] at h1
/-- Lower-triangular $\mathbf{L}$ with nonzero diagonal induces positive definite covariance. -/
theorem choleskyCov_posDef_of_lowerTriangular {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i : Fin d, L i i ≠ 0) : (choleskyCov L).PosDef :=
  choleskyCov_posDef <| hL.det_ne_zero_iff.mpr hdiag
/-- Witness that $\mathbf{L}\mathbf{L}^\top$ is not always strictly positive definite. -/
theorem choleskyCov_not_always_posDef :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ, ¬ (choleskyCov L).PosDef :=
  ⟨0, fun h ↦ by have hpos := h.det_pos; simp [choleskyCov] at hpos⟩
/-- Determinant identity $\det(\mathbf{L}\mathbf{L}^\top) = (\det \mathbf{L})^2$. -/
theorem det_choleskyCov {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : (choleskyCov L).det = L.det ^ 2 :=
  by rw [choleskyCov, Matrix.det_mul, Matrix.det_transpose, sq]
/-- Inverse factorization $(\mathbf{L}\mathbf{L}^\top)^{-1} = (\mathbf{L}^{-1})^\top L^{-1}$. -/
theorem choleskyCov_inv {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    (choleskyCov L)⁻¹ = (L⁻¹).transpose * L⁻¹ := by
  rw [choleskyCov, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]

/-- Canonical multivariate Gaussian policy measure $\mathcal{N}(\mu, \mathbf{L}\mathbf{L}^\top)$. -/
noncomputable def gaussianPolicyMeasure {d : ℕ} (mu : Fin d → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 mu) (choleskyCov L)
/-- Unfolding lemma for `gaussianPolicyMeasure`. -/
theorem gaussianPolicyMeasure_def {d : ℕ} (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    gaussianPolicyMeasure mu L =
      ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 mu) (choleskyCov L) := by rfl
/-- Canonical standard normal measure $\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
noncomputable def standardNormalMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
/-- Unfolding lemma for `standardNormalMeasure`. -/
theorem standardNormalMeasure_def (d : ℕ) :
    standardNormalMeasure d =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Multivariate Gaussian policy density $\pi(\mathbf{a} \mid \mathbf{s})$. -/
noncomputable def gaussianPolicyDensity {d : ℕ} (mu : Fin d → ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) : ℝ :=
  (Real.sqrt (Sigma.det * (2 * Real.pi) ^ d))⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * dotProduct (a - mu) (Sigma⁻¹.mulVec (a - mu)))
/-- Unfolding lemma for `gaussianPolicyDensity`. -/
theorem gaussianPolicyDensity_def {d : ℕ} (mu : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → ℝ) :
    gaussianPolicyDensity mu Sigma a = (Real.sqrt (Sigma.det * (2 * Real.pi) ^ d))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * dotProduct (a - mu) (Sigma⁻¹.mulVec (a - mu))) := by rfl
/-- Bridge between `gaussianPolicyDensity` and `TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem gaussianPolicyDensity_eq_tauCetiPDF {d : ℕ} (mu : Fin d → ℝ)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (a : Fin d → ℝ) :
    gaussianPolicyDensity mu Sigma a =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 mu) Sigma
        (WithLp.toLp 2 a) := by
  rw [gaussianPolicyDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  have hdet : 0 < Sigma.det := hSigma.det_pos
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hpref : (Real.sqrt (Sigma.det * (2 * Real.pi) ^ d))⁻¹ =
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hdet.le, mul_inv, mul_comm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hdet.le, ← Real.rpow_neg (pow_nonneg hpi.le d),
      ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_mul hpi.le]
    simp only [Fintype.card_fin]; congr 2 <;> ring
  have hsub : WithLp.toLp 2 a - WithLp.toLp 2 mu = WithLp.toLp 2 (a - mu) := rfl
  rw [hpref, hsub, inner_toLp_toEuclideanLin]; congr 1; ring_nf

/-- Closed-form Kullback-Leibler divergence between two multivariate Gaussians. -/
noncomputable def gaussianKLDivergence {d : ℕ} (mu : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (mu_t : Fin d → ℝ) (Sigma_t : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (Sigma_t⁻¹ * Sigma) +
    dotProduct (mu_t - mu) (Sigma_t⁻¹.mulVec (mu_t - mu)) - (d : ℝ) +
    Real.log (Sigma_t.det / Sigma.det))
/-- Unfolding lemma for `gaussianKLDivergence`. -/
theorem gaussianKLDivergence_def {d : ℕ} (mu : Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (mu_t : Fin d → ℝ) (Sigma_t : Matrix (Fin d) (Fin d) ℝ) :
    gaussianKLDivergence mu Sigma mu_t Sigma_t = (1 / 2 : ℝ) * (Matrix.trace (Sigma_t⁻¹ * Sigma) +
      dotProduct (mu_t - mu) (Sigma_t⁻¹.mulVec (mu_t - mu)) - (d : ℝ) +
      Real.log (Sigma_t.det / Sigma.det)) := by rfl
/-- Bridge between `gaussianKLDivergence` and `InformationTheory.klDiv`. -/
theorem gaussianKLDivergence_eq_toReal_klDiv {d : ℕ} (mu : Fin d → ℝ)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (mu_t : Fin d → ℝ)
    {Sigma_t : Matrix (Fin d) (Fin d) ℝ} (hSigma_t : Sigma_t.PosDef) :
    gaussianKLDivergence mu Sigma mu_t Sigma_t =
      (InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 mu) Sigma)
        (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 mu_t) Sigma_t)).toReal := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian (WithLp.toLp 2 mu)
    (WithLp.toLp 2 mu_t) hSigma hSigma_t, gaussianKLDivergence_def]
  have hsub : WithLp.toLp 2 mu_t - WithLp.toLp 2 mu = WithLp.toLp 2 (mu_t - mu) := rfl
  rw [hsub, inner_toLp_toEuclideanLin, Fintype.card_fin]; ring

/-- Canonical policy KL divergence $D_{\mathrm{KL}}(\pi_\theta \Vert \pi_{\theta_t})$. -/
noncomputable def policyKLDivergence {d h : ℕ} (mu : (Fin h → ℝ) → (Fin d → ℝ))
    (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ) (theta theta_t : Fin h → ℝ) : ℝ :=
  (InformationTheory.klDiv (gaussianPolicyMeasure (mu theta) (L theta))
    (gaussianPolicyMeasure (mu theta_t) (L theta_t))).toReal
/-- Unfolding lemma for `policyKLDivergence`. -/
theorem policyKLDivergence_def {d h : ℕ} (mu : (Fin h → ℝ) → (Fin d → ℝ))
    (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ) (theta theta_t : Fin h → ℝ) :
    policyKLDivergence mu L theta theta_t =
      (InformationTheory.klDiv (gaussianPolicyMeasure (mu theta) (L theta))
        (gaussianPolicyMeasure (mu theta_t) (L theta_t))).toReal := by rfl
/-- At $\boldsymbol{\theta} = \boldsymbol{\theta}_t$, the policy KL divergence vanishes. -/
@[simp]
theorem policyKLDivergence_self {d h : ℕ} (mu : (Fin h → ℝ) → (Fin d → ℝ))
    (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ) (theta_t : Fin h → ℝ) :
    policyKLDivergence mu L theta_t theta_t = 0 := by
  rw [policyKLDivergence_def, gaussianPolicyMeasure_def, InformationTheory.klDiv_self,
    ENNReal.toReal_zero]

/-- FNN policy parameterization generating mean and lower-triangular Cholesky factor. -/
structure FNNPolicyNetwork (S : Type*) (h d : ℕ) where
  /-- Number of parameters $\boldsymbol{\theta}^\mu$ in the mean FNN. -/
  h_mu : ℕ
  /-- Number of parameters $\boldsymbol{\theta}^\Sigma$ in the covariance factor FNN. -/
  h_sigma : ℕ
  /-- Total parameter dimension decomposition $h = h_\mu + h_\Sigma$. -/
  h_split : h_mu + h_sigma = h
  /-- Mean FNN $\hat{f}^{(1)}_{\boldsymbol{\theta}}(\mathbf{s}) \in \mathbb{R}^d$. -/
  f1 : (Fin h → ℝ) → S → (Fin d → ℝ)
  /-- Lower-triangular covariance factor FNN $\hat{f}^{(2)}_{\boldsymbol{\theta}}(\mathbf{s})$. -/
  f2 : (Fin h → ℝ) → S → Matrix (Fin d) (Fin d) ℝ
  /-- The output of $\hat{f}^{(2)}_{\boldsymbol{\theta}}(\mathbf{s})$ is lower triangular. -/
  f2_lowerTriangular : ∀ (theta : Fin h → ℝ) (s : S), (f2 theta s).IsLowerTriangular

/-- Mean vector produced by an `FNNPolicyNetwork`. -/
def FNNPolicyNetwork.mu {S : Type*} {h d : ℕ} (net : FNNPolicyNetwork S h d)
    (theta : Fin h → ℝ) (s : S) : Fin d → ℝ := net.f1 theta s
/-- Covariance matrix $\mathbf{L}_{\boldsymbol{\theta}}\mathbf{L}_{\boldsymbol{\theta}}^\top$. -/
def FNNPolicyNetwork.sigma {S : Type*} {h d : ℕ} (net : FNNPolicyNetwork S h d)
    (theta : Fin h → ℝ) (s : S) : Matrix (Fin d) (Fin d) ℝ := choleskyCov (net.f2 theta s)
/-- Canonical multivariate Gaussian policy measure induced by an `FNNPolicyNetwork`. -/
noncomputable def FNNPolicyNetwork.policyMeasure {S : Type*} {h d : ℕ}
    (net : FNNPolicyNetwork S h d) (theta : Fin h → ℝ) (s : S) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianPolicyMeasure (net.mu theta s) (net.f2 theta s)
/-- Non-degenerate instantiation of `FNNPolicyNetwork` with PD covariance at `0`. -/
theorem fnnPolicyNetwork_nonvacuous :
    ∃ net : FNNPolicyNetwork Unit 4 2,
      net.h_mu = 2 ∧ net.h_sigma = 2 ∧ (net.sigma 0 ()).PosDef := by
  refine ⟨{ h_mu := 2, h_sigma := 2, h_split := rfl
            f1 := fun th _ ↦ ![th 0, th 1]
            f2 := fun th _ ↦ !![1 + th 2, 0; th 3, 1]
            f2_lowerTriangular := fun th _ i j hij ↦ by
              change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all },
    rfl, rfl, choleskyCov_posDef_of_lowerTriangular
      (fun i j hij ↦ by change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num)⟩

/-! ### Section 3: Expected Reward, Expected Constraints, Exact CPO & Relaxed Convex QCQP -/

/-- Expected reward $J^R(\pi_{\boldsymbol{\theta}}, \mathbf{s}_t)$ under `gaussianPolicyMeasure`. -/
noncomputable def expectedRewardGaussian {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ a : EuclideanSpace ℝ (Fin d), mdp.R s a.ofLp ∂(gaussianPolicyMeasure mu L)
/-- Unfolding lemma for `expectedRewardGaussian`. -/
theorem expectedRewardGaussian_def {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    expectedRewardGaussian mdp s mu L =
      ∫ a : EuclideanSpace ℝ (Fin d), mdp.R s a.ofLp ∂(gaussianPolicyMeasure mu L) := by rfl
/-- Expected constraint vector $J^{\mathbf{C}}(\pi_{\boldsymbol{\theta}}, \mathbf{s}_t)$. -/
noncomputable def expectedConstraintGaussian {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) : Fin M → ℝ :=
  fun m ↦ ∫ a : EuclideanSpace ℝ (Fin d), mdp.C s a.ofLp m ∂(gaussianPolicyMeasure mu L)
/-- Componentwise evaluation of `expectedConstraintGaussian`. -/
@[simp, grind =]
theorem expectedConstraintGaussian_apply {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (m : Fin M) :
    expectedConstraintGaussian mdp s mu L m =
      ∫ a : EuclideanSpace ℝ (Fin d), mdp.C s a.ofLp m ∂(gaussianPolicyMeasure mu L) := by rfl
/-- Feasibility of $\boldsymbol{\theta}$ for the exact episodic CPO problem at $\mathbf{s}_t$,
comparing raw `ENNReal`-valued `klDiv` against `ENNReal.ofReal delta` (`0 ≤ delta`). -/
def IsExactCPOFeasible {S : Type*} {d h M : ℕ} (mdp : CMDP S (Fin d → ℝ) M) (s_t : S)
    (mu : (Fin h → ℝ) → (Fin d → ℝ)) (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (delta : ℝ) (theta theta_t : Fin h → ℝ) : Prop :=
  (∀ m : Fin M,
    Integrable (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.C s_t a.ofLp m)
      (gaussianPolicyMeasure (mu theta) (L theta)) ∧
    expectedConstraintGaussian mdp s_t (mu theta) (L theta) m ≤ 0) ∧
  0 ≤ delta ∧
  InformationTheory.klDiv (gaussianPolicyMeasure (mu theta) (L theta))
    (gaussianPolicyMeasure (mu theta_t) (L theta_t)) ≤ ENNReal.ofReal delta
/-- Linearized objective $\mathbf{a}_t^\top (\boldsymbol{\theta} - \boldsymbol{\theta}_t)$. -/
def qcqpObjective {h : ℕ} (a_t theta theta_t : Fin h → ℝ) : ℝ := dotProduct a_t (theta - theta_t)
/-- Unfolding lemma for `qcqpObjective`. -/
theorem qcqpObjective_def {h : ℕ} (a_t theta theta_t : Fin h → ℝ) :
    qcqpObjective a_t theta theta_t = dotProduct a_t (theta - theta_t) := by rfl
/-- Linearized constraint $\mathbf{B}_t^\top (\theta - \theta_t) + \mathbf{c}_t \le 0$. -/
def qcqpLinearConstraint {h M : ℕ} (B_t : Matrix (Fin h) (Fin M) ℝ) (c_t : Fin M → ℝ)
    (theta theta_t : Fin h → ℝ) : Prop :=
  ∀ m : Fin M, (B_t.transpose.mulVec (theta - theta_t) + c_t) m ≤ 0
/-- Characterization of `qcqpLinearConstraint`. -/
@[simp, grind =]
theorem qcqpLinearConstraint_iff {h M : ℕ} (B_t : Matrix (Fin h) (Fin M) ℝ) (c_t : Fin M → ℝ)
    (theta theta_t : Fin h → ℝ) :
    qcqpLinearConstraint B_t c_t theta theta_t ↔
      ∀ m : Fin M, (B_t.transpose.mulVec (theta - theta_t) + c_t) m ≤ 0 := by rfl
/-- Trust-region constraint $(\theta - \theta_t)^\top F_t (\theta - \theta_t) \le \delta$. -/
def qcqpTrustRegionConstraint {h : ℕ} (F_t : Matrix (Fin h) (Fin h) ℝ) (delta : ℝ)
    (theta theta_t : Fin h → ℝ) : Prop :=
  dotProduct (theta - theta_t) (F_t.mulVec (theta - theta_t)) ≤ delta
/-- Characterization of `qcqpTrustRegionConstraint`. -/
@[simp, grind =]
theorem qcqpTrustRegionConstraint_iff {h : ℕ} (F_t : Matrix (Fin h) (Fin h) ℝ) (delta : ℝ)
    (theta theta_t : Fin h → ℝ) :
    qcqpTrustRegionConstraint F_t delta theta theta_t ↔
      dotProduct (theta - theta_t) (F_t.mulVec (theta - theta_t)) ≤ delta := by rfl
/-- Combined feasibility predicate for the relaxed CPO QCQP problem. -/
def IsQCQPFeasible {h M : ℕ} (B_t : Matrix (Fin h) (Fin M) ℝ) (c_t : Fin M → ℝ)
    (F_t : Matrix (Fin h) (Fin h) ℝ) (delta : ℝ) (theta theta_t : Fin h → ℝ) : Prop :=
  qcqpLinearConstraint B_t c_t theta theta_t ∧ qcqpTrustRegionConstraint F_t delta theta theta_t

/-- Convexity of $\mathbf{x} \mapsto \mathbf{x}^\top \mathbf{F} \mathbf{x}$ for symmetric PSD
$\mathbf{F}$. -/
theorem quadForm_convex_comb_le {h : ℕ} (F : Matrix (Fin h) (Fin h) ℝ) (hSymm : F.IsSymm)
    (hPSD : ∀ v : Fin h → ℝ, 0 ≤ dotProduct v (F.mulVec v)) (x y : Fin h → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dotProduct (a • x + b • y) (F.mulVec (a • x + b • y)) ≤
      a * dotProduct x (F.mulVec x) + b * dotProduct y (F.mulVec y) := by
  have hDiff : 0 ≤ a * b * dotProduct (x - y) (F.mulVec (x - y)) :=
    mul_nonneg (mul_nonneg ha hb) (hPSD (x - y))
  have hSymXY : dotProduct y (F.mulVec x) = dotProduct x (F.mulVec y) :=
    dotProduct_mulVec_symm hSymm y x
  have hId : dotProduct (a • x + b • y) (F.mulVec (a • x + b • y)) +
      a * b * dotProduct (x - y) (F.mulVec (x - y)) =
      a * dotProduct x (F.mulVec x) + b * dotProduct y (F.mulVec y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hSymXY]; rw [show a = 1 - b by linarith]; ring
  linarith

private theorem convex_comb_sub {h : ℕ} {x y theta_t : Fin h → ℝ} {a b : ℝ} (hab : a + b = 1) :
    a • x + b • y - theta_t = a • (x - theta_t) + b • (y - theta_t) := by
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination theta_t i * hab
/-- The QCQP trust-region set is convex for any symmetric positive semidefinite $\mathbf{F}_t$. -/
theorem convex_qcqpTrustRegion {h : ℕ} (F_t : Matrix (Fin h) (Fin h) ℝ) (hSymm : F_t.IsSymm)
    (hPSD : ∀ v : Fin h → ℝ, 0 ≤ dotProduct v (F_t.mulVec v)) (delta : ℝ) (theta_t : Fin h → ℝ) :
    Convex ℝ {theta : Fin h → ℝ | qcqpTrustRegionConstraint F_t delta theta theta_t} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, qcqpTrustRegionConstraint] at hx hy ⊢; rw [convex_comb_sub hab]
  have hLe := quadForm_convex_comb_le F_t hSymm hPSD (x - theta_t) (y - theta_t) ha hb hab
  have hB := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hD : a * delta + b * delta = delta := by rw [← add_mul, hab, one_mul]
  linarith
/-- The linearized QCQP constraint set is convex. -/
theorem convex_qcqpLinearConstraint {h M : ℕ} (B_t : Matrix (Fin h) (Fin M) ℝ) (c_t : Fin M → ℝ)
    (theta_t : Fin h → ℝ) :
    Convex ℝ {theta : Fin h → ℝ | qcqpLinearConstraint B_t c_t theta theta_t} := by
  intro x hx y hy a b ha hb hab m
  simp only [Set.mem_ofPred_eq, qcqpLinearConstraint] at hx hy ⊢
  have hLin : (B_t.transpose.mulVec (a • x + b • y - theta_t) + c_t) m =
      a * (B_t.transpose.mulVec (x - theta_t) + c_t) m +
        b * (B_t.transpose.mulVec (y - theta_t) + c_t) m := by
    rw [convex_comb_sub hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -c_t m * hab
  rw [hLin]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (hx m), mul_nonpos_of_nonneg_of_nonpos hb (hy m)]
/-- The full relaxed QCQP feasible set is convex whenever $\mathbf{F}_t$ is symmetric PSD. -/
theorem convex_qcqpFeasibleSet {h M : ℕ} (B_t : Matrix (Fin h) (Fin M) ℝ) (c_t : Fin M → ℝ)
    (F_t : Matrix (Fin h) (Fin h) ℝ) (hSymm : F_t.IsSymm)
    (hPSD : ∀ v : Fin h → ℝ, 0 ≤ dotProduct v (F_t.mulVec v)) (delta : ℝ) (theta_t : Fin h → ℝ) :
    Convex ℝ {theta : Fin h → ℝ | IsQCQPFeasible B_t c_t F_t delta theta theta_t} :=
  (convex_qcqpLinearConstraint B_t c_t theta_t).inter
    (convex_qcqpTrustRegion F_t hSymm hPSD delta theta_t)

/-! ### Section 4: Vectorization, Reparameterization Trick & Differentiation Under the Integral -/

/-- Column-major vectorization $\mathbf{v} = \mathrm{vec}(\mathbf{L})$ indexed by `(col, row)`,
reusing Mathlib's canonical `Matrix.vec`. -/
abbrev vecMatrix {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) : Fin d × Fin d → ℝ := Matrix.vec L
/-- Evaluation of `vecMatrix`. -/
theorem vecMatrix_apply {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (p : Fin d × Fin d) :
    vecMatrix L p = L p.2 p.1 := by rfl
/-- Kronecker product matrix $\boldsymbol{\epsilon}^\top \otimes \mathbf{I}_d$. -/
def kroneckerEpsId {d : ℕ} (eps : Fin d → ℝ) : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i p ↦ if i = p.2 then eps p.1 else 0
/-- Evaluation of `kroneckerEpsId`. -/
@[simp, grind =]
theorem kroneckerEpsId_apply {d : ℕ} (eps : Fin d → ℝ) (i : Fin d) (p : Fin d × Fin d) :
    kroneckerEpsId eps i p = if i = p.2 then eps p.1 else 0 := by rfl
/-- Exact bridge identifying `kroneckerEpsId eps` with Mathlib's Kronecker product
$\boldsymbol{\epsilon}^\top \otimes \mathbf{I}_d$ (`Matrix.kronecker`). -/
theorem kroneckerEpsId_eq_kronecker {d : ℕ} (eps : Fin d → ℝ) (i : Fin d) (p : Fin d × Fin d) :
    kroneckerEpsId eps i p =
      Matrix.kronecker (Matrix.of fun (_ : Fin 1) j ↦ eps j)
        (1 : Matrix (Fin d) (Fin d) ℝ) (0, i) p := by
  simp [kroneckerEpsId, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
/-- Vectorization-Kronecker identity
$\mathbf{L}\boldsymbol{\epsilon} = (\boldsymbol{\epsilon}^\top \otimes \mathbf{I}_d)\,
\mathrm{vec}(\mathbf{L})$. -/
theorem mulVec_eq_kroneckerEpsId_vecMatrix {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin d → ℝ) : L.mulVec eps = (kroneckerEpsId eps).mulVec (vecMatrix L) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, kroneckerEpsId_apply, vecMatrix_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
/-- Reparameterized Gaussian action $L_\theta \epsilon + \mu_\theta$. -/
def reparamAction {d : ℕ} (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (eps : Fin d → ℝ) :
    Fin d → ℝ := L.mulVec eps + mu
/-- Unfolding lemma for `reparamAction`. -/
theorem reparamAction_def {d : ℕ} (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin d → ℝ) : reparamAction mu L eps = L.mulVec eps + mu := by rfl
/-- Kronecker-vectorized representation of `reparamAction`. -/
theorem reparamAction_eq_kroneckerEpsId_vecMatrix {d : ℕ} (mu : Fin d → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) (eps : Fin d → ℝ) :
    reparamAction mu L eps = (kroneckerEpsId eps).mulVec (vecMatrix L) + mu := by
  rw [reparamAction_def, mulVec_eq_kroneckerEpsId_vecMatrix]
/-- Gaussian reparameterization trick for expected reward `expectedRewardGaussian`. -/
theorem expectedRewardGaussian_eq_reparam {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.R s a.ofLp)
      (gaussianPolicyMeasure mu L)) :
    expectedRewardGaussian mdp s mu L =
      ∫ eps : EuclideanSpace ℝ (Fin d),
        mdp.R s (reparamAction mu L eps.ofLp) ∂(standardNormalMeasure d) := by
  rw [expectedRewardGaussian_def, gaussianPolicyMeasure_def, choleskyCov_def,
    standardNormalMeasure_def, InformationTheory.integral_multivariateGaussian_cholesky
      (WithLp.toLp 2 mu) L (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.R s a.ofLp) hf]; rfl
/-- Gaussian reparameterization trick for expected constraints `expectedConstraintGaussian`. -/
theorem expectedConstraintGaussian_eq_reparam {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s : S) (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (m : Fin M)
    (hf : AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.C s a.ofLp m)
      (gaussianPolicyMeasure mu L)) :
    expectedConstraintGaussian mdp s mu L m =
      ∫ eps : EuclideanSpace ℝ (Fin d),
        mdp.C s (reparamAction mu L eps.ofLp) m ∂(standardNormalMeasure d) := by
  rw [expectedConstraintGaussian_apply, gaussianPolicyMeasure_def, choleskyCov_def,
    standardNormalMeasure_def, InformationTheory.integral_multivariateGaussian_cholesky
      (WithLp.toLp 2 mu) L (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.C s a.ofLp m) hf]; rfl
/-- Jacobian $(\boldsymbol{\epsilon}^\top \otimes \mathbf{I}_d) D\mathbf{v} + D\boldsymbol{\mu}$. -/
def reparamActionJacobian {d h : ℕ} (eps : Fin d → ℝ) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) : Matrix (Fin d) (Fin h) ℝ :=
  kroneckerEpsId eps * dVecL + dMu
/-- Unfolding lemma for `reparamActionJacobian`. -/
theorem reparamActionJacobian_def {d h : ℕ} (eps : Fin d → ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ) :
    reparamActionJacobian eps dVecL dMu = kroneckerEpsId eps * dVecL + dMu := by rfl
/-- Action of `reparamActionJacobian` on a parameter direction $\mathbf{u} \in \mathbb{R}^h$. -/
theorem reparamActionJacobian_mulVec {d h : ℕ} (eps : Fin d → ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ) (u : Fin h → ℝ) :
    (reparamActionJacobian eps dVecL dMu).mulVec u =
      (kroneckerEpsId eps).mulVec (dVecL.mulVec u) + dMu.mulVec u := by
  rw [reparamActionJacobian_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]
/-- Continuous linear map $\mathbf{u} \mapsto \mathbf{M}\mathbf{u}$. -/
noncomputable def matrixMulVecCLM {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
/-- Evaluation of `matrixMulVecCLM`. -/
@[simp, grind =]
theorem matrixMulVecCLM_apply {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (u : n → ℝ) : matrixMulVecCLM M u = M.mulVec u := by rfl
/-- Continuous linear functional $\mathbf{v} \mapsto \mathbf{g}^\top \mathbf{v}$. -/
noncomputable def dotProductCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ dotProduct g v, map_add' := fun x y ↦ dotProduct_add g x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
/-- Evaluation of `dotProductCLM`. -/
@[simp, grind =]
theorem dotProductCLM_apply {d : ℕ} (g v : Fin d → ℝ) : dotProductCLM g v = dotProduct g v := by rfl
/-- Fréchet derivative of $\theta \mapsto L_\theta \epsilon + \mu_\theta$ at $\theta_t$. -/
theorem hasFDerivAt_reparamAction {d h : ℕ} (mu : (Fin h → ℝ) → (Fin d → ℝ))
    (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ) (eps : Fin d → ℝ) (theta_t : Fin h → ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ)
    (hVecL : HasFDerivAt (fun theta ↦ vecMatrix (L theta)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t) :
    HasFDerivAt (fun theta ↦ reparamAction (mu theta) (L theta) eps)
      (matrixMulVecCLM (reparamActionJacobian eps dVecL dMu)) theta_t := by
  have hSum := ((matrixMulVecCLM (kroneckerEpsId eps)).hasFDerivAt.comp theta_t hVecL).add hMu
  refine (hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun theta ↦
    reparamAction_eq_kroneckerEpsId_vecMatrix (mu theta) (L theta) eps)).congr_fderiv ?_
  ext u i; simp [reparamActionJacobian_mulVec]
/-- Chain-rule Fréchet derivative of the reparameterized reward at $\boldsymbol{\theta}_t$. -/
theorem hasFDerivAt_reparamReward {d h : ℕ} (R_t : (Fin d → ℝ) → ℝ)
    (mu : (Fin h → ℝ) → (Fin d → ℝ)) (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin d → ℝ) (theta_t : Fin h → ℝ) (gradR : Fin d → ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ)
    (hR : HasFDerivAt R_t (dotProductCLM gradR) (reparamAction (mu theta_t) (L theta_t) eps))
    (hVecL : HasFDerivAt (fun theta ↦ vecMatrix (L theta)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t) :
    HasFDerivAt (fun theta ↦ R_t (reparamAction (mu theta) (L theta) eps))
      (dotProductCLM ((reparamActionJacobian eps dVecL dMu).transpose.mulVec gradR)) theta_t := by
  refine (hR.comp theta_t
    (hasFDerivAt_reparamAction mu L eps theta_t dVecL dMu hVecL hMu)).congr_fderiv ?_
  ext u; simp [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
/-- Chain-rule Fréchet derivative of the reparameterized constraint vector at $\theta_t$. -/
theorem hasFDerivAt_reparamConstraint {d h M : ℕ} (C_t : (Fin d → ℝ) → (Fin M → ℝ))
    (mu : (Fin h → ℝ) → (Fin d → ℝ)) (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin d → ℝ) (theta_t : Fin h → ℝ) (jacC : Matrix (Fin M) (Fin d) ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ)
    (hC : HasFDerivAt C_t (matrixMulVecCLM jacC) (reparamAction (mu theta_t) (L theta_t) eps))
    (hVecL : HasFDerivAt (fun theta ↦ vecMatrix (L theta)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t) :
    HasFDerivAt (fun theta ↦ C_t (reparamAction (mu theta) (L theta) eps))
      (matrixMulVecCLM (jacC * reparamActionJacobian eps dVecL dMu)) theta_t := by
  refine (hC.comp theta_t
    (hasFDerivAt_reparamAction mu L eps theta_t dVecL dMu hVecL hMu)).congr_fderiv ?_
  ext u m; simp [Matrix.mulVec_mulVec]

/-- Closed-form QCQP objective gradient vector $\mathbf{a}_t \in \mathbb{R}^h$, evaluating
$\nabla_{\mathbf{a}} R(\mathbf{s}_t, \mathbf{a})$ at the reparameterized action
$\mathbf{a} = \mathbf{L}_t \boldsymbol{\epsilon} + \boldsymbol{\mu}_t$. -/
noncomputable def qcqpGradientA {d h : ℕ} (nu : Measure (EuclideanSpace ℝ (Fin d)))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (gradR : (Fin d → ℝ) → (Fin d → ℝ)) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) : Fin h → ℝ :=
  fun i ↦ ∫ eps : EuclideanSpace ℝ (Fin d),
    ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
      (gradR (reparamAction mu_t L_t eps.ofLp))) i ∂nu
/-- Entrywise formula for `qcqpGradientA`. -/
@[simp, grind =]
theorem qcqpGradientA_apply {d h : ℕ} (nu : Measure (EuclideanSpace ℝ (Fin d)))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (gradR : (Fin d → ℝ) → (Fin d → ℝ)) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) (i : Fin h) :
    qcqpGradientA nu mu_t L_t gradR dVecL dMu i = ∫ eps : EuclideanSpace ℝ (Fin d),
      ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
        (gradR (reparamAction mu_t L_t eps.ofLp))) i ∂nu := by rfl
/-- Closed-form QCQP constraint Jacobian matrix $\mathbf{B}_t \in \mathbb{R}^{h \times M}$,
evaluating $D_{\mathbf{a}} \mathbf{C}(\mathbf{s}_t, \mathbf{a})$ at
$\mathbf{a} = \mathbf{L}_t \boldsymbol{\epsilon} + \boldsymbol{\mu}_t$. -/
noncomputable def qcqpConstraintJacobianB {d h M : ℕ} (nu : Measure (EuclideanSpace ℝ (Fin d)))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ) :
    Matrix (Fin h) (Fin M) ℝ :=
  fun i m ↦ ∫ eps : EuclideanSpace ℝ (Fin d),
    (jacC (reparamAction mu_t L_t eps.ofLp) *
      reparamActionJacobian eps.ofLp dVecL dMu) m i ∂nu
/-- Entrywise formula for `qcqpConstraintJacobianB`. -/
@[simp, grind =]
theorem qcqpConstraintJacobianB_apply {d h M : ℕ} (nu : Measure (EuclideanSpace ℝ (Fin d)))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) (i : Fin h) (m : Fin M) :
    qcqpConstraintJacobianB nu mu_t L_t jacC dVecL dMu i m = ∫ eps : EuclideanSpace ℝ (Fin d),
      (jacC (reparamAction mu_t L_t eps.ofLp) *
        reparamActionJacobian eps.ofLp dVecL dMu) m i ∂nu := by rfl
/-- Closed-form QCQP constraint offset vector $\mathbf{c}_t =
J^{\mathbf{C}}(\pi_{\boldsymbol{\theta}_t}, \mathbf{s}_t) \in \mathbb{R}^M$. -/
noncomputable def qcqpConstraintOffsetC {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s_t : S) (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ) : Fin M → ℝ :=
  expectedConstraintGaussian mdp s_t mu_t L_t
/-- Entrywise formula for `qcqpConstraintOffsetC`. -/
@[simp, grind =]
theorem qcqpConstraintOffsetC_apply {S : Type*} {d M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s_t : S) (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ) (m : Fin M) :
    qcqpConstraintOffsetC mdp s_t mu_t L_t m =
      ∫ a : EuclideanSpace ℝ (Fin d), mdp.C s_t a.ofLp m ∂(gaussianPolicyMeasure mu_t L_t) := by rfl

private theorem integral_dotProductCLM {α : Type*} [MeasurableSpace α] {h : ℕ} {ν : Measure α}
    {g : α → (Fin h → ℝ)} (hg : Integrable (fun a ↦ dotProductCLM (g a)) ν) :
    (∫ a, dotProductCLM (g a) ∂ν) = dotProductCLM (fun i ↦ ∫ a, g a i ∂ν) := by
  ext v; rw [ContinuousLinearMap.integral_apply hg v]; simp only [dotProductCLM_apply, dotProduct]
  have hi : ∀ i : Fin h, Integrable (fun a ↦ g a i * v i) ν := fun i ↦ by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).integrable_comp hg
    have h2 : (fun a ↦ dotProductCLM (g a) (Pi.single i (1 : ℝ))) = fun a ↦ g a i := by
      ext a; simp [dotProduct_single]
    exact (h2 ▸ h1).mul_const (v i)
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const (v i) (fun a ↦ g a i)
private theorem integral_matrixMulVecCLM {α : Type*} [MeasurableSpace α] {M h : ℕ} {ν : Measure α}
    {A : α → Matrix (Fin M) (Fin h) ℝ} (hA : Integrable (fun a ↦ matrixMulVecCLM (A a)) ν) :
    (∫ a, matrixMulVecCLM (A a) ∂ν) = matrixMulVecCLM (Matrix.of fun m i ↦ ∫ a, A a m i ∂ν) := by
  ext v m; rw [ContinuousLinearMap.integral_apply hA v, matrixMulVecCLM_apply]
  have hproj : ((∫ a, matrixMulVecCLM (A a) v ∂ν) m) = ∫ a, ((A a).mulVec v) m ∂ν :=
    (ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) m)
      (hA.apply_continuousLinearMap v)).symm
  rw [hproj]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hi : ∀ i : Fin h, Integrable (fun a ↦ A a m i * v i) ν := fun i ↦ by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) m).integrable_comp
      (hA.apply_continuousLinearMap (Pi.single i (1 : ℝ)))
    have h2 : (fun a ↦ (A a).mulVec (Pi.single i (1 : ℝ)) m) = fun a ↦ A a m i := by
      ext a; simp [Matrix.mulVec_single]
    exact (h2 ▸ h1).mul_const (v i)
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const (v i) (fun a ↦ A a m i)
private theorem aemeasurable_affine_reparam {d : ℕ} (mu : Fin d → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) :
    AEMeasurable (fun eps : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin eps + WithLp.toLp 2 mu)
      (standardNormalMeasure d) :=
  ((L.toEuclideanLin.continuous_of_finiteDimensional).add continuous_const).measurable.aemeasurable
private theorem map_affine_standardNormal {d : ℕ} (mu : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    (standardNormalMeasure d).map
      (fun eps : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin eps + WithLp.toLp 2 mu) =
      gaussianPolicyMeasure mu L := by
  simpa [standardNormalMeasure_def, gaussianPolicyMeasure_def, choleskyCov_def, Matrix.mul_one]
    using TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) L (WithLp.toLp 2 mu)

/-- **Differentiation under the integral sign for expected reward
$J^R(\pi_{\boldsymbol{\theta}}, \mathbf{s}_t)$**: combining the Gaussian reparameterization
trick with Leibniz's rule (`hasFDerivAt_integral_of_dominated_loc_of_lip'`) yields
$\nabla_{\boldsymbol{\theta}} J^R(\pi_{\boldsymbol{\theta}}, \mathbf{s}_t) = \mathbf{a}_t$. -/
theorem hasFDerivAt_expectedRewardGaussian {S : Type*} {d h M : ℕ} (mdp : CMDP S (Fin d → ℝ) M)
    (s_t : S) (mu : (Fin h → ℝ) → (Fin d → ℝ)) (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (theta_t : Fin h → ℝ) (s : Set (Fin h → ℝ)) (bound : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradR : (Fin d → ℝ) → (Fin d → ℝ)) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) (hs : s ∈ 𝓝 theta_t)
    (hR_meas : ∀ th ∈ s, AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.R s_t a.ofLp)
      (gaussianPolicyMeasure (mu th) (L th)))
    (hR_int : Integrable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      mdp.R s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) (standardNormalMeasure d))
    (hF'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      dotProductCLM ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
        (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))) (standardNormalMeasure d))
    (h_lipsch : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d), ∀ th ∈ s,
      ‖mdp.R s_t (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.R s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)‖ ≤ bound eps * ‖th - theta_t‖)
    (hbound_int : Integrable bound (standardNormalMeasure d))
    (hR : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d),
      HasFDerivAt (mdp.R s_t)
        (dotProductCLM (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))
        (reparamAction (mu theta_t) (L theta_t) eps.ofLp))
    (hVecL : HasFDerivAt (fun th ↦ vecMatrix (L th)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t) :
    HasFDerivAt (fun th ↦ expectedRewardGaussian mdp s_t (mu th) (L th))
      (dotProductCLM
        (qcqpGradientA (standardNormalMeasure d) (mu theta_t) (L theta_t) gradR dVecL dMu))
      theta_t := by
  have hF_meas : ∀ th ∈ s, AEStronglyMeasurable
      (fun eps : EuclideanSpace ℝ (Fin d) ↦ mdp.R s_t (reparamAction (mu th) (L th) eps.ofLp))
      (standardNormalMeasure d) := fun th hth ↦ by
    have hm := hR_meas th hth; rw [← map_affine_standardNormal (mu th) (L th)] at hm
    exact hm.comp_aemeasurable (aemeasurable_affine_reparam (mu th) (L th))
  obtain ⟨hF'_int, hFDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun th (eps : EuclideanSpace ℝ (Fin d)) ↦
      mdp.R s_t (reparamAction (mu th) (L th) eps.ofLp))
    (F' := fun eps : EuclideanSpace ℝ (Fin d) ↦ dotProductCLM
      ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
        (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp))))
    hs hF_meas hR_int hF'_meas h_lipsch hbound_int
    (hR.mono fun eps heps ↦ hasFDerivAt_reparamReward (mdp.R s_t) mu L eps.ofLp theta_t
      (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) dVecL dMu heps hVecL hMu)
  rw [integral_dotProductCLM hF'_int] at hFDeriv
  refine hFDeriv.congr_of_eventuallyEq (Filter.eventually_of_mem hs fun th hth ↦
    expectedRewardGaussian_eq_reparam mdp s_t (mu th) (L th) (hR_meas th hth))
/-- **Differentiation under the integral sign for expected constraint vector
$J^{\mathbf{C}}(\pi_{\boldsymbol{\theta}}, \mathbf{s}_t)$**: yields Fréchet derivative
$\mathbf{u} \mapsto \mathbf{B}_t^\top \mathbf{u}$. -/
theorem hasFDerivAt_expectedConstraintGaussian {S : Type*} {d h M : ℕ}
    (mdp : CMDP S (Fin d → ℝ) M) (s_t : S) (mu : (Fin h → ℝ) → (Fin d → ℝ))
    (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ) (theta_t : Fin h → ℝ) (s : Set (Fin h → ℝ))
    (bound : EuclideanSpace ℝ (Fin d) → ℝ) (jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ)
    (hs : s ∈ 𝓝 theta_t)
    (hC_meas : ∀ th ∈ s, ∀ m : Fin M, AEStronglyMeasurable
      (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.C s_t a.ofLp m)
      (gaussianPolicyMeasure (mu th) (L th)))
    (hC_int : Integrable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      mdp.C s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) (standardNormalMeasure d))
    (hF'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      matrixMulVecCLM (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp) *
        reparamActionJacobian eps.ofLp dVecL dMu))
      (standardNormalMeasure d))
    (h_lipsch : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d), ∀ th ∈ s,
      ‖mdp.C s_t (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.C s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)‖ ≤ bound eps * ‖th - theta_t‖)
    (hbound_int : Integrable bound (standardNormalMeasure d))
    (hC : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d),
      HasFDerivAt (mdp.C s_t)
        (matrixMulVecCLM (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))
        (reparamAction (mu theta_t) (L theta_t) eps.ofLp))
    (hVecL : HasFDerivAt (fun th ↦ vecMatrix (L th)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t) :
    HasFDerivAt (fun th ↦ expectedConstraintGaussian mdp s_t (mu th) (L th))
      (matrixMulVecCLM
        (qcqpConstraintJacobianB (standardNormalMeasure d) (mu theta_t) (L theta_t)
          jacC dVecL dMu).transpose)
      theta_t := by
  have hF_meas : ∀ th ∈ s, AEStronglyMeasurable
      (fun eps : EuclideanSpace ℝ (Fin d) ↦ mdp.C s_t (reparamAction (mu th) (L th) eps.ofLp))
      (standardNormalMeasure d) := fun th hth ↦
    aestronglyMeasurable_iff_aemeasurable.mpr <| aemeasurable_pi_iff.mpr fun m ↦ by
      have hm := hC_meas th hth m; rw [← map_affine_standardNormal (mu th) (L th)] at hm
      exact (hm.comp_aemeasurable (aemeasurable_affine_reparam (mu th) (L th))).aemeasurable
  obtain ⟨hF'_int, hFDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun th (eps : EuclideanSpace ℝ (Fin d)) ↦
      mdp.C s_t (reparamAction (mu th) (L th) eps.ofLp))
    (F' := fun eps : EuclideanSpace ℝ (Fin d) ↦
      matrixMulVecCLM (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp) *
        reparamActionJacobian eps.ofLp dVecL dMu))
    hs hF_meas hC_int hF'_meas h_lipsch hbound_int
    (hC.mono fun eps heps ↦ hasFDerivAt_reparamConstraint (mdp.C s_t) mu L eps.ofLp theta_t
      (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) dVecL dMu heps hVecL hMu)
  rw [integral_matrixMulVecCLM hF'_int] at hFDeriv
  refine (hFDeriv.congr_fderiv (by ext u m; rfl)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with th hth
  have hInt_th : Integrable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      mdp.C s_t (reparamAction (mu th) (L th) eps.ofLp)) (standardNormalMeasure d) :=
    integrable_of_norm_sub_le (hF_meas th hth) hC_int (hbound_int.norm.const_mul ‖th - theta_t‖)
      (h_lipsch.mono fun eps heps ↦ by
        rw [norm_sub_rev]; exact (heps th hth).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)))
  ext m
  rw [expectedConstraintGaussian_eq_reparam mdp s_t (mu th) (L th) m (hC_meas th hth m)]
  exact ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) m) hInt_th
/-- Coordinatewise form of `hasFDerivAt_expectedConstraintGaussian` for constraint index `m`. -/
theorem hasFDerivAt_expectedConstraintGaussian_coord {S : Type*} {d h M : ℕ}
    {mdp : CMDP S (Fin d → ℝ) M} {s_t : S} {mu : (Fin h → ℝ) → (Fin d → ℝ)}
    {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    {jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ} {dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ}
    {dMu : Matrix (Fin d) (Fin h) ℝ}
    (hvec : HasFDerivAt (fun th ↦ expectedConstraintGaussian mdp s_t (mu th) (L th))
      (matrixMulVecCLM
        (qcqpConstraintJacobianB (standardNormalMeasure d) (mu theta_t) (L theta_t)
          jacC dVecL dMu).transpose)
      theta_t) (m : Fin M) :
    HasFDerivAt (fun th ↦ expectedConstraintGaussian mdp s_t (mu th) (L th) m)
      (dotProductCLM (fun i ↦
        qcqpConstraintJacobianB (standardNormalMeasure d) (mu theta_t) (L theta_t)
          jacC dVecL dMu i m)) theta_t := by
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) m).hasFDerivAt.comp
    theta_t hvec).congr_fderiv ?_
  ext u; simp [Matrix.mulVec, dotProduct]

/-! ### Section 5: Fisher Information Matrix, KL Hessian, Proposition 1 & Remark 1 -/

/-- Closed-form Gaussian Fisher Information Matrix $\mathbf{F}_t \in \mathbb{R}^{h \times h}$
at covariance $\mathbf{L}\mathbf{L}^\top$. -/
noncomputable def fisherInformationMatrix {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin h) (Fin h) ℝ :=
  fun i j ↦ dotProduct (dMu i) ((choleskyCov L)⁻¹.mulVec (dMu j)) +
    (1 / 2 : ℝ) * Matrix.trace ((choleskyCov L)⁻¹ * dSigma i * (choleskyCov L)⁻¹ * dSigma j)
/-- Entrywise formula for `fisherInformationMatrix`. -/
@[simp, grind =]
theorem fisherInformationMatrix_apply {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ) (i j : Fin h) :
    fisherInformationMatrix L dMu dSigma i j =
      dotProduct (dMu i) ((choleskyCov L)⁻¹.mulVec (dMu j)) +
        (1 / 2 : ℝ) * Matrix.trace ((choleskyCov L)⁻¹ * dSigma i * (choleskyCov L)⁻¹ * dSigma j) :=
  by rfl
/-- Exact bridge between `fisherInformationMatrix` and `InformationTheory.gaussianFisherMatrix`. -/
theorem fisherInformationMatrix_eq_gaussianFisherMatrix {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ) :
    fisherInformationMatrix L dMu dSigma =
      InformationTheory.gaussianFisherMatrix (choleskyCov L)
        (fun i ↦ WithLp.toLp 2 (dMu i)) dSigma := by
  ext i j
  rw [fisherInformationMatrix_apply, InformationTheory.gaussianFisherMatrix_apply,
    inner_toLp_toEuclideanLin]; ring
/-- Partial derivative matrix $d\mathbf{L}\,\mathbf{L}^\top + \mathbf{L}\,d\mathbf{L}^\top$ of
$h(\mathbf{L}) = \mathbf{L}\mathbf{L}^\top$. -/
def choleskyCovDeriv {d : ℕ} (L dL : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  dL * L.transpose + L * dL.transpose
/-- Unfolding lemma for `choleskyCovDeriv`. -/
theorem choleskyCovDeriv_def {d : ℕ} (L dL : Matrix (Fin d) (Fin d) ℝ) :
    choleskyCovDeriv L dL = dL * L.transpose + L * dL.transpose := by rfl
/-- The covariance derivative `choleskyCovDeriv L dL` is always symmetric. -/
theorem choleskyCovDeriv_isSymm {d : ℕ} (L dL : Matrix (Fin d) (Fin d) ℝ) :
    (choleskyCovDeriv L dL).IsSymm := by
  ext i j; simp [choleskyCovDeriv, Matrix.add_apply, Matrix.mul_apply, add_comm, mul_comm]
/-- The Fisher Information Matrix $\mathbf{F}_t$ is symmetric. -/
theorem fisherInformationMatrix_isSymm {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ) :
    (fisherInformationMatrix L dMu dSigma).IsSymm := by
  rw [fisherInformationMatrix_eq_gaussianFisherMatrix]
  exact InformationTheory.gaussianFisherMatrix_isSymm (choleskyCov_isSymm L) _ _
/-- The Fisher Information Matrix $\mathbf{F}_t$ has a nonnegative quadratic form whenever
$\det \mathbf{L} \neq 0$ and each $d\boldsymbol{\Sigma}_i$ is symmetric. -/
theorem fisherInformationMatrix_quadraticForm_nonneg {d h : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.det ≠ 0) (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ)
    (hdSigma : ∀ i : Fin h, (dSigma i).IsSymm) (w : Fin h → ℝ) :
    0 ≤ dotProduct w ((fisherInformationMatrix L dMu dSigma).mulVec w) := by
  rw [fisherInformationMatrix_eq_gaussianFisherMatrix]
  exact InformationTheory.gaussianFisherMatrix_quadraticForm_nonneg (choleskyCov_posDef hL) _
    hdSigma w
/-- The Fisher Information Matrix $\mathbf{F}_t$ is positive semidefinite (`Matrix.PosSemidef`)
whenever $\det \mathbf{L} \neq 0$ and each $d\boldsymbol{\Sigma}_i$ is symmetric. -/
theorem fisherInformationMatrix_posSemidef {d h : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.det ≠ 0) (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ)
    (hdSigma : ∀ i : Fin h, (dSigma i).IsSymm) :
    (fisherInformationMatrix L dMu dSigma).PosSemidef := by
  rw [fisherInformationMatrix_eq_gaussianFisherMatrix]
  exact InformationTheory.gaussianFisherMatrix_posSemidef (choleskyCov_posDef hL) _ hdSigma
/-- Second-order Taylor approximation $\frac{1}{2}(\boldsymbol{\theta} - \boldsymbol{\theta}_t)^\top
\mathbf{F}_t (\boldsymbol{\theta} - \boldsymbol{\theta}_t)$ of the Gaussian KL divergence. -/
noncomputable def gaussianKLTaylorQuad {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ)
    (theta theta_t : Fin h → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    dotProduct (theta - theta_t) ((fisherInformationMatrix L dMu dSigma).mulVec (theta - theta_t))
/-- Twice `gaussianKLTaylorQuad` at $\boldsymbol{\theta}_t + \mathbf{w}$ equals the Fisher
quadratic form $\mathbf{w}^\top \mathbf{F}_t \mathbf{w}$. -/
theorem two_mul_gaussianKLTaylorQuad_add {d h : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (dMu : Fin h → (Fin d → ℝ)) (dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ)
    (theta_t w : Fin h → ℝ) :
    2 * gaussianKLTaylorQuad L dMu dSigma (theta_t + w) theta_t =
      dotProduct w ((fisherInformationMatrix L dMu dSigma).mulVec w) := by
  simp only [gaussianKLTaylorQuad, add_sub_cancel_left]; ring

section KLHessianCalculus
open scoped Matrix.Norms.Operator
private noncomputable def transposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
private noncomputable def unvecMatrixCLM (d : ℕ) :
    (Fin d × Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i j ↦ v (j, i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private theorem unvecMatrixCLM_apply (d : ℕ) (v : Fin d × Fin d → ℝ) (a b : Fin d) :
    unvecMatrixCLM d v a b = v (b, a) := rfl
private theorem hasFDerivAt_choleskyCov_of_hasFDerivAt {d h : ℕ}
    {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {dL : (Fin h → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    (hL : HasFDerivAt L dL theta_t) :
    HasFDerivAt (fun th ↦ choleskyCov (L th))
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).precompR (Fin h → ℝ)
        (L theta_t) ((transposeCLM d).comp dL) +
        (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).precompL (Fin h → ℝ)
        dL (L theta_t).transpose) theta_t :=
  hL.mul' ((transposeCLM d).hasFDerivAt.comp theta_t hL)
private theorem hasDerivAt_choleskyCov_of_hasDerivAt {d : ℕ}
    {L : ℝ → Matrix (Fin d) (Fin d) ℝ} {dL : Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L dL t₀) :
    HasDerivAt (fun t ↦ choleskyCov (L t)) (choleskyCovDeriv (L t₀) dL) t₀ :=
  hL.mul ((transposeCLM d).hasFDerivAt.comp_hasDerivAt t₀ hL)
private theorem eventually_choleskyCov_posDef {d h : ℕ}
    {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    (hL_cont : ContinuousAt L theta_t) (hL_det : (L theta_t).det ≠ 0) :
    ∀ᶠ th in 𝓝 theta_t, (choleskyCov (L th)).PosDef :=
  (((continuous_id.matrix_det.continuousAt).comp hL_cont).eventually
    (isOpen_ne.mem_nhds hL_det)).mono fun _ ↦ choleskyCov_posDef

/-- **Vanishing of the first Fréchet derivative of policy KL divergence**: when
$\det \mathbf{L}_{\boldsymbol{\theta}_t} \neq 0$ and $\boldsymbol{\mu}, \mathbf{L}$ are
differentiable at $\boldsymbol{\theta}_t$, $\nabla_{\boldsymbol{\theta}}
D_{\mathrm{KL}}(\pi_{\boldsymbol{\theta}} \Vert \pi_{\boldsymbol{\theta}_t}) = 0$. -/
theorem hasFDerivAt_policyKLDivergence_self {d h : ℕ} {mu : (Fin h → ℝ) → (Fin d → ℝ)}
    {dMu : (Fin h → ℝ) →L[ℝ] (Fin d → ℝ)} {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {dL : (Fin h → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    (hL_det : (L theta_t).det ≠ 0) (hMu : HasFDerivAt mu dMu theta_t)
    (hL : HasFDerivAt L dL theta_t) :
    HasFDerivAt (fun th ↦ policyKLDivergence mu L th theta_t) (0 : (Fin h → ℝ) →L[ℝ] ℝ) theta_t :=
  InformationTheory.hasFDerivAt_toReal_klDiv_multivariateGaussian_self
    (eventually_choleskyCov_posDef hL.continuousAt hL_det)
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp theta_t hMu)
    (hasFDerivAt_choleskyCov_of_hasFDerivAt hL)

/-- **Mixed second partial derivatives of policy KL divergence equal the Fisher Information
Matrix**: $\partial_j \partial_i D_{\mathrm{KL}}(\pi_{\boldsymbol{\theta}} \Vert
\pi_{\boldsymbol{\theta}_t})\big|_{\boldsymbol{\theta}_t} = \mathbf{F}_t(i, j)$. -/
theorem hasDerivAt_partial_policyKLDivergence_self {d h : ℕ} {mu : (Fin h → ℝ) → (Fin d → ℝ)}
    {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    {dMu : Fin h → (Fin d → ℝ)} {dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ}
    {pMu : ℝ → (Fin d → ℝ)} {pSigma : ℝ → Matrix (Fin d) (Fin d) ℝ} {i j : Fin h}
    (hS_ev : ∀ᶠ th in 𝓝 theta_t, (choleskyCov (L th)).PosDef)
    (hMu_i : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ mu (theta_t + s • Pi.single j 1 + t • Pi.single i 1)) (pMu s) 0)
    (hS_i : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ choleskyCov (L (theta_t + s • Pi.single j 1 + t • Pi.single i 1)))
        (pSigma s) 0)
    (hpMu0 : pMu 0 = dMu i) (hpS0 : pSigma 0 = dSigma i)
    (hpMu_diff : DifferentiableAt ℝ pMu 0) (hpS_diff : DifferentiableAt ℝ pSigma 0)
    (hMu_j : HasDerivAt (fun s : ℝ ↦ mu (theta_t + s • Pi.single j 1)) (dMu j) 0)
    (hS_j : HasDerivAt (fun s : ℝ ↦ choleskyCov (L (theta_t + s • Pi.single j 1))) (dSigma j) 0) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        policyKLDivergence mu L (theta_t + s • Pi.single j 1 + t • Pi.single i 1) theta_t) 0)
      (fisherInformationMatrix (L theta_t) dMu dSigma i j) 0 := by
  let toEuc := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hmain := InformationTheory.hasDerivAt_partial_toReal_klDiv_multivariateGaussian_self
    (μ := fun th ↦ WithLp.toLp 2 (mu th)) (S := fun th ↦ choleskyCov (L th))
    (θ₀ := theta_t) (dμ := fun k ↦ WithLp.toLp 2 (dMu k)) (dS := dSigma)
    (pμ := fun s ↦ WithLp.toLp 2 (pMu s)) (pS := pSigma)
    hS_ev (hMu_i.mono fun _ hs ↦ toEuc.hasFDerivAt.comp_hasDerivAt 0 hs) hS_i
    (congrArg (WithLp.toLp 2) hpMu0) hpS0 (toEuc.differentiableAt.comp 0 hpMu_diff) hpS_diff
    (toEuc.hasFDerivAt.comp_hasDerivAt 0 hMu_j) hS_j
  rwa [← fisherInformationMatrix_eq_gaussianFisherMatrix] at hmain

/-- **Second directional derivative of policy KL divergence equals the Fisher quadratic form**:
along any $\mathbf{w} \in \mathbb{R}^h$, the second derivative at $0$ of
$t \mapsto D_{\mathrm{KL}}(\pi_{\boldsymbol{\theta}_t + t\mathbf{w}} \Vert
\pi_{\boldsymbol{\theta}_t})$ equals $\mathbf{w}^\top \mathbf{F}_t \mathbf{w}$. -/
theorem hasDerivAt_deriv_policyKLDivergence_dir {d h : ℕ} {mu : (Fin h → ℝ) → (Fin d → ℝ)}
    {L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ} {theta_t : Fin h → ℝ}
    {dMu : Fin h → (Fin d → ℝ)} {dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ} (w : Fin h → ℝ)
    {mu' : ℝ → (Fin d → ℝ)} {sigma' : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hS_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (choleskyCov (L (theta_t + t • w))).PosDef)
    (hMu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ mu (theta_t + s • w)) (mu' t) t)
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ choleskyCov (L (theta_t + s • w))) (sigma' t) t)
    (hMu0 : mu' 0 = ∑ i : Fin h, w i • dMu i) (hS0 : sigma' 0 = ∑ i : Fin h, w i • dSigma i)
    (hMu'' : DifferentiableAt ℝ mu' 0) (hS'' : DifferentiableAt ℝ sigma' 0) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ policyKLDivergence mu L (theta_t + s • w) theta_t) t)
      (dotProduct w ((fisherInformationMatrix (L theta_t) dMu dSigma).mulVec w)) 0 := by
  let toEuc := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hMu0' : WithLp.toLp 2 (mu' 0) = ∑ i : Fin h, w i • WithLp.toLp 2 (dMu i) := by
    rw [hMu0]; ext k; simp
  have hmain := InformationTheory.hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_dir
    (μ := fun th ↦ WithLp.toLp 2 (mu th)) (S := fun th ↦ choleskyCov (L th))
    (θ₀ := theta_t) (dμ := fun k ↦ WithLp.toLp 2 (dMu k)) (dS := dSigma) w hS_ev
    (hMu.mono fun t ht ↦ toEuc.hasFDerivAt.comp_hasDerivAt t ht) hS hMu0' hS0
    (toEuc.differentiableAt.comp 0 hMu'') hS''
  rwa [← fisherInformationMatrix_eq_gaussianFisherMatrix] at hmain

/-- **Closed-Form QCQP Parameters via Cholesky Reparameterization and Fisher Information**:
for a smooth nondegenerate Gaussian policy at $\boldsymbol{\theta}_t$:
(1) $\nabla_{\boldsymbol{\theta}} J^R = \mathbf{a}_t$,
(2) $\nabla_{\boldsymbol{\theta}} J^{\mathbf{C}} = \mathbf{B}_t^\top$,
(3) $\mathbf{c}_t = J^{\mathbf{C}}(\pi_{\boldsymbol{\theta}_t}, \mathbf{s}_t)$ equals the
reparameterized expectation under $\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$, and
(4) $D_{\mathrm{KL}}(\pi_{\boldsymbol{\theta}} \Vert \pi_{\boldsymbol{\theta}_t})$ vanishes to
0th and 1st order at $\boldsymbol{\theta}_t$ while its mixed 2nd partials equal the symmetric PSD
Fisher Information Matrix $\mathbf{F}_t$. -/
theorem prop1_qcqp_parameters {S : Type*} {d h M : ℕ} (mdp : CMDP S (Fin d → ℝ) M) (s_t : S)
    (mu : (Fin h → ℝ) → (Fin d → ℝ)) (L : (Fin h → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (theta_t : Fin h → ℝ) (s : Set (Fin h → ℝ)) (boundR boundC : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradR : (Fin d → ℝ) → (Fin d → ℝ)) (jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ)
    (pMu : Fin h → Fin h → ℝ → (Fin d → ℝ)) (pL : Fin h → Fin h → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hs : s ∈ 𝓝 theta_t) (hL_det : (L theta_t).det ≠ 0)
    (hR_meas : ∀ th ∈ s, AEStronglyMeasurable (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.R s_t a.ofLp)
      (gaussianPolicyMeasure (mu th) (L th)))
    (hR_int : Integrable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      mdp.R s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) (standardNormalMeasure d))
    (hR'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      dotProductCLM ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
        (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))) (standardNormalMeasure d))
    (hR_lip : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d), ∀ th ∈ s,
      ‖mdp.R s_t (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.R s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)‖ ≤ boundR eps * ‖th - theta_t‖)
    (hboundR_int : Integrable boundR (standardNormalMeasure d))
    (hR : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d),
      HasFDerivAt (mdp.R s_t)
        (dotProductCLM (gradR (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))
        (reparamAction (mu theta_t) (L theta_t) eps.ofLp))
    (hC_meas : ∀ th ∈ s, ∀ m : Fin M, AEStronglyMeasurable
      (fun a : EuclideanSpace ℝ (Fin d) ↦ mdp.C s_t a.ofLp m)
      (gaussianPolicyMeasure (mu th) (L th)))
    (hC_int : Integrable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      mdp.C s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)) (standardNormalMeasure d))
    (hC'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin d) ↦
      matrixMulVecCLM (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp) *
        reparamActionJacobian eps.ofLp dVecL dMu))
      (standardNormalMeasure d))
    (hC_lip : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d), ∀ th ∈ s,
      ‖mdp.C s_t (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.C s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp)‖ ≤ boundC eps * ‖th - theta_t‖)
    (hboundC_int : Integrable boundC (standardNormalMeasure d))
    (hC : ∀ᵐ eps : EuclideanSpace ℝ (Fin d) ∂(standardNormalMeasure d),
      HasFDerivAt (mdp.C s_t)
        (matrixMulVecCLM (jacC (reparamAction (mu theta_t) (L theta_t) eps.ofLp)))
        (reparamAction (mu theta_t) (L theta_t) eps.ofLp))
    (hVecL : HasFDerivAt (fun th ↦ vecMatrix (L th)) (matrixMulVecCLM dVecL) theta_t)
    (hMu : HasFDerivAt mu (matrixMulVecCLM dMu) theta_t)
    (hMu_i : ∀ i j : Fin h, ∀ᶠ r in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ mu (theta_t + r • Pi.single j 1 + t • Pi.single i 1)) (pMu i j r) 0)
    (hL_i : ∀ i j : Fin h, ∀ᶠ r in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ L (theta_t + r • Pi.single j 1 + t • Pi.single i 1)) (pL i j r) 0)
    (hpMu0 : ∀ i j : Fin h, pMu i j 0 = fun k ↦ dMu k i)
    (hpL0 : ∀ i j : Fin h, pL i j 0 = fun a b ↦ dVecL (b, a) i)
    (hpMu_diff : ∀ i j : Fin h, DifferentiableAt ℝ (pMu i j) 0)
    (hpL_diff : ∀ i j : Fin h, DifferentiableAt ℝ (pL i j) 0) :
    let a_t := qcqpGradientA (standardNormalMeasure d) (mu theta_t) (L theta_t) gradR dVecL dMu
    let B_t := qcqpConstraintJacobianB (standardNormalMeasure d) (mu theta_t) (L theta_t)
      jacC dVecL dMu
    let c_t := qcqpConstraintOffsetC mdp s_t (mu theta_t) (L theta_t)
    let dMuCols : Fin h → (Fin d → ℝ) := fun i k ↦ dMu k i
    let dSigma : Fin h → Matrix (Fin d) (Fin d) ℝ :=
      fun i ↦ choleskyCovDeriv (L theta_t) (fun a b ↦ dVecL (b, a) i)
    let F_t := fisherInformationMatrix (L theta_t) dMuCols dSigma
    HasFDerivAt (fun th ↦ expectedRewardGaussian mdp s_t (mu th) (L th))
      (dotProductCLM a_t) theta_t ∧
    HasFDerivAt (fun th ↦ expectedConstraintGaussian mdp s_t (mu th) (L th))
      (matrixMulVecCLM B_t.transpose) theta_t ∧
    (c_t = expectedConstraintGaussian mdp s_t (mu theta_t) (L theta_t) ∧
      c_t = fun m ↦ ∫ eps : EuclideanSpace ℝ (Fin d),
        mdp.C s_t (reparamAction (mu theta_t) (L theta_t) eps.ofLp) m ∂(standardNormalMeasure d)) ∧
    (policyKLDivergence mu L theta_t theta_t = 0 ∧
      HasFDerivAt (fun th ↦ policyKLDivergence mu L th theta_t) (0 : (Fin h → ℝ) →L[ℝ] ℝ) theta_t ∧
      (∀ i j : Fin h, HasDerivAt
        (fun r : ℝ ↦ deriv (fun t : ℝ ↦
          policyKLDivergence mu L (theta_t + r • Pi.single j 1 + t • Pi.single i 1) theta_t) 0)
        (F_t i j) 0) ∧
      F_t.IsSymm ∧ F_t.PosSemidef) := by
  have hL : HasFDerivAt L ((unvecMatrixCLM d).comp (matrixMulVecCLM dVecL)) theta_t :=
    ((unvecMatrixCLM d).hasFDerivAt.comp theta_t hVecL).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hasFDerivAt_expectedRewardGaussian mdp s_t mu L theta_t s boundR gradR dVecL dMu
      hs hR_meas hR_int hR'_meas hR_lip hboundR_int hR hVecL hMu,
    hasFDerivAt_expectedConstraintGaussian mdp s_t mu L theta_t s boundC jacC dVecL dMu
      hs hC_meas hC_int hC'_meas hC_lip hboundC_int hC hVecL hMu,
    ⟨rfl, funext fun m ↦ expectedConstraintGaussian_eq_reparam mdp s_t (mu theta_t) (L theta_t) m
      (hC_meas theta_t (mem_of_mem_nhds hs) m)⟩,
    policyKLDivergence_self mu L theta_t, hasFDerivAt_policyKLDivergence_self hL_det hMu hL,
    fun i j ↦ ?_, fisherInformationMatrix_isSymm _ _ _,
    fisherInformationMatrix_posSemidef hL_det _ _ fun i ↦ choleskyCovDeriv_isSymm _ _⟩
  have hline : HasDerivAt (fun r : ℝ ↦ theta_t + r • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add theta_t
  have hMu_j : HasDerivAt (fun r : ℝ ↦ mu (theta_t + r • Pi.single j 1)) (fun k ↦ dMu k j) 0 :=
    (hMu.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv
      (by ext k; simp [Matrix.mulVec_single])
  have hL_j : HasDerivAt (fun r : ℝ ↦ L (theta_t + r • Pi.single j 1))
      (fun a b ↦ dVecL (b, a) j) 0 := by
    refine (hL.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv ?_
    ext a b; change unvecMatrixCLM d (matrixMulVecCLM dVecL (Pi.single j 1)) a b = dVecL (b, a) j
    simp only [unvecMatrixCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul]; rfl
  let pSigma : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun r ↦ choleskyCovDeriv (L (theta_t + r • Pi.single j 1)) (pL i j r)
  have hpS_diff : DifferentiableAt ℝ pSigma 0 :=
    ((hpL_diff i j).mul ((transposeCLM d).differentiableAt.comp (0 : ℝ) hL_j.differentiableAt)).add
      (hL_j.differentiableAt.mul ((transposeCLM d).differentiableAt.comp (0 : ℝ) (hpL_diff i j)))
  exact hasDerivAt_partial_policyKLDivergence_self
    (eventually_choleskyCov_posDef hL.continuousAt hL_det) (hMu_i i j)
    ((hL_i i j).mono fun r hr ↦ by simpa [pSigma] using hasDerivAt_choleskyCov_of_hasDerivAt hr)
    (hpMu0 i j) (by simp [pSigma, hpL0 i j]) (hpMu_diff i j) hpS_diff hMu_j
    (by simpa using hasDerivAt_choleskyCov_of_hasDerivAt hL_j)

/-- Joint non-vacuity witness for `prop1_qcqp_parameters` ($d = 2, h = 2, M = 1$). -/
theorem prop1_nonvacuous_example :
    let mdp : CMDP Unit (Fin 2 → ℝ) 1 :=
      { p := fun _ _ _ ↦ 1, p_nonneg := fun _ _ _ ↦ zero_le_one, p_le_one := fun _ _ _ ↦ le_rfl
        R := fun _ a ↦ 2 * a 0 - a 1, C := fun _ a _ ↦ a 0 + a 1 - 1
        gamma := 9 / 10, gamma_pos := by norm_num, gamma_le_one := by norm_num }
    let mu : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun th ↦ th
    let L : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun th ↦ !![1 + th 0, 0; th 1, 1]
    let dVecL : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
      fun p j ↦ if p = (0, 0) ∧ j = 0 then 1 else if p = (0, 1) ∧ j = 1 then 1 else 0
    let dMu : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gradR : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![2, -1]
    let jacC : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ !![1, 1]
    let F_t := fisherInformationMatrix (L 0) (fun i k ↦ dMu k i)
      (fun i ↦ choleskyCovDeriv (L 0) (fun a b ↦ dVecL (b, a) i))
    (∀ th, (L th).IsLowerTriangular) ∧
    HasFDerivAt (fun th ↦ expectedRewardGaussian mdp () (mu th) (L th))
      (dotProductCLM (qcqpGradientA (standardNormalMeasure 2) (mu 0) (L 0) gradR dVecL dMu)) 0 ∧
    HasFDerivAt (fun th ↦ expectedConstraintGaussian mdp () (mu th) (L th))
      (matrixMulVecCLM
        (qcqpConstraintJacobianB (standardNormalMeasure 2) (mu 0) (L 0) jacC dVecL dMu).transpose)
      0 ∧
    policyKLDivergence mu L 0 0 = 0 ∧
    HasFDerivAt (fun th ↦ policyKLDivergence mu L th 0) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 ∧
    (∀ i j : Fin 2, HasDerivAt
      (fun r : ℝ ↦ deriv (fun t : ℝ ↦
        policyKLDivergence mu L ((0 : Fin 2 → ℝ) + r • Pi.single j 1 + t • Pi.single i 1) 0) 0)
      (F_t i j) 0) ∧
    0 < dotProduct ![1, 0] (F_t.mulVec ![1, 0]) := by
  intro mdp mu L dVecL dMu gradR jacC F_t
  let ν := standardNormalMeasure 2
  have hL_lt : ∀ th, (L th).IsLowerTriangular := fun th i j hij ↦ by
    change i < j at hij; fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL0_eq : L 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hL_det : (L 0).det ≠ 0 := by rw [hL0_eq, Matrix.det_one]; exact one_ne_zero
  have hRep0 : ∀ eps, reparamAction (mu 0) (L 0) eps = eps := fun eps ↦ by
    simp [reparamAction, mu, hL0_eq]
  have hν_eq : ν = ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have hNorm_int : Integrable (fun eps : EuclideanSpace ℝ (Fin 2) ↦ ‖eps‖) ν := by
    rw [hν_eq]; exact ((ProbabilityTheory.IsGaussian.memLp_id _ 1 (by simp)).integrable_norm_rpow
      (by simp) (by simp)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hBnd_int : Integrable (fun eps : EuclideanSpace ℝ (Fin 2) ↦ ‖eps‖ + 1) ν :=
    hNorm_int.add (by rw [hν_eq]; exact integrable_const 1)
  have hCoord_le : ∀ (eps : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |eps.ofLp i| ≤ ‖eps‖ :=
    fun eps i ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le eps i
  have hProj : ∀ i : Fin 2, Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ a.ofLp i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hRc : Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ mdp.R () a.ofLp) :=
    ((continuous_const (y := (2 : ℝ))).mul (hProj 0)).sub (hProj 1)
  have hCc : ∀ m : Fin 1, Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ mdp.C () a.ofLp m) :=
    fun _ ↦ ((hProj 0).add (hProj 1)).sub (continuous_const (y := (1 : ℝ)))
  have hR_int : Integrable (fun eps : EuclideanSpace ℝ (Fin 2) ↦
      mdp.R () (reparamAction (mu 0) (L 0) eps.ofLp)) ν :=
    (hNorm_int.const_mul 3).mono' (hRc.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun eps ↦ by dsimp only; rw [hRep0]))
      (Filter.Eventually.of_forall fun eps ↦ by
        rw [hRep0, Real.norm_eq_abs]; have h0 := hCoord_le eps 0; have h1 := hCoord_le eps 1
        have hs := abs_sub (2 * eps.ofLp 0) (eps.ofLp 1)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs; linarith)
  have hC_int : Integrable (fun eps : EuclideanSpace ℝ (Fin 2) ↦
      mdp.C () (reparamAction (mu 0) (L 0) eps.ofLp)) ν :=
    (hBnd_int.const_mul 2).mono'
      (aestronglyMeasurable_iff_aemeasurable.mpr <| aemeasurable_pi_iff.mpr fun m ↦
        ((hCc m).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun eps ↦ by dsimp only; rw [hRep0])).aemeasurable)
      (Filter.Eventually.of_forall fun eps ↦ by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro _; rw [hRep0, Real.norm_eq_abs]
        have h0 := hCoord_le eps 0; have h1 := hCoord_le eps 1
        have hs := abs_sub (eps.ofLp 0 + eps.ofLp 1) (1 : ℝ)
        have ha := abs_add_le (eps.ofLp 0) (eps.ofLp 1); rw [abs_one] at hs; linarith)
  have hJac_cont : ∀ i j : Fin 2, Continuous (fun eps : EuclideanSpace ℝ (Fin 2) ↦
      reparamActionJacobian eps.ofLp dVecL dMu i j) := fun i j ↦ by
    simp only [reparamActionJacobian, Matrix.add_apply, Matrix.mul_apply, kroneckerEpsId_apply]
    refine (continuous_finsetSum _ fun p _ ↦ ?_).add continuous_const
    split_ifs; · exact (hProj p.1).mul continuous_const
    · simpa using continuous_const
  have hR'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin 2) ↦
      dotProductCLM ((reparamActionJacobian eps.ofLp dVecL dMu).transpose.mulVec
        (gradR (reparamAction (mu 0) (L 0) eps.ofLp)))) ν := by
    refine ((LinearMap.toContinuousLinearMap
        { toFun := dotProductCLM, map_add' := fun x y ↦ by ext v; simp [add_dotProduct]
          map_smul' := fun c x ↦ by ext v; simp [smul_dotProduct] } :
      (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ)).continuous.comp ?_).aestronglyMeasurable
    refine continuous_pi fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gradR]
      exact continuous_finsetSum _ fun i _ ↦ (hJac_cont i j).mul continuous_const
  have hC'_meas : AEStronglyMeasurable (fun eps : EuclideanSpace ℝ (Fin 2) ↦
      matrixMulVecCLM (jacC (reparamAction (mu 0) (L 0) eps.ofLp) *
        reparamActionJacobian eps.ofLp dVecL dMu)) ν := by
    refine ((LinearMap.toContinuousLinearMap
        { toFun := matrixMulVecCLM, map_add' := fun A B ↦ by ext v m; simp [Matrix.add_mulVec]
          map_smul' := fun c A ↦ by ext v m; simp [Matrix.smul_mulVec] } :
      Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ))).continuous.comp
        ?_).aestronglyMeasurable
    refine continuous_pi fun m ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply, jacC]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hJac_cont i j)
  have he0_le : ∀ eps : EuclideanSpace ℝ (Fin 2), |eps.ofLp 0 + 1| ≤ ‖eps‖ + 1 := fun eps ↦
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [hCoord_le eps 0])
  have hth_le : ∀ (th : Fin 2 → ℝ) (i : Fin 2), |th i| ≤ ‖th‖ := fun th i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm th i
  have hR_lip : ∀ᵐ eps : EuclideanSpace ℝ (Fin 2) ∂ν, ∀ th ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ‖mdp.R () (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.R () (reparamAction (mu 0) (L 0) eps.ofLp)‖ ≤ 3 * (‖eps‖ + 1) * ‖th - 0‖ :=
    Filter.Eventually.of_forall fun eps th _ ↦ by
      have hdiff : mdp.R () (reparamAction (mu th) (L th) eps.ofLp) -
          mdp.R () (reparamAction (mu 0) (L 0) eps.ofLp) =
          2 * (eps.ofLp 0 + 1) * th 0 - (eps.ofLp 0 + 1) * th 1 := by
        simp [mdp, reparamAction, mu, L, dotProduct, Fin.sum_univ_two]; ring
      rw [hdiff, sub_zero, Real.norm_eq_abs]
      have ht0 := hth_le th 0; have ht1 := hth_le th 1; have he0 := he0_le eps
      have h1 : |2 * (eps.ofLp 0 + 1) * th 0 - (eps.ofLp 0 + 1) * th 1| ≤
          2 * |eps.ofLp 0 + 1| * |th 0| + |eps.ofLp 0 + 1| * |th 1| := by
        simpa [abs_mul, mul_assoc] using abs_sub (2 * (eps.ofLp 0 + 1) * th 0)
          ((eps.ofLp 0 + 1) * th 1)
      nlinarith [abs_nonneg (eps.ofLp 0 + 1), abs_nonneg (th 0), abs_nonneg (th 1)]
  have hC_lip : ∀ᵐ eps : EuclideanSpace ℝ (Fin 2) ∂ν, ∀ th ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ‖mdp.C () (reparamAction (mu th) (L th) eps.ofLp) -
        mdp.C () (reparamAction (mu 0) (L 0) eps.ofLp)‖ ≤ 2 * (‖eps‖ + 1) * ‖th - 0‖ :=
    Filter.Eventually.of_forall fun eps th _ ↦ by
      rw [sub_zero, pi_norm_le_iff_of_nonneg (by positivity)]; intro m
      have hdiff : (mdp.C () (reparamAction (mu th) (L th) eps.ofLp) -
          mdp.C () (reparamAction (mu 0) (L 0) eps.ofLp)) m =
          (eps.ofLp 0 + 1) * th 0 + (eps.ofLp 0 + 1) * th 1 := by
        simp [mdp, reparamAction, mu, L, dotProduct, Fin.sum_univ_two]; ring
      rw [hdiff, Real.norm_eq_abs]
      have ht0 := hth_le th 0; have ht1 := hth_le th 1; have he0 := he0_le eps
      have h1 : |(eps.ofLp 0 + 1) * th 0 + (eps.ofLp 0 + 1) * th 1| ≤
          |eps.ofLp 0 + 1| * |th 0| + |eps.ofLp 0 + 1| * |th 1| := by
        simpa [abs_mul] using abs_add_le ((eps.ofLp 0 + 1) * th 0) ((eps.ofLp 0 + 1) * th 1)
      nlinarith [abs_nonneg (eps.ofLp 0 + 1), abs_nonneg (th 0), abs_nonneg (th 1)]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hVecL_aff : ∀ th : Fin 2 → ℝ, vecMatrix (L th) = vecMatrix (L 0) + dVecL.mulVec th := by
    intro th; ext ⟨j, i⟩; fin_cases j <;> fin_cases i <;>
      simp [L, dVecL, Matrix.mulVec, dotProduct, flip]
  have hL_aff : ∀ th : Fin 2 → ℝ, L th = L 0 + (unvecMatrixCLM 2) (dVecL.mulVec th) := fun th ↦ by
    ext a b; simpa [unvecMatrixCLM_apply] using congrFun (hVecL_aff th) (b, a)
  have hL_i : ∀ i j : Fin 2, ∀ᶠ r in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ L ((0 : Fin 2 → ℝ) + r • Pi.single j 1 + t • Pi.single i 1))
        (fun a b ↦ dVecL (b, a) i) 0 := fun i j ↦ Filter.Eventually.of_forall fun r ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ (0 : Fin 2 → ℝ) + r • Pi.single j 1 + t • Pi.single i 1)
        (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add
        ((0 : Fin 2 → ℝ) + r • Pi.single j (1 : ℝ))
    refine (((((unvecMatrixCLM 2).comp (matrixMulVecCLM dVecL)).hasFDerivAt.comp_hasDerivAt 0
      hline).const_add (L 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ hL_aff _)).congr_deriv ?_
    ext a b; change unvecMatrixCLM 2 (matrixMulVecCLM dVecL (Pi.single i 1)) a b = dVecL (b, a) i
    simp only [unvecMatrixCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul]; rfl
  rcases prop1_qcqp_parameters mdp () mu L 0 Set.univ
    (fun eps ↦ 3 * (‖eps‖ + 1)) (fun eps ↦ 2 * (‖eps‖ + 1)) gradR jacC dVecL dMu
    (fun i _ _ k ↦ dMu k i) (fun i _ _ a b ↦ dVecL (b, a) i) Filter.univ_mem hL_det
    (fun _ _ ↦ hRc.aestronglyMeasurable) hR_int hR'_meas hR_lip (hBnd_int.const_mul 3)
    (Filter.Eventually.of_forall fun _ ↦
      ((p0.hasFDerivAt.const_mul 2).sub p1.hasFDerivAt).congr_fderiv
        (by ext v; simp [p0, p1, gradR, dotProduct, Fin.sum_univ_two]; ring))
    (fun _ _ m ↦ (hCc m).aestronglyMeasurable) hC_int hC'_meas hC_lip (hBnd_int.const_mul 2)
    (Filter.Eventually.of_forall fun _ ↦
      (hasFDerivAt_pi.mpr fun _ : Fin 1 ↦
        (p0.hasFDerivAt.add p1.hasFDerivAt).sub_const 1).congr_fderiv
        (by ext v m; fin_cases m; simp [p0, p1, jacC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    (((matrixMulVecCLM dVecL).hasFDerivAt.const_add (vecMatrix (L 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hVecL_aff))
    ((hasFDerivAt_id (0 : Fin 2 → ℝ)).congr_fderiv (by ext v i; simp [dMu]))
    (fun i j ↦ Filter.Eventually.of_forall fun r ↦
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add
        ((0 : Fin 2 → ℝ) + r • Pi.single j (1 : ℝ))).congr_deriv
        (by ext k; fin_cases i <;> fin_cases k <;> simp [dMu]))
    hL_i (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _) with
    ⟨hR_deriv, hC_deriv, _, hKL0, hKL1, hKL2, _, _⟩
  refine ⟨hL_lt, hR_deriv, hC_deriv, hKL0, hKL1, hKL2, ?_⟩
  have h1 : (choleskyCov (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 := by simp [choleskyCov]
  have hD0 : choleskyCovDeriv (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun a b ↦ dVecL (b, a) 0) =
      !![2, 0; 0, 0] := by
    change (Matrix.of fun a b ↦ dVecL (b, a) 0) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ +
      1 * (Matrix.of fun a b ↦ dVecL (b, a) 0)ᵀ = !![2, 0; 0, 0]
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
    ext a b; fin_cases a <;> fin_cases b <;> simp [dVecL, Function.swap]; norm_num
  have hF00 : F_t 0 0 = 3 := by
    simp only [F_t, fisherInformationMatrix_apply, hL0_eq, h1, hD0, Matrix.one_mulVec,
      Matrix.one_mul, dMu, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two]; norm_num
  have hquad : dotProduct ![1, 0] (F_t.mulVec ![1, 0]) = F_t 0 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hquad, hF00]; norm_num
end KLHessianCalculus

private theorem integral_sq_coord_standardNormal_one :
    ∫ eps : EuclideanSpace ℝ (Fin 1), (eps.ofLp 0) ^ 2 ∂(standardNormalMeasure 1) = 1 := by
  have hmp : MeasurePreserving (fun eps : EuclideanSpace ℝ (Fin 1) ↦ eps 0)
      (standardNormalMeasure 1) (gaussianReal 0 1) := by
    simpa [standardNormalMeasure_def] using
      ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 1))) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)) (i := (0 : Fin 1))
  have h1 : ∫ eps : EuclideanSpace ℝ (Fin 1), (eps 0) ^ 2 ∂(standardNormalMeasure 1) =
      ∫ x : ℝ, x ^ 2 ∂((standardNormalMeasure 1).map (fun eps ↦ eps 0)) :=
    (integral_map (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  rw [show (fun eps : EuclideanSpace ℝ (Fin 1) ↦ (eps.ofLp 0) ^ 2) =
    fun eps : EuclideanSpace ℝ (Fin 1) ↦ (eps 0) ^ 2 from rfl, h1, hmp.map_eq,
    TauCeti.Probability.integral_sq_gaussianReal]; norm_num
/-- Concrete 1D discrepancy witness for the literal covariance reparameterization using
$\boldsymbol{\Sigma}_\theta = \mathbf{L}_\theta \mathbf{L}_\theta^\top$ instead of the Cholesky
factor $\mathbf{L}_\theta$: for $d = 1, h = 1, \mu(\theta) = 0, L(\theta) = \theta, R(u) = u^2$
at $\theta_0 = 2$, the true policy-gradient derivative is $4$, whereas replacing $\mathbf{L}_\theta$
by $\boldsymbol{\Sigma}_\theta$ yields $32 \neq 4$ (repaired by `prop1_qcqp_parameters`). -/
theorem prop1_literal_cov_mismatch :
    let L : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun th ↦ Matrix.of fun _ _ ↦ th
    let Sigma : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun th ↦ choleskyCov (L th)
    let gradR : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u ↦ ![2 * u 0]
    let dVecSigma : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4
    let dMu : Matrix (Fin 1) (Fin 1) ℝ := 0
    deriv (fun th : ℝ ↦
      ∫ a : EuclideanSpace ℝ (Fin 1), (a.ofLp 0) ^ 2 ∂(gaussianPolicyMeasure ![0] (L th))) 2 = 4 ∧
    qcqpGradientA (standardNormalMeasure 1) ![0] (Sigma 2) gradR dVecSigma dMu 0 = 32 ∧
    (4 : ℝ) ≠ 32 := by
  intro L Sigma gradR dVecSigma dMu
  have hExp : ∀ th : ℝ,
      (∫ a : EuclideanSpace ℝ (Fin 1), (a.ofLp 0) ^ 2 ∂(gaussianPolicyMeasure ![0] (L th))) =
        th ^ 2 := fun th ↦ by
    have hmp : MeasurePreserving (fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0)
        (gaussianPolicyMeasure ![0] (L th)) (gaussianReal 0 ((th ^ 2 : ℝ).toNNReal)) := by
      simpa [gaussianPolicyMeasure_def, choleskyCov_apply, L, sq] using
        ProbabilityTheory.measurePreserving_eval_multivariateGaussian
          (μ := WithLp.toLp 2 (![0] : Fin 1 → ℝ)) (S := choleskyCov (L th))
          (choleskyCov_posSemidef (L th)) (i := (0 : Fin 1))
    have h1 : ∫ a : EuclideanSpace ℝ (Fin 1), (a 0) ^ 2 ∂(gaussianPolicyMeasure ![0] (L th)) =
        ∫ x : ℝ, x ^ 2 ∂((gaussianPolicyMeasure ![0] (L th)).map (fun a ↦ a 0)) :=
      (integral_map (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [show (fun a : EuclideanSpace ℝ (Fin 1) ↦ (a.ofLp 0) ^ 2) =
      fun a : EuclideanSpace ℝ (Fin 1) ↦ (a 0) ^ 2 from rfl, h1, hmp.map_eq,
      TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (sq_nonneg th)]; ring
  refine ⟨?_, ?_, by norm_num⟩
  · rw [show (fun th : ℝ ↦
      ∫ a : EuclideanSpace ℝ (Fin 1), (a.ofLp 0) ^ 2 ∂(gaussianPolicyMeasure ![0] (L th))) =
      fun th : ℝ ↦ th * th from funext fun th ↦ by rw [hExp, sq]]
    have hd : HasDerivAt (fun th : ℝ ↦ th * th) (1 * 2 + 2 * 1) 2 :=
      (hasDerivAt_id' (2 : ℝ)).mul (hasDerivAt_id' (2 : ℝ))
    rw [hd.deriv]; norm_num
  · have h : (fun eps : EuclideanSpace ℝ (Fin 1) ↦
        ((reparamActionJacobian eps.ofLp dVecSigma dMu).transpose.mulVec
          (gradR (reparamAction ![0] (Sigma 2) eps.ofLp))) 0) =
        fun eps : EuclideanSpace ℝ (Fin 1) ↦ 32 * (eps.ofLp 0) ^ 2 := by
      ext eps
      simp only [reparamActionJacobian_def, reparamAction_def, Sigma, L, choleskyCov, gradR,
        dVecSigma, dMu, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.mul_apply, kroneckerEpsId_apply, Matrix.of_apply, Matrix.zero_apply,
        Fintype.sum_prod_type, Fin.sum_univ_one, Pi.add_apply, Matrix.cons_val_zero, ↓reduceIte]
      ring
    rw [qcqpGradientA_apply, h, integral_const_mul, integral_sq_coord_standardNormal_one, mul_one]

/-- When $\nabla_{\mathbf{a}} R(\mathbf{s}_t, \mathbf{a}) \equiv \mathbf{g}$ is constant (linear
reward), the covariance-derivative expectation term in `qcqpGradientA` vanishes identically under
$\boldsymbol{\epsilon} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
theorem qcqpGradientA_cov_term_eq_zero_of_const_grad {d h : ℕ}
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (g : Fin d → ℝ) :
    (fun i : Fin h ↦ ∫ eps : EuclideanSpace ℝ (Fin d),
      ((kroneckerEpsId eps.ofLp * dVecL).transpose.mulVec g) i ∂(standardNormalMeasure d)) = 0 := by
  ext i
  let φ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.toContinuousLinearMap
    { toFun := fun eps ↦ ((kroneckerEpsId eps.ofLp * dVecL).transpose.mulVec g) i
      map_add' := fun x y ↦ by
        have hadd : kroneckerEpsId (x + y).ofLp =
            kroneckerEpsId x.ofLp + kroneckerEpsId y.ofLp := by
          ext r p; simp only [kroneckerEpsId_apply, Matrix.add_apply, PiLp.add_apply]
          split_ifs <;> ring
        rw [hadd, Matrix.add_mul, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun c x ↦ by
        have hsmul : kroneckerEpsId (c • x).ofLp = c • kroneckerEpsId x.ofLp := by
          ext r p
          simp only [kroneckerEpsId_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hsmul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply,
          RingHom.id_apply] }
  rw [standardNormalMeasure_def, ProbabilityTheory.multivariateGaussian_zero_one]
  exact ProbabilityTheory.integral_strongDual_stdGaussian φ

/-- Counterexample for nonlinear rewards: for $R(u) = u_0^2$ ($\nabla R(u) = [2 u_0]$), $d = 1$,
$h = 1$, $\mu = 0$, $L = 1$, and $d\mathrm{vec}(L) = 1$, the covariance-derivative expectation term
evaluates to $2 \neq 0$. -/
theorem qcqpGradientA_cov_term_ne_zero_quadratic :
    let gradR : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u ↦ ![2 * u 0]
    let dVecL : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∫ eps : EuclideanSpace ℝ (Fin 1),
      ((kroneckerEpsId eps.ofLp * dVecL).transpose.mulVec
        (gradR (reparamAction ![0] L eps.ofLp))) 0 ∂(standardNormalMeasure 1)) = 2 ∧
    (2 : ℝ) ≠ 0 := by
  intro gradR dVecL L; refine ⟨?_, by norm_num⟩
  have h : (fun eps : EuclideanSpace ℝ (Fin 1) ↦
      ((kroneckerEpsId eps.ofLp * dVecL).transpose.mulVec
        (gradR (reparamAction ![0] L eps.ofLp))) 0) =
      fun eps : EuclideanSpace ℝ (Fin 1) ↦ 2 * (eps.ofLp 0) ^ 2 := by
    ext eps
    simp only [reparamAction_def, gradR, dVecL, L, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.mul_apply, kroneckerEpsId_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Pi.add_apply,
      Matrix.cons_val_zero, ↓reduceIte]; ring
  rw [h, integral_const_mul, integral_sq_coord_standardNormal_one, mul_one]

/-! ### Section 6: Table II CPO Hyperparameters and Monte Carlo Sample Estimators -/

/-- Hyperparameters of the Constrained Policy Optimization (CPO) solver from Table II. -/
structure CPOHyperparameters where
  /-- Layer widths of the policy FNN $f_{\boldsymbol{\theta}}$. -/
  fnnLayerSizes : List ℕ
  /-- Scalar neural network activation function. -/
  activation : ℝ → ℝ
  /-- Trust-region KL divergence bound $\delta > 0$. -/
  trustRegionDelta : ℝ
  /-- Number of standard normal samples $\boldsymbol{\epsilon}$ drawn per time step. -/
  numEpsilonSamples : ℕ
  /-- Stale update interval $m$ for inverting $\boldsymbol{\Sigma}_{\boldsymbol{\theta}}^{-1}$. -/
  staleUpdateM : ℕ
  /-- Candidate discount factors $\gamma \in (0, 1]$ evaluated in the experiments. -/
  gammaCandidates : List ℝ
/-- Table II CPO hyperparameter instantiation for the 36-bus microgrid. -/
noncomputable def table2CPOParams_36bus : CPOHyperparameters :=
  { fnnLayerSizes := [344, 100, 75, 440], activation := Real.tanh, trustRegionDelta := 1 / 1000
    numEpsilonSamples := 32, staleUpdateM := 5, gammaCandidates := [8 / 10, 9 / 10, 1] }
/-- Table II CPO hyperparameter instantiation for the 141-bus microgrid. -/
noncomputable def table2CPOParams_141bus : CPOHyperparameters :=
  { fnnLayerSizes := [1403, 500, 250, 1630], activation := Real.tanh, trustRegionDelta := 8 / 1000
    numEpsilonSamples := 64, staleUpdateM := 5, gammaCandidates := [8 / 10, 9 / 10, 1] }
/-- Positivity of Table II 36-bus CPO hyperparameters ($\delta > 0$, $B > 0$, $m > 0$). -/
theorem table2CPOParams_36bus_pos :
    0 < table2CPOParams_36bus.trustRegionDelta ∧ 0 < table2CPOParams_36bus.numEpsilonSamples ∧
    0 < table2CPOParams_36bus.staleUpdateM :=
  ⟨by norm_num [table2CPOParams_36bus], by decide, by decide⟩
/-- Positivity of Table II 141-bus CPO hyperparameters ($\delta > 0$, $B > 0$, $m > 0$). -/
theorem table2CPOParams_141bus_pos :
    0 < table2CPOParams_141bus.trustRegionDelta ∧ 0 < table2CPOParams_141bus.numEpsilonSamples ∧
    0 < table2CPOParams_141bus.staleUpdateM :=
  ⟨by norm_num [table2CPOParams_141bus], by decide, by decide⟩
/-- Every candidate discount factor $\gamma$ in Table II lies in $(0, 1]$. -/
theorem table2CPOParams_gammaCandidates_mem_Ioc :
    (∀ g ∈ table2CPOParams_36bus.gammaCandidates, g ∈ Set.Ioc (0 : ℝ) 1) ∧
    (∀ g ∈ table2CPOParams_141bus.gammaCandidates, g ∈ Set.Ioc (0 : ℝ) 1) := by
  constructor <;>
  · intro g hg; simp only [table2CPOParams_36bus, table2CPOParams_141bus, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> constructor <;> norm_num
/-- Monte Carlo sample average estimator for $\mathbf{a}_t$ over $N$ standard normal draws. -/
noncomputable def monteCarloGradientA {N d h : ℕ} (epsSamples : Fin N → (Fin d → ℝ))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (gradR : (Fin d → ℝ) → (Fin d → ℝ)) (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ)
    (dMu : Matrix (Fin d) (Fin h) ℝ) : Fin h → ℝ :=
  fun i ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
    ((reparamActionJacobian (epsSamples s) dVecL dMu).transpose.mulVec
      (gradR (reparamAction mu_t L_t (epsSamples s)))) i
/-- Monte Carlo sample average estimator for $\mathbf{B}_t$ over $N$ standard normal draws. -/
noncomputable def monteCarloConstraintJacobianB {N d h M : ℕ} (epsSamples : Fin N → (Fin d → ℝ))
    (mu_t : Fin d → ℝ) (L_t : Matrix (Fin d) (Fin d) ℝ)
    (jacC : (Fin d → ℝ) → Matrix (Fin M) (Fin d) ℝ)
    (dVecL : Matrix (Fin d × Fin d) (Fin h) ℝ) (dMu : Matrix (Fin d) (Fin h) ℝ) :
    Matrix (Fin h) (Fin M) ℝ :=
  fun i m ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
    (jacC (reparamAction mu_t L_t (epsSamples s)) *
      reparamActionJacobian (epsSamples s) dVecL dMu) m i

end Papers.arxiv_2111_02054
