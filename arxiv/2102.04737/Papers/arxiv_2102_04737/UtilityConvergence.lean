module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muah Kim, Onur Günlü, Rafael F. Schaefer,
   "Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
   Communication", arXiv:2102.04737 (v1), https://arxiv.org/abs/2102.04737. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2102_04737.SystemModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Probabilistic Utility and Convergence Analysis for Noisy Federated SGD

This module formalizes Section 3.1 (equations (7) and (11)), Section 3.2 (lines 197 and 245),
and Appendix A (equations (24)–(42), lines 322–427) of Kim, Günlü, and Schaefer, *Federated
Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and Communication*
(`arXiv:2102.04737v1`), using genuine measure-theoretic expectations and multivariate Gaussian
random vectors under standard Lean axioms.

## Main declarations

- Domain-restricted strong convexity & smoothness (`IsStronglyConvexOnLoss`, `IsSmoothOnLoss`,
  `IsStronglyConvexLoss`, `IsSmoothLoss`), Eqs. (24)–(27) and Rakhlin Lemma 2 on `W`, quadratic
  loss witness, and global incompatibility `not_exists_isStronglyConvexLoss_and_norm_grad_le`.
- Aggregated noise variance (`aggregatedNoiseVar`, `aggregatedNoiseVar_const`,
  `expectedBatchWeight`), multivariate Gaussian second moment
  `integral_norm_sq_multivariateGaussian_smul_one`, independent linear-combination law
  `hasLaw_sum_smul_gaussianLDPMechanism` / `hasLaw_aggregatedNoise_expectedBatchWeight`,
  `integral_norm_sq_aggregatedNoise`, and `integral_inner_eq_zero_of_indepFun_zeroMean`.
- Projected noisy FedSGD (`projNoisyFedSgdStep`, `noisyFedSgdIterates`), one-step expected MSE
  recurrence `expected_one_step_mse_recurrence_noisyFedSgd`, multi-step expected MSE & excess-loss
  bounds `expected_mse_noisyFedSgd_le` and `expected_excessLoss_noisyFedSgd_le`, Theorem 1 Eq. (11)
  utility lower bound `utilityLowerBound_le_fedUtility_noisyFedSgd`, concrete product-Gaussian
  non-vacuity witness `exists_noisyFedSgd_joint_witness`, and comparative statics.

## Source correspondence

- `FL_LDP_ICASSP_latest_v11_LongerWebsiteversion.tex`:
  - Section 3.1 (`\label{sec:pagestyle}`, lines 128–164): Eq. (7) (`fedUtility`), Theorem 1
    Eq. (11) (`utilityLowerBound`, `utilityLowerBound_le_fedUtility_noisyFedSgd`), line 163
    (`utilityLowerBound_anti_σSq`, `tendsto_utilityLowerBound_linear_noise`).
  - Section 3.2 (`\label{subsec_sim}`, lines 197, 245): `aggregatedNoiseVar_const`,
    `utilityLowerBound_eq_max_of_le_one`.
  - Appendix A (`\label{app:Theorem1proof}`, lines 322–427): Eqs. (24)–(42).

## Formalization Notes

In Appendix A (lines 322–347), $\lambda$-strong convexity ($\lambda > 0$) and $\|\nabla L\| \le G$
are stated without restricting iterates to a bounded domain $W \subseteq \mathbb{R}^d$;
`not_exists_isStronglyConvexLoss_and_norm_grad_le` proves these are jointly inconsistent on
$\mathbb{R}^d$ ($d > 0$). Restricting to a bounded domain $W$ with non-expansive projection
restores joint satisfiability (`exists_noisyFedSgd_joint_witness`) and Theorem 1 Eq. (11).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2102_04737

/-! ### Part 1: Strong Convexity, Smoothness on `W`, and Global Domain Incompatibility -/

section ConvexityAndSmoothness

variable {d : ℕ}

/-- $\lambda$-strong convexity of $L$ with gradient $\nabla L$ on $W \subseteq \mathbb{R}^d$. -/
def IsStronglyConvexOnLoss (W : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≥ ⟪gradL w, w' - w⟫_ℝ + (lam / 2) * ‖w' - w‖ ^ 2

/-- Unfolding lemma for `IsStronglyConvexOnLoss`. -/
lemma isStronglyConvexOnLoss_def (W : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexOnLoss W lam L gradL =
      (∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≥ ⟪gradL w, w' - w⟫_ℝ + (lam / 2) * ‖w' - w‖ ^ 2) := by
  rw [IsStronglyConvexOnLoss]

@[simp, grind =]
lemma isStronglyConvexOnLoss_iff {W : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsStronglyConvexOnLoss W lam L gradL ↔
      ∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≥ ⟪gradL w, w' - w⟫_ℝ + (lam / 2) * ‖w' - w‖ ^ 2 := by
  rw [IsStronglyConvexOnLoss]

/-- $\mu$-smoothness of loss $L$ with gradient map $\nabla L$ on $W \subseteq \mathbb{R}^d$. -/
def IsSmoothOnLoss (W : Set (EuclideanSpace ℝ (Fin d))) (mu : ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≤ ⟪gradL w, w' - w⟫_ℝ + (mu / 2) * ‖w' - w‖ ^ 2

/-- Unfolding lemma for `IsSmoothOnLoss`. -/
lemma isSmoothOnLoss_def (W : Set (EuclideanSpace ℝ (Fin d))) (mu : ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothOnLoss W mu L gradL =
      (∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≤ ⟪gradL w, w' - w⟫_ℝ + (mu / 2) * ‖w' - w‖ ^ 2) := by
  rw [IsSmoothOnLoss]

@[simp, grind =]
lemma isSmoothOnLoss_iff {W : Set (EuclideanSpace ℝ (Fin d))} {mu : ℝ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsSmoothOnLoss W mu L gradL ↔
      ∀ w ∈ W, ∀ w' ∈ W, L w' - L w ≤ ⟪gradL w, w' - w⟫_ℝ + (mu / 2) * ‖w' - w‖ ^ 2 := by
  rw [IsSmoothOnLoss]

/-- Global $\lambda$-strong convexity on $\mathbb{R}^d$. -/
def IsStronglyConvexLoss (lam : ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStronglyConvexOnLoss Set.univ lam L gradL

/-- Unfolding lemma for `IsStronglyConvexLoss`. -/
lemma isStronglyConvexLoss_def (lam : ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexLoss lam L gradL = IsStronglyConvexOnLoss Set.univ lam L gradL := by
  rw [IsStronglyConvexLoss]

@[simp, grind =]
lemma isStronglyConvexLoss_iff {lam : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsStronglyConvexLoss lam L gradL ↔
      ∀ w w' : EuclideanSpace ℝ (Fin d),
        L w' - L w ≥ ⟪gradL w, w' - w⟫_ℝ + (lam / 2) * ‖w' - w‖ ^ 2 := by
  simp [IsStronglyConvexLoss]

/-- Global $\mu$-smoothness on $\mathbb{R}^d$. -/
def IsSmoothLoss (mu : ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSmoothOnLoss Set.univ mu L gradL

/-- Unfolding lemma for `IsSmoothLoss`. -/
lemma isSmoothLoss_def (mu : ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothLoss mu L gradL = IsSmoothOnLoss Set.univ mu L gradL := by
  rw [IsSmoothLoss]

@[simp, grind =]
lemma isSmoothLoss_iff {mu : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsSmoothLoss mu L gradL ↔
      ∀ w w' : EuclideanSpace ℝ (Fin d),
        L w' - L w ≤ ⟪gradL w, w' - w⟫_ℝ + (mu / 2) * ‖w' - w‖ ^ 2 := by
  simp [IsSmoothLoss]

/-- **First strong-convexity inequality on `W`** (Appendix A, Eq. (25)). -/
theorem sub_add_half_mul_norm_sq_le_inner_of_isStronglyConvexOnLoss
    {W : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsStronglyConvexOnLoss W lam L gradL) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ W) (hwStar : wStar ∈ W) :
    L w - L wStar + (lam / 2) * ‖w - wStar‖ ^ 2 ≤ ⟪gradL w, w - wStar⟫_ℝ := by
  have hww := (isStronglyConvexOnLoss_iff.mp h) w hw wStar hwStar
  rw [show wStar - w = -(w - wStar) by abel, inner_neg_right, norm_neg] at hww
  linarith

/-- **Second strong-convexity inequality on `W`** (Appendix A, Eq. (26)). -/
theorem half_mul_norm_sq_le_sub_of_isStronglyConvexOnLoss
    {W : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsStronglyConvexOnLoss W lam L gradL) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ W) (hwStar : wStar ∈ W) (hStar : gradL wStar = 0) :
    (lam / 2) * ‖w - wStar‖ ^ 2 ≤ L w - L wStar := by
  have hww := (isStronglyConvexOnLoss_iff.mp h) wStar hwStar w hw
  rw [hStar, inner_zero_left, zero_add] at hww; exact hww

/-- **Combined strong-convexity coercivity inequality on `W`** (Appendix A, Eqs. (25)–(26)). -/
theorem mul_norm_sq_le_inner_of_isStronglyConvexOnLoss
    {W : Set (EuclideanSpace ℝ (Fin d))} {lam : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsStronglyConvexOnLoss W lam L gradL) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ W) (hwStar : wStar ∈ W) (hStar : gradL wStar = 0) :
    lam * ‖w - wStar‖ ^ 2 ≤ L w - L wStar + (lam / 2) * ‖w - wStar‖ ^ 2 ∧
      lam * ‖w - wStar‖ ^ 2 ≤ ⟪gradL w, w - wStar⟫_ℝ := by
  have h1 := sub_add_half_mul_norm_sq_le_inner_of_isStronglyConvexOnLoss h hw hwStar
  have h2 := half_mul_norm_sq_le_sub_of_isStronglyConvexOnLoss h hw hwStar hStar
  constructor <;> linarith

/-- **Smoothness excess-loss upper bound on `W`** (Appendix A, Eq. (27)). -/
theorem sub_le_half_mul_norm_sq_of_isSmoothOnLoss
    {W : Set (EuclideanSpace ℝ (Fin d))} {mu : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsSmoothOnLoss W mu L gradL) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ W) (hwStar : wStar ∈ W) (hStar : gradL wStar = 0) :
    L w - L wStar ≤ (mu / 2) * ‖w - wStar‖ ^ 2 := by
  have hww := (isSmoothOnLoss_iff.mp h) wStar hwStar w hw
  rw [hStar, inner_zero_left, zero_add] at hww; exact hww

/-- **Distance and squared-error bound on `W`** (Rakhlin et al., Lemma 2):
$\|\mathbf{w} - \mathbf{w}^*\| \le 2G / \lambda$ and
$\|\mathbf{w} - \mathbf{w}^*\|^2 \le 4G^2 / \lambda^2$. -/
theorem norm_sub_sq_le_four_mul_sq_div_sq_of_isStronglyConvexOnLoss
    {W : Set (EuclideanSpace ℝ (Fin d))} {lam G : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsStronglyConvexOnLoss W lam L gradL) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ W) (hwStar : wStar ∈ W) (hStar : gradL wStar = 0) (hlam : 0 < lam)
    (hg : ‖gradL w‖ ≤ G) :
    ‖w - wStar‖ ≤ 2 * G / lam ∧ ‖w - wStar‖ ^ 2 ≤ 4 * G ^ 2 / lam ^ 2 := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hg
  have h1 := sub_add_half_mul_norm_sq_le_inner_of_isStronglyConvexOnLoss h hw hwStar
  have h2 := half_mul_norm_sq_le_sub_of_isStronglyConvexOnLoss h hw hwStar hStar
  have hsub_nn : 0 ≤ L w - L wStar := (mul_nonneg (half_pos hlam).le (sq_nonneg _)).trans h2
  have hcs : ⟪gradL w, w - wStar⟫_ℝ ≤ G * ‖w - wStar‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hquad : (lam / 2) * ‖w - wStar‖ ^ 2 ≤ G * ‖w - wStar‖ := by linarith
  have hnorm : ‖w - wStar‖ ≤ 2 * G / lam := by
    rcases (norm_nonneg (w - wStar)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hlam]; nlinarith
  exact ⟨hnorm, (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)⟩

/-- **Quadratic loss witness**: $L(\mathbf{w}) = \frac{\lambda}{2} \|\mathbf{w}\|^2$ with
$\nabla L(\mathbf{w}) = \lambda \mathbf{w}$ is globally $\lambda$-strongly convex and
$\lambda$-smooth. -/
theorem isStronglyConvexLoss_and_isSmoothLoss_quadratic (lam : ℝ) :
    IsStronglyConvexLoss lam (fun w : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖w‖ ^ 2)
        (fun w ↦ lam • w) ∧
      IsSmoothLoss lam (fun w : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖w‖ ^ 2)
        (fun w ↦ lam • w) := by
  have hid (w w' : EuclideanSpace ℝ (Fin d)) :
      (lam / 2) * ‖w'‖ ^ 2 - (lam / 2) * ‖w‖ ^ 2 =
        ⟪lam • w, w' - w⟫_ℝ + (lam / 2) * ‖w' - w‖ ^ 2 := by
    have hnorm : ‖w'‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, w' - w⟫_ℝ + ‖w' - w‖ ^ 2 := by
      have hadd := norm_add_sq_real w (w' - w); rwa [add_sub_cancel] at hadd
    rw [inner_smul_left, RCLike.conj_to_real, hnorm]; ring
  exact ⟨isStronglyConvexLoss_iff.mpr fun w w' ↦ (hid w w').ge,
    isSmoothLoss_iff.mpr fun w w' ↦ (hid w w').le⟩

/-- **Global domain incompatibility**: for $d > 0$, $\lambda > 0$, $G \ge 0$, no loss on all of
$\mathbb{R}^d$ is globally $\lambda$-strongly convex with a stationary point and
$\|\nabla L\| \le G$. -/
theorem not_exists_isStronglyConvexLoss_and_norm_grad_le {lam G : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hG : 0 ≤ G) :
    ¬ ∃ (L : EuclideanSpace ℝ (Fin d) → ℝ)
        (gradL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (wStar : EuclideanSpace ℝ (Fin d)),
        IsStronglyConvexLoss lam L gradL ∧ gradL wStar = 0 ∧ ∀ w, ‖gradL w‖ ≤ G := by
  rintro ⟨L, gradL, wStar, hconv, hStar, hg⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let r : ℝ := 2 * G / lam + 1
  let w : EuclideanSpace ℝ (Fin d) := wStar + r • e₀
  have hle : ‖w - wStar‖ ≤ 2 * G / lam :=
    (norm_sub_sq_le_four_mul_sq_div_sq_of_isStronglyConvexOnLoss
      (isStronglyConvexLoss_def lam L gradL ▸ hconv)
      (Set.mem_univ w) (Set.mem_univ wStar) hStar hlam (hg w)).1
  have hr_pos : 0 < r := by positivity
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, EuclideanSpace.single]
  have hnorm_w : ‖w - wStar‖ = r := by
    rw [show w - wStar = r • e₀ from add_sub_cancel_left wStar (r • e₀), norm_smul,
      Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
  linarith

end ConvexityAndSmoothness

/-! ### Part 2: Aggregated Noise Variance and Multivariate Gaussian Noise Law -/

section AggregatedGaussianNoise

variable {d K : ℕ}

/-- Aggregated effective noise variance
$\sigma^2 = \frac{\sum_k (|\mathcal{D}_k| q_k \sigma_k)^2}{(\sum_k |\mathcal{D}_k| q_k)^2}$. -/
def aggregatedNoiseVar (Dcard q σ : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (Dcard k * q k * σ k) ^ 2) / (∑ k : Fin K, Dcard k * q k) ^ 2

/-- Unfolding lemma for `aggregatedNoiseVar`. -/
lemma aggregatedNoiseVar_def (Dcard q σ : Fin K → ℝ) :
    aggregatedNoiseVar Dcard q σ =
      (∑ k : Fin K, (Dcard k * q k * σ k) ^ 2) / (∑ k : Fin K, Dcard k * q k) ^ 2 := by
  rw [aggregatedNoiseVar]

@[simp, grind =]
lemma aggregatedNoiseVar_apply (Dcard q σ : Fin K → ℝ) :
    aggregatedNoiseVar Dcard q σ =
      (∑ k : Fin K, (Dcard k * q k * σ k) ^ 2) / (∑ k : Fin K, Dcard k * q k) ^ 2 := by
  rw [aggregatedNoiseVar]

/-- Nonnegativity of `aggregatedNoiseVar`. -/
theorem aggregatedNoiseVar_nonneg (Dcard q σ : Fin K → ℝ) :
    0 ≤ aggregatedNoiseVar Dcard q σ := by
  rw [aggregatedNoiseVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- **Homogeneous aggregated noise variance reduction** ($\sigma^2 = \sigma_0^2 / K$). -/
theorem aggregatedNoiseVar_const {D₀ q₀ σ₀ : ℝ} (hK : 0 < K) (hDq : D₀ * q₀ ≠ 0) :
    aggregatedNoiseVar (fun (_ : Fin K) ↦ D₀) (fun _ ↦ q₀) (fun _ ↦ σ₀) = σ₀ ^ 2 / (K : ℝ) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [aggregatedNoiseVar_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK', hDq]; exact mul_div_cancel_left₀ (σ₀ ^ 2) hDq

/-- Expected batch weight $p_k = \frac{|\mathcal{D}_k| q_k}{\sum_j |\mathcal{D}_j| q_j}$. -/
def expectedBatchWeight (Dcard q : Fin K → ℝ) (k : Fin K) : ℝ :=
  (Dcard k * q k) / ∑ j : Fin K, Dcard j * q j

/-- Unfolding lemma for `expectedBatchWeight`. -/
lemma expectedBatchWeight_def (Dcard q : Fin K → ℝ) (k : Fin K) :
    expectedBatchWeight Dcard q k = (Dcard k * q k) / ∑ j : Fin K, Dcard j * q j := by
  rw [expectedBatchWeight]

@[simp, grind =]
lemma expectedBatchWeight_apply (Dcard q : Fin K → ℝ) (k : Fin K) :
    expectedBatchWeight Dcard q k = (Dcard k * q k) / ∑ j : Fin K, Dcard j * q j := by
  rw [expectedBatchWeight]

/-- Nonnegativity of `expectedBatchWeight`. -/
lemma expectedBatchWeight_nonneg {Dcard q : Fin K → ℝ}
    (hDq : ∀ k : Fin K, 0 ≤ Dcard k * q k) (k : Fin K) : 0 ≤ expectedBatchWeight Dcard q k := by
  rw [expectedBatchWeight_def]
  exact div_nonneg (hDq k) (Finset.sum_nonneg fun j _ ↦ hDq j)

/-- Expected batch weights sum to $1$ whenever the total expected batch size is nonzero. -/
lemma sum_expectedBatchWeight {Dcard q : Fin K → ℝ}
    (hsum : ∑ j : Fin K, Dcard j * q j ≠ 0) : ∑ k : Fin K, expectedBatchWeight Dcard q k = 1 := by
  simp_rw [expectedBatchWeight_def, ← Finset.sum_div]; exact div_self hsum

/-- Weighted sum of squared noise scales under `expectedBatchWeight` equals `aggregatedNoiseVar`. -/
lemma sum_expectedBatchWeight_sq_mul_eq_aggregatedNoiseVar (Dcard q σ : Fin K → ℝ) :
    ∑ k : Fin K, (expectedBatchWeight Dcard q k) ^ 2 * (σ k) ^ 2 =
      aggregatedNoiseVar Dcard q σ := by
  simp_rw [expectedBatchWeight_def, div_pow, div_mul_eq_mul_div, ← mul_pow, ← Finset.sum_div,
    aggregatedNoiseVar_def]

private lemma posSemidef_smul_one {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv

/-- Integrability of $\|\mathbf{x}\|^2$ under $\mathcal{N}(\mathbf{0}, v \mathbf{I}_d)$
($v \ge 0$). -/
theorem integrable_norm_sq_multivariateGaussian_smul_one {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hS := posSemidef_smul_one (d := d) hv
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (x i) ^ 2)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i :=
        i)).integrable_comp_of_integrable
        (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

/-- **Second moment of an isotropic multivariate Gaussian**:
$\mathbb{E}_{\mathbf{x} \sim \mathcal{N}(\mathbf{0}, v \mathbf{I}_d)}[\|\mathbf{x}\|^2] = d v$. -/
theorem integral_norm_sq_multivariateGaussian_smul_one {v : ℝ} (hv : 0 ≤ v) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2
        ∂(multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) = (d : ℝ) * v := by
  have hS := posSemidef_smul_one (d := d) hv
  have hcoord (i : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2)
        (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).integrable_comp_of_integrable
      (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, (x i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  have heval (i : Fin d) :
      ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2
        ∂(multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) = v := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have hcomp : ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2
        ∂(multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        ∫ y : ℝ, y ^ 2 ∂(gaussianReal (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin d)) i)
          ((v • (1 : Matrix (Fin d) (Fin d) ℝ)) i i).toNNReal) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal]
    simp [Real.coe_toNNReal v hv]
  simp [heval]

private lemma integrable_id_multivariateGaussian_smul_one {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_norm_sq_multivariateGaussian_smul_one hv)).integrable one_le_two

private lemma hasLaw_add_multivariateGaussian_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (multivariateGaussian 0 (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hY : HasLaw Y (multivariateGaussian 0 (v₂ • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω)
      (multivariateGaussian 0 ((v₁ + v₂) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hmXY : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.aemeasurable.add hY.aemeasurable
  refine ⟨hmXY, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmXY).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  have hcf := congr_fun (hind.charFun_map_fun_add_eq_mul hX.aemeasurable hY.aemeasurable) t
  simp only [Pi.mul_apply, hX.map_eq, hY.map_eq,
    charFun_multivariateGaussian (posSemidef_smul_one hv₁),
    charFun_multivariateGaussian (posSemidef_smul_one hv₂),
    charFun_multivariateGaussian (posSemidef_smul_one (add_nonneg hv₁ hv₂))] at hcf ⊢
  rw [hcf, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
  ring

private lemma hasLaw_smul_gaussianLDPMechanism {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a C σ : ℝ) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (gaussianLDPMechanism C σ 0) P) :
    HasLaw (fun ω ↦ a • Z ω)
      (multivariateGaussian 0 ((C ^ 2 * a ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hS := posSemidef_smul_one (d := d) (mul_nonneg (sq_nonneg C) (sq_nonneg σ))
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS 0 a
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d)) + a • z) =
      fun z ↦ a • z := by ext z i; simp
  rw [hfun, smul_zero, add_zero, smul_smul,
    show a ^ 2 * (C ^ 2 * σ ^ 2) = C ^ 2 * a ^ 2 * σ ^ 2 by ring] at hmap
  have hY : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ a • z)
      (multivariateGaussian 0 ((C ^ 2 * a ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (gaussianLDPMechanism C σ 0) :=
    ⟨(measurable_const_smul a).aemeasurable, by rw [gaussianLDPMechanism_def, hmap]⟩
  exact hY.fun_comp hZ

/-- **Aggregated Gaussian LDP noise law**: for independent
$\mathbf{Z}_k \sim \mathcal{N}(\mathbf{0}, C^2 \sigma_k^2 \mathbf{I}_d)$,
$\sum_{k=1}^K p_k \mathbf{Z}_k \sim
\mathcal{N}(\mathbf{0}, (C^2 \sum_{k=1}^K p_k^2 \sigma_k^2) \mathbf{I}_d)$. -/
theorem hasLaw_sum_smul_gaussianLDPMechanism {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Fin K → ℝ) (C : ℝ) (σ : Fin K → ℝ)
    {Z : Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun Z P)
    (hlaw : ∀ k : Fin K, HasLaw (Z k) (gaussianLDPMechanism C (σ k) 0) P) :
    HasLaw (fun ω ↦ ∑ k : Fin K, p k • Z k ω)
      (multivariateGaussian 0
        ((C ^ 2 * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hind_smul : iIndepFun (fun (k : Fin K) ω ↦ p k • Z k ω) P :=
    hind.comp (fun k z ↦ p k • z) (fun k ↦ measurable_const_smul (p k))
  have hmeas_smul : ∀ k : Fin K, AEMeasurable (fun ω ↦ p k • Z k ω) P :=
    fun k ↦ (hasLaw_smul_gaussianLDPMechanism (p k) C (σ k) (hlaw k)).aemeasurable
  suffices hs : ∀ s : Finset (Fin K),
      HasLaw (fun ω ↦ ∑ k ∈ s, p k • Z k ω)
        (multivariateGaussian 0
          ((C ^ 2 * ∑ k ∈ s, (p k) ^ 2 * (σ k) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P from
    hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert k s hk ih =>
    have hterm := hasLaw_smul_gaussianLDPMechanism (p k) C (σ k) (hlaw k)
    have hind_ks : IndepFun (fun ω ↦ p k • Z k ω) (fun ω ↦ ∑ j ∈ s, p j • Z j ω) P := by
      have h1 := (hind_smul.indepFun_finsetSum_of_notMem₀ hmeas_smul hk).symm
      rwa [show (∑ j ∈ s, fun ω ↦ p j • Z j ω) = fun ω ↦ ∑ j ∈ s, p j • Z j ω from
        funext fun ω ↦ Finset.sum_apply ω s _] at h1
    have hv₁ : 0 ≤ C ^ 2 * (p k) ^ 2 * (σ k) ^ 2 := by positivity
    have hv₂ : 0 ≤ C ^ 2 * ∑ j ∈ s, (p j) ^ 2 * (σ j) ^ 2 :=
      mul_nonneg (sq_nonneg C) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hadd := hasLaw_add_multivariateGaussian_smul_one hv₁ hv₂ hterm ih hind_ks
    have hfn : (fun ω ↦ ∑ j ∈ insert k s, p j • Z j ω) =
        fun ω ↦ p k • Z k ω + ∑ j ∈ s, p j • Z j ω := funext fun ω ↦ Finset.sum_insert hk
    have hvar : C ^ 2 * (p k) ^ 2 * (σ k) ^ 2 + C ^ 2 * ∑ j ∈ s, (p j) ^ 2 * (σ j) ^ 2 =
        C ^ 2 * ∑ j ∈ insert k s, (p j) ^ 2 * (σ j) ^ 2 := by rw [Finset.sum_insert hk]; ring
    rwa [hfn, ← hvar]

/-- **Aggregated noise law under expected batch weights**:
$\sum_k p_k \mathbf{Z}_k \sim \mathcal{N}(\mathbf{0}, C^2 \sigma^2 \mathbf{I}_d)$. -/
theorem hasLaw_aggregatedNoise_expectedBatchWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Dcard q : Fin K → ℝ) (C : ℝ) (σ : Fin K → ℝ)
    {Z : Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun Z P)
    (hlaw : ∀ k : Fin K, HasLaw (Z k) (gaussianLDPMechanism C (σ k) 0) P) :
    HasLaw (fun ω ↦ ∑ k : Fin K, expectedBatchWeight Dcard q k • Z k ω)
      (multivariateGaussian 0
        ((C ^ 2 * aggregatedNoiseVar Dcard q σ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  rw [← sum_expectedBatchWeight_sq_mul_eq_aggregatedNoiseVar]
  exact hasLaw_sum_smul_gaussianLDPMechanism (expectedBatchWeight Dcard q) C σ hind hlaw

/-- **Exact expected squared norm of aggregated Gaussian LDP noise**:
$\mathbb{E}[\|\sum_k p_k \mathbf{Z}_k\|^2] = d C^2 \sum_k p_k^2 \sigma_k^2$. -/
theorem integral_norm_sq_aggregatedNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Fin K → ℝ) (C : ℝ) (σ : Fin K → ℝ)
    {Z : Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun Z P)
    (hlaw : ∀ k : Fin K, HasLaw (Z k) (gaussianLDPMechanism C (σ k) 0) P) :
    ∫ ω, ‖∑ k : Fin K, p k • Z k ω‖ ^ 2 ∂P =
      (d : ℝ) * C ^ 2 * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2 := by
  have hlaw_agg := hasLaw_sum_smul_gaussianLDPMechanism p C σ hind hlaw
  have hv : 0 ≤ C ^ 2 * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2 :=
    mul_nonneg (sq_nonneg C) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcomp := hlaw_agg.integral_comp (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
    (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ ω, ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘
      fun ω ↦ ∑ k : Fin K, p k • Z k ω) ω ∂P = _
  rw [hcomp, integral_norm_sq_multivariateGaussian_smul_one hv]; ring

/-- **Zero-mean independence orthogonality**: if $\mathbf{V} \perp \mathbf{Z}$ are integrable and
$\mathbb{E}[\mathbf{Z}] = \mathbf{0}$, then $\mathbb{E}[\langle \mathbf{V}, \mathbf{Z} \rangle] =
  0$. -/
theorem integral_inner_eq_zero_of_indepFun_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hind : IndepFun V Z P) (hV : Integrable V P) (hZ : Integrable Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) : ∫ ω, ⟪V ω, Z ω⟫_ℝ ∂P = 0 := by
  have hcoord (i : Fin d) :
      Integrable (fun ω ↦ V ω i * Z ω i) P ∧ ∫ ω, V ω i * Z ω i ∂P = 0 := by
    let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hVi : Integrable (fun ω ↦ V ω i) P := pr.integrable_comp hV
    have hZi : Integrable (fun ω ↦ Z ω i) P := pr.integrable_comp hZ
    have hindi : IndepFun (fun ω ↦ V ω i) (fun ω ↦ Z ω i) P :=
      hind.comp pr.measurable pr.measurable
    have hmul : ∫ ω, V ω i * Z ω i ∂P = (∫ ω, V ω i ∂P) * ∫ ω, Z ω i ∂P :=
      hindi.integral_fun_mul_eq_mul_integral hVi.aestronglyMeasurable hZi.aestronglyMeasurable
    have hZi_zero : ∫ ω, Z ω i ∂P = 0 := by simpa [pr, hmean] using pr.integral_comp_comm hZ
    exact ⟨hindi.integrable_mul hVi hZi, by rw [hmul, hZi_zero, mul_zero]⟩
  have hinner : (fun ω ↦ ⟪V ω, Z ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, V ω i * Z ω i := by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  rw [hinner, integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
  simp [fun i ↦ (hcoord i).2]

end AggregatedGaussianNoise

/-! ### Part 3: End-to-End Probabilistic Noisy FedSGD Convergence and Utility -/

section ProbabilisticConvergenceAndUtility

variable {d K : ℕ}

/-- Projected noisy FedSGD weight update. -/
def projNoisyFedSgdStep (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  proj (noisyFedSgdStep η p w gBar z)

/-- Unfolding lemma for `projNoisyFedSgdStep`. -/
lemma projNoisyFedSgdStep_def (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    projNoisyFedSgdStep proj η p w gBar z = proj (noisyFedSgdStep η p w gBar z) := by
  rw [projNoisyFedSgdStep]

@[simp, grind =]
lemma projNoisyFedSgdStep_apply (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    projNoisyFedSgdStep proj η p w gBar z = proj (noisyFedSgdStep η p w gBar z) := by
  rw [projNoisyFedSgdStep]

/-- Adaptive learning rate $\eta_t = \frac{G}{C \lambda t}$. -/
def adaptiveLearningRate (G C lam : ℝ) (t : ℕ) : ℝ := G / (C * lam * (t : ℝ))

/-- Unfolding lemma for `adaptiveLearningRate`. -/
lemma adaptiveLearningRate_def (G C lam : ℝ) (t : ℕ) :
    adaptiveLearningRate G C lam t = G / (C * lam * (t : ℝ)) := by rw [adaptiveLearningRate]

@[simp, grind =]
lemma adaptiveLearningRate_apply (G C lam : ℝ) (t : ℕ) :
    adaptiveLearningRate G C lam t = G / (C * lam * (t : ℝ)) := by rw [adaptiveLearningRate]

/-- Utility metric $\mathcal{U}(T) = \frac{1}{\mathbb{E}[\mathcal{L}(\mathbf{w}^{(T)})] -
\mathcal{L}(\mathbf{w}^*)}$ (Section 3.1, Eq. (7)). -/
def fedUtility (expectedLoss optimalLoss : ℝ) : ℝ := 1 / (expectedLoss - optimalLoss)

/-- Unfolding lemma for `fedUtility`. -/
lemma fedUtility_def (expectedLoss optimalLoss : ℝ) :
    fedUtility expectedLoss optimalLoss = 1 / (expectedLoss - optimalLoss) := by rw [fedUtility]

@[simp, grind =]
lemma fedUtility_apply (expectedLoss optimalLoss : ℝ) :
    fedUtility expectedLoss optimalLoss = 1 / (expectedLoss - optimalLoss) := by rw [fedUtility]

/-- Theoretical utility lower bound (Theorem 1, Eq. (11)):
$\frac{\lambda^2 T}{\mu G^2} \min(\frac{1}{2}, \frac{1}{1 + d \sigma^2})$. -/
def utilityLowerBound (lam mu G : ℝ) (d T : ℕ) (σSq : ℝ) : ℝ :=
  (lam ^ 2 * (T : ℝ) / (mu * G ^ 2)) * min (1 / 2) (1 / (1 + (d : ℝ) * σSq))

/-- Unfolding lemma for `utilityLowerBound`. -/
lemma utilityLowerBound_def (lam mu G : ℝ) (d T : ℕ) (σSq : ℝ) :
    utilityLowerBound lam mu G d T σSq =
      (lam ^ 2 * (T : ℝ) / (mu * G ^ 2)) * min (1 / 2) (1 / (1 + (d : ℝ) * σSq)) := by
  rw [utilityLowerBound]

@[simp, grind =]
lemma utilityLowerBound_apply (lam mu G : ℝ) (d T : ℕ) (σSq : ℝ) :
    utilityLowerBound lam mu G d T σSq =
      (lam ^ 2 * (T : ℝ) / (mu * G ^ 2)) * min (1 / 2) (1 / (1 + (d : ℝ) * σSq)) := by
  rw [utilityLowerBound]

/-- Exact one-step squared-error expansion for noisy FedSGD. -/
theorem norm_noisyFedSgdStep_sub_sq (η : ℝ) (p : Fin K → ℝ)
    (w wStar : EuclideanSpace ℝ (Fin d)) (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖noisyFedSgdStep η p w gBar z - wStar‖ ^ 2 =
      ‖w - wStar‖ ^ 2 + η ^ 2 * ‖∑ k : Fin K, p k • noisyGradient (gBar k) (z k)‖ ^ 2 -
        2 * η * ⟪w - wStar, ∑ k : Fin K, p k • noisyGradient (gBar k) (z k)⟫_ℝ := by
  have hsub : noisyFedSgdStep η p w gBar z - wStar =
      (w - wStar) - η • ∑ k : Fin K, p k • noisyGradient (gBar k) (z k) := by
    rw [noisyFedSgdStep_def, fedSgdStep_def, sub_right_comm]
  rw [hsub, norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Convex-combination clipped gradient norm bound ($\|\sum_k p_k \bar{\mathbf{g}}_k\| \le C$). -/
theorem norm_sum_smul_clipGradient_sq_le {C : ℝ} (hC : 0 < C) {p : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (g : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖∑ k : Fin K, p k • clipGradient C (g k)‖ ≤ C ∧
      ‖∑ k : Fin K, p k • clipGradient C (g k)‖ ^ 2 ≤ C ^ 2 := by
  have hnorm : ‖∑ k : Fin K, p k • clipGradient C (g k)‖ ≤ C := calc
    ‖∑ k : Fin K, p k • clipGradient C (g k)‖
      ≤ ∑ k : Fin K, ‖p k • clipGradient C (g k)‖ := norm_sum_le _ _
    _ = ∑ k : Fin K, p k * ‖clipGradient C (g k)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hp k)]
    _ ≤ ∑ k : Fin K, p k * C :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (norm_clipGradient_le hC _) (hp k)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]
  exact ⟨hnorm, pow_le_pow_left₀ (norm_nonneg _) hnorm 2⟩

/-- Third-term inner-product decomposition into signal and noise parts. -/
theorem inner_sum_smul_noisyGradient (η : ℝ) (p : Fin K → ℝ)
    (w wStar : EuclideanSpace ℝ (Fin d)) (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    -2 * η * ⟪w - wStar, ∑ k : Fin K, p k • noisyGradient (gBar k) (z k)⟫_ℝ =
      -2 * η * (∑ k : Fin K, p k * ⟪w - wStar, gBar k⟫_ℝ) -
        2 * η * ∑ k : Fin K, p k * ⟪w - wStar, z k⟫_ℝ := by
  simp_rw [noisyGradient_def, smul_add, Finset.sum_add_distrib, inner_add_right, inner_sum,
    inner_smul_right]; ring

/-- Third-term signal inner-product bound on `W`. -/
theorem third_term_mse_bound_on {W : Set (EuclideanSpace ℝ (Fin d))} {C G η lam : ℝ}
    (hC : 0 < C) (hCG : C ≤ G) (hη : 0 ≤ η) (hlam : 0 ≤ lam) {p : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w wStar : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) (hwStar : wStar ∈ W)
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hStar : ∀ k : Fin K, gradL k wStar = 0) (hg : ∀ k : Fin K, ‖gradL k w‖ ≤ G) :
    -2 * η * (∑ k : Fin K, p k * ⟪w - wStar, clipGradient C (gradL k w)⟫_ℝ) ≤
      -2 * η * (C / G) * lam * ‖w - wStar‖ ^ 2 := by
  have hG : 0 < G := hC.trans_le hCG
  have hterm (k : Fin K) :
      p k * ((C / G) * (lam * ‖w - wStar‖ ^ 2)) ≤
        p k * ⟪w - wStar, clipGradient C (gradL k w)⟫_ℝ := by
    refine mul_le_mul_of_nonneg_left ?_ (hp k)
    have hinner : lam * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, gradL k w⟫_ℝ := by
      rw [real_inner_comm]
      exact (mul_norm_sq_le_inner_of_isStronglyConvexOnLoss (hconv k) hw hwStar (hStar k)).2
    exact (mul_le_mul_of_nonneg_left hinner (div_nonneg hC.le hG.le)).trans
      (mul_inner_le_inner_clipGradient hC hCG (hg k)
        ((mul_nonneg hlam (sq_nonneg _)).trans hinner))
  have hsum_le : (C / G) * lam * ‖w - wStar‖ ^ 2 ≤
      ∑ k : Fin K, p k * ⟪w - wStar, clipGradient C (gradL k w)⟫_ℝ := calc
    (C / G) * lam * ‖w - wStar‖ ^ 2
      = (∑ k : Fin K, p k) * ((C / G) * (lam * ‖w - wStar‖ ^ 2)) := by rw [hsum]; ring
    _ = ∑ k : Fin K, p k * ((C / G) * (lam * ‖w - wStar‖ ^ 2)) := Finset.sum_mul _ _ _
    _ ≤ ∑ k : Fin K, p k * ⟪w - wStar, clipGradient C (gradL k w)⟫_ℝ :=
        Finset.sum_le_sum fun k _ ↦ hterm k
  nlinarith

/-- Substitution of $\eta_t = \frac{G}{C \lambda t}$ into the one-step MSE recurrence. -/
theorem one_step_mse_recurrence_adaptive {G C lam : ℝ} {t : ℕ}
    (hC : C ≠ 0) (hG : G ≠ 0) (hlam : lam ≠ 0) (ht : t ≠ 0) (et σSq : ℝ) :
    (1 - 2 * adaptiveLearningRate G C lam t * (C / G) * lam) * et +
        (adaptiveLearningRate G C lam t) ^ 2 * C ^ 2 * (1 + (d : ℝ) * σSq) =
      (1 - 2 / (t : ℝ)) * et + G ^ 2 * (1 + (d : ℝ) * σSq) / (lam ^ 2 * (t : ℝ) ^ 2) := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [adaptiveLearningRate_def]; field_simp [hC, hG, hlam, ht']

private lemma mse_le_max_mul_div_of_le {e : ℕ → ℝ} {G lam σSq : ℝ} {T : ℕ}
    (he_nonneg : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ e t) (hT : 1 ≤ T)
    (he₁ : e 1 ≤ 4 * G ^ 2 / lam ^ 2)
    (hrec : ∀ t, 1 ≤ t → t < T → e (t + 1) ≤
      (1 - 2 / (t : ℝ)) * e t + G ^ 2 * (1 + (d : ℝ) * σSq) / (lam ^ 2 * (t : ℝ) ^ 2)) :
    ∀ t, 1 ≤ t → t ≤ T →
      e t ≤ max 2 (1 + (d : ℝ) * σSq) * (2 * G ^ 2 / (lam ^ 2 * (t : ℝ))) := by
  set a₁ : ℝ := 2 * max 2 (1 + (d : ℝ) * σSq)
  have ha₁_four : 4 ≤ a₁ := by linarith [le_max_left (2 : ℝ) (1 + (d : ℝ) * σSq)]
  have ha₁_two : 2 * (1 + (d : ℝ) * σSq) ≤ a₁ := by
    linarith [le_max_right (2 : ℝ) (1 + (d : ℝ) * σSq)]
  have ha₁_one : 1 + (d : ℝ) * σSq ≤ a₁ := by linarith
  have ha₁_nn : 0 ≤ a₁ := by linarith
  suffices hmain : ∀ t, 1 ≤ t → t ≤ T → e t ≤ a₁ * G ^ 2 / (lam ^ 2 * (t : ℝ)) from
    fun t ht htT ↦ (hmain t ht htT).trans_eq (by dsimp only [a₁]; ring)
  intro t
  induction t with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hnT
    rcases eq_or_ne n 0 with rfl | hn0
    · calc e 1 ≤ 4 * G ^ 2 / lam ^ 2 := he₁
        _ ≤ a₁ * G ^ 2 / lam ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁_four (sq_nonneg G))
              (sq_nonneg lam)
        _ = a₁ * G ^ 2 / (lam ^ 2 * ((1 : ℕ) : ℝ)) := by push_cast; ring
    · rcases eq_or_ne n 1 with rfl | hn1
      · have hr := hrec 1 le_rfl (by omega)
        have he1_nn := he_nonneg 1 le_rfl hT
        push_cast at hr; rw [div_one, one_pow, mul_one] at hr
        have hstep : e 2 ≤ (2 * (1 + (d : ℝ) * σSq)) * G ^ 2 / (lam ^ 2 * ((2 : ℕ) : ℝ)) :=
          (show e 2 ≤ G ^ 2 * (1 + (d : ℝ) * σSq) / lam ^ 2 by linarith).trans_eq
            (by push_cast; ring)
        exact hstep.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha₁_two (sq_nonneg G)) (by positivity))
      · have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hcoeff : 0 ≤ 1 - 2 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; exact hn_two
        have hstep1 := add_le_add
          (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) hcoeff)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha₁_one (sq_nonneg G))
            (by positivity : 0 ≤ lam ^ 2 * (n : ℝ) ^ 2))
        have hdiff :
            a₁ * G ^ 2 / (lam ^ 2 * ((n : ℝ) + 1)) -
              ((1 - 2 / (n : ℝ)) * (a₁ * G ^ 2 / (lam ^ 2 * (n : ℝ))) +
                a₁ * G ^ 2 / (lam ^ 2 * (n : ℝ) ^ 2)) =
            (a₁ * G ^ 2 / lam ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']; ring
        have hstep2 :
            (1 - 2 / (n : ℝ)) * (a₁ * G ^ 2 / (lam ^ 2 * (n : ℝ))) +
                G ^ 2 * a₁ / (lam ^ 2 * (n : ℝ) ^ 2) ≤
              a₁ * G ^ 2 / (lam ^ 2 * ((n : ℝ) + 1)) := by
          have hnn : 0 ≤ (a₁ * G ^ 2 / lam ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by positivity
          linarith [show G ^ 2 * a₁ / (lam ^ 2 * (n : ℝ) ^ 2) =
            a₁ * G ^ 2 / (lam ^ 2 * (n : ℝ) ^ 2) by ring]
        push_cast
        exact (hrec n (by omega) (by omega)).trans
          ((hstep1.trans_eq (by ring)).trans hstep2)

/-- **Explicit $O(1/t)$ MSE convergence bound**. -/
theorem mse_le_max_mul_div {e : ℕ → ℝ} {G lam σSq : ℝ}
    (he_nonneg : ∀ t ≥ 1, 0 ≤ e t) (he₁ : e 1 ≤ 4 * G ^ 2 / lam ^ 2)
    (hrec : ∀ t ≥ 1, e (t + 1) ≤
      (1 - 2 / (t : ℝ)) * e t + G ^ 2 * (1 + (d : ℝ) * σSq) / (lam ^ 2 * (t : ℝ) ^ 2)) :
    ∀ t ≥ 1, e t ≤ max 2 (1 + (d : ℝ) * σSq) * (2 * G ^ 2 / (lam ^ 2 * (t : ℝ))) :=
  fun t ht ↦ mse_le_max_mul_div_of_le (fun s hs _ ↦ he_nonneg s hs) ht he₁
    (fun s hs _ ↦ hrec s hs) t ht le_rfl

private lemma measurable_clipGradient (C : ℝ) : Measurable (clipGradient (d := d) C) :=
  (((continuous_const.max (continuous_norm.div_const C)).inv₀
    fun g ↦ (clipDivisor_pos C g).ne').smul continuous_id).measurable

private lemma norm_sub_le_of_mem_domain {W : Set (EuclideanSpace ℝ (Fin d))} {lam G : ℝ}
    {p : Fin K → ℝ} (hsum : ∑ k : Fin K, p k = 1)
    {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w wStar : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) (hwStar : wStar ∈ W) (hlam : 0 < lam)
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hStar : ∀ k : Fin K, gradL k wStar = 0)
    (hg : ∀ k : Fin K, ∀ u ∈ W, ‖gradL k u‖ ≤ G) :
    ‖w - wStar‖ ≤ 2 * G / lam ∧ ‖w - wStar‖ ^ 2 ≤ 4 * G ^ 2 / lam ^ 2 := by
  have hK : Nonempty (Fin K) := by
    by_contra h
    have : IsEmpty (Fin K) := not_nonempty_iff.mp h
    simp at hsum
  obtain ⟨k₀⟩ := hK
  exact norm_sub_sq_le_four_mul_sq_div_sq_of_isStronglyConvexOnLoss (hconv k₀) hw hwStar
    (hStar k₀) hlam (hg k₀ w hw)

/-- **Stochastic one-step expected MSE recurrence for projected noisy FedSGD** (Appendix A,
Eqs. (28)–(35)): on a probability space $(\Omega, P)$ with independent Gaussian LDP noises
$\mathbf{Z}_k \sim \mathcal{N}(\mathbf{0}, C^2 \sigma_k^2 \mathbf{I}_d)$ independent of
$\mathbf{w}^{(t)} \in W$, one projected step with $\eta_t = G / (C \lambda t)$ satisfies
$\mathbb{E}[\|\mathbf{w}^{(t+1)} - \mathbf{w}^*\|^2] \le (1 - \frac{2}{t})
\mathbb{E}[\|\mathbf{w}^{(t)} - \mathbf{w}^*\|^2] +
\frac{G^2 (1 + d \sum_k p_k^2 \sigma_k^2)}{\lambda^2 t^2}$. -/
theorem expected_one_step_mse_recurrence_noisyFedSgd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℕ} {C G lam : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p σ : Fin K → ℝ} {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} {wCur : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam) (ht : 1 ≤ t)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (hwStar : wStar ∈ W) (hproj_nonexp : ∀ u, ‖proj u - wStar‖ ≤ ‖u - wStar‖)
    (hproj_meas : Measurable proj) (hwCur_mem : ∀ ω, wCur ω ∈ W)
    (hwCur_meas : AEStronglyMeasurable wCur P) (hgrad_meas : ∀ k : Fin K, Measurable (gradL k))
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hStar : ∀ k : Fin K, gradL k wStar = 0)
    (hg : ∀ k : Fin K, ∀ w ∈ W, ‖gradL k w‖ ≤ G)
    (hZ_ind : iIndepFun Z P)
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (gaussianLDPMechanism C (σ k) 0) P)
    (hwZ_ind : IndepFun wCur (fun ω ↦ ∑ k : Fin K, p k • Z k ω) P) :
    ∫ ω, ‖projNoisyFedSgdStep proj (adaptiveLearningRate G C lam t) p (wCur ω)
        (fun k ↦ clipGradient C (gradL k (wCur ω))) (fun k ↦ Z k ω) - wStar‖ ^ 2 ∂P ≤
      (1 - 2 / (t : ℝ)) * (∫ ω, ‖wCur ω - wStar‖ ^ 2 ∂P) +
        G ^ 2 * (1 + (d : ℝ) * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) /
          (lam ^ 2 * (t : ℝ) ^ 2) := by
  have hG : 0 < G := hC.trans_le hCG
  let η : ℝ := adaptiveLearningRate G C lam t
  have hη : 0 ≤ η := by dsimp only [η]; rw [adaptiveLearningRate_def]; positivity
  let fAvg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ ∑ k : Fin K, p k • clipGradient C (gradL k w)
  have hfAvg_meas : Measurable fAvg :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_clipGradient C).comp (hgrad_meas k)).const_smul (p k)
  let gAvg : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ fAvg (wCur ω)
  let ZAgg : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k : Fin K, p k • Z k ω
  let wNext : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    projNoisyFedSgdStep proj η p (wCur ω) (fun k ↦ clipGradient C (gradL k (wCur ω)))
      (fun k ↦ Z k ω)
  have hv : 0 ≤ C ^ 2 * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2 :=
    mul_nonneg (sq_nonneg C) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hZAgg_law := hasLaw_sum_smul_gaussianLDPMechanism p C σ hZ_ind hZ_law
  have hZAgg_int : Integrable ZAgg P :=
    hZAgg_law.integrable (integrable_id_multivariateGaussian_smul_one hv)
  have hZAgg_mean : ∫ ω, ZAgg ω ∂P = 0 := by
    rw [hZAgg_law.integral_eq, integral_id_multivariateGaussian]
  have hZAgg_sq_int : Integrable (fun ω ↦ ‖ZAgg ω‖ ^ 2) P :=
    hZAgg_law.integrable_comp (integrable_norm_sq_multivariateGaussian_smul_one hv)
  have hw_bd (ω : Ω) :=
    norm_sub_le_of_mem_domain hsum (hwCur_mem ω) hwStar hlam hconv hStar hg
  have hg_bd (ω : Ω) := norm_sum_smul_clipGradient_sq_le hC hp hsum fun k ↦ gradL k (wCur ω)
  have hwSub_meas : AEStronglyMeasurable (fun ω ↦ wCur ω - wStar) P :=
    hwCur_meas.sub aestronglyMeasurable_const
  have hwSub_int : Integrable (fun ω ↦ wCur ω - wStar) P :=
    Integrable.of_bound hwSub_meas (2 * G / lam) (Filter.Eventually.of_forall fun ω ↦ (hw_bd ω).1)
  have hwSq_int : Integrable (fun ω ↦ ‖wCur ω - wStar‖ ^ 2) P :=
    Integrable.of_bound (hwSub_meas.norm.pow 2) (4 * G ^ 2 / lam ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hw_bd ω).2)
  have hgAvg_meas : AEStronglyMeasurable gAvg P :=
    (hfAvg_meas.comp_aemeasurable hwCur_meas.aemeasurable).aestronglyMeasurable
  have hgAvg_int : Integrable gAvg P :=
    Integrable.of_bound hgAvg_meas C (Filter.Eventually.of_forall fun ω ↦ (hg_bd ω).1)
  have hcross1_int : Integrable (fun ω ↦ ⟪gAvg ω, ZAgg ω⟫_ℝ) P :=
    (hZAgg_int.norm.const_mul C).mono' (hgAvg_meas.inner hZAgg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hg_bd ω).1 (norm_nonneg _)))
  have hcross2_int : Integrable (fun ω ↦ ⟪wCur ω - wStar, ZAgg ω⟫_ℝ) P :=
    (hZAgg_int.norm.const_mul (2 * G / lam)).mono'
      (hwSub_meas.inner hZAgg_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hw_bd ω).1 (norm_nonneg _)))
  have hcross1_zero : ∫ ω, ⟪gAvg ω, ZAgg ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_indepFun_zeroMean (hwZ_ind.comp hfAvg_meas measurable_id)
      hgAvg_int hZAgg_int hZAgg_mean
  have hcross2_zero : ∫ ω, ⟪wCur ω - wStar, ZAgg ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_indepFun_zeroMean
      (hwZ_ind.comp (measurable_id.sub measurable_const) measurable_id)
      hwSub_int hZAgg_int hZAgg_mean
  let t1 : Ω → ℝ := fun ω ↦ (1 - 2 * η * (C / G) * lam) * ‖wCur ω - wStar‖ ^ 2
  let t2 : Ω → ℝ := fun _ ↦ η ^ 2 * C ^ 2
  let t3 : Ω → ℝ := fun ω ↦ η ^ 2 * ‖ZAgg ω‖ ^ 2
  let t4 : Ω → ℝ := fun ω ↦ 2 * η ^ 2 * ⟪gAvg ω, ZAgg ω⟫_ℝ
  let t5 : Ω → ℝ := fun ω ↦ 2 * η * ⟪wCur ω - wStar, ZAgg ω⟫_ℝ
  have ht1 : Integrable t1 P := hwSq_int.const_mul _
  have ht2 : Integrable t2 P := integrable_const _
  have ht3 : Integrable t3 P := hZAgg_sq_int.const_mul _
  have ht4 : Integrable t4 P := hcross1_int.const_mul _
  have ht5 : Integrable t5 P := hcross2_int.const_mul _
  let rhs : Ω → ℝ := fun ω ↦ (((t1 ω + t2 ω) + t3 ω) + t4 ω) - t5 ω
  have hpt (ω : Ω) : ‖wNext ω - wStar‖ ^ 2 ≤ rhs ω := by
    have hproj_sq : ‖wNext ω - wStar‖ ^ 2 ≤
        ‖noisyFedSgdStep η p (wCur ω) (fun k ↦ clipGradient C (gradL k (wCur ω)))
          (fun k ↦ Z k ω) - wStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hproj_nonexp _) 2
    have hexp := norm_noisyFedSgdStep_sub_sq η p (wCur ω) wStar
      (fun k ↦ clipGradient C (gradL k (wCur ω))) (fun k ↦ Z k ω)
    have hsum_ng : ∑ k : Fin K, p k • noisyGradient (clipGradient C (gradL k (wCur ω))) (Z k ω) =
        gAvg ω + ZAgg ω :=
      sum_smul_noisyGradient p (fun k ↦ clipGradient C (gradL k (wCur ω))) (fun k ↦ Z k ω)
    have hinner_split : ⟪wCur ω - wStar, gAvg ω + ZAgg ω⟫_ℝ =
        (∑ k : Fin K, p k * ⟪wCur ω - wStar, clipGradient C (gradL k (wCur ω))⟫_ℝ) +
          ⟪wCur ω - wStar, ZAgg ω⟫_ℝ := by
      rw [inner_add_right]; congr 1; simp only [gAvg, fAvg, inner_sum, inner_smul_right]
    have h3 := third_term_mse_bound_on hC hCG hη hlam.le hp hsum (hwCur_mem ω) hwStar
      hconv hStar (fun k ↦ hg k (wCur ω) (hwCur_mem ω))
    have h2 : η ^ 2 * ‖gAvg ω‖ ^ 2 ≤ η ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_left (hg_bd ω).2 (sq_nonneg η)
    rw [hsum_ng, norm_add_sq_real, hinner_split] at hexp
    dsimp only [rhs, t1, t2, t3, t4, t5]; linarith
  have h12 : Integrable (fun ω ↦ t1 ω + t2 ω) P := ht1.add ht2
  have h123 : Integrable (fun ω ↦ (t1 ω + t2 ω) + t3 ω) P := h12.add ht3
  have h1234 : Integrable (fun ω ↦ ((t1 ω + t2 ω) + t3 ω) + t4 ω) P := h123.add ht4
  have hrhs_int : Integrable rhs P := h1234.sub ht5
  have hwNext_meas : AEStronglyMeasurable wNext P := by
    have hstep : wNext = fun ω ↦ proj (wCur ω - η • (gAvg ω + ZAgg ω)) := by
      ext ω
      simp only [wNext, projNoisyFedSgdStep_def, noisyFedSgdStep_def, fedSgdStep_def,
        sum_smul_noisyGradient, gAvg, fAvg, ZAgg]
    rw [hstep]
    exact (hproj_meas.comp_aemeasurable
      (hwCur_meas.sub ((hgAvg_meas.add hZAgg_int.aestronglyMeasurable).const_smul η)).aemeasurable)
      |>.aestronglyMeasurable
  have hlhs_int : Integrable (fun ω ↦ ‖wNext ω - wStar‖ ^ 2) P :=
    hrhs_int.mono' ((hwNext_meas.sub aestronglyMeasurable_const).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hrhs_eval : ∫ ω, rhs ω ∂P =
      (1 - 2 * η * (C / G) * lam) * (∫ ω, ‖wCur ω - wStar‖ ^ 2 ∂P) +
        η ^ 2 * C ^ 2 * (1 + (d : ℝ) * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) := by
    dsimp only [rhs]
    rw [integral_sub h1234 ht5, integral_add h123 ht4, integral_add h12 ht3, integral_add ht1 ht2]
    dsimp only [t1, t2, t3, t4, t5]
    simp_rw [integral_const_mul]
    rw [integral_const, probReal_univ, one_smul, hcross1_zero, hcross2_zero,
      integral_norm_sq_aggregatedNoise p C σ hZ_ind hZ_law]
    ring
  have hrec := one_step_mse_recurrence_adaptive (d := d) hC.ne' hG.ne' hlam.ne'
    (Nat.one_le_iff_ne_zero.mp ht) (∫ ω, ‖wCur ω - wStar‖ ^ 2 ∂P)
    (∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2)
  exact (integral_mono hlhs_int hrhs_int hpt).trans_eq (hrhs_eval.trans hrec)

/-- Recursive iterates $\mathbf{w}^{(t)}$ of projected noisy FedSGD from $\mathbf{w}^{(1)}$. -/
def noisyFedSgdIterates {Ω : Type*}
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G C lam : ℝ) (p : Fin K → ℝ)
    (gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₁ : Ω → EuclideanSpace ℝ (Fin d))
    (Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => w₁
  | 1 => w₁
  | t + 1 => fun ω ↦
      projNoisyFedSgdStep proj (adaptiveLearningRate G C lam t) p
        (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)
        (fun k ↦ clipGradient C (gradL k (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)))
        (fun k ↦ Z t k ω)

@[simp, grind =]
lemma noisyFedSgdIterates_one {Ω : Type*}
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G C lam : ℝ) (p : Fin K → ℝ)
    (gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₁ : Ω → EuclideanSpace ℝ (Fin d))
    (Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)) :
    noisyFedSgdIterates proj G C lam p gradL w₁ Z 1 = w₁ := by
  rw [noisyFedSgdIterates]

/-- Step recurrence lemma for `noisyFedSgdIterates` at $t \ge 1$. -/
lemma noisyFedSgdIterates_succ {Ω : Type*}
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G C lam : ℝ) (p : Fin K → ℝ)
    (gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₁ : Ω → EuclideanSpace ℝ (Fin d))
    (Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    noisyFedSgdIterates proj G C lam p gradL w₁ Z (t + 1) ω =
      projNoisyFedSgdStep proj (adaptiveLearningRate G C lam t) p
        (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)
        (fun k ↦ clipGradient C (gradL k (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)))
        (fun k ↦ Z t k ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  rw [noisyFedSgdIterates]
  exact Nat.succ_ne_zero m

private lemma noisyFedSgdIterates_mem_and_meas {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ} {G C lam : ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p σ : Fin K → ℝ} {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w₁ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hproj_mem : ∀ u, proj u ∈ W) (hproj_meas : Measurable proj)
    (hw₁_mem : ∀ ω, w₁ ω ∈ W) (hw₁_meas : AEStronglyMeasurable w₁ P)
    (hgrad_meas : ∀ k : Fin K, Measurable (gradL k))
    (hZ_law : ∀ t, 1 ≤ t → t < T → ∀ k : Fin K, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P) :
    ∀ t, 1 ≤ t → t ≤ T →
      (∀ ω, noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω ∈ W) ∧
        AEStronglyMeasurable (noisyFedSgdIterates proj G C lam p gradL w₁ Z t) P := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hnT
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [noisyFedSgdIterates_one] using And.intro hw₁_mem hw₁_meas
    · have hn1 : 1 ≤ n := by omega
      have ⟨_, hmeas_n⟩ := ih hn1 (by omega)
      refine ⟨fun ω ↦ by rw [noisyFedSgdIterates_succ _ _ _ _ _ _ _ _ hn1]; exact hproj_mem _, ?_⟩
      have hfn : noisyFedSgdIterates proj G C lam p gradL w₁ Z (n + 1) =
          fun ω ↦ proj (noisyFedSgdIterates proj G C lam p gradL w₁ Z n ω -
            adaptiveLearningRate G C lam n •
              ∑ k : Fin K, p k •
                (clipGradient C (gradL k (noisyFedSgdIterates proj G C lam p gradL w₁ Z n ω)) +
                  Z n k ω)) := by
        ext ω
        rw [noisyFedSgdIterates_succ _ _ _ _ _ _ _ _ hn1]
        simp [noisyFedSgdStep_def]
      rw [hfn]
      have hsum_meas : AEStronglyMeasurable
          (fun ω ↦ ∑ k : Fin K, p k •
            (clipGradient C (gradL k (noisyFedSgdIterates proj G C lam p gradL w₁ Z n ω)) +
              Z n k ω)) P :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun (k : Fin K) _ ↦
          ((((measurable_clipGradient C).comp (hgrad_meas k)).comp_aemeasurable
            hmeas_n.aemeasurable).aestronglyMeasurable.add
            (hZ_law n hn1 (by omega) k).aemeasurable.aestronglyMeasurable).const_smul (p k)
      exact (hproj_meas.comp_aemeasurable
        (hmeas_n.sub (hsum_meas.const_smul (adaptiveLearningRate G C lam n))).aemeasurable)
        |>.aestronglyMeasurable

/-- **End-to-end probabilistic $O(1/t)$ MSE convergence bound for projected noisy FedSGD**
(Appendix A, Eq. (40)). -/
theorem expected_mse_noisyFedSgd_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {C G lam : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p σ : Fin K → ℝ} {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} {w₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (hwStar : wStar ∈ W) (hproj_mem : ∀ u, proj u ∈ W)
    (hproj_nonexp : ∀ u, ‖proj u - wStar‖ ≤ ‖u - wStar‖)
    (hproj_meas : Measurable proj) (hw₁_mem : ∀ ω, w₁ ω ∈ W)
    (hw₁_meas : AEStronglyMeasurable w₁ P) (hgrad_meas : ∀ k : Fin K, Measurable (gradL k))
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hStar : ∀ k : Fin K, gradL k wStar = 0)
    (hg : ∀ k : Fin K, ∀ w ∈ W, ‖gradL k w‖ ≤ G)
    (hZ_ind : ∀ t, 1 ≤ t → t < T → iIndepFun (Z t) P)
    (hZ_law : ∀ t, 1 ≤ t → t < T → ∀ k : Fin K, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P)
    (hwZ_ind : ∀ t, 1 ≤ t → t < T →
      IndepFun (noisyFedSgdIterates proj G C lam p gradL w₁ Z t)
        (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) P) :
    ∀ t, 1 ≤ t → t ≤ T →
      ∫ ω, ‖noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω - wStar‖ ^ 2 ∂P ≤
        max 2 (1 + (d : ℝ) * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) *
          (2 * G ^ 2 / (lam ^ 2 * (t : ℝ))) := by
  have hmem_meas := noisyFedSgdIterates_mem_and_meas (G := G) (lam := lam) (p := p) (σ := σ)
    hproj_mem hproj_meas hw₁_mem hw₁_meas hgrad_meas hZ_law
  let e : ℕ → ℝ := fun t ↦
    ∫ ω, ‖noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω - wStar‖ ^ 2 ∂P
  have he₁ : e 1 ≤ 4 * G ^ 2 / lam ^ 2 := by
    have hpt (ω : Ω) :=
      (norm_sub_le_of_mem_domain hsum (hw₁_mem ω) hwStar hlam hconv hStar hg).2
    have hint : Integrable (fun ω ↦ ‖w₁ ω - wStar‖ ^ 2) P :=
      Integrable.of_bound ((hw₁_meas.sub aestronglyMeasurable_const).norm.pow 2)
        (4 * G ^ 2 / lam ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    calc e 1 = ∫ ω, ‖w₁ ω - wStar‖ ^ 2 ∂P := by simp only [e, noisyFedSgdIterates_one]
      _ ≤ ∫ _ : Ω, (4 * G ^ 2 / lam ^ 2) ∂P := integral_mono hint (integrable_const _) hpt
      _ = 4 * G ^ 2 / lam ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  refine mse_le_max_mul_div_of_le (d := d) (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hT he₁ fun t ht htT ↦ ?_
  have ⟨hmt, hmeast⟩ := hmem_meas t ht (by omega)
  simpa only [e, noisyFedSgdIterates_succ _ _ _ _ _ _ _ _ ht] using
    expected_one_step_mse_recurrence_noisyFedSgd hC hCG hlam ht hp hsum hwStar hproj_nonexp
      hproj_meas hmt hmeast hgrad_meas hconv hStar hg
      (hZ_ind t ht htT) (hZ_law t ht htT) (hwZ_ind t ht htT)

/-- **End-to-end probabilistic $O(1/t)$ expected excess-loss bound for projected noisy FedSGD**. -/
theorem expected_excessLoss_noisyFedSgd_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {C G lam mu : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p σ : Fin K → ℝ} {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} {w₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 1 ≤ T) (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (hwStar : wStar ∈ W) (hproj_mem : ∀ u, proj u ∈ W)
    (hproj_nonexp : ∀ u, ‖proj u - wStar‖ ≤ ‖u - wStar‖)
    (hproj_meas : Measurable proj) (hw₁_mem : ∀ ω, w₁ ω ∈ W)
    (hw₁_meas : AEStronglyMeasurable w₁ P) (hL_meas : ∀ k : Fin K, Measurable (L k))
    (hgrad_meas : ∀ k : Fin K, Measurable (gradL k))
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hsmooth : IsSmoothOnLoss W mu (fun w ↦ ∑ k : Fin K, p k * L k w)
      (fun w ↦ ∑ k : Fin K, p k • gradL k w))
    (hStar : ∀ k : Fin K, gradL k wStar = 0)
    (hg : ∀ k : Fin K, ∀ w ∈ W, ‖gradL k w‖ ≤ G)
    (hZ_ind : ∀ t, 1 ≤ t → t < T → iIndepFun (Z t) P)
    (hZ_law : ∀ t, 1 ≤ t → t < T → ∀ k : Fin K, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P)
    (hwZ_ind : ∀ t, 1 ≤ t → t < T →
      IndepFun (noisyFedSgdIterates proj G C lam p gradL w₁ Z t)
        (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) P) :
    ∀ t, 1 ≤ t → t ≤ T →
      ∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)) ∂P -
          (∑ k : Fin K, p k * L k wStar) ≤
        max 2 (1 + (d : ℝ) * ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) *
          (mu * G ^ 2 / (lam ^ 2 * (t : ℝ))) := by
  have hmse := expected_mse_noisyFedSgd_le hT hC hCG hlam hp hsum hwStar hproj_mem hproj_nonexp
    hproj_meas hw₁_mem hw₁_meas hgrad_meas hconv hStar hg hZ_ind hZ_law hwZ_ind
  have hmem_meas := noisyFedSgdIterates_mem_and_meas (G := G) (lam := lam) (p := p) (σ := σ)
    hproj_mem hproj_meas hw₁_mem hw₁_meas hgrad_meas hZ_law
  have hgradStar : (∑ k : Fin K, p k • gradL k wStar) = 0 := by simp [hStar]
  intro t ht htT
  have ⟨hmt, hmeast⟩ := hmem_meas t ht htT
  let wt := noisyFedSgdIterates proj G C lam p gradL w₁ Z t
  have hpt_nn (ω : Ω) : 0 ≤ (∑ k : Fin K, p k * L k (wt ω)) - ∑ k : Fin K, p k * L k wStar := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [← mul_sub]
      exact mul_nonneg (hp k) ((mul_nonneg (half_pos hlam).le (sq_nonneg _)).trans
        (half_mul_norm_sq_le_sub_of_isStronglyConvexOnLoss (hconv k) (hmt ω) hwStar (hStar k)))
  have hpt_le (ω : Ω) :
      (∑ k : Fin K, p k * L k (wt ω)) - (∑ k : Fin K, p k * L k wStar) ≤
        (mu / 2) * ‖wt ω - wStar‖ ^ 2 :=
    sub_le_half_mul_norm_sq_of_isSmoothOnLoss hsmooth (hmt ω) hwStar hgradStar
  have hnorm_sq_int : Integrable (fun ω ↦ ‖wt ω - wStar‖ ^ 2) P :=
    Integrable.of_bound ((hmeast.sub aestronglyMeasurable_const).norm.pow 2)
      (4 * G ^ 2 / lam ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (norm_sub_le_of_mem_domain hsum (hmt ω) hwStar hlam hconv hStar hg).2)
  have hL_aem : AEStronglyMeasurable (fun ω ↦ ∑ k : Fin K, p k * L k (wt ω)) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun (k : Fin K) _ ↦
      ((hL_meas k).comp_aemeasurable hmeast.aemeasurable).aestronglyMeasurable.const_mul (p k)
  have hdiff_int : Integrable
      (fun ω ↦ (∑ k : Fin K, p k * L k (wt ω)) - ∑ k : Fin K, p k * L k wStar) P :=
    (hnorm_sq_int.const_mul (mu / 2)).mono' (hL_aem.sub aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hpt_nn ω)]; exact hpt_le ω)
  have hL_int : Integrable (fun ω ↦ ∑ k : Fin K, p k * L k (wt ω)) P := by
    have hadd := hdiff_int.add (integrable_const (∑ k : Fin K, p k * L k wStar))
    exact hadd.congr (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hexp_le :
      ∫ ω, (∑ k : Fin K, p k * L k (wt ω)) ∂P - (∑ k : Fin K, p k * L k wStar) ≤
        (mu / 2) * ∫ ω, ‖wt ω - wStar‖ ^ 2 ∂P := calc
    ∫ ω, (∑ k : Fin K, p k * L k (wt ω)) ∂P - (∑ k : Fin K, p k * L k wStar)
      = ∫ ω, ((∑ k : Fin K, p k * L k (wt ω)) - ∑ k : Fin K, p k * L k wStar) ∂P := by
        rw [integral_sub hL_int (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, ((mu / 2) * ‖wt ω - wStar‖ ^ 2) ∂P :=
        integral_mono hdiff_int (hnorm_sq_int.const_mul (mu / 2)) hpt_le
    _ = (mu / 2) * ∫ ω, ‖wt ω - wStar‖ ^ 2 ∂P := integral_const_mul _ _
  exact (hexp_le.trans (mul_le_mul_of_nonneg_left (hmse t ht htT)
    (div_nonneg hmu zero_le_two))).trans_eq (by ring)

/-- **Utility lower bound from an expected excess-loss bound** (Theorem 1, Eq. (11)). -/
theorem utilityLowerBound_le_fedUtility {expectedLoss optimalLoss lam mu G σSq : ℝ}
    {T : ℕ} (hlam : 0 < lam) (hmu : 0 < mu) (hG : 0 < G) (hT : 0 < T) (hσ : 0 ≤ σSq)
    (hpos : 0 < expectedLoss - optimalLoss)
    (hbound : expectedLoss - optimalLoss ≤
      max 2 (1 + (d : ℝ) * σSq) * (mu * G ^ 2 / (lam ^ 2 * (T : ℝ)))) :
    utilityLowerBound lam mu G d T σSq ≤ fedUtility expectedLoss optimalLoss := by
  have h1 : (0 : ℝ) < 1 + (d : ℝ) * σSq := by positivity
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmin : min (1 / 2 : ℝ) (1 / (1 + (d : ℝ) * σSq)) =
      (max (2 : ℝ) (1 + (d : ℝ) * σSq))⁻¹ := by
    rcases le_total (2 : ℝ) (1 + (d : ℝ) * σSq) with hle | hle
    · rw [max_eq_right hle, min_eq_right (one_div_le_one_div_of_le zero_lt_two hle), one_div]
    · rw [max_eq_left hle, min_eq_left (one_div_le_one_div_of_le h1 hle), one_div]
  have hrew : utilityLowerBound lam mu G d T σSq =
      1 / (max 2 (1 + (d : ℝ) * σSq) * (mu * G ^ 2 / (lam ^ 2 * (T : ℝ)))) := by
    have hmax_pos : (0 : ℝ) < max 2 (1 + (d : ℝ) * σSq) := zero_lt_two.trans_le (le_max_left _ _)
    rw [utilityLowerBound_def, hmin]; field_simp [hlam.ne', hmu.ne', hG.ne', hT'.ne', hmax_pos.ne']
  rw [hrew, fedUtility_def]; exact one_div_le_one_div_of_le hpos hbound

/-- **End-to-end Theorem 1 Eq. (11) utility lower bound for projected noisy FedSGD**. -/
theorem utilityLowerBound_le_fedUtility_noisyFedSgd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {C G lam mu : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p σ : Fin K → ℝ} {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} {w₁ : Ω → EuclideanSpace ℝ (Fin d)}
    {Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (hwStar : wStar ∈ W) (hproj_mem : ∀ u, proj u ∈ W)
    (hproj_nonexp : ∀ u, ‖proj u - wStar‖ ≤ ‖u - wStar‖)
    (hproj_meas : Measurable proj) (hw₁_mem : ∀ ω, w₁ ω ∈ W)
    (hw₁_meas : AEStronglyMeasurable w₁ P) (hL_meas : ∀ k : Fin K, Measurable (L k))
    (hgrad_meas : ∀ k : Fin K, Measurable (gradL k))
    (hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k))
    (hsmooth : IsSmoothOnLoss W mu (fun w ↦ ∑ k : Fin K, p k * L k w)
      (fun w ↦ ∑ k : Fin K, p k • gradL k w))
    (hStar : ∀ k : Fin K, gradL k wStar = 0)
    (hg : ∀ k : Fin K, ∀ w ∈ W, ‖gradL k w‖ ≤ G)
    (hZ_ind : ∀ t, 1 ≤ t → t < T → iIndepFun (Z t) P)
    (hZ_law : ∀ t, 1 ≤ t → t < T → ∀ k : Fin K, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P)
    (hwZ_ind : ∀ t, 1 ≤ t → t < T →
      IndepFun (noisyFedSgdIterates proj G C lam p gradL w₁ Z t)
        (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) P)
    (hpos : 0 < ∫ ω, (∑ k : Fin K, p k * L k
        (noisyFedSgdIterates proj G C lam p gradL w₁ Z T ω)) ∂P -
      ∑ k : Fin K, p k * L k wStar) :
    utilityLowerBound lam mu G d T (∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2) ≤
      fedUtility
        (∫ ω, (∑ k : Fin K, p k * L k
          (noisyFedSgdIterates proj G C lam p gradL w₁ Z T ω)) ∂P)
        (∑ k : Fin K, p k * L k wStar) :=
  utilityLowerBound_le_fedUtility hlam hmu (hC.trans_le hCG) hT
    (Finset.sum_nonneg fun _ _ ↦ by positivity) hpos
    (expected_excessLoss_noisyFedSgd_le hT hC hCG hlam hmu.le hp hsum hwStar hproj_mem
      hproj_nonexp hproj_meas hw₁_mem hw₁_meas hL_meas hgrad_meas hconv hsmooth hStar hg
      hZ_ind hZ_law hwZ_ind T hT le_rfl)

/-- **Low-noise utility plateau** (Section 3.2, line 245). -/
theorem utilityLowerBound_eq_max_of_le_one (lam mu G : ℝ) (T : ℕ) {σSq : ℝ}
    (hσ : 0 ≤ σSq) (hdσ : (d : ℝ) * σSq ≤ 1) :
    utilityLowerBound lam mu G d T σSq = lam ^ 2 * (T : ℝ) / (2 * mu * G ^ 2) := by
  have h1 : (0 : ℝ) < 1 + (d : ℝ) * σSq := by positivity
  rw [utilityLowerBound_def, min_eq_left (one_div_le_one_div_of_le h1 (by linarith))]; ring

/-- **Antitonicity of the utility lower bound in $\sigma^2$** (Section 3.1, line 163). -/
theorem utilityLowerBound_anti_σSq (lam G : ℝ) {mu : ℝ} (hmu : 0 ≤ mu)
    (T : ℕ) {σSq₁ σSq₂ : ℝ} (hσ₁ : 0 ≤ σSq₁) (h₁₂ : σSq₁ ≤ σSq₂) :
    utilityLowerBound lam mu G d T σSq₂ ≤ utilityLowerBound lam mu G d T σSq₁ := by
  rw [utilityLowerBound_def, utilityLowerBound_def]
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_)
    (div_nonneg (mul_nonneg (sq_nonneg lam) (Nat.cast_nonneg T)) (mul_nonneg hmu (sq_nonneg G)))
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left h₁₂ (Nat.cast_nonneg d)])

/-- **Finite asymptotic utility ceiling under linear noise scaling** (Section 3.1, line 163). -/
theorem tendsto_utilityLowerBound_linear_noise (lam mu G : ℝ) {d : ℕ} {c : ℝ}
    (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ utilityLowerBound lam mu G d T (c * (T : ℝ)))
      atTop (𝓝 (lam ^ 2 / (mu * G ^ 2 * (d : ℝ) * c))) := by
  have hdc : 0 < (d : ℝ) * c := mul_pos (Nat.cast_pos.mpr hd) hc
  have hev : (fun T : ℕ ↦ utilityLowerBound lam mu G d T (c * (T : ℝ))) =ᶠ[atTop]
      fun T : ℕ ↦ (lam ^ 2 / (mu * G ^ 2)) * ((T : ℝ)⁻¹ + (d : ℝ) * c)⁻¹ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (((d : ℝ) * c)⁻¹) + 1)] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_ge : ((d : ℝ) * c)⁻¹ ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (((d : ℝ) * c)⁻¹) ≤ T by omega))
    have hdcT : 1 ≤ (d : ℝ) * (c * (T : ℝ)) := calc
      (1 : ℝ) = ((d : ℝ) * c) * ((d : ℝ) * c)⁻¹ := (mul_inv_cancel₀ hdc.ne').symm
      _ ≤ ((d : ℝ) * c) * (T : ℝ) := mul_le_mul_of_nonneg_left hT_ge hdc.le
      _ = (d : ℝ) * (c * (T : ℝ)) := by ring
    rw [utilityLowerBound_def,
      min_eq_right (one_div_le_one_div_of_le zero_lt_two (by linarith))]
    field_simp [hT_pos.ne']
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := ((hinv.add (tendsto_const_nhds (x := (d : ℝ) * c))).inv₀
    (by linarith)).const_mul (lam ^ 2 / (mu * G ^ 2))
  rw [show lam ^ 2 / (mu * G ^ 2 * (d : ℝ) * c) =
      (lam ^ 2 / (mu * G ^ 2)) * (0 + (d : ℝ) * c)⁻¹ by rw [zero_add]; ring]
  exact hlim.congr' hev.symm

end ProbabilisticConvergenceAndUtility

/-! ### Part 4: Concrete Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

variable {d : ℕ}

/-- Radial projection onto the closed Euclidean ball $\overline{B}(\mathbf{0}, R)$. -/
def projClosedBall (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Unfolding lemma for `projClosedBall`. -/
lemma projClosedBall_def (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projClosedBall R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rw [projClosedBall]

@[simp, grind =]
lemma projClosedBall_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projClosedBall R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rw [projClosedBall]

/-- `projClosedBall R` maps every vector into `Metric.closedBall 0 R` when $R \ge 0$. -/
lemma projClosedBall_mem_closedBall {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    projClosedBall R x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  rw [Metric.mem_closedBall, dist_zero_right, projClosedBall_def]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']

/-- `projClosedBall R` is non-expansive toward the origin when $R \ge 0$. -/
lemma norm_projClosedBall_le {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projClosedBall R x - 0‖ ≤ ‖x - 0‖ := by
  simp only [sub_zero, projClosedBall_def]
  split_ifs with hx
  · exact le_rfl
  · have hlt : R < ‖x‖ := lt_of_not_ge hx
    have hpos : 0 < ‖x‖ := hR.trans_lt hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']
    exact hlt.le

/-- Measurability of `projClosedBall R`. -/
lemma measurable_projClosedBall (R : ℝ) : Measurable (projClosedBall (d := d) R) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id ((measurable_const.div continuous_norm.measurable).smul measurable_id)

/-- **Concrete intended-domain joint non-vacuity witness**: for any $d, K, T > 0$, $0 < C \le G$,
$\lambda > 0$, and $\sigma_k > 0$, the product Gaussian space with quadratic losses on
$\overline{B}(\mathbf{0}, G / \lambda)$, nonzero initial iterate
$\mathbf{w}^{(1)} = (G / \lambda)\mathbf{e}_0$, and radial projection satisfies all hypotheses of
`expected_mse_noisyFedSgd_le`, `expected_excessLoss_noisyFedSgd_le`, and (at $t = 1$)
`utilityLowerBound_le_fedUtility_noisyFedSgd` jointly with positive noise variance
$d \sigma^2 > 0$. -/
theorem exists_noisyFedSgd_joint_witness {K T : ℕ} {C G lam : ℝ} {σ : Fin K → ℝ}
    (hd : 0 < d) (hK : 0 < K) (hT : 0 < T) (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam)
    (hσ : ∀ k : Fin K, 0 < σ k) :
    let Ω := Fin T → Fin K → EuclideanSpace ℝ (Fin d)
    let P : Measure Ω := Measure.pi fun _ : Fin T ↦
      Measure.pi fun k : Fin K ↦ gaussianLDPMechanism C (σ k) 0
    let Dcard : Fin K → ℝ := fun _ ↦ 1
    let q : Fin K → ℝ := fun _ ↦ 1 / 2
    let p : Fin K → ℝ := expectedBatchWeight Dcard q
    let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := projClosedBall (G / lam)
    let L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ (lam / 2) * ‖w‖ ^ 2
    let gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ w ↦ lam • w
    let w₁ : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ (G / lam) • EuclideanSpace.single ⟨0, hd⟩ 1
    let Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t k ω ↦ if h : t < T then ω ⟨t, h⟩ k else 0
    0 < (d : ℝ) * aggregatedNoiseVar Dcard q σ ∧
      (∀ t, 1 ≤ t → t ≤ T →
        ∫ ω, ‖noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω - 0‖ ^ 2 ∂P ≤
          max 2 (1 + (d : ℝ) * aggregatedNoiseVar Dcard q σ) *
            (2 * G ^ 2 / (lam ^ 2 * (t : ℝ)))) ∧
      (∀ t, 1 ≤ t → t ≤ T →
        ∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)) ∂P -
            (∑ k : Fin K, p k * L k 0) ≤
          max 2 (1 + (d : ℝ) * aggregatedNoiseVar Dcard q σ) *
            (lam * G ^ 2 / (lam ^ 2 * (t : ℝ)))) ∧
      (0 < ∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z 1 ω)) ∂P -
            ∑ k : Fin K, p k * L k 0 ∧
        utilityLowerBound lam lam G d 1 (aggregatedNoiseVar Dcard q σ) ≤
          fedUtility
            (∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z 1 ω)) ∂P)
            (∑ k : Fin K, p k * L k 0)) := by
  intro Ω P Dcard q p proj L gradL w₁ Z
  have hG : 0 < G := hC.trans_le hCG
  have hR : 0 ≤ G / lam := div_nonneg hG.le hlam.le
  let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (G / lam)
  have hDq_sum_pos : 0 < ∑ j : Fin K, Dcard j * q j := by
    have : ∑ j : Fin K, Dcard j * q j = (K : ℝ) * (1 / 2) := by simp [Dcard, q]
    rw [this]; positivity
  have hp : ∀ k : Fin K, 0 ≤ p k :=
    expectedBatchWeight_nonneg fun k ↦ by dsimp only [Dcard, q]; positivity
  have hsum : ∑ k : Fin K, p k = 1 := sum_expectedBatchWeight hDq_sum_pos.ne'
  have he₀ : ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]
  have hw₁_norm (ω : Ω) : ‖w₁ ω‖ = G / lam := by
    dsimp only [w₁]; rw [norm_smul, Real.norm_of_nonneg hR, he₀, mul_one]
  have hw₁_mem (ω : Ω) : w₁ ω ∈ W := by
    rw [Metric.mem_closedBall, dist_zero_right, hw₁_norm ω]
  have hnoise_pos : 0 < (d : ℝ) * aggregatedNoiseVar Dcard q σ := by
    refine mul_pos (Nat.cast_pos.mpr hd) ?_
    rw [aggregatedNoiseVar_def]
    refine div_pos (Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨⟨0, hK⟩, Finset.mem_univ _, sq_pos_of_pos (by
        have hk := hσ ⟨0, hK⟩; dsimp only [Dcard, q]; positivity)⟩) (sq_pos_of_pos hDq_sum_pos)
  have hquad := isStronglyConvexLoss_and_isSmoothLoss_quadratic (d := d) lam
  have hconv : ∀ k : Fin K, IsStronglyConvexOnLoss W lam (L k) (gradL k) :=
    fun _ w _ w' _ ↦ hquad.1 w (Set.mem_univ w) w' (Set.mem_univ w')
  have hsmooth : IsSmoothOnLoss W lam (fun w ↦ ∑ k : Fin K, p k * L k w)
      (fun w ↦ ∑ k : Fin K, p k • gradL k w) := by
    have hL_eq : (fun w ↦ ∑ k : Fin K, p k * L k w) = fun w ↦ (lam / 2) * ‖w‖ ^ 2 := by
      ext w; simp [L, ← Finset.sum_mul, hsum]
    have hg_eq : (fun w ↦ ∑ k : Fin K, p k • gradL k w) = fun w ↦ lam • w := by
      ext w; simp [gradL, ← Finset.sum_smul, hsum]
    rw [hL_eq, hg_eq]; exact fun w _ w' _ ↦ hquad.2 w (Set.mem_univ w) w' (Set.mem_univ w')
  have hg : ∀ k : Fin K, ∀ w ∈ W, ‖gradL k w‖ ≤ G := by
    intro _ w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    dsimp only [gradL]; rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact (mul_le_mul_of_nonneg_left hw hlam.le).trans_eq (mul_div_cancel₀ G hlam.ne')
  have hZ_law : ∀ t, 1 ≤ t → t < T →
      ∀ k : Fin K, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P := by
    intro t _ htT k
    have hmp1 := measurePreserving_eval (fun _ : Fin T ↦
      Measure.pi fun j : Fin K ↦ gaussianLDPMechanism (d := d) C (σ j) 0) ⟨t, htT⟩
    have hmp2 := measurePreserving_eval
      (fun j : Fin K ↦ gaussianLDPMechanism (d := d) C (σ j) 0) k
    have hfn : Z t k = (fun x : Fin K → EuclideanSpace ℝ (Fin d) ↦ x k) ∘
        (fun ω : Ω ↦ ω ⟨t, htT⟩) := by ext ω; simp [Z, htT]
    rw [hfn]; exact (hmp2.comp hmp1).hasLaw
  have hZ_ind : ∀ t, 1 ≤ t → t < T → iIndepFun (Z t) P := by
    intro t ht1 htT
    rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hZ_law t ht1 htT k).aemeasurable]
    have hmp := measurePreserving_eval (fun _ : Fin T ↦
      Measure.pi fun k : Fin K ↦ gaussianLDPMechanism (d := d) C (σ k) 0) ⟨t, htT⟩
    have hfun_eq : (fun ω k ↦ Z t k ω) = Function.eval ⟨t, htT⟩ := by
      funext ω k; simp [Z, htT]
    rw [hfun_eq, hmp.map_eq]
    congr 1; funext k; exact (hZ_law t ht1 htT k).map_eq.symm
  have hwZ_ind : ∀ t, 1 ≤ t → t < T →
      IndepFun (noisyFedSgdIterates proj G C lam p gradL w₁ Z t)
        (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) P := by
    intro t _ htT
    let S : Finset (Fin T) := Finset.univ.filter fun r : Fin T ↦ r.val < t
    let U : Finset (Fin T) := {⟨t, htT⟩}
    have hdisj : Disjoint S U := by rw [Finset.disjoint_singleton_right]; simp [S]
    have hpi : iIndepFun (fun (r : Fin T) (ω : Ω) ↦ ω r) P := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hind_SU := hpi.indepFun_finset S U hdisj fun r ↦ measurable_pi_apply r
    have hfactor : ∀ s ≤ t, ∃ F : (S → Fin K → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d), Measurable F ∧
        ∀ ω : Ω, noisyFedSgdIterates proj G C lam p gradL w₁ Z s ω = F (fun r : S ↦ ω r.1) := by
      intro s
      induction s with
      | zero => exact fun _ ↦ ⟨fun _ ↦ (G / lam) • EuclideanSpace.single ⟨0, hd⟩ 1,
          measurable_const, fun _ ↦ rfl⟩
      | succ n ih =>
        intro hn
        rcases eq_or_ne n 0 with rfl | hn0
        · exact ⟨fun _ ↦ (G / lam) • EuclideanSpace.single ⟨0, hd⟩ 1,
            measurable_const, fun _ ↦ by simp [noisyFedSgdIterates_one, w₁]⟩
        · obtain ⟨Fn, hFn_m, hFn_eq⟩ := ih (by omega)
          have hnT : n < T := by omega
          have hnS : ⟨n, hnT⟩ ∈ S := by simp [S]; omega
          let idxS : S := ⟨⟨n, hnT⟩, hnS⟩
          let F' : (S → Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
            fun x ↦ proj (Fn x - adaptiveLearningRate G C lam n •
              ∑ k : Fin K, p k • (clipGradient C (gradL k (Fn x)) + x idxS k))
          have hsum_m : Measurable (fun x : S → Fin K → EuclideanSpace ℝ (Fin d) ↦
              ∑ k : Fin K, p k • (clipGradient C (gradL k (Fn x)) + x idxS k)) :=
            Finset.measurable_sum Finset.univ fun k _ ↦
              ((((measurable_clipGradient C).comp (measurable_const_smul lam)).comp hFn_m).add
                ((measurable_pi_apply k).comp (measurable_pi_apply idxS))).const_smul (p k)
          have hF'_m : Measurable F' :=
            (measurable_projClosedBall (G / lam)).comp
              (hFn_m.sub (hsum_m.const_smul (adaptiveLearningRate G C lam n)))
          refine ⟨F', hF'_m, fun ω ↦ ?_⟩
          rw [noisyFedSgdIterates_succ _ _ _ _ _ _ _ _ (by omega : 1 ≤ n)]
          simp [F', idxS, hFn_eq ω, noisyFedSgdStep_def, Z, hnT]
    obtain ⟨Ft, hFt_m, hFt_eq⟩ := hfactor t le_rfl
    let idxU : U := ⟨⟨t, htT⟩, Finset.mem_singleton_self _⟩
    let Gz : (U → Fin K → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∑ k : Fin K, p k • y idxU k
    have hGz_m : Measurable Gz :=
      Finset.measurable_sum Finset.univ fun k _ ↦ by fun_prop
    rw [show noisyFedSgdIterates proj G C lam p gradL w₁ Z t = Ft ∘ fun ω (r : S) ↦ ω r.1 from
        funext hFt_eq,
      show (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) = Gz ∘ fun ω (r : U) ↦ ω r.1 by
        ext ω; simp [Gz, idxU, Z, htT]]
    exact hind_SU.comp hFt_m hGz_m
  have hmse := expected_mse_noisyFedSgd_le hT hC hCG hlam hp hsum
    (Metric.mem_closedBall_self hR) (projClosedBall_mem_closedBall hR)
    (norm_projClosedBall_le hR) (measurable_projClosedBall (G / lam))
    hw₁_mem aestronglyMeasurable_const
    (fun _ ↦ measurable_const_smul lam) hconv (fun _ ↦ smul_zero lam) hg hZ_ind hZ_law hwZ_ind
  have hexcess := expected_excessLoss_noisyFedSgd_le hT hC hCG hlam hlam.le hp hsum
    (Metric.mem_closedBall_self hR) (projClosedBall_mem_closedBall hR)
    (norm_projClosedBall_le hR) (measurable_projClosedBall (G / lam))
    hw₁_mem aestronglyMeasurable_const
    (fun _ ↦ (continuous_const.mul (continuous_norm.pow 2)).measurable)
    (fun _ ↦ measurable_const_smul lam) hconv hsmooth (fun _ ↦ smul_zero lam) hg hZ_ind hZ_law
    hwZ_ind
  have hpos1 : 0 < ∫ ω, (∑ k : Fin K, p k *
      L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z 1 ω)) ∂P -
      ∑ k : Fin K, p k * L k 0 := by
    have hval : (fun ω ↦ ∑ k : Fin K, p k *
        L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z 1 ω)) =
        fun _ ↦ (lam / 2) * (G / lam) ^ 2 := by
      ext ω; simp [noisyFedSgdIterates_one, L, hw₁_norm ω, ← Finset.sum_mul, hsum]
    rw [hval, integral_const, probReal_univ, one_smul]
    simp only [L, norm_zero, sq, mul_zero, Finset.sum_const_zero, sub_zero]
    positivity
  have hutil1 := utilityLowerBound_le_fedUtility_noisyFedSgd (T := 1) (σ := σ)
    zero_lt_one hC hCG hlam hlam hp hsum (Metric.mem_closedBall_self hR)
    (projClosedBall_mem_closedBall hR) (norm_projClosedBall_le hR)
    (measurable_projClosedBall (G / lam)) hw₁_mem aestronglyMeasurable_const
    (fun _ ↦ (continuous_const.mul (continuous_norm.pow 2)).measurable)
    (fun _ ↦ measurable_const_smul lam) hconv hsmooth (fun _ ↦ smul_zero lam) hg
    (fun _ h1 h2 ↦ by omega) (fun _ h1 h2 ↦ by omega) (fun _ h1 h2 ↦ by omega) hpos1
  rw [sum_expectedBatchWeight_sq_mul_eq_aggregatedNoiseVar] at hmse hexcess hutil1
  exact ⟨hnoise_pos, hmse, hexcess, hpos1, hutil1⟩

end NonVacuityWitness

end Papers.arxiv_2102_04737

end
