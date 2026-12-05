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

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# System Model for Federated SGD with Local Differential Privacy

This module formalizes the system model of Section 2 (`\label{sec:format}`) and the gradient
clipping sensitivity analysis from Appendix A (`\label{app:Theorem1proof}`) of Kim, Günlü, and
Schaefer, *Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility,
and Communication* (`arXiv:2102.04737v1`):

1. **Local and global empirical loss and gradients** (`\label{ssec:FedSGD}`, equations (1), (4),
   and (5)): per-user empirical loss `localLoss`, per-user empirical gradient `localGrad`, exact
   Fréchet gradient linearity `gradient_localLoss_eq_localGrad`, sample-size aggregation weights
   `userSampleWeight`, and weighted-sum decompositions of global loss and global gradient across
   pairwise disjoint user sample sets (`localLoss_biUnion_eq_sum_userSampleWeight_mul`,
   `localGrad_biUnion_eq_sum_userSampleWeight_smul`,
   `gradient_localLoss_biUnion_eq_sum_userSampleWeight_smul`).
2. **Gradient clipping, inner-product scaling, and query sensitivity** (equation (2) and
   Appendix A lines 257–260, 375): clipping divisor `clipDivisor`, clipped gradient `clipGradient`,
   exact norm identity `norm_clipGradient_eq_min`, norm bound `norm_clipGradient_le`, inner-product
   lower bound `mul_inner_le_inner_clipGradient`, and pairwise query sensitivity bound
   `norm_clipGradient_sub_clipGradient_le` ($\|\bar{\mathbf{g}}_1 - \bar{\mathbf{g}}_2\| \le 2C$)
   with antipodal attainment `norm_clipGradient_sub_clipGradient_neg_eq` ($= 2C$).
3. **FedSGD updates and Gaussian local differential privacy** (equations (3) and (6)): noiseless
   and noisy FedSGD weight updates `fedSgdStep` and `noisyFedSgdStep`, equivalence between
   unclipped federated SGD and centralized SGD `fedSgdStep_localGrad_eq_centralized`, measure-valued
   $(\varepsilon_k, \delta_k)$-local differential privacy `IsLocalDP`, and the isotropic
   multivariate Gaussian LDP mechanism `gaussianLDPMechanism`.

## Main declarations

- `Papers.«arxiv-2102.04737».localLoss`, `Papers.«arxiv-2102.04737».localGrad`,
  `Papers.«arxiv-2102.04737».gradient_localLoss_eq_localGrad`,
  `Papers.«arxiv-2102.04737».userSampleWeight`,
  `Papers.«arxiv-2102.04737».localLoss_biUnion_eq_sum_userSampleWeight_mul`,
  `Papers.«arxiv-2102.04737».localGrad_biUnion_eq_sum_userSampleWeight_smul`:
  local and global empirical losses and gradients (equations (1), (4), (5)).
- `Papers.«arxiv-2102.04737».clipDivisor`, `Papers.«arxiv-2102.04737».clipGradient`,
  `Papers.«arxiv-2102.04737».norm_clipGradient_eq_min`,
  `Papers.«arxiv-2102.04737».norm_clipGradient_le`,
  `Papers.«arxiv-2102.04737».mul_inner_le_inner_clipGradient`,
  `Papers.«arxiv-2102.04737».norm_clipGradient_sub_clipGradient_le`,
  `Papers.«arxiv-2102.04737».norm_clipGradient_sub_clipGradient_neg_eq`:
  gradient clipping, directional contraction bound, and $2C$ query sensitivity (equation (2) and
  Appendix A).
- `Papers.«arxiv-2102.04737».fedSgdStep`, `Papers.«arxiv-2102.04737».noisyGradient`,
  `Papers.«arxiv-2102.04737».noisyFedSgdStep`,
  `Papers.«arxiv-2102.04737».fedSgdStep_localGrad_eq_centralized`,
  `Papers.«arxiv-2102.04737».IsLocalDP`, `Papers.«arxiv-2102.04737».gaussianLDPMechanism`:
  FedSGD weight updates and Gaussian LDP mechanism (equations (3) and (6)).

## Source correspondence

- `FL_LDP_ICASSP_latest_v11_LongerWebsiteversion.tex`:
  - Section 2.1 (`\label{ssec:FedSGD}`, lines 79–112):
    - Equation (1) (`\label{def_local_loss}`, line 84): `localLoss`
    - Unnumbered local gradient formula (line 89): `localGrad`, `gradient_localLoss_eq_localGrad`
    - Equation (2) (line 94): `clipDivisor`, `clipGradient`
    - Equation (3) (`\label{eq_SGD}`, line 98): `fedSgdStep`
    - Equations (4)–(5) and centralized equivalence (lines 103–112): `userSampleWeight`,
      `localLoss_biUnion_eq_sum_userSampleWeight_mul`,
      `localGrad_biUnion_eq_sum_userSampleWeight_smul`,
      `gradient_localLoss_biUnion_eq_sum_userSampleWeight_smul`,
      `fedSgdStep_localGrad_eq_centralized`
  - Section 2.2 (lines 113–121):
    - Equation (6) (lines 116–117): `IsLocalDP`, `isLocalDP_iff_forall_measurableSet`
    - Gaussian LDP mechanism and noisy weight update (lines 119–120): `noisyGradient`,
      `noisyFedSgdStep`, `gaussianLDPMechanism`, `map_add_left_gaussianLDPMechanism_zero`
  - Appendix A (`\label{app:Theorem1proof}`, lines 257–260 and 375):
    - Query sensitivity $\le 2C$: `norm_clipGradient_sub_clipGradient_le`,
      `norm_clipGradient_sub_clipGradient_neg_eq`
    - Clipped gradient inner-product lower bound: `mul_inner_le_inner_clipGradient`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_04737

/-! ### Section 2.1: Local and Global Empirical Loss and Gradients -/

section EmpiricalLossAndGradient

variable {d : ℕ} {X : Type*}

/-- Local (per-user) empirical loss $\mathcal{L}_k(\mathbf{w}, \mathcal{J}_k) =
\frac{1}{|\mathcal{J}_k|} \sum_{x \in \mathcal{J}_k} \ell(\mathbf{w}, x)$ for weight vector
$\mathbf{w} \in \mathbb{R}^d$ and sampled dataset $\mathcal{J}_k$. -/
def localLoss (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) : ℝ :=
  (J.card : ℝ)⁻¹ * ∑ x ∈ J, ℓ w x

/-- Unfolding lemma for `localLoss`. -/
lemma localLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) :
    localLoss ℓ w J = (J.card : ℝ)⁻¹ * ∑ x ∈ J, ℓ w x := rfl

/-- Evaluation formula for `localLoss`. -/
@[grind =]
lemma localLoss_apply (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) :
    localLoss ℓ w J = (J.card : ℝ)⁻¹ * ∑ x ∈ J, ℓ w x := rfl

/-- The local empirical loss over an empty sample set is zero. -/
@[simp]
lemma localLoss_empty (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    localLoss ℓ w ∅ = 0 := by
  simp [localLoss]

/-- The local empirical loss over a singleton sample set `{x}` equals `ℓ w x`. -/
@[simp]
lemma localLoss_singleton (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (x : X) :
    localLoss ℓ w {x} = ℓ w x := by
  simp [localLoss]

/-- Unnormalized sum identity $|\mathcal{J}_k| \mathcal{L}_k(\mathbf{w}, \mathcal{J}_k) =
\sum_{x \in \mathcal{J}_k} \ell(\mathbf{w}, x)$ for a nonempty finite sample set. -/
lemma card_mul_localLoss (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {J : Finset X} (hJ : J.Nonempty) :
    (J.card : ℝ) * localLoss ℓ w J = ∑ x ∈ J, ℓ w x := by
  have hcard : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.card_ne_zero
  rw [localLoss_def, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Local empirical gradient $\mathbf{g}_k(\mathbf{w}, \mathcal{J}_k) =
\frac{1}{|\mathcal{J}_k|} \sum_{x \in \mathcal{J}_k} \nabla_{\mathbf{w}} \ell(\mathbf{w}, x)$
over a finite sampled dataset $\mathcal{J}_k$. -/
def localGrad (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) : EuclideanSpace ℝ (Fin d) :=
  (J.card : ℝ)⁻¹ • ∑ x ∈ J, gradℓ w x

/-- Unfolding lemma for `localGrad`. -/
lemma localGrad_def (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) :
    localGrad gradℓ w J = (J.card : ℝ)⁻¹ • ∑ x ∈ J, gradℓ w x := rfl

/-- Evaluation formula for `localGrad`. -/
@[grind =]
lemma localGrad_apply (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X) :
    localGrad gradℓ w J = (J.card : ℝ)⁻¹ • ∑ x ∈ J, gradℓ w x := rfl

/-- The local empirical gradient over an empty sample set is zero. -/
@[simp]
lemma localGrad_empty (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    localGrad gradℓ w ∅ = 0 := by
  simp [localGrad]

/-- The local empirical gradient over a singleton sample set `{x}` equals `gradℓ w x`. -/
@[simp]
lemma localGrad_singleton
    (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (x : X) :
    localGrad gradℓ w {x} = gradℓ w x := by
  simp [localGrad]

/-- Unnormalized sum identity $|\mathcal{J}_k| \mathbf{g}_k(\mathbf{w}, \mathcal{J}_k) =
\sum_{x \in \mathcal{J}_k} \nabla_{\mathbf{w}} \ell(\mathbf{w}, x)$ for a nonempty finite sample
set. -/
lemma card_smul_localGrad (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) {J : Finset X} (hJ : J.Nonempty) :
    (J.card : ℝ) • localGrad gradℓ w J = ∑ x ∈ J, gradℓ w x := by
  have hcard : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.card_ne_zero
  rw [localGrad_def, smul_smul, mul_inv_cancel₀ hcard, one_smul]

/-- **Local gradient identity**: when each sample loss $\mathbf{w}' \mapsto \ell(\mathbf{w}', x)$
($x \in \mathcal{J}_k$) is Fréchet-differentiable at $\mathbf{w}$, the gradient
$\nabla_{\mathbf{w}} \mathcal{L}_k(\mathbf{w}, \mathcal{J}_k)$ of the local loss equals the
empirical average $\frac{1}{|\mathcal{J}_k|} \sum_{x \in \mathcal{J}_k}
\nabla_{\mathbf{w}} \ell(\mathbf{w}, x)$ of the sample gradients. -/
theorem gradient_localLoss_eq_localGrad (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (J : Finset X)
    (hdiff : ∀ x ∈ J, DifferentiableAt ℝ (fun w' ↦ ℓ w' x) w) :
    gradient (fun w' ↦ localLoss ℓ w' J) w =
      localGrad (fun w' x ↦ gradient (fun u ↦ ℓ u x) w') w J := by
  have hsum : HasFDerivAt (fun w' ↦ ∑ x ∈ J, ℓ w' x)
      (∑ x ∈ J, fderiv ℝ (fun w' ↦ ℓ w' x) w) w :=
    HasFDerivAt.fun_sum fun x hx ↦ (hdiff x hx).hasFDerivAt
  have hloss : HasFDerivAt (fun w' ↦ localLoss ℓ w' J)
      ((J.card : ℝ)⁻¹ • ∑ x ∈ J, fderiv ℝ (fun w' ↦ ℓ w' x) w) w := by
    simpa [localLoss_def] using hsum.const_mul (J.card : ℝ)⁻¹
  rw [gradient, hloss.fderiv, map_smul, map_sum, localGrad_def]
  rfl

/-- User $k$'s sample-size aggregation weight
$\frac{|\mathcal{J}_k|}{\sum_{j=1}^K |\mathcal{J}_j|}$ across $K$ users. -/
def userSampleWeight {K : ℕ} (J : Fin K → Finset X) (k : Fin K) : ℝ :=
  ((J k).card : ℝ) / ∑ j : Fin K, ((J j).card : ℝ)

/-- Unfolding lemma for `userSampleWeight`. -/
lemma userSampleWeight_def {K : ℕ} (J : Fin K → Finset X) (k : Fin K) :
    userSampleWeight J k = ((J k).card : ℝ) / ∑ j : Fin K, ((J j).card : ℝ) := rfl

/-- Nonnegativity of `userSampleWeight`. -/
lemma userSampleWeight_nonneg {K : ℕ} (J : Fin K → Finset X) (k : Fin K) :
    0 ≤ userSampleWeight J k :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The user sample weights sum to $1$ whenever at least one user has a nonempty sampled dataset. -/
lemma sum_userSampleWeight {K : ℕ} {J : Fin K → Finset X}
    (hne : ∃ k : Fin K, (J k).Nonempty) :
    ∑ k : Fin K, userSampleWeight J k = 1 := by
  rcases hne with ⟨k₀, hk₀⟩
  have hpos : (0 : ℝ) < ∑ j : Fin K, ((J j).card : ℝ) :=
    Finset.sum_pos' (fun j _ ↦ Nat.cast_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, Nat.cast_pos.mpr hk₀.card_pos⟩
  simp_rw [userSampleWeight_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- When the user sample sets $\{\mathcal{J}_k\}_{k=1}^K$ are pairwise disjoint,
`userSampleWeight J k` equals $\frac{|\mathcal{J}_k|}{|\bigcup_{j=1}^K \mathcal{J}_j|}$. -/
lemma userSampleWeight_eq_card_div_card_biUnion [DecidableEq X] {K : ℕ}
    {J : Fin K → Finset X}
    (hdisj : Pairwise fun j k ↦ Disjoint (J j) (J k)) (k : Fin K) :
    userSampleWeight J k =
      ((J k).card : ℝ) / ((Finset.biUnion Finset.univ J).card : ℝ) := by
  have hcard : (Finset.biUnion Finset.univ J).card = ∑ j : Fin K, (J j).card :=
    Finset.card_biUnion fun j _ l _ hjl ↦ hdisj hjl
  rw [userSampleWeight_def, hcard, Nat.cast_sum]

/-- **Global loss decomposition**: for pairwise disjoint user sample sets
$\{\mathcal{J}_k\}_{k=1}^K$ with union $\mathcal{J} = \bigcup_{k=1}^K \mathcal{J}_k$, the global
loss $\mathcal{L}(\mathbf{w}, \mathcal{J})$ equals the sample-size-weighted sum of the local losses
$\sum_{k=1}^K \frac{|\mathcal{J}_k|}{|\mathcal{J}|} \mathcal{L}_k(\mathbf{w}, \mathcal{J}_k)$. -/
theorem localLoss_biUnion_eq_sum_userSampleWeight_mul [DecidableEq X] {K : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ) (w : EuclideanSpace ℝ (Fin d))
    {J : Fin K → Finset X} (hdisj : Pairwise fun j k ↦ Disjoint (J j) (J k)) :
    localLoss ℓ w (Finset.biUnion Finset.univ J) =
      ∑ k : Fin K, userSampleWeight J k * localLoss ℓ w (J k) := by
  have hcard : ((Finset.biUnion Finset.univ J).card : ℝ) = ∑ j : Fin K, ((J j).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion fun j _ l _ hjl ↦ hdisj hjl)
  have hsum : ∑ x ∈ Finset.biUnion Finset.univ J, ℓ w x =
      ∑ k : Fin K, ∑ x ∈ J k, ℓ w x :=
    Finset.sum_biUnion fun j _ l _ hjl ↦ hdisj hjl
  rw [localLoss_def, hcard, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userSampleWeight_def, localLoss_def]
  by_cases hk : (J k).card = 0
  · simp [Finset.card_eq_zero.mp hk]
  · have hk' : ((J k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp [hk']

/-- **Global gradient decomposition**: for pairwise disjoint user sample sets
$\{\mathcal{J}_k\}_{k=1}^K$ with union $\mathcal{J} = \bigcup_{k=1}^K \mathcal{J}_k$, the global
empirical gradient $\mathbf{g}(\mathbf{w}, \mathcal{J})$ equals the sample-size-weighted average
$\sum_{k=1}^K \frac{|\mathcal{J}_k|}{|\mathcal{J}|} \mathbf{g}_k(\mathbf{w}, \mathcal{J}_k)$ of the
local gradients. -/
theorem localGrad_biUnion_eq_sum_userSampleWeight_smul [DecidableEq X] {K : ℕ}
    (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) {J : Fin K → Finset X}
    (hdisj : Pairwise fun j k ↦ Disjoint (J j) (J k)) :
    localGrad gradℓ w (Finset.biUnion Finset.univ J) =
      ∑ k : Fin K, userSampleWeight J k • localGrad gradℓ w (J k) := by
  have hcard : ((Finset.biUnion Finset.univ J).card : ℝ) = ∑ j : Fin K, ((J j).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion fun j _ l _ hjl ↦ hdisj hjl)
  have hsum : ∑ x ∈ Finset.biUnion Finset.univ J, gradℓ w x =
      ∑ k : Fin K, ∑ x ∈ J k, gradℓ w x :=
    Finset.sum_biUnion fun j _ l _ hjl ↦ hdisj hjl
  rw [localGrad_def, hcard, hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userSampleWeight_def, localGrad_def, smul_smul]
  by_cases hk : (J k).card = 0
  · simp [Finset.card_eq_zero.mp hk]
  · have hk' : ((J k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    congr 1
    field_simp [hk']

/-- **Fréchet gradient of the global loss**: for pairwise disjoint user sample sets
$\{\mathcal{J}_k\}_{k=1}^K$ and differentiable sample losses, the Fréchet gradient of the global
loss $\nabla_{\mathbf{w}} \mathcal{L}(\mathbf{w}, \bigcup_{k=1}^K \mathcal{J}_k)$ equals the
weighted average of the local gradients. -/
theorem gradient_localLoss_biUnion_eq_sum_userSampleWeight_smul [DecidableEq X] {K : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) → X → ℝ) (w : EuclideanSpace ℝ (Fin d))
    {J : Fin K → Finset X} (hdisj : Pairwise fun j k ↦ Disjoint (J j) (J k))
    (hdiff : ∀ k : Fin K, ∀ x ∈ J k, DifferentiableAt ℝ (fun w' ↦ ℓ w' x) w) :
    gradient (fun w' ↦ localLoss ℓ w' (Finset.biUnion Finset.univ J)) w =
      ∑ k : Fin K, userSampleWeight J k •
        localGrad (fun w' x ↦ gradient (fun u ↦ ℓ u x) w') w (J k) := by
  rw [gradient_localLoss_eq_localGrad ℓ w (Finset.biUnion Finset.univ J) (by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
    exact hdiff k x hxk)]
  exact localGrad_biUnion_eq_sum_userSampleWeight_smul _ w hdisj

end EmpiricalLossAndGradient

/-! ### Section 2.1 & Appendix A: Gradient Clipping and Query Sensitivity -/

section GradientClipping

variable {d : ℕ}

/-- Clipping divisor $\max(1, \|\mathbf{g}\| / C)$ for clipping threshold $C \in \mathbb{R}$. -/
def clipDivisor (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 1 (‖g‖ / C)

/-- Unfolding lemma for `clipDivisor`. -/
lemma clipDivisor_def (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipDivisor C g = max 1 (‖g‖ / C) := rfl

/-- Evaluation formula for `clipDivisor`. -/
@[grind =]
lemma clipDivisor_apply (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipDivisor C g = max 1 (‖g‖ / C) := rfl

/-- The clipping divisor is always at least $1$. -/
lemma one_le_clipDivisor (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    1 ≤ clipDivisor C g :=
  le_max_left 1 (‖g‖ / C)

/-- Strict positivity of `clipDivisor`. -/
lemma clipDivisor_pos (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    0 < clipDivisor C g :=
  zero_lt_one.trans_le (one_le_clipDivisor C g)

/-- The clipping divisor at zero equals $1$. -/
@[simp]
lemma clipDivisor_zero (C : ℝ) :
    clipDivisor C (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [clipDivisor]

/-- The clipping divisor is invariant under negation. -/
@[simp]
lemma clipDivisor_neg (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipDivisor C (-g) = clipDivisor C g := by
  simp [clipDivisor]

/-- Clipped gradient $\bar{\mathbf{g}} = \mathbf{g} / \max(1, \|\mathbf{g}\| / C)$ with clipping
threshold $C$. -/
def clipGradient (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (clipDivisor C g)⁻¹ • g

/-- Unfolding lemma for `clipGradient`. -/
lemma clipGradient_def (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipGradient C g = (clipDivisor C g)⁻¹ • g := rfl

/-- Evaluation formula for `clipGradient`. -/
@[grind =]
lemma clipGradient_apply (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipGradient C g = (clipDivisor C g)⁻¹ • g := rfl

/-- Clipping the zero vector yields zero. -/
@[simp]
lemma clipGradient_zero (C : ℝ) :
    clipGradient C (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [clipGradient]

/-- Gradient clipping commutes with negation. -/
@[simp]
lemma clipGradient_neg (C : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    clipGradient C (-g) = -clipGradient C g := by
  simp [clipGradient]

/-- When $C > 0$ and $\|\mathbf{g}\| \le C$, gradient clipping leaves $\mathbf{g}$ unchanged. -/
lemma clipGradient_of_norm_le {C : ℝ} (hC : 0 < C) {g : EuclideanSpace ℝ (Fin d)}
    (hg : ‖g‖ ≤ C) :
    clipGradient C g = g := by
  have hdiv : ‖g‖ / C ≤ 1 := (div_le_one hC).mpr hg
  rw [clipGradient_def, clipDivisor_def, max_eq_left hdiv, inv_one, one_smul]

/-- When $C > 0$ and $C \le \|\mathbf{g}\|$, $\mathrm{clipGradient}(C, \mathbf{g}) =
(C / \|\mathbf{g}\|) \mathbf{g}$. -/
lemma clipGradient_of_le_norm {C : ℝ} (hC : 0 < C) {g : EuclideanSpace ℝ (Fin d)}
    (hg : C ≤ ‖g‖) :
    clipGradient C g = (C / ‖g‖) • g := by
  have hdiv : 1 ≤ ‖g‖ / C := (one_le_div hC).mpr hg
  rw [clipGradient_def, clipDivisor_def, max_eq_right hdiv, inv_div]

/-- For $C > 0$, the Euclidean norm of the clipped gradient equals $\min(\|\mathbf{g}\|, C)$. -/
theorem norm_clipGradient_eq_min {C : ℝ} (hC : 0 < C) (g : EuclideanSpace ℝ (Fin d)) :
    ‖clipGradient C g‖ = min ‖g‖ C := by
  rcases le_total ‖g‖ C with hg | hg
  · rw [clipGradient_of_norm_le hC hg, min_eq_left hg]
  · have hgn : 0 < ‖g‖ := hC.trans_le hg
    rw [clipGradient_of_le_norm hC hg, norm_smul, Real.norm_of_nonneg (div_nonneg hC.le hgn.le),
      div_mul_cancel₀ C hgn.ne', min_eq_right hg]

/-- For $C > 0$, the clipped gradient has Euclidean norm at most $C$. -/
theorem norm_clipGradient_le {C : ℝ} (hC : 0 < C) (g : EuclideanSpace ℝ (Fin d)) :
    ‖clipGradient C g‖ ≤ C := by
  rw [norm_clipGradient_eq_min hC]
  exact min_le_right ‖g‖ C

/-- When $0 < C \le \|\mathbf{g}\|$, the clipped gradient has exact Euclidean norm $C$. -/
theorem norm_clipGradient_eq_of_le {C : ℝ} (hC : 0 < C) {g : EuclideanSpace ℝ (Fin d)}
    (hg : C ≤ ‖g‖) :
    ‖clipGradient C g‖ = C := by
  rw [norm_clipGradient_eq_min hC, min_eq_right hg]

/-- **Pairwise query sensitivity of clipped gradients** (Appendix A, lines 257–260): for any
clipping threshold $C > 0$ and any vectors $\mathbf{g}_1, \mathbf{g}_2 \in \mathbb{R}^d$,
$\|\mathrm{clipGradient}(C, \mathbf{g}_1) - \mathrm{clipGradient}(C, \mathbf{g}_2)\| \le 2C$. -/
theorem norm_clipGradient_sub_clipGradient_le {C : ℝ} (hC : 0 < C)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    ‖clipGradient C g₁ - clipGradient C g₂‖ ≤ 2 * C := by
  calc
    ‖clipGradient C g₁ - clipGradient C g₂‖
      ≤ ‖clipGradient C g₁‖ + ‖clipGradient C g₂‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (norm_clipGradient_le hC g₁) (norm_clipGradient_le hC g₂)
    _ = 2 * C := by ring

/-- **Antipodal attainment of the $2C$ query sensitivity** (Appendix A, lines 257–260): for any
vector $\mathbf{g} \in \mathbb{R}^d$ with $\|\mathbf{g}\| \ge C > 0$, the antipodal clipped
gradients $\bar{\mathbf{g}}_1 = \mathrm{clipGradient}(C, \mathbf{g})$ and
$\bar{\mathbf{g}}_2 = \mathrm{clipGradient}(C, -\mathbf{g}) = -\bar{\mathbf{g}}_1$ satisfy
$\|\bar{\mathbf{g}}_1 - \bar{\mathbf{g}}_2\| = 2C$. -/
theorem norm_clipGradient_sub_clipGradient_neg_eq {C : ℝ} (hC : 0 < C)
    {g : EuclideanSpace ℝ (Fin d)} (hg : C ≤ ‖g‖) :
    ‖clipGradient C g - clipGradient C (-g)‖ = 2 * C := by
  rw [clipGradient_neg, sub_neg_eq_add, ← two_smul ℝ (clipGradient C g), norm_smul,
    Real.norm_of_nonneg zero_le_two, norm_clipGradient_eq_of_le hC hg]

/-- When $0 < C \le G$ and $\|\mathbf{g}\| \le G$, the clipping scale factor
$(\max(1, \|\mathbf{g}\| / C))^{-1}$ is bounded below by $C / G$. -/
lemma div_le_inv_clipDivisor {C G : ℝ} (hC : 0 < C) (hCG : C ≤ G)
    {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ ≤ G) :
    C / G ≤ (clipDivisor C g)⁻¹ := by
  have hG : 0 < G := hC.trans_le hCG
  have hmax : clipDivisor C g ≤ G / C := by
    rw [clipDivisor_def]
    exact max_le ((one_le_div hC).mpr hCG) (div_le_div_of_nonneg_right hg hC.le)
  have hinv := inv_anti₀ (clipDivisor_pos C g) hmax
  rwa [inv_div] at hinv

/-- **Clipped gradient inner-product lower bound** (Appendix A, line 375): when $0 < C \le G$,
$\|\mathbf{g}\| \le G$, and $\langle \mathbf{u}, \mathbf{g} \rangle \ge 0$, clipping preserves the
direction of $\mathbf{g}$ with scale at least $C / G$, so
$\frac{C}{G} \langle \mathbf{u}, \mathbf{g} \rangle \le
\langle \mathbf{u}, \mathrm{clipGradient}(C, \mathbf{g}) \rangle$. -/
theorem mul_inner_le_inner_clipGradient {C G : ℝ} (hC : 0 < C) (hCG : C ≤ G)
    {u g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ ≤ G) (hug : 0 ≤ ⟪u, g⟫_ℝ) :
    (C / G) * ⟪u, g⟫_ℝ ≤ ⟪u, clipGradient C g⟫_ℝ := by
  rw [clipGradient_def, inner_smul_right]
  exact mul_le_mul_of_nonneg_right (div_le_inv_clipDivisor hC hCG hg) hug

end GradientClipping

/-! ### Section 2.1 & 2.2: FedSGD Weight Updates and Gaussian Local Differential Privacy -/

section FedSGDAndLDP

variable {K d : ℕ}

/-- One step of the FedSGD weight update (equation (3), `\label{eq_SGD}`):
$\mathbf{w}^{(t+1)} = \mathbf{w}^{(t)} - \eta_t \sum_{k=1}^K p_k \bar{\mathbf{g}}_k^{(t)}$. -/
def fedSgdStep (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar : Fin K → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - η • ∑ k : Fin K, p k • gBar k

/-- Unfolding lemma for `fedSgdStep`. -/
lemma fedSgdStep_def (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar : Fin K → EuclideanSpace ℝ (Fin d)) :
    fedSgdStep η p w gBar = w - η • ∑ k : Fin K, p k • gBar k := rfl

@[simp, grind =]
lemma fedSgdStep_apply (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar : Fin K → EuclideanSpace ℝ (Fin d)) :
    fedSgdStep η p w gBar = w - η • ∑ k : Fin K, p k • gBar k := rfl

/-- **Equivalence of unclipped FedSGD and centralized SGD** (Section 2.1, line 112): for pairwise
disjoint user sample sets $\{\mathcal{J}_k\}_{k=1}^K$, the unclipped federated weight update with
weights `userSampleWeight J` equals the centralized SGD step computed on the union dataset
$\bigcup_{k=1}^K \mathcal{J}_k$. -/
theorem fedSgdStep_localGrad_eq_centralized {X : Type*} [DecidableEq X]
    (gradℓ : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) {J : Fin K → Finset X}
    (hdisj : Pairwise fun j k ↦ Disjoint (J j) (J k)) :
    fedSgdStep η (userSampleWeight J) w (fun k ↦ localGrad gradℓ w (J k)) =
      w - η • localGrad gradℓ w (Finset.biUnion Finset.univ J) := by
  rw [fedSgdStep_def, localGrad_biUnion_eq_sum_userSampleWeight_smul gradℓ w hdisj]

/-- Noisy clipped gradient $\tilde{\mathbf{g}}_k^{(t)} = \bar{\mathbf{g}}_k^{(t)} + \mathbf{Z}_k$
(Section 2.2, line 119). -/
def noisyGradient (gBar z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gBar + z

/-- Unfolding lemma for `noisyGradient`. -/
lemma noisyGradient_def (gBar z : EuclideanSpace ℝ (Fin d)) :
    noisyGradient gBar z = gBar + z := rfl

@[simp, grind =]
lemma noisyGradient_apply (gBar z : EuclideanSpace ℝ (Fin d)) :
    noisyGradient gBar z = gBar + z := rfl

/-- Noisy FedSGD weight update (Section 2.2, line 120), obtained by replacing each user's clipped
gradient $\bar{\mathbf{g}}_k^{(t)}$ in equation (3) with the noisy gradient
$\tilde{\mathbf{g}}_k^{(t)} = \bar{\mathbf{g}}_k^{(t)} + \mathbf{Z}_k$. -/
def noisyFedSgdStep (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fedSgdStep η p w (fun k ↦ noisyGradient (gBar k) (z k))

/-- Unfolding lemma for `noisyFedSgdStep`. -/
lemma noisyFedSgdStep_def (η : ℝ) (p : Fin K → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    noisyFedSgdStep η p w gBar z =
      fedSgdStep η p w (fun k ↦ noisyGradient (gBar k) (z k)) := rfl

/-- Decomposition of the aggregated noisy gradient into the weighted clipped gradient plus the
aggregated noise $\mathbf{Z} = \sum_{k=1}^K p_k \mathbf{Z}_k$ (Appendix A, equations (24) and
lines 350–353). -/
lemma sum_smul_noisyGradient (p : Fin K → ℝ)
    (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, p k • noisyGradient (gBar k) (z k) =
      (∑ k : Fin K, p k • gBar k) + ∑ k : Fin K, p k • z k := by
  simp_rw [noisyGradient_def, smul_add, Finset.sum_add_distrib]

/-- Decomposition of `noisyFedSgdStep` into the noiseless clipped FedSGD step minus $\eta_t$ times
the aggregated noise vector. -/
lemma noisyFedSgdStep_eq_fedSgdStep_sub (η : ℝ) (p : Fin K → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (gBar z : Fin K → EuclideanSpace ℝ (Fin d)) :
    noisyFedSgdStep η p w gBar z =
      fedSgdStep η p w gBar - η • ∑ k : Fin K, p k • z k := by
  rw [noisyFedSgdStep_def, fedSgdStep_def, fedSgdStep_def, sum_smul_noisyGradient, smul_add,
    sub_sub]

/-- A randomized mechanism $\mathcal{M} : \mathcal{D} \to \mathrm{Measure}\,\Theta$ satisfies
$(\varepsilon_k, \delta_k)$-local differential privacy with respect to a neighboring dataset
relation $\mathrm{adj}$ (Section 2.2, equation (6)) if for all neighboring datasets $D \sim D'$,
$\mathcal{M}(D)$ and $\mathcal{M}(D')$ are $(\varepsilon_k, \delta_k)$-approximately
indistinguishable. -/
def IsLocalDP {D Θ : Type*} [MeasurableSpace Θ] (adj : D → D → Prop)
    (M : D → Measure Θ) (ε δ : ℝ) : Prop :=
  ∀ ⦃d₁ d₂ : D⦄, adj d₁ d₂ → InformationTheory.IsApproxIndistinguishable ε δ (M d₁) (M d₂)

/-- Unfolding lemma for `IsLocalDP`. -/
lemma isLocalDP_def {D Θ : Type*} [MeasurableSpace Θ] (adj : D → D → Prop)
    (M : D → Measure Θ) (ε δ : ℝ) :
    IsLocalDP adj M ε δ =
      (∀ ⦃d₁ d₂ : D⦄, adj d₁ d₂ →
        InformationTheory.IsApproxIndistinguishable ε δ (M d₁) (M d₂)) := rfl

@[simp, grind =]
lemma isLocalDP_iff {D Θ : Type*} [MeasurableSpace Θ] (adj : D → D → Prop)
    (M : D → Measure Θ) (ε δ : ℝ) :
    IsLocalDP adj M ε δ ↔
      ∀ ⦃d₁ d₂ : D⦄, adj d₁ d₂ →
        InformationTheory.IsApproxIndistinguishable ε δ (M d₁) (M d₂) := Iff.rfl

/-- Equivalence between `IsLocalDP` and the eventwise inequality
$\Pr[\mathcal{M}_D \in \mathcal{S}] \le e^{\varepsilon_k} \Pr[\mathcal{M}_{D'} \in \mathcal{S}] +
\delta_k$ of equation (6) when the neighboring relation $\mathrm{adj}$ is symmetric and all output
measures are finite. -/
theorem isLocalDP_iff_forall_measurableSet {D Θ : Type*} [MeasurableSpace Θ]
    (adj : D → D → Prop) [Std.Symm adj] (M : D → Measure Θ)
    [∀ x, IsFiniteMeasure (M x)] (ε δ : ℝ) :
    IsLocalDP adj M ε δ ↔
      ∀ ⦃d₁ d₂ : D⦄, adj d₁ d₂ → ∀ S : Set Θ, MeasurableSet S →
        (M d₁).real S ≤ Real.exp ε * (M d₂).real S + δ := by
  constructor
  · intro h d₁ d₂ hadj S hS
    exact ((h hadj).approxIndistinguishableReal hS).1
  · intro h d₁ d₂ hadj
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S hS
    exact ⟨h hadj S hS, h (symm hadj) S hS⟩

/-- Monotonicity of $(\varepsilon, \delta)$-local differential privacy in the privacy parameters. -/
theorem IsLocalDP.mono {D Θ : Type*} [MeasurableSpace Θ] {adj : D → D → Prop}
    {M : D → Measure Θ} {ε₁ ε₂ δ₁ δ₂ : ℝ} (h : IsLocalDP adj M ε₁ δ₁)
    (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsLocalDP adj M ε₂ δ₂ :=
  fun _ _ hadj ↦ (h hadj).mono hε hδ

/-- User $k$'s Gaussian LDP mechanism on $\mathbb{R}^d$ (Section 2.2, line 119):
$\mathcal{M}_k(\bar{\mathbf{g}}) = \mathcal{N}(\bar{\mathbf{g}}, C^2 \sigma_k^2 \mathbf{I}_d)$,
represented by `ProbabilityTheory.multivariateGaussian gBar ((C ^ 2 * σ ^ 2) • 1)`. -/
def gaussianLDPMechanism (C σ : ℝ) (gBar : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian gBar ((C ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding lemma for `gaussianLDPMechanism`. -/
lemma gaussianLDPMechanism_def (C σ : ℝ) (gBar : EuclideanSpace ℝ (Fin d)) :
    gaussianLDPMechanism C σ gBar =
      multivariateGaussian gBar ((C ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp, grind =]
lemma gaussianLDPMechanism_apply (C σ : ℝ) (gBar : EuclideanSpace ℝ (Fin d)) :
    gaussianLDPMechanism C σ gBar =
      multivariateGaussian gBar ((C ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

private lemma posSemidef_gaussianLDPCov (C σ : ℝ) :
    (((C ^ 2 * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
  Matrix.PosSemidef.one.smul (mul_nonneg (sq_nonneg C) (sq_nonneg σ))

/-- `gaussianLDPMechanism C σ gBar` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isProbabilityMeasure_gaussianLDPMechanism (C σ : ℝ)
    (gBar : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianLDPMechanism C σ gBar) := by
  rw [gaussianLDPMechanism_def]
  infer_instance

/-- **Additive noise representation of the Gaussian LDP mechanism** (Section 2.2, line 119):
pushing forward the centered Gaussian noise $\mathbf{Z}_k \sim \mathcal{N}(\mathbf{0},
C^2 \sigma_k^2 \mathbf{I}_d)$ under $\mathbf{z} \mapsto \bar{\mathbf{g}}_k + \mathbf{z}$ yields
$\mathcal{M}_k(\bar{\mathbf{g}}_k) = \mathcal{N}(\bar{\mathbf{g}}_k, C^2 \sigma_k^2 \mathbf{I}_d)$.
-/
theorem map_add_left_gaussianLDPMechanism_zero (C σ : ℝ)
    (gBar : EuclideanSpace ℝ (Fin d)) :
    (gaussianLDPMechanism C σ 0).map (fun z ↦ noisyGradient gBar z) =
      gaussianLDPMechanism C σ gBar := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ noisyGradient gBar z) =
      fun z ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z + gBar := by
    ext z i
    simp [add_comm]
  rw [gaussianLDPMechanism_def, gaussianLDPMechanism_def, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian 0 (posSemidef_gaussianLDPCov C σ) 1 gBar]
  simp

end FedSGDAndLDP

end Papers.arxiv_2102_04737
