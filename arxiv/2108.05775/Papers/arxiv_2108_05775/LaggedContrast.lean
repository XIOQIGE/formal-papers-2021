module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2108_05775.HypoellipticModel
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Lagged Observability Assumption (H1) and Gaussian Contrast Construction

This module formalizes under standard Lean axioms the discrete lagged observability assumption
(H1) and the lagged Gaussian estimation contrast of Quentin Clairon and Adeline Samson, *Optimal
control for parameter estimation in partially observed hypoelliptic stochastic differential
equations* (`arXiv:2108.05775v1`, Assumption 1 in Section 2.3 and all of Section 3).

All core definitions and theorems are formulated over finite index types `ι` (state dimension $d$),
`κ` (rough Brownian dimension $d_U$), and `ο` (observation dimension $d_o$) on `EuclideanSpace ℝ ·`,
and specialized directly to block split-state spaces `Fin dV ⊕ Fin dU` and canonical smooth-block
observations $Y_t = V_t$.

## Main declarations

- **Assumption (H1) and rank/dimension characterizations**:
  `laggedObsDiffMat`, `laggedObsDiffMat_eq_seqLeftProdIcc`, `SatisfiesAssumptionH1Step`,
  `satisfiesAssumptionH1Step_iff_injective_transpose`, `satisfiesAssumptionH1Step_iff_rank_eq_card`,
  `SatisfiesAssumptionH1Step.card_le`, `SatisfiesAssumptionH1OnHorizon`, `smoothObsMat`,
  `satisfiesAssumptionH1Step_zero_iff`, `satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero`,
  `satisfiesAssumptionH1Step_smoothObsMat_one_iff`.
- **Lagged drift, noise gain, innovation, and covariance positive definiteness**:
  `laggedDriftTerm`, `laggedNoiseGain`, `laggedInnovation`, `laggedCovMat`,
  `laggedInnovation_eq_sum_noise`, `eulerMaruyamaRollout_laggedInnovation_eq_sum_noise`,
  `isSymm_laggedCovMat`, `posSemidef_laggedCovMat`, `posDef_laggedCovMat`,
  `det_laggedCovMat_pos`, `isUnit_laggedCovMat`,
  `overdeterminedObsCounterexample_rank_and_singular`.
- **Multivariate Gaussian law, Lebesgue density, independence, and contrast equivalence**:
  `laggedContrastStep`, `laggedContrast`, `hasLaw_sum_laggedNoiseGain`, `hasLaw_laggedInnovation`,
  `hasPDF_sum_laggedNoiseGain`, `pdf_sum_laggedNoiseGain_ae_eq`, `hasPDF_laggedInnovation`,
  `neg_two_mul_sum_log_multivariateGaussianPDFReal`,
  `neg_two_mul_log_prod_multivariateGaussianPDFReal`,
  `isMinOn_neg_sum_log_multivariateGaussianPDFReal_iff`,
  `isMinOn_neg_sum_log_pdf_iff_laggedContrast`,
  `iIndepFun_sum_laggedNoiseGain_of_singleStepSupport`,
  `hasLaw_pi_sum_laggedNoiseGain_of_singleStepSupport`.
- **Elliptic ($m_B = 0$) and $1$-step hypoelliptic ($m_B = 1$) simplifications**:
  `laggedInnovation_zero`, `laggedCovMat_zero`, `iIndepFun_sum_laggedNoiseGain_zero`,
  `hasLaw_laggedInnovation_zero`, `laggedNoiseGain_one_one_of_mul_eq_zero`,
  `iIndepFun_sum_laggedNoiseGain_one`, `laggedInnovation_one`, `laggedNoiseGain_one_zero`,
  `laggedNoiseGain_one_zero_rpow`, `laggedCovMat_one`, `hasLaw_laggedInnovation_one`,
  `paperDisplayedOneStepCov`, `paperDisplayedOneStepCov_fhn_neg`,
  `not_posSemidef_paperDisplayedOneStepCov_fhn`, `smul_oneStepCov_ne_laggedCovMat`.

## Source correspondence

Corresponds to `Manuscript.tex` (lines 300–442):
- Section 2.3, Assumption 1 (`Manuscript.tex`, lines 300–323 & 429–431): `laggedObsDiffMat`,
  `SatisfiesAssumptionH1Step`, `SatisfiesAssumptionH1OnHorizon`, `smoothObsMat`,
  `satisfiesAssumptionH1Step_iff_rank_eq_card`, `SatisfiesAssumptionH1Step.card_le`,
  `satisfiesAssumptionH1Step_zero_iff`, `satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero`.
- Section 3.1 (`Manuscript.tex`, lines 376–408, definitions of $X_{i:i+m_B+1}$ and $H^{m_B}$):
  `laggedDriftTerm`, `laggedNoiseGain`, `laggedInnovation`, `laggedCovMat`,
  `laggedInnovation_eq_sum_noise`, `posDef_laggedCovMat`, `hasLaw_sum_laggedNoiseGain`,
  `hasPDF_sum_laggedNoiseGain`, `neg_two_mul_sum_log_multivariateGaussianPDFReal`,
  `isMinOn_neg_sum_log_pdf_iff_laggedContrast`.
- Section 3.2 (`Manuscript.tex`, lines 410–441, simplified $H^{m_B}$ and Sections 3.2.1–3.2.2):
  `laggedContrastStep`, `laggedContrast`, `iIndepFun_sum_laggedNoiseGain_of_singleStepSupport`,
  `laggedInnovation_zero`, `laggedCovMat_zero`, `laggedInnovation_one`, `laggedCovMat_one`.

## Formalization Notes

1. **Row-rank vs. unrestricted full-rank ambiguity in Assumption 1 (H1) when $d_o > d_U$**
   (`arXiv:2108.05775v1`, Section 2.3, lines 302–308, and Section 3.1, lines 391–393): Assumption 1
   states that the $d_o \times d_U$ matrix
   $C (\prod_{l=1}^{m_B} \mathbf{A}_{\theta, i+l}) \Gamma_\sigma(z_i, t_i)$ is "full rank", and
   Section 3.1 deduces that $\Sigma_{i:i+m_B}$ is nonsingular. When $d_o > d_U$, full matrix rank
   $\mathrm{rank}(M) = \min(d_o, d_U) = d_U$ (full column rank) does not suffice: for a genuine
   hypoelliptic split SDE with $d_V = 2, d_U = 1, d_o = 2$ observing $Y_t = V_t$ at $m_B = 1$,
   `overdeterminedObsCounterexample_rank_and_singular` proves that `laggedObsDiffMat` has rank
   $1 = \min(2, 1)$ yet `laggedCovMat` has determinant $0$, fails `Matrix.PosDef`, and induces a
   Gaussian law singular with respect to Lebesgue measure. Full row rank
   ($\mathrm{rank}(M) = d_o$, requiring $d_o \le d_U$) is the sharp condition.
2. **Missing transpose and $\Delta$ vs. $\Delta^3$ scaling in the $1$-step hypoelliptic covariance**
   (`arXiv:2108.05775v1`, Section 3.2.2, line 439): the displayed formula writes
   $\Sigma_{i:i+1} = \Delta \, C A_\theta \Gamma_\sigma \Gamma_\sigma^\top A_\theta C^\top$,
   omitting the transpose on the second $A_\theta$ and writing $\Delta$ instead of $\Delta^3$.
   On the paper's FitzHugh–Nagumo parameters ($\varepsilon = 0.1, \gamma = 1.5, \sigma = 0.3,
   \Delta = 0.01, V = 0$), `paperDisplayedOneStepCov_fhn_neg` and
   `not_posSemidef_paperDisplayedOneStepCov_fhn` show that the literal expression evaluates to
   $-27 / 2000 < 0$ (not positive semidefinite), and `smul_oneStepCov_ne_laggedCovMat` proves
   that even with $A_\theta^\top$ restored, the $\Delta$ prefactor differs from the true covariance
   $\Delta^3 C A_\theta \Gamma_\sigma \Gamma_\sigma^\top A_\theta^\top C^\top$ (`laggedCovMat_one`)
   whenever $\Delta > 0$, $\Delta \neq 1$, and $C A_\theta \Gamma_\sigma \neq 0$.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2108_05775

/-! ### Private Linear-Algebraic and Probabilistic Helpers -/

section PrivateHelpers

private lemma ofLp_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply_rect {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix l m ℝ) (N : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  apply PiLp.ext; intro a
  rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_toEuclideanLin, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, S.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma surjective_toEuclideanLin_iff_mulVecLin {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    Function.Surjective M.toEuclideanLin ↔ Function.Surjective M.mulVecLin := by
  constructor
  · intro hsurj y; obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 y); refine ⟨x.ofLp, ?_⟩
    simpa [Matrix.mulVecLin_apply, ofLp_toEuclideanLin] using congrArg WithLp.ofLp hx
  · intro hsurj y; obtain ⟨x, hx⟩ := hsurj y.ofLp; refine ⟨WithLp.toLp 2 x, ?_⟩
    apply PiLp.ext; intro i
    simpa [Matrix.mulVecLin_apply, ofLp_toEuclideanLin] using congr_fun hx i

private lemma surjective_mulVecLin_iff_injective_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Function.Surjective M.mulVecLin ↔ Function.Injective Mᵀ.mulVecLin := by
  constructor
  · intro hsurj y₁ y₂ hy
    have hsub : Mᵀ *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hy
    obtain ⟨x, hx⟩ := hsurj (y₁ - y₂)
    have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
      calc
        (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = (y₁ - y₂) ⬝ᵥ (M *ᵥ x) := by rw [← Matrix.mulVecLin_apply, hx]
        _ = (Mᵀ *ᵥ (y₁ - y₂)) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hsub, zero_dotProduct]
    have hzero : y₁ - y₂ = 0 := by
      have hstar : star (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by simpa using hdot
      exact dotProduct_star_self_eq_zero.mp hstar
    exact sub_eq_zero.mp hzero
  · intro hinj
    have hPD : (M * Mᵀ).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        Matrix.PosDef.conjTranspose_mul_self Mᵀ hinj
    have hsurj_MM : Function.Surjective (M * Mᵀ).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hPD.mulVec_injective
    intro y; obtain ⟨w, hw⟩ := hsurj_MM y; refine ⟨Mᵀ *ᵥ w, ?_⟩
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hw

private lemma mul_transpose_self_ne_zero {m n : Type*} [Fintype n] {M : Matrix m n ℝ}
    (hM : M ≠ 0) : M * Mᵀ ≠ 0 := by
  intro hzero
  have hex : ∃ a b, M a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun a b ↦ hall a b)
  obtain ⟨a, b, hab⟩ := hex
  have haa : (M * Mᵀ) a a = 0 := by rw [hzero]; rfl
  rw [Matrix.mul_apply] at haa
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ M a j * Mᵀ j a := fun j _ ↦ by
    rw [Matrix.transpose_apply]; exact mul_self_nonneg (M a j)
  have hmem := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp haa b (Finset.mem_univ b)
  rw [Matrix.transpose_apply, mul_self_eq_zero] at hmem; exact hab hmem

end PrivateHelpers

/-! ### Section 1: Assumption 1 (H1), Full Row Rank, and Model Specializations -/

section AssumptionH1

/-- Lagged $(d_o \times d_U)$ observability-diffusion matrix
$C (\prod_{l=1}^{m_B} \mathbf{A}_{\theta, i+l}) \Gamma_{\sigma, i}$ at step `i` and lag
`mB`. -/
@[expose] def laggedObsDiffMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    Matrix ο κ ℝ :=
  C * seqLeftProd A_disc (i + 1) mB * Γ_i

/-- Definitional formula for `laggedObsDiffMat`. -/
theorem laggedObsDiffMat_def {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    laggedObsDiffMat C A_disc Γ_i i mB = C * seqLeftProd A_disc (i + 1) mB * Γ_i := rfl

/-- Zero-lag (`mB = 0`) simplification `laggedObsDiffMat C A_disc Γ_i i 0 = C * Γ_i`. -/
@[simp, grind =]
theorem laggedObsDiffMat_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i : ℕ) :
    laggedObsDiffMat C A_disc Γ_i i 0 = C * Γ_i := by
  simp [laggedObsDiffMat]

/-- Unit-lag (`mB = 1`) evaluation
`laggedObsDiffMat C A_disc Γ_i i 1 = C * A_disc (i + 1) * Γ_i`. -/
theorem laggedObsDiffMat_one {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i : ℕ) :
    laggedObsDiffMat C A_disc Γ_i i 1 = C * A_disc (i + 1) * Γ_i := by
  simp [laggedObsDiffMat]

/-- Expresses `laggedObsDiffMat` via the interval-indexed sequential left product
`seqLeftProdIcc A_disc (i + 1) (i + mB)`. -/
theorem laggedObsDiffMat_eq_seqLeftProdIcc {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    laggedObsDiffMat C A_disc Γ_i i mB = C * seqLeftProdIcc A_disc (i + 1) (i + mB) * Γ_i := by
  rcases mB with _ | m
  · simp [laggedObsDiffMat]
  · rw [laggedObsDiffMat, seqLeftProdIcc_of_le A_disc (by omega),
      show i + (m + 1) + 1 - (i + 1) = m + 1 by omega]

/-- Stepwise Assumption (H1) at step `i` and lag `mB`: full row rank (surjectivity onto the
observation space `EuclideanSpace ℝ ο`) of `laggedObsDiffMat C A_disc Γ_i i mB`. -/
@[expose] def SatisfiesAssumptionH1Step {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) : Prop :=
  Function.Surjective (laggedObsDiffMat C A_disc Γ_i i mB).toEuclideanLin

/-- Definitional characterization of `SatisfiesAssumptionH1Step`. -/
@[simp, grind =]
theorem satisfiesAssumptionH1Step_iff {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i mB ↔
      Function.Surjective (laggedObsDiffMat C A_disc Γ_i i mB).toEuclideanLin := Iff.rfl

/-- Equivalence between `SatisfiesAssumptionH1Step` and surjectivity of `mulVecLin`. -/
theorem satisfiesAssumptionH1Step_iff_surjective_mulVecLin {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i mB ↔
      Function.Surjective (laggedObsDiffMat C A_disc Γ_i i mB).mulVecLin :=
  surjective_toEuclideanLin_iff_mulVecLin _

/-- Equivalence between `SatisfiesAssumptionH1Step` and injectivity of the transpose linear map
`(laggedObsDiffMat C A_disc Γ_i i mB)ᵀ.mulVecLin`. -/
theorem satisfiesAssumptionH1Step_iff_injective_transpose {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i mB ↔
      Function.Injective (laggedObsDiffMat C A_disc Γ_i i mB)ᵀ.mulVecLin :=
  (satisfiesAssumptionH1Step_iff_surjective_mulVecLin C A_disc Γ_i i mB).trans
    (surjective_mulVecLin_iff_injective_transpose _)

/-- Equivalence between `SatisfiesAssumptionH1Step` and full row rank
`(laggedObsDiffMat C A_disc Γ_i i mB).rank = Fintype.card ο`. -/
theorem satisfiesAssumptionH1Step_iff_rank_eq_card {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i mB : ℕ) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i mB ↔
      (laggedObsDiffMat C A_disc Γ_i i mB).rank = Fintype.card ο := by
  rw [satisfiesAssumptionH1Step_iff_surjective_mulVecLin, ← LinearMap.range_eq_top,
    Submodule.eq_top_iff_finrank_eq, Matrix.rank, Module.finrank_pi]

/-- Necessary dimension inequality $d_o \le d_U$ (`Fintype.card ο ≤ Fintype.card κ`) implied by
`SatisfiesAssumptionH1Step`. -/
theorem SatisfiesAssumptionH1Step.card_le {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]
    {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {Γ_i : Matrix ι κ ℝ} {i mB : ℕ}
    (h : SatisfiesAssumptionH1Step C A_disc Γ_i i mB) :
    Fintype.card ο ≤ Fintype.card κ := by
  rw [← (satisfiesAssumptionH1Step_iff_rank_eq_card C A_disc Γ_i i mB).mp h]
  exact Matrix.rank_le_card_width _

/-- Uniform horizon-wide Assumption (H1) over all steps `1 ≤ i ≤ n - mB` and all discrete state
trajectories `z : ℕ → EuclideanSpace ℝ ι`. -/
@[expose] def SatisfiesAssumptionH1OnHorizon {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (Γ : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (t : ℕ → ℝ) (n mB : ℕ) : Prop :=
  ∀ (z : ℕ → EuclideanSpace ℝ ι) (i : ℕ), 1 ≤ i → i ≤ n - mB →
    SatisfiesAssumptionH1Step C (fun k ↦ discreteTransMat Δ (A (z k) (t k))) (Γ (z i) (t i)) i mB

/-- Definitional characterization of `SatisfiesAssumptionH1OnHorizon`. -/
@[simp, grind =]
theorem satisfiesAssumptionH1OnHorizon_iff {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (Γ : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ) (t : ℕ → ℝ) (n mB : ℕ) :
    SatisfiesAssumptionH1OnHorizon Δ C A Γ t n mB ↔
      ∀ (z : ℕ → EuclideanSpace ℝ ι) (i : ℕ), 1 ≤ i → i ≤ n - mB →
        SatisfiesAssumptionH1Step C (fun k ↦ discreteTransMat Δ (A (z k) (t k)))
          (Γ (z i) (t i)) i mB := Iff.rfl

/-- Specialization of `SatisfiesAssumptionH1OnHorizon` to `i ∈ Finset.Ico 1 (n - mB)`. -/
theorem SatisfiesAssumptionH1OnHorizon.step_of_mem_Ico {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ}
    {Γ : EuclideanSpace ℝ ι → ℝ → Matrix ι κ ℝ} {t : ℕ → ℝ} {n mB : ℕ}
    (hH1 : SatisfiesAssumptionH1OnHorizon Δ C A Γ t n mB)
    (z : ℕ → EuclideanSpace ℝ ι) {i : ℕ} (hi : i ∈ Finset.Ico 1 (n - mB)) :
    SatisfiesAssumptionH1Step C (fun k ↦ discreteTransMat Δ (A (z k) (t k)))
      (Γ (z i) (t i)) i mB := by
  rw [Finset.mem_Ico] at hi; exact hH1 z i hi.1 (le_of_lt hi.2)

/-- Elliptic (`mB = 0`) specialization of `SatisfiesAssumptionH1Step`: reduces to surjectivity of
`(C * Γ_i).toEuclideanLin`. -/
theorem satisfiesAssumptionH1Step_zero_iff {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ) (Γ_i : Matrix ι κ ℝ) (i : ℕ) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i 0 ↔
      Function.Surjective (C * Γ_i).toEuclideanLin := by
  simp [SatisfiesAssumptionH1Step]

/-- For a $1$-step hypoelliptic observation (`mB = 1` with `C * Γ_i = 0` and
`A_disc (i + 1) = discreteTransMat Δ A_next`), `laggedObsDiffMat` equals
`Δ • (C * A_next * Γ_i)`. -/
theorem laggedObsDiffMat_one_of_mul_eq_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_i : Matrix ι κ ℝ} {i : ℕ}
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next) (hCΓ : C * Γ_i = 0) :
    laggedObsDiffMat C A_disc Γ_i i 1 = Δ • (C * A_next * Γ_i) := by
  rw [laggedObsDiffMat_one, hA, discreteTransMat_apply, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, hCΓ, zero_add, Matrix.mul_smul, Matrix.smul_mul]

/-- For a $1$-step hypoelliptic observation (`mB = 1`, `C * Γ_i = 0`,
`A_disc (i + 1) = discreteTransMat Δ A_next`, `Δ ≠ 0`), `SatisfiesAssumptionH1Step` holds iff
`(C * A_next * Γ_i).toEuclideanLin` is surjective. -/
theorem satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_i : Matrix ι κ ℝ} {i : ℕ}
    (hΔ : Δ ≠ 0) (hA : A_disc (i + 1) = discreteTransMat Δ A_next) (hCΓ : C * Γ_i = 0) :
    SatisfiesAssumptionH1Step C A_disc Γ_i i 1 ↔
      Function.Surjective (C * A_next * Γ_i).toEuclideanLin := by
  rw [SatisfiesAssumptionH1Step, laggedObsDiffMat_one_of_mul_eq_zero hA hCΓ]
  constructor
  · intro hsurj y
    obtain ⟨x, hx⟩ := hsurj (Δ • y)
    refine ⟨x, ?_⟩
    have hx' : Δ • (C * A_next * Γ_i).toEuclideanLin x = Δ • y := by simpa [map_smul] using hx
    exact smul_right_injective _ hΔ hx'
  · intro hsurj y
    obtain ⟨x, hx⟩ := hsurj (Δ⁻¹ • y)
    refine ⟨x, ?_⟩
    apply PiLp.ext
    intro a
    have ha := congrArg (fun v ↦ v.ofLp a) hx
    rw [ofLp_toEuclideanLin, PiLp.smul_apply, smul_eq_mul] at ha
    change ((Δ • (C * A_next * Γ_i)).toEuclideanLin x).ofLp a = y.ofLp a
    rw [ofLp_toEuclideanLin, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ha,
      ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]

/-- Canonical smooth-block observation matrix $C = (I_{d_V}, 0_{d_V, d_U})$ projecting
$Z = (V, U) \in \mathbb{R}^{d_V + d_U}$ onto $Y = V \in \mathbb{R}^{d_V}$. -/
@[expose] def smoothObsMat {dV dU : ℕ} : Matrix (Fin dV) (Fin dV ⊕ Fin dU) ℝ :=
  Matrix.fromCols 1 0

/-- Definitional formula for `smoothObsMat`. -/
theorem smoothObsMat_def {dV dU : ℕ} :
    smoothObsMat (dV := dV) (dU := dU) = Matrix.fromCols 1 0 := rfl

/-- Applying `smoothObsMat.toEuclideanLin` extracts `smoothPart z`. -/
@[simp, grind =]
theorem toEuclideanLin_smoothObsMat {dV dU : ℕ} (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    (smoothObsMat (dV := dV) (dU := dU)).toEuclideanLin z = smoothPart z := by
  ext l; rw [ofLp_toEuclideanLin]
  simp [smoothObsMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Multiplying `smoothObsMat` against `splitDiffusionMat B z t` vanishes identically
($C \Gamma_\sigma(z, t) = 0$). -/
@[simp, grind =]
theorem smoothObsMat_mul_splitDiffusionMat {dV dU : ℕ}
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    (smoothObsMat (dV := dV) (dU := dU)) * splitDiffusionMat B z t = 0 := by
  ext l j
  simp only [smoothObsMat_def, splitDiffusionMat_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero]

/-- On `Fin dV ⊕ Fin dU`, `smoothObsMat * A_next * splitDiffusionMat B z t` extracts the
smooth-to-rough coupling block `(A_next.submatrix Sum.inl Sum.inr) * B z t`. -/
theorem smoothObsMat_mul_mul_splitDiffusionMat {dV dU : ℕ}
    (A_next : Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ)
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    (smoothObsMat (dV := dV) (dU := dU)) * A_next * splitDiffusionMat B z t =
      A_next.submatrix Sum.inl Sum.inr * B z t := by
  ext l j; rw [Matrix.mul_assoc]
  simp only [smoothObsMat_def, splitDiffusionMat_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.zero_apply, Matrix.submatrix_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]

/-- Split-state specialization of `SatisfiesAssumptionH1Step` at `mB = 1` for general observations
`C : Matrix (Fin dO) (Fin dV ⊕ Fin dU) ℝ` satisfying `C * splitDiffusionMat B z_i t_i = 0`. -/
theorem satisfiesAssumptionH1Step_split_one_iff {dV dU dO : ℕ} {Δ : ℝ}
    {C : Matrix (Fin dO) (Fin dV ⊕ Fin dU) ℝ}
    {A_disc : ℕ → Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {A_next : Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ}
    {z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t_i : ℝ} {i : ℕ}
    (hΔ : Δ ≠ 0) (hA : A_disc (i + 1) = discreteTransMat Δ A_next)
    (hCΓ : C * splitDiffusionMat B z_i t_i = 0) :
    SatisfiesAssumptionH1Step C A_disc (splitDiffusionMat B z_i t_i) i 1 ↔
      Function.Surjective (C * A_next * splitDiffusionMat B z_i t_i).toEuclideanLin :=
  satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero hΔ hA hCΓ

/-- Split-state specialization of `SatisfiesAssumptionH1Step` at `mB = 1` under smooth-block
observations $Y_t = V_t$ (`smoothObsMat`) and invertible rough diffusion `IsUnit (B z_i t_i)`:
equivalent to surjectivity of `A_next.submatrix Sum.inl Sum.inr`. -/
theorem satisfiesAssumptionH1Step_smoothObsMat_one_iff {dV dU : ℕ} {Δ : ℝ}
    {A_disc : ℕ → Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {A_next : Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ}
    {z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t_i : ℝ} {i : ℕ}
    (hΔ : Δ ≠ 0) (hA : A_disc (i + 1) = discreteTransMat Δ A_next)
    (hB : IsUnit (B z_i t_i)) :
    SatisfiesAssumptionH1Step smoothObsMat A_disc (splitDiffusionMat B z_i t_i) i 1 ↔
      Function.Surjective (A_next.submatrix Sum.inl Sum.inr).toEuclideanLin := by
  rw [satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero hΔ hA
    (smoothObsMat_mul_splitDiffusionMat B z_i t_i),
    smoothObsMat_mul_mul_splitDiffusionMat]
  obtain ⟨uB, huB⟩ := hB
  constructor
  · intro hsurj y; obtain ⟨x, hx⟩ := hsurj y
    refine ⟨(B z_i t_i).toEuclideanLin x, ?_⟩; rwa [← toEuclideanLin_mul_apply_rect]
  · intro hsurj y; obtain ⟨w, hw⟩ := hsurj y
    refine ⟨(↑uB⁻¹ : Matrix (Fin dU) (Fin dU) ℝ).toEuclideanLin w, ?_⟩
    rw [← toEuclideanLin_mul_apply_rect, Matrix.mul_assoc, ← huB, Units.mul_inv,
      Matrix.mul_one, hw]

end AssumptionH1

/-! ### Section 2: Lagged Drift `F`, Noise Gain `G`, Innovation `X`, and Covariance `Σ` -/

section LaggedQuantitiesAndCovariance

/-- Lagged drift contribution
$F_{i+r:i+m_B} = \Delta C (\prod_{l=r+1}^{m_B} \mathbf{A}_{\theta, i+l}) r_\theta(t_{i+r})$
in `EuclideanSpace ℝ ο`. -/
@[expose] noncomputable def laggedDriftTerm {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (i mB r : ℕ) : EuclideanSpace ℝ ο :=
  Δ • (C * seqLeftProd A_disc (i + r + 1) (mB - r)).toEuclideanLin (r_vec (i + r))

/-- Definitional formula for `laggedDriftTerm`. -/
theorem laggedDriftTerm_def {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (i mB r : ℕ) :
    laggedDriftTerm Δ C A_disc r_vec i mB r =
      Δ • (C * seqLeftProd A_disc (i + r + 1) (mB - r)).toEuclideanLin (r_vec (i + r)) := rfl

/-- Expresses `laggedDriftTerm` for `r ≤ mB` via `seqLeftProdIcc`. -/
theorem laggedDriftTerm_eq_seqLeftProdIcc {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) {i mB r : ℕ} (hr : r ≤ mB) :
    laggedDriftTerm Δ C A_disc r_vec i mB r =
      Δ • (C * seqLeftProdIcc A_disc (i + r + 1) (i + mB)).toEuclideanLin (r_vec (i + r)) := by
  rw [laggedDriftTerm, seqLeftProd_tail_eq_seqLeftProdIcc A_disc hr]

/-- Terminal summand (`r = mB`) evaluation of `laggedDriftTerm`. -/
theorem laggedDriftTerm_self {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (i mB : ℕ) :
    laggedDriftTerm Δ C A_disc r_vec i mB mB = Δ • C.toEuclideanLin (r_vec (i + mB)) := by
  simp [laggedDriftTerm]

/-- Lagged $(d_o \times d_U)$ noise gain matrix
$G_{i+r:i+m_B} = \sqrt{\Delta} C \left(\prod_{l=r+1}^{m_B} \mathbf{A}_{\theta, i+l}\right)
\Gamma_{\sigma, i+r}$. -/
@[expose] noncomputable def laggedNoiseGain {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB r : ℕ) : Matrix ο κ ℝ :=
  Real.sqrt Δ • (C * seqLeftProd A_disc (i + r + 1) (mB - r) * Γ_mat (i + r))

/-- Definitional formula for `laggedNoiseGain`. -/
theorem laggedNoiseGain_def {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB r : ℕ) :
    laggedNoiseGain Δ C A_disc Γ_mat i mB r =
      Real.sqrt Δ • (C * seqLeftProd A_disc (i + r + 1) (mB - r) * Γ_mat (i + r)) := rfl

/-- Leading (`r = 0`) noise gain equals `Real.sqrt Δ • laggedObsDiffMat C A_disc (Γ_mat i) i mB`. -/
@[simp, grind =]
theorem laggedNoiseGain_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    laggedNoiseGain Δ C A_disc Γ_mat i mB 0 =
      Real.sqrt Δ • laggedObsDiffMat C A_disc (Γ_mat i) i mB := by
  simp [laggedNoiseGain, laggedObsDiffMat]

/-- Terminal (`r = mB`) noise gain equals `Real.sqrt Δ • (C * Γ_mat (i + mB))`. -/
theorem laggedNoiseGain_self {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    laggedNoiseGain Δ C A_disc Γ_mat i mB mB = Real.sqrt Δ • (C * Γ_mat (i + mB)) := by
  simp [laggedNoiseGain]

/-- Expresses `laggedNoiseGain` for `r ≤ mB` via `seqLeftProdIcc`. -/
theorem laggedNoiseGain_eq_seqLeftProdIcc {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) {i mB r : ℕ} (hr : r ≤ mB) :
    laggedNoiseGain Δ C A_disc Γ_mat i mB r =
      Real.sqrt Δ • (C * seqLeftProdIcc A_disc (i + r + 1) (i + mB) * Γ_mat (i + r)) := by
  rw [laggedNoiseGain, seqLeftProd_tail_eq_seqLeftProdIcc A_disc hr]

/-- Lagged observation innovation vector
$X_{i:i+m_B+1} = Y_{i+m_B+1} - C \left(\prod_{r=0}^{m_B} \mathbf{A}_{\theta, i+r}\right) \tilde Z_i
- \sum_{r=0}^{m_B} F_{i+r:i+m_B}$ in `EuclideanSpace ℝ ο`. -/
@[expose] noncomputable def laggedInnovation {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Y : ℕ → EuclideanSpace ℝ ο)
    (Z : ℕ → EuclideanSpace ℝ ι) (i mB : ℕ) : EuclideanSpace ℝ ο :=
  Y (i + mB + 1) - (C * seqLeftProd A_disc i (mB + 1)).toEuclideanLin (Z i) -
    ∑ r ∈ Finset.range (mB + 1), laggedDriftTerm Δ C A_disc r_vec i mB r

/-- Definitional formula for `laggedInnovation`. -/
theorem laggedInnovation_def {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Y : ℕ → EuclideanSpace ℝ ο)
    (Z : ℕ → EuclideanSpace ℝ ι) (i mB : ℕ) :
    laggedInnovation Δ C A_disc r_vec Y Z i mB =
      Y (i + mB + 1) - (C * seqLeftProd A_disc i (mB + 1)).toEuclideanLin (Z i) -
        ∑ r ∈ Finset.range (mB + 1), laggedDriftTerm Δ C A_disc r_vec i mB r := rfl

/-- Lagged $(d_o \times d_o)$ innovation covariance matrix
$\Sigma_{i:i+m_B} = \sum_{r=0}^{m_B} G_{i+r:i+m_B} G_{i+r:i+m_B}^\top$. -/
@[expose] noncomputable def laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) : Matrix ο ο ℝ :=
  ∑ r ∈ Finset.range (mB + 1),
    laggedNoiseGain Δ C A_disc Γ_mat i mB r * (laggedNoiseGain Δ C A_disc Γ_mat i mB r)ᵀ

/-- Definitional formula for `laggedCovMat`. -/
theorem laggedCovMat_def {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    laggedCovMat Δ C A_disc Γ_mat i mB =
      ∑ r ∈ Finset.range (mB + 1),
        laggedNoiseGain Δ C A_disc Γ_mat i mB r *
          (laggedNoiseGain Δ C A_disc Γ_mat i mB r)ᵀ := rfl

/-- Moving-average noise representation of `laggedInnovation`: whenever `Z` satisfies the one-step
pseudo-linear state update and `Y (i + mB + 1) = C.toEuclideanLin (Z (i + mB + 1))`,
`laggedInnovation` equals $\sum_{r=0}^{m_B} G_{i+r:i+m_B} u_{i+r}$. -/
theorem laggedInnovation_eq_sum_noise {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Δ : ℝ} {C : Matrix ο ι ℝ}
    {A_disc : ℕ → Matrix ι ι ℝ} {r_vec : ℕ → EuclideanSpace ℝ ι}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {u : ℕ → EuclideanSpace ℝ κ}
    {Y : ℕ → EuclideanSpace ℝ ο} {Z : ℕ → EuclideanSpace ℝ ι} {i mB : ℕ}
    (hStep : ∀ k : ℕ, Z (k + 1) =
      (A_disc k).toEuclideanLin (Z k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k))
    (hY : Y (i + mB + 1) = C.toEuclideanLin (Z (i + mB + 1))) :
    laggedInnovation Δ C A_disc r_vec Y Z i mB =
      ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r)) := by
  rw [laggedInnovation, hY, lagged_pseudoLinear_expansion hStep i mB]
  simp only [map_add, map_sum, map_smul, ← toEuclideanLin_mul_apply_rect]
  have hdrift :
      (∑ r ∈ Finset.range (mB + 1),
        Δ • (C * seqLeftProd A_disc (i + r + 1) (mB - r)).toEuclideanLin (r_vec (i + r))) =
      ∑ r ∈ Finset.range (mB + 1), laggedDriftTerm Δ C A_disc r_vec i mB r := rfl
  have hnoise :
      (∑ r ∈ Finset.range (mB + 1),
        Real.sqrt Δ • (C * (seqLeftProd A_disc (i + r + 1) (mB - r) *
          Γ_mat (i + r))).toEuclideanLin (u (i + r))) =
      ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [laggedNoiseGain, Matrix.mul_assoc]
  rw [hdrift, hnoise]; abel

/-- Specialization of `laggedInnovation_eq_sum_noise` directly to `eulerMaruyamaRollout` on
`EuclideanSpace ℝ (Fin dV ⊕ Fin dU)` under `IsPseudoLinearDecomp f A r`. -/
theorem eulerMaruyamaRollout_laggedInnovation_eq_sum_noise {dV dU : ℕ} {ο : Type*} (Δ : ℝ)
    {f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {A : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ →
      Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} (hDecomp : IsPseudoLinearDecomp f A r)
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (C : Matrix ο (Fin dV ⊕ Fin dU) ℝ) (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
    (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) {Y : ℕ → EuclideanSpace ℝ ο} {i mB : ℕ}
    (hY : Y (i + mB + 1) = C.toEuclideanLin (eulerMaruyamaRollout Δ f B t u z₀ (i + mB + 1))) :
    let Z := eulerMaruyamaRollout Δ f B t u z₀
    let A_disc := fun k ↦ discreteTransMat Δ (A (Z k) (t k))
    let Γ_mat := fun k ↦ splitDiffusionMat B (Z k) (t k)
    laggedInnovation Δ C A_disc (fun k ↦ r (t k)) Y Z i mB =
      ∑ s ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB s).toEuclideanLin (u (i + s)) :=
  laggedInnovation_eq_sum_noise (eulerMaruyamaRollout_succ_eq_pseudoLinear Δ hDecomp B t u z₀) hY

/-- `laggedCovMat` is unconditionally symmetric (`Matrix.IsSymm`). -/
theorem isSymm_laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    (laggedCovMat Δ C A_disc Γ_mat i mB).IsSymm := by
  rw [Matrix.IsSymm, laggedCovMat, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `laggedCovMat` is unconditionally positive semidefinite (`Matrix.PosSemidef`). -/
theorem posSemidef_laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Finite ο]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    (laggedCovMat Δ C A_disc Γ_mat i mB).PosSemidef := by
  have _ := Fintype.ofFinite ο
  refine Matrix.posSemidef_sum _ fun r _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (laggedNoiseGain Δ C A_disc Γ_mat i mB r)

/-- Under `0 < Δ` and `SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB`, `laggedCovMat` is
strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Finite ο]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ}
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    (laggedCovMat Δ C A_disc Γ_mat i mB).PosDef := by
  have _ := Fintype.ofFinite ο
  rw [laggedCovMat, Finset.sum_range_succ']
  have hsqrt : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hinj_obs : Function.Injective (laggedObsDiffMat C A_disc (Γ_mat i) i mB)ᵀ.mulVec :=
    (satisfiesAssumptionH1Step_iff_injective_transpose C A_disc (Γ_mat i) i mB).mp hH1
  have hinj_G0 : Function.Injective (laggedNoiseGain Δ C A_disc Γ_mat i mB 0)ᵀ.mulVec := by
    intro x y hxy; apply hinj_obs
    have hsmul : Real.sqrt Δ • ((laggedObsDiffMat C A_disc (Γ_mat i) i mB)ᵀ *ᵥ x) =
        Real.sqrt Δ • ((laggedObsDiffMat C A_disc (Γ_mat i) i mB)ᵀ *ᵥ y) := by
      simpa only [laggedNoiseGain_zero, Matrix.transpose_smul, Matrix.smul_mulVec] using hxy
    exact smul_right_injective _ hsqrt hsmul
  have hPD0 :
      (laggedNoiseGain Δ C A_disc Γ_mat i mB 0 *
        (laggedNoiseGain Δ C A_disc Γ_mat i mB 0)ᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.PosDef.conjTranspose_mul_self (laggedNoiseGain Δ C A_disc Γ_mat i mB 0)ᵀ hinj_G0
  have hPSD_tail :
      (∑ k ∈ Finset.range mB,
        laggedNoiseGain Δ C A_disc Γ_mat i mB (k + 1) *
          (laggedNoiseGain Δ C A_disc Γ_mat i mB (k + 1))ᵀ).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (laggedNoiseGain Δ C A_disc Γ_mat i mB (k + 1))
  exact Matrix.PosDef.posSemidef_add hPSD_tail hPD0

/-- Under `0 < Δ` and `SatisfiesAssumptionH1Step`, `(laggedCovMat ...).det` is strictly positive. -/
theorem det_laggedCovMat_pos {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ}
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    0 < (laggedCovMat Δ C A_disc Γ_mat i mB).det :=
  (posDef_laggedCovMat hΔ hH1).det_pos

/-- Under `0 < Δ` and `SatisfiesAssumptionH1Step`, `laggedCovMat` is invertible (`IsUnit`). -/
theorem isUnit_laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ}
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    IsUnit (laggedCovMat Δ C A_disc Γ_mat i mB) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_laggedCovMat_pos hΔ hH1).ne')

/-! #### Overdetermined Observation Counterexample ($d_o = 2 > 1 = d_U$) -/

private def overdetDriftG (v : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u.ofLp 0, v.ofLp 0 + u.ofLp 0]

private def overdetDriftH (_ : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) := 0

private def overdetDiffB (_ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (_ : ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Drift matrix $A$ for the overdetermined $d_V = 2, d_U = 1, d_o = 2$ hypoelliptic
counterexample (`overdeterminedObsCounterexample_rank_and_singular`). -/
def overdetMatA : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0))
    (Matrix.of (fun _ _ ↦ 1)) 0 0

/-- Overdetermined-observation sharpness witness ($d_V = 2, d_U = 1, d_o = 2$, observing
$Y_t = V_t$ via `smoothObsMat` at lag $m_B = 1$ with $\Delta = 1$): on a genuine hypoelliptic split
SDE satisfying `IsHypoellipticSplitSDE` and `IsPseudoLinearDecomp` everywhere, the $2 \times 1$
matrix `laggedObsDiffMat` has full column rank `1 = min 2 1`, yet `SatisfiesAssumptionH1Step`
fails, `laggedCovMat` equals the all-ones $2 \times 2$ matrix with determinant `0` and `¬ PosDef`,
and the induced centered Gaussian law is mutually singular with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem overdeterminedObsCounterexample_rank_and_singular :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (B : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (A : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → ℝ →
        Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ),
      (∀ z t, IsHypoellipticSplitSDE (splitDrift g h) B z t) ∧
      IsPseudoLinearDecomp (splitDrift g h) A (fun _ ↦ 0) ∧
      (let A_disc : ℕ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
          fun _ ↦ discreteTransMat 1 overdetMatA
        let Γ_mat : ℕ → Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ :=
          fun k ↦ splitDiffusionMat B 0 (k : ℝ)
        (laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1).rank = min 2 1 ∧
        ¬ SatisfiesAssumptionH1Step smoothObsMat A_disc (Γ_mat 1) 1 1 ∧
        laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1 = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∧
        (laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1).det = 0 ∧
        ¬ (laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1).PosDef ∧
        ProbabilityTheory.multivariateGaussian 0
          (laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1) ⟂ₘ
            (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  let A_fn : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → ℝ →
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun _ _ ↦ overdetMatA
  have hDecomp :
      IsPseudoLinearDecomp (splitDrift overdetDriftG overdetDriftH) A_fn (fun _ ↦ 0) := by
    intro z t
    rw [add_zero]
    ext k
    rw [ofLp_toEuclideanLin, splitDrift_apply]
    rcases k with l | j
    · fin_cases l <;>
        simp [A_fn, overdetMatA, overdetDriftG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · fin_cases j
      simp [A_fn, overdetMatA, overdetDriftH, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hf_eq : ∀ z t, splitDrift overdetDriftG overdetDriftH z t =
      overdetMatA.toEuclideanLin z := fun z t ↦ by
    simpa [A_fn] using (hDecomp z t).symm
  have hHypo : ∀ z t,
      IsHypoellipticSplitSDE (splitDrift overdetDriftG overdetDriftH) overdetDiffB z t := by
    intro z t
    refine ⟨by omega, isUnit_one, 2, ?_⟩
    let F : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      fun x ↦ splitDrift overdetDriftG overdetDriftH x t
    let G0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      fun x ↦ splitDiffusionCol overdetDiffB 0 x t
    have hF_clm : F = overdetMatA.toEuclideanLin.toContinuousLinearMap := by
      ext x k; exact congrArg (fun v ↦ v.ofLp k) (hf_eq x t)
    have hG0_const : G0 = fun _ ↦ EuclideanSpace.single (Sum.inr 0) 1 := by
      ext x k
      rcases k with l | j
      · fin_cases l <;> simp [G0]
      · fin_cases j; simp [G0, overdetDiffB]
    let L : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      overdetMatA.toEuclideanLin.toContinuousLinearMap
    have hB1 : VectorField.lieBracket ℝ F G0 =
        fun _ ↦ -L (EuclideanSpace.single (Sum.inr 0) 1) := by
      ext x k
      rw [hF_clm, hG0_const, VectorField.lieBracket, fderiv_const_apply, L.fderiv]; simp
    have hB2 : VectorField.lieBracket ℝ F (VectorField.lieBracket ℝ F G0) =
        fun _ ↦ L (L (EuclideanSpace.single (Sum.inr 0) 1)) := by
      ext x k
      rw [hB1, hF_clm, VectorField.lieBracket, fderiv_const_apply, L.fderiv]; simp
    let v₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := G0 z
    let v₁ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := VectorField.lieBracket ℝ F G0 z
    let v₂ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      VectorField.lieBracket ℝ F (VectorField.lieBracket ℝ F G0) z
    have hv₀_mem : v₀ ∈ ProbabilityTheory.iteratedBracketSpanAt F
        (fun j x ↦ splitDiffusionCol overdetDiffB j x t) 2 z :=
      Submodule.subset_span ⟨G0, Or.inl (Or.inl ⟨0, rfl⟩), rfl⟩
    have hv₁_mem : v₁ ∈ ProbabilityTheory.iteratedBracketSpanAt F
        (fun j x ↦ splitDiffusionCol overdetDiffB j x t) 2 z :=
      Submodule.subset_span ⟨VectorField.lieBracket ℝ F G0,
        Or.inl (Or.inr ⟨G0, ⟨0, rfl⟩, Or.inr rfl⟩), rfl⟩
    have hv₂_mem : v₂ ∈ ProbabilityTheory.iteratedBracketSpanAt F
        (fun j x ↦ splitDiffusionCol overdetDiffB j x t) 2 z :=
      Submodule.subset_span ⟨VectorField.lieBracket ℝ F (VectorField.lieBracket ℝ F G0),
        Or.inr ⟨VectorField.lieBracket ℝ F G0, Or.inr ⟨G0, ⟨0, rfl⟩, Or.inr rfl⟩, Or.inr rfl⟩,
        rfl⟩
    rw [eq_top_iff]; intro w _
    have hw_decomp : w = (-w.ofLp (Sum.inl 0)) • v₁ +
        (w.ofLp (Sum.inl 1) - w.ofLp (Sum.inl 0)) • v₂ + w.ofLp (Sum.inr 0) • v₀ := by
      ext k
      have hv₀_val : v₀ = EuclideanSpace.single (Sum.inr 0) 1 := by simp [v₀, hG0_const]
      have hv₁_val : v₁ = -L (EuclideanSpace.single (Sum.inr 0) 1) := by simp [v₁, hB1]
      have hv₂_val : v₂ = L (L (EuclideanSpace.single (Sum.inr 0) 1)) := by simp [v₂, hB2]
      rw [hv₀_val, hv₁_val, hv₂_val]
      rcases k with l | j
      · fin_cases l <;>
          simp [L, overdetMatA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · fin_cases j; simp [L, overdetMatA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hw_decomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁_mem)
      (Submodule.smul_mem _ _ hv₂_mem)) (Submodule.smul_mem _ _ hv₀_mem)
  refine ⟨overdetDriftG, overdetDriftH, overdetDiffB, A_fn, hHypo, hDecomp, ?_⟩
  let A_disc : ℕ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    fun _ ↦ discreteTransMat 1 overdetMatA
  let Γ_mat : ℕ → Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ :=
    fun k ↦ splitDiffusionMat overdetDiffB 0 (k : ℝ)
  have hObsEq : laggedObsDiffMat (smoothObsMat (dV := 2) (dU := 1)) A_disc (Γ_mat 1) 1 1 =
      Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) := by
    have h1 := laggedObsDiffMat_one_of_mul_eq_zero (C := smoothObsMat (dV := 2) (dU := 1))
      (A_disc := A_disc) (A_next := overdetMatA) (Γ_i := Γ_mat 1) (i := 1) rfl
      (smoothObsMat_mul_splitDiffusionMat overdetDiffB 0 (1 : ℝ))
    have h2 : smoothObsMat * overdetMatA * Γ_mat 1 =
        overdetMatA.submatrix Sum.inl Sum.inr * overdetDiffB 0 (1 : ℝ) := by
      change smoothObsMat * overdetMatA * splitDiffusionMat overdetDiffB 0 (1 : ℝ) = _
      exact smoothObsMat_mul_mul_splitDiffusionMat overdetMatA overdetDiffB 0 (1 : ℝ)
    change laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1 = _
    rw [h1, one_smul, h2]
    ext l j; fin_cases l <;> fin_cases j <;>
      simp [overdetMatA, overdetDiffB, Matrix.mul_apply]
  have hRank : (laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1).rank = min 2 1 := by
    have hle : (laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1).rank ≤ 1 :=
      Matrix.rank_le_width _
    have hne : laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1 ≠ 0 := by
      rw [hObsEq]; intro h0
      have h00 : (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))) 0 0 = 0 := by rw [h0]; rfl
      norm_num at h00
    have hpos : 0 < (laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1).rank := by
      by_contra h0
      have hr0 : (laggedObsDiffMat smoothObsMat A_disc (Γ_mat 1) 1 1).rank = 0 := by omega
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
      apply hne; ext l j; fin_cases j
      have hv := congr_fun (LinearMap.congr_fun hr0 ![1]) l
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hv
    omega
  have hNotH1 : ¬ SatisfiesAssumptionH1Step smoothObsMat A_disc (Γ_mat 1) 1 1 := fun hH1 ↦ by
    have hcard := hH1.card_le; simp at hcard
  have hCovEq : laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1 =
      Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
    have hG0 : laggedNoiseGain 1 smoothObsMat A_disc Γ_mat 1 1 0 =
        Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) := by
      rw [laggedNoiseGain_zero, Real.sqrt_one, one_smul, hObsEq]
    have hG1 : laggedNoiseGain 1 smoothObsMat A_disc Γ_mat 1 1 1 = 0 := by
      rw [laggedNoiseGain_self, smoothObsMat_mul_splitDiffusionMat, smul_zero]
    rw [laggedCovMat, Finset.sum_range_succ, Finset.sum_range_one, hG0, hG1]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  have hDet : (laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1).det = 0 := by
    rw [hCovEq, Matrix.det_fin_two]; norm_num
  have hNotPD : ¬ (laggedCovMat 1 smoothObsMat A_disc Γ_mat 1 1).PosDef := fun hPD ↦ by
    linarith [hPD.det_pos, hDet]
  exact ⟨hRank, hNotH1, hCovEq, hDet, hNotPD,
    TauCeti.Probability.mutuallySingular_multivariateGaussian_volume hNotPD 0⟩

end LaggedQuantitiesAndCovariance

/-! ### Section 3: Multivariate Gaussian Law, Density, Independence, and Contrast `H^{m_B}` -/

section GaussianLawAndContrast

/-- Single-step quadratic-plus-log-determinant Gaussian contrast term
$X^\top \Sigma^{-1} X + \log |\Sigma|$. -/
@[expose] noncomputable def laggedContrastStep {ο : Type*} [Fintype ο] [DecidableEq ο]
    (X : EuclideanSpace ℝ ο) (covMat : Matrix ο ο ℝ) : ℝ :=
  X.ofLp ⬝ᵥ (covMat⁻¹ *ᵥ X.ofLp) + Real.log covMat.det

/-- Definitional formula for `laggedContrastStep`. -/
theorem laggedContrastStep_def {ο : Type*} [Fintype ο] [DecidableEq ο]
    (X : EuclideanSpace ℝ ο) (covMat : Matrix ο ο ℝ) :
    laggedContrastStep X covMat = X.ofLp ⬝ᵥ (covMat⁻¹ *ᵥ X.ofLp) + Real.log covMat.det := rfl

/-- Horizon-summed lagged Gaussian contrast
$H^{m_B}(\psi \mid Y, Z) = \sum_{i=1}^{n - m_B - 1} \left(X_{i:i+m_B+1}^\top
\Sigma_{i:i+m_B}^{-1} X_{i:i+m_B+1} + \log |\Sigma_{i:i+m_B}|\right)$. -/
@[expose] noncomputable def laggedContrast {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ο] [DecidableEq ο]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Γ_mat : ℕ → Matrix ι κ ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (Z : ℕ → EuclideanSpace ℝ ι) (n mB : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (n - mB),
    laggedContrastStep (laggedInnovation Δ C A_disc r_vec Y Z i mB)
      (laggedCovMat Δ C A_disc Γ_mat i mB)

/-- Definitional formula for `laggedContrast`. -/
theorem laggedContrast_def {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ο] [DecidableEq ο]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Γ_mat : ℕ → Matrix ι κ ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (Z : ℕ → EuclideanSpace ℝ ι) (n mB : ℕ) :
    laggedContrast Δ C A_disc r_vec Γ_mat Y Z n mB =
      ∑ i ∈ Finset.Ico 1 (n - mB),
        laggedContrastStep (laggedInnovation Δ C A_disc r_vec Y Z i mB)
          (laggedCovMat Δ C A_disc Γ_mat i mB) := rfl

/-- Applying a deterministic rectangular matrix `G : Matrix ο κ ℝ` to a standard Gaussian vector
with law `multivariateGaussian 0 1` yields law `multivariateGaussian 0 (G * Gᵀ)`. -/
theorem hasLaw_toEuclideanLin_multivariateGaussian_one {Ω κ ο : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {U : Ω → EuclideanSpace ℝ κ}
    (hU : HasLaw U (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P) (G : Matrix ο κ ℝ) :
    HasLaw (fun ω ↦ G.toEuclideanLin (U ω)) (multivariateGaussian 0 (G * Gᵀ)) P := by
  let f : EuclideanSpace ℝ κ → EuclideanSpace ℝ ο :=
    fun x ↦ G.toEuclideanLin.toContinuousLinearMap x + 0
  have hf_meas : Measurable f := by fun_prop
  have hcomp : HasLaw (f ∘ U) ((multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map f) P :=
    ⟨hf_meas.aemeasurable.comp_aemeasurable hU.aemeasurable,
      by rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU.aemeasurable,
        hU.map_eq]⟩
  have hmap : (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map f =
      multivariateGaussian 0 (G * Gᵀ) := by
    simpa [f] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ κ) Matrix.PosSemidef.one G 0
  rw [hmap] at hcomp; simpa [f, Function.comp_def] using hcomp

/-- Genuine multivariate Gaussian law of the moving-average lagged innovation sum: for mutually
independent standard Gaussian increments `u k ~ N(0, I)` and deterministic `(A_disc, Γ_mat)`,
$\sum_{r=0}^{m_B} G_{i+r:i+m_B} u_{i+r} \sim \mathcal{N}(0, \Sigma_{i:i+m_B})$. -/
theorem hasLaw_sum_laggedNoiseGain {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i mB : ℕ) :
    HasLaw
      (fun ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r) ω))
      (multivariateGaussian 0 (laggedCovMat Δ C A_disc Γ_mat i mB)) P := by
  let g : ℕ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ο :=
    fun r x ↦ (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin.toContinuousLinearMap x
  have hg_meas : ∀ r, Measurable (g r) := fun _ ↦ by fun_prop
  have hind_V : iIndepFun (fun r ↦ g r ∘ u (i + r)) P :=
    (hu_indep.precomp (add_right_injective i)).comp g hg_meas
  have hlaw_V : ∀ r ∈ Finset.range (mB + 1),
      HasLaw (g r ∘ u (i + r)) (multivariateGaussian 0 (laggedNoiseGain Δ C A_disc Γ_mat i mB r *
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r)ᵀ)) P :=
    fun r _ ↦ hasLaw_toEuclideanLin_multivariateGaussian_one (hu_law (i + r)) _
  have hpsd_V : ∀ r ∈ Finset.range (mB + 1),
      (laggedNoiseGain Δ C A_disc Γ_mat i mB r *
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r)ᵀ).PosSemidef := fun r _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (laggedNoiseGain Δ C A_disc Γ_mat i mB r)
  have hsum := hind_V.hasLaw_finset_sum_multivariateGaussian_zero (Finset.range (mB + 1))
    hlaw_V hpsd_V
  have hfun : (∑ r ∈ Finset.range (mB + 1), g r ∘ u (i + r)) =
      fun ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r) ω) := by
    ext ω k; simp [g]
  rwa [hfun, ← laggedCovMat_def] at hsum

/-- Trajectory-level Gaussian law of `laggedInnovation` for random pseudo-linear rollouts driven by
independent standard Gaussian increments `u` and deterministic/frozen `(A_disc, r_vec, Γ_mat)`. -/
theorem hasLaw_laggedInnovation {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {r_vec : ℕ → EuclideanSpace ℝ ι} {Γ_mat : ℕ → Matrix ι κ ℝ}
    {Y : Ω → ℕ → EuclideanSpace ℝ ο} {Z : Ω → ℕ → EuclideanSpace ℝ ι} {i mB : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (A_disc k).toEuclideanLin (Z ω k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + mB + 1) = C.toEuclideanLin (Z ω (i + mB + 1))) :
    HasLaw (fun ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i mB)
      (multivariateGaussian 0 (laggedCovMat Δ C A_disc Γ_mat i mB)) P := by
  have heq : (fun ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i mB) =
      fun ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r) ω) := by
    ext ω k; exact congrArg (fun v ↦ v.ofLp k) (laggedInnovation_eq_sum_noise (hStep ω) (hY ω))
  rw [heq]; exact hasLaw_sum_laggedNoiseGain hu_indep hu_law Δ C A_disc Γ_mat i mB

/-- Under `0 < Δ` and `SatisfiesAssumptionH1Step`, the random lagged innovation sum admits a
Lebesgue probability density (`MeasureTheory.HasPDF`) on `EuclideanSpace ℝ ο`. -/
theorem hasPDF_sum_laggedNoiseGain {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ}
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    HasPDF (fun ω ↦ ∑ r ∈ Finset.range (mB + 1),
      (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r) ω)) P := by
  classical
  exact TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian (posDef_laggedCovMat hΔ hH1)
    (hasLaw_sum_laggedNoiseGain hu_indep hu_law Δ C A_disc Γ_mat i mB)

/-- Under `0 < Δ` and `SatisfiesAssumptionH1Step`, the Lebesgue density (`MeasureTheory.pdf`) of
the random lagged innovation sum equals `TauCeti.Probability.multivariateGaussianPDF` a.e. -/
theorem pdf_sum_laggedNoiseGain_ae_eq {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ}
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    pdf (fun ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r) ω)) P =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDF 0 (laggedCovMat Δ C A_disc Γ_mat i mB) :=
  TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    (posDef_laggedCovMat hΔ hH1)
    (hasLaw_sum_laggedNoiseGain hu_indep hu_law Δ C A_disc Γ_mat i mB)

/-- Trajectory-level `HasPDF` theorem for `laggedInnovation` under `0 < Δ` and
`SatisfiesAssumptionH1Step`. -/
theorem hasPDF_laggedInnovation {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {r_vec : ℕ → EuclideanSpace ℝ ι} {Γ_mat : ℕ → Matrix ι κ ℝ}
    {Y : Ω → ℕ → EuclideanSpace ℝ ο} {Z : Ω → ℕ → EuclideanSpace ℝ ι} {i mB : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (A_disc k).toEuclideanLin (Z ω k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + mB + 1) = C.toEuclideanLin (Z ω (i + mB + 1)))
    (hΔ : 0 < Δ) (hH1 : SatisfiesAssumptionH1Step C A_disc (Γ_mat i) i mB) :
    HasPDF (fun ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i mB) P := by
  classical
  exact TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian (posDef_laggedCovMat hΔ hH1)
    (hasLaw_laggedInnovation hu_indep hu_law hStep hY)

/-- Single-step centered Gaussian log-density identity: when `covMat.PosDef`, scaling the
log-density by `-2` recovers `laggedContrastStep X covMat` plus `d_o * log (2π)`. -/
theorem neg_two_mul_log_multivariateGaussianPDFReal_zero {ο : Type*} [Fintype ο] [DecidableEq ο]
    {covMat : Matrix ο ο ℝ} (hCov : covMat.PosDef) (X : EuclideanSpace ℝ ο) :
    -2 * Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 covMat X) =
      laggedContrastStep X covMat + (Fintype.card ο : ℝ) * Real.log (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < covMat.det := hCov.det_pos
  have hrpow1 : 0 < (2 * Real.pi) ^ (-(Fintype.card ο : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hrpow2 : 0 < covMat.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, inner_toEuclideanLin_eq_dotProduct,
    Real.log_mul (mul_pos hrpow1 hrpow2).ne' (Real.exp_pos _).ne',
    Real.log_mul hrpow1.ne' hrpow2.ne',
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp, laggedContrastStep]
  ring

/-- Horizon Gaussian log-likelihood identity over `Finset.Ico 1 (n - mB)`: when every covariance
`cov_i i` is positive definite, `-2` times the sum of marginal Gaussian log-densities equals the
sum of `laggedContrastStep` terms plus `card (Ico 1 (n - mB)) * card ο * log (2π)`. -/
theorem neg_two_mul_sum_log_multivariateGaussianPDFReal {ο : Type*} [Fintype ο] [DecidableEq ο]
    {n mB : ℕ} {cov_i : ℕ → Matrix ο ο ℝ} (X_i : ℕ → EuclideanSpace ℝ ο)
    (hCov : ∀ i ∈ Finset.Ico 1 (n - mB), (cov_i i).PosDef) :
    -2 * ∑ i ∈ Finset.Ico 1 (n - mB),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (cov_i i) (X_i i)) =
      (∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_i i) (cov_i i)) +
        ((Finset.Ico 1 (n - mB)).card : ℝ) * (Fintype.card ο : ℝ) * Real.log (2 * Real.pi) := by
  rw [Finset.mul_sum]
  have hcongr :
      (∑ i ∈ Finset.Ico 1 (n - mB),
        -2 * Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (cov_i i) (X_i i))) =
      ∑ i ∈ Finset.Ico 1 (n - mB),
        (laggedContrastStep (X_i i) (cov_i i) + (Fintype.card ο : ℝ) * Real.log (2 * Real.pi)) :=
    Finset.sum_congr rfl fun i hi ↦ neg_two_mul_log_multivariateGaussianPDFReal_zero (hCov i hi) _
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Product-density Gaussian log-likelihood identity over `Finset.Ico 1 (n - mB)`: when every
covariance `cov_i i` is positive definite, `-2` times the log of the product of Gaussian densities
equals the sum of `laggedContrastStep` terms plus `card (Ico 1 (n - mB)) * card ο * log (2π)`. -/
theorem neg_two_mul_log_prod_multivariateGaussianPDFReal {ο : Type*} [Fintype ο] [DecidableEq ο]
    {n mB : ℕ} {cov_i : ℕ → Matrix ο ο ℝ} (X_i : ℕ → EuclideanSpace ℝ ο)
    (hCov : ∀ i ∈ Finset.Ico 1 (n - mB), (cov_i i).PosDef) :
    -2 * Real.log (∏ i ∈ Finset.Ico 1 (n - mB),
        TauCeti.Probability.multivariateGaussianPDFReal 0 (cov_i i) (X_i i)) =
      (∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_i i) (cov_i i)) +
        ((Finset.Ico 1 (n - mB)).card : ℝ) * (Fintype.card ο : ℝ) * Real.log (2 * Real.pi) := by
  rw [Real.log_prod fun i hi ↦
    (TauCeti.Probability.multivariateGaussianPDFReal_pos (hCov i hi).det_pos 0 (X_i i)).ne']
  exact neg_two_mul_sum_log_multivariateGaussianPDFReal X_i hCov

/-- Exact minimizer equivalence (`IsMinOn`) between the negative Gaussian log-likelihood sum and the
simplified quadratic-plus-log-determinant contrast over any parameter set `S`. -/
theorem isMinOn_neg_sum_log_multivariateGaussianPDFReal_iff {Ψ ο : Type*}
    [Fintype ο] [DecidableEq ο] {S : Set Ψ} {ψ_hat : Ψ} {n mB : ℕ}
    {cov_param : Ψ → ℕ → Matrix ο ο ℝ} {X_param : Ψ → ℕ → EuclideanSpace ℝ ο}
    (hψ_hat : ψ_hat ∈ S)
    (hCov : ∀ ψ ∈ S, ∀ i ∈ Finset.Ico 1 (n - mB), (cov_param ψ i).PosDef) :
    IsMinOn
      (fun ψ ↦ -∑ i ∈ Finset.Ico 1 (n - mB),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (cov_param ψ i) (X_param ψ i))) S ψ_hat ↔
    IsMinOn
      (fun ψ ↦ ∑ i ∈ Finset.Ico 1 (n - mB),
        laggedContrastStep (X_param ψ i) (cov_param ψ i)) S ψ_hat := by
  have h_id : ∀ ψ ∈ S,
      -∑ i ∈ Finset.Ico 1 (n - mB),
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            (cov_param ψ i) (X_param ψ i)) =
        (1 / 2) * ((∑ i ∈ Finset.Ico 1 (n - mB),
            laggedContrastStep (X_param ψ i) (cov_param ψ i)) +
          ((Finset.Ico 1 (n - mB)).card : ℝ) * (Fintype.card ο : ℝ) * Real.log (2 * Real.pi)) := by
    intro ψ hψ; have h2 := neg_two_mul_sum_log_multivariateGaussianPDFReal (X_param ψ) (hCov ψ hψ)
    linarith
  constructor
  · intro hmin ψ hψ
    have hle :
        -∑ i ∈ Finset.Ico 1 (n - mB),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
              (cov_param ψ_hat i) (X_param ψ_hat i)) ≤
          -∑ i ∈ Finset.Ico 1 (n - mB),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
              (cov_param ψ i) (X_param ψ i)) := hmin hψ
    rw [h_id ψ_hat hψ_hat, h_id ψ hψ] at hle
    change ∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_param ψ_hat i) (cov_param ψ_hat i) ≤
      ∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_param ψ i) (cov_param ψ i)
    linarith
  · intro hmin ψ hψ
    have hle :
        ∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_param ψ_hat i) (cov_param ψ_hat i) ≤
          ∑ i ∈ Finset.Ico 1 (n - mB), laggedContrastStep (X_param ψ i) (cov_param ψ i) :=
      hmin hψ
    change
        -∑ i ∈ Finset.Ico 1 (n - mB),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
              (cov_param ψ_hat i) (X_param ψ_hat i)) ≤
          -∑ i ∈ Finset.Ico 1 (n - mB),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
              (cov_param ψ i) (X_param ψ i))
    rw [h_id ψ_hat hψ_hat, h_id ψ hψ]; linarith

/-- Direct parameter-estimation equivalence (`IsMinOn`) between minimizing the negative Gaussian
log-likelihood sum and minimizing `laggedContrast` under `0 < Δ` and `SatisfiesAssumptionH1Step`. -/
theorem isMinOn_neg_sum_log_pdf_iff_laggedContrast {Ψ ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {S : Set Ψ} {ψ_hat : Ψ} {Δ : ℝ} {C : Ψ → Matrix ο ι ℝ}
    {A_disc : Ψ → ℕ → Matrix ι ι ℝ} {r_vec : Ψ → ℕ → EuclideanSpace ℝ ι}
    {Γ_mat : Ψ → ℕ → Matrix ι κ ℝ} {Y : ℕ → EuclideanSpace ℝ ο}
    {Z : Ψ → ℕ → EuclideanSpace ℝ ι} {n mB : ℕ}
    (hΔ : 0 < Δ) (hψ_hat : ψ_hat ∈ S)
    (hH1 : ∀ ψ ∈ S, ∀ i ∈ Finset.Ico 1 (n - mB),
      SatisfiesAssumptionH1Step (C ψ) (A_disc ψ) (Γ_mat ψ i) i mB) :
    IsMinOn
      (fun ψ ↦ -∑ i ∈ Finset.Ico 1 (n - mB),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
          (laggedCovMat Δ (C ψ) (A_disc ψ) (Γ_mat ψ) i mB)
          (laggedInnovation Δ (C ψ) (A_disc ψ) (r_vec ψ) Y (Z ψ) i mB))) S ψ_hat ↔
    IsMinOn
      (fun ψ ↦ laggedContrast Δ (C ψ) (A_disc ψ) (r_vec ψ) (Γ_mat ψ) Y (Z ψ) n mB) S ψ_hat :=
  isMinOn_neg_sum_log_multivariateGaussianPDFReal_iff hψ_hat
    (fun ψ hψ i hi ↦ posDef_laggedCovMat hΔ (hH1 ψ hψ i hi))

/-- Under single-step noise support (`laggedNoiseGain ... i mB r = 0` for all `1 ≤ r ≤ mB`), the
moving-average noise sum collapses to its `r = 0` term depending solely on `u i`. -/
theorem sum_laggedNoiseGain_eq_zero_term_of_Ico_eq_zero {ι κ ο : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i mB : ℕ} (u : ℕ → EuclideanSpace ℝ κ)
    (hZero : ∀ r ∈ Finset.Ico 1 (mB + 1), laggedNoiseGain Δ C A_disc Γ_mat i mB r = 0) :
    (∑ r ∈ Finset.range (mB + 1),
      (laggedNoiseGain Δ C A_disc Γ_mat i mB r).toEuclideanLin (u (i + r))) =
    (laggedNoiseGain Δ C A_disc Γ_mat i mB 0).toEuclideanLin (u i) := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r hr _; rw [Finset.mem_range] at hr
    rw [hZero r (Finset.mem_Ico.mpr ⟨by omega, hr⟩)]; simp
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ mB)))

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of the family of random lagged innovations
over any finite set `s : Finset ℕ` whenever higher-lag noise gains (`1 ≤ r ≤ mB`) vanish on `s`. -/
theorem iIndepFun_sum_laggedNoiseGain_of_singleStepSupport {Ω ι κ ο : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Finite ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {s : Finset ℕ} {mB : ℕ}
    (hZero : ∀ i ∈ s, ∀ r ∈ Finset.Ico 1 (mB + 1),
      laggedNoiseGain Δ C A_disc Γ_mat i mB r = 0) :
    iIndepFun
      (fun (i : s) ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 mB r).toEuclideanLin (u (i.1 + r) ω)) P := by
  have _ := Fintype.ofFinite ο
  let g : s → EuclideanSpace ℝ κ → EuclideanSpace ℝ ο :=
    fun i x ↦ (laggedNoiseGain Δ C A_disc Γ_mat i.1 mB 0).toEuclideanLin.toContinuousLinearMap x
  have hg_meas : ∀ i : s, Measurable (g i) := fun _ ↦ by fun_prop
  have hind_g : iIndepFun (fun i : s ↦ g i ∘ u i.1) P :=
    (hu_indep.precomp Subtype.val_injective).comp g hg_meas
  have hfun : (fun i : s ↦ g i ∘ u i.1) =
      fun (i : s) ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 mB r).toEuclideanLin (u (i.1 + r) ω) := by
    ext i ω k
    have hcollapse := sum_laggedNoiseGain_eq_zero_term_of_Ico_eq_zero (fun k ↦ u k ω)
      (hZero i.1 i.2)
    simpa [g] using (congrArg (fun v ↦ v.ofLp k) hcollapse).symm
  rwa [hfun] at hind_g

/-- Trajectory-level mutual independence (`iIndepFun`) of `laggedInnovation` over `s : Finset ℕ`
under single-step noise support. -/
theorem iIndepFun_laggedInnovation_of_singleStepSupport {Ω ι κ ο : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Finite ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {r_vec : ℕ → EuclideanSpace ℝ ι} {Γ_mat : ℕ → Matrix ι κ ℝ}
    {Y : Ω → ℕ → EuclideanSpace ℝ ο} {Z : Ω → ℕ → EuclideanSpace ℝ ι}
    {s : Finset ℕ} {mB : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (A_disc k).toEuclideanLin (Z ω k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k ω))
    (hY : ∀ i ∈ s, ∀ ω, Y ω (i + mB + 1) = C.toEuclideanLin (Z ω (i + mB + 1)))
    (hZero : ∀ i ∈ s, ∀ r ∈ Finset.Ico 1 (mB + 1),
      laggedNoiseGain Δ C A_disc Γ_mat i mB r = 0) :
    iIndepFun (fun (i : s) ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i.1 mB) P := by
  have heq : (fun (i : s) ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i.1 mB) =
      fun (i : s) ω ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 mB r).toEuclideanLin (u (i.1 + r) ω) := by
    ext i ω k
    exact congrArg (fun v ↦ v.ofLp k) (laggedInnovation_eq_sum_noise (hStep ω) (hY i.1 i.2 ω))
  rw [heq]; exact iIndepFun_sum_laggedNoiseGain_of_singleStepSupport hu_indep hZero

/-- Joint product-Gaussian law (`Measure.pi`) of the `s`-indexed family of lagged innovations under
single-step noise support. -/
theorem hasLaw_pi_sum_laggedNoiseGain_of_singleStepSupport {Ω ι κ ο : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {s : Finset ℕ} {mB : ℕ}
    (hZero : ∀ i ∈ s, ∀ r ∈ Finset.Ico 1 (mB + 1),
      laggedNoiseGain Δ C A_disc Γ_mat i mB r = 0) :
    HasLaw
      (fun ω (i : s) ↦ ∑ r ∈ Finset.range (mB + 1),
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 mB r).toEuclideanLin (u (i.1 + r) ω))
      (Measure.pi fun i : s ↦
        multivariateGaussian 0 (laggedCovMat Δ C A_disc Γ_mat i.1 mB)) P :=
  (iIndepFun_sum_laggedNoiseGain_of_singleStepSupport hu_indep hZero).hasLaw_pi
    (fun i ↦ hasLaw_sum_laggedNoiseGain hu_indep hu_law Δ C A_disc Γ_mat i.1 mB)

end GaussianLawAndContrast

/-! ### Section 4: Elliptic (`mB = 0`), 1-Step Hypoelliptic (`mB = 1`), and Line-439 Erratum -/

section EllipticAndOneStepSpecializations

/-! #### Subsection 4.1: Elliptic System (`mB = 0`) -/

/-- Elliptic (`mB = 0`) innovation formula:
$X_{i:i+1} = Y_{i+1} - C (\mathbf{A}_{\theta, i} \tilde Z_i + \Delta r_\theta(t_i))$. -/
theorem laggedInnovation_zero {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Y : ℕ → EuclideanSpace ℝ ο)
    (Z : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    laggedInnovation Δ C A_disc r_vec Y Z i 0 =
      Y (i + 1) - C.toEuclideanLin ((A_disc i).toEuclideanLin (Z i) + Δ • r_vec i) := by
  rw [laggedInnovation, Finset.sum_range_one, laggedDriftTerm_self,
    show 0 + 1 = 1 by rfl, seqLeftProd_one]
  simp only [Nat.add_zero, toEuclideanLin_mul_apply_rect, map_add, map_smul, sub_sub]

/-- Elliptic (`mB = 0`) noise gain formula `Real.sqrt Δ • (C * Γ_mat i)`. -/
theorem laggedNoiseGain_zero_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i : ℕ) :
    laggedNoiseGain Δ C A_disc Γ_mat i 0 0 = Real.sqrt Δ • (C * Γ_mat i) := by simp

/-- Elliptic (`mB = 0`) covariance formula for `0 ≤ Δ`:
$\Sigma_{i:i} = \Delta C \Gamma_{\sigma, i} \Gamma_{\sigma, i}^\top C^\top$. -/
theorem laggedCovMat_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (i : ℕ) :
    laggedCovMat Δ C A_disc Γ_mat i 0 = Δ • (C * Γ_mat i * (Γ_mat i)ᵀ * Cᵀ) := by
  rw [laggedCovMat, Finset.sum_range_one, laggedNoiseGain_zero_zero, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hΔ, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Unconditional mutual independence (`iIndepFun`) of elliptic (`mB = 0`) lagged innovations over
any `s : Finset ℕ` for deterministic `(A_disc, Γ_mat)`. -/
theorem iIndepFun_sum_laggedNoiseGain_zero {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (Γ_mat : ℕ → Matrix ι κ ℝ) (s : Finset ℕ) :
    iIndepFun
      (fun (i : s) ω ↦ ∑ r ∈ Finset.range 1,
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 0 r).toEuclideanLin (u (i.1 + r) ω)) P :=
  iIndepFun_sum_laggedNoiseGain_of_singleStepSupport hu_indep fun _ _ _ hr ↦ by simp at hr

/-- Marginal Gaussian law of elliptic (`mB = 0`) `laggedInnovation` when `0 ≤ Δ`. -/
theorem hasLaw_laggedInnovation_zero {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ}
    {r_vec : ℕ → EuclideanSpace ℝ ι} {Γ_mat : ℕ → Matrix ι κ ℝ}
    {Y : Ω → ℕ → EuclideanSpace ℝ ο} {Z : Ω → ℕ → EuclideanSpace ℝ ι} {i : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (A_disc k).toEuclideanLin (Z ω k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + 1) = C.toEuclideanLin (Z ω (i + 1))) :
    HasLaw (fun ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i 0)
      (multivariateGaussian 0 (Δ • (C * Γ_mat i * (Γ_mat i)ᵀ * Cᵀ))) P := by
  rw [← laggedCovMat_zero hΔ C A_disc Γ_mat i]
  exact hasLaw_laggedInnovation hu_indep hu_law hStep hY

/-! #### Subsection 4.2: 1-Step Hypoelliptic System (`mB = 1`) -/

/-- For a $1$-step hypoelliptic observation satisfying `C * Γ_mat (i + 1) = 0`, the `r = 1` noise
gain `laggedNoiseGain Δ C A_disc Γ_mat i 1 1` vanishes. -/
theorem laggedNoiseGain_one_one_of_mul_eq_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) {C : Matrix ο ι ℝ} (A_disc : ℕ → Matrix ι ι ℝ)
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i : ℕ} (hCΓ_next : C * Γ_mat (i + 1) = 0) :
    laggedNoiseGain Δ C A_disc Γ_mat i 1 1 = 0 := by
  rw [laggedNoiseGain_self, hCΓ_next, smul_zero]

/-- Mutual independence (`iIndepFun`) of $1$-step hypoelliptic (`mB = 1`) lagged innovations over
any `s : Finset ℕ` whenever `C * Γ_mat (i + 1) = 0` for all `i ∈ s`. -/
theorem iIndepFun_sum_laggedNoiseGain_one {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (Δ : ℝ) {C : Matrix ο ι ℝ} (A_disc : ℕ → Matrix ι ι ℝ)
    {Γ_mat : ℕ → Matrix ι κ ℝ} {s : Finset ℕ}
    (hCΓ : ∀ i ∈ s, C * Γ_mat (i + 1) = 0) :
    iIndepFun
      (fun (i : s) ω ↦ ∑ r ∈ Finset.range 2,
        (laggedNoiseGain Δ C A_disc Γ_mat i.1 1 r).toEuclideanLin (u (i.1 + r) ω)) P := by
  refine iIndepFun_sum_laggedNoiseGain_of_singleStepSupport hu_indep fun i hi r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hr1 : r = 1 := by omega
  subst hr1; exact laggedNoiseGain_one_one_of_mul_eq_zero Δ A_disc (hCΓ i hi)

/-- Explicit $1$-step (`mB = 1`) innovation formula:
$X_{i:i+2} = Y_{i+2} - C \mathbf{A}_{\theta, i+1} \mathbf{A}_{\theta, i} \tilde Z_i
- C (\Delta \mathbf{A}_{\theta, i+1} r_\theta(t_i) + \Delta r_\theta(t_{i+1}))$. -/
theorem laggedInnovation_one {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_disc : ℕ → Matrix ι ι ℝ)
    (r_vec : ℕ → EuclideanSpace ℝ ι) (Y : ℕ → EuclideanSpace ℝ ο)
    (Z : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    laggedInnovation Δ C A_disc r_vec Y Z i 1 =
      Y (i + 2) - (C * A_disc (i + 1) * A_disc i).toEuclideanLin (Z i) -
        C.toEuclideanLin (Δ • (A_disc (i + 1)).toEuclideanLin (r_vec i) + Δ • r_vec (i + 1)) := by
  have hprod2 : seqLeftProd A_disc i 2 = A_disc (i + 1) * A_disc i := by
    rw [seqLeftProd_succ, seqLeftProd_one]
  rw [laggedInnovation, show i + 1 + 1 = i + 2 by omega, hprod2, ← Matrix.mul_assoc,
    Finset.sum_range_succ, Finset.sum_range_one, laggedDriftTerm_self]
  simp only [laggedDriftTerm, Nat.add_zero, Nat.sub_zero, seqLeftProd_one,
    toEuclideanLin_mul_apply_rect, map_add, map_smul]

/-- Leading (`r = 0`) noise gain for a $1$-step hypoelliptic observation (`C * Γ_mat i = 0`,
`A_disc (i + 1) = discreteTransMat Δ A_next`): equals
`(Δ * Real.sqrt Δ) • (C * A_next * Γ_mat i)`. -/
theorem laggedNoiseGain_one_zero {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : ℝ} {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i : ℕ}
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next) (hCΓ_curr : C * Γ_mat i = 0) :
    laggedNoiseGain Δ C A_disc Γ_mat i 1 0 = (Δ * Real.sqrt Δ) • (C * A_next * Γ_mat i) := by
  rw [laggedNoiseGain_zero, laggedObsDiffMat_one_of_mul_eq_zero hA hCΓ_curr, smul_smul, mul_comm]

/-- Fractional-power (`Δ ^ (3 / 2 : ℝ)`) form of `laggedNoiseGain_one_zero` when `0 ≤ Δ`. -/
theorem laggedNoiseGain_one_zero_rpow {ι κ ο : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i : ℕ}
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next) (hCΓ_curr : C * Γ_mat i = 0) :
    laggedNoiseGain Δ C A_disc Γ_mat i 1 0 = (Δ ^ (3 / 2 : ℝ)) • (C * A_next * Γ_mat i) := by
  rw [laggedNoiseGain_one_zero hA hCΓ_curr]; congr 1
  rcases eq_or_lt_of_le hΔ with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by norm_num)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Sharp $1$-step hypoelliptic covariance formula for `0 ≤ Δ`,
`A_disc (i + 1) = discreteTransMat Δ A_next`, `C * Γ_mat i = 0`, and `C * Γ_mat (i + 1) = 0`:
$\Sigma_{i:i+1} = \Delta^3 C A_{\theta, i+1} \Gamma_{\sigma, i} \Gamma_{\sigma, i}^\top
A_{\theta, i+1}^\top C^\top$. -/
theorem laggedCovMat_one {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i : ℕ}
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next)
    (hCΓ_curr : C * Γ_mat i = 0) (hCΓ_next : C * Γ_mat (i + 1) = 0) :
    laggedCovMat Δ C A_disc Γ_mat i 1 =
      Δ ^ 3 • (C * A_next * Γ_mat i * (Γ_mat i)ᵀ * A_nextᵀ * Cᵀ) := by
  rw [laggedCovMat, Finset.sum_range_succ, Finset.sum_range_one,
    laggedNoiseGain_one_zero hA hCΓ_curr,
    laggedNoiseGain_one_one_of_mul_eq_zero Δ A_disc hCΓ_next,
    Matrix.transpose_zero, Matrix.mul_zero, add_zero,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hpow : (Δ * Real.sqrt Δ) * (Δ * Real.sqrt Δ) = Δ ^ 3 := by
    calc
      (Δ * Real.sqrt Δ) * (Δ * Real.sqrt Δ) = Δ * Δ * (Real.sqrt Δ * Real.sqrt Δ) := by ring
      _ = Δ * Δ * Δ := by rw [Real.mul_self_sqrt hΔ]
      _ = Δ ^ 3 := by ring
  rw [hpow, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Marginal Gaussian law of $1$-step hypoelliptic (`mB = 1`) `laggedInnovation` with covariance
`Δ ^ 3 • (C * A_next * Γ_mat i * (Γ_mat i)ᵀ * A_nextᵀ * Cᵀ)`. -/
theorem hasLaw_laggedInnovation_one {Ω ι κ ο : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο] [DecidableEq ο]
    {u : ℕ → Ω → EuclideanSpace ℝ κ} (hu_indep : iIndepFun u P)
    (hu_law : ∀ k, HasLaw (u k) (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {r_vec : ℕ → EuclideanSpace ℝ ι} {Γ_mat : ℕ → Matrix ι κ ℝ}
    {Y : Ω → ℕ → EuclideanSpace ℝ ο} {Z : Ω → ℕ → EuclideanSpace ℝ ι} {i : ℕ}
    (hStep : ∀ ω k, Z ω (k + 1) =
      (A_disc k).toEuclideanLin (Z ω k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k ω))
    (hY : ∀ ω, Y ω (i + 2) = C.toEuclideanLin (Z ω (i + 2)))
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next)
    (hCΓ_curr : C * Γ_mat i = 0) (hCΓ_next : C * Γ_mat (i + 1) = 0) :
    HasLaw (fun ω ↦ laggedInnovation Δ C A_disc r_vec (Y ω) (Z ω) i 1)
      (multivariateGaussian 0 (Δ ^ 3 • (C * A_next * Γ_mat i * (Γ_mat i)ᵀ * A_nextᵀ * Cᵀ))) P := by
  rw [← laggedCovMat_one hΔ hA hCΓ_curr hCΓ_next]
  exact hasLaw_laggedInnovation hu_indep hu_law hStep
    (by simpa only [show i + 1 + 1 = i + 2 by omega] using hY)

/-! #### Subsection 4.3: Discrepancy Witness for Displayed Covariance Formula on Line 439 -/

/-- Literal displayed $1$-step hypoelliptic covariance expression
$\Delta C A_{\mathrm{next}} \Gamma_{\mathrm{curr}} \Gamma_{\mathrm{curr}}^\top A_{\mathrm{next}}
C^\top$ from the source text, omitting the transpose on the second $A_{\mathrm{next}}$ and using
prefactor $\Delta$ rather than $\Delta^3$. -/
@[expose] def paperDisplayedOneStepCov {ι κ ο : Type*} [Fintype ι] [Fintype κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_next : Matrix ι ι ℝ) (Γ_curr : Matrix ι κ ℝ) : Matrix ο ο ℝ :=
  Δ • (C * A_next * Γ_curr * Γ_currᵀ * A_next * Cᵀ)

/-- Definitional formula for `paperDisplayedOneStepCov`. -/
theorem paperDisplayedOneStepCov_def {ι κ ο : Type*} [Fintype ι] [Fintype κ]
    (Δ : ℝ) (C : Matrix ο ι ℝ) (A_next : Matrix ι ι ℝ) (Γ_curr : Matrix ι κ ℝ) :
    paperDisplayedOneStepCov Δ C A_next Γ_curr =
      Δ • (C * A_next * Γ_curr * Γ_currᵀ * A_next * Cᵀ) := rfl

/-- FitzHugh–Nagumo observation matrix $C = (1, 0)$ on `Fin 1 × Fin 2` for the line-439 check. -/
def fhnDiscrepancyObsMat : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0
/-- FitzHugh–Nagumo pseudo-linear drift matrix $A_\theta(Z, t)$ at $V = 0$ with benchmark
parameters $\varepsilon = 1/10$ and $\gamma = 3/2$. -/
noncomputable def fhnDiscrepancyDriftMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 10 else -10) else (if j = 0 then 3 / 2 else -1)
/-- FitzHugh–Nagumo diffusion matrix $\Gamma_\sigma = (0, \sigma)^\top$ with $\sigma = 3/10$. -/
noncomputable def fhnDiscrepancyDiffMat : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 3 / 10

/-- On the FitzHugh–Nagumo benchmark parameters ($\varepsilon = 1/10, \gamma = 3/2, \sigma = 3/10,
\Delta = 1/100, V = 0$), `fhnDiscrepancyObsMat * fhnDiscrepancyDiffMat = 0` and
`SatisfiesAssumptionH1Step` holds, yet `paperDisplayedOneStepCov` evaluates to `-27 / 2000`. -/
theorem paperDisplayedOneStepCov_fhn_eq :
    fhnDiscrepancyObsMat * fhnDiscrepancyDiffMat = 0 ∧
      SatisfiesAssumptionH1Step fhnDiscrepancyObsMat
        (fun _ ↦ discreteTransMat (1 / 100) fhnDiscrepancyDriftMat) fhnDiscrepancyDiffMat 1 1 ∧
      paperDisplayedOneStepCov (1 / 100) fhnDiscrepancyObsMat fhnDiscrepancyDriftMat
        fhnDiscrepancyDiffMat 0 0 = -27 / 2000 := by
  have hCΓ : fhnDiscrepancyObsMat * fhnDiscrepancyDiffMat = 0 := by
    ext a b; fin_cases a; fin_cases b
    simp [fhnDiscrepancyObsMat, fhnDiscrepancyDiffMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hH1 : SatisfiesAssumptionH1Step fhnDiscrepancyObsMat
      (fun _ ↦ discreteTransMat (1 / 100) fhnDiscrepancyDriftMat) fhnDiscrepancyDiffMat 1 1 := by
    rw [satisfiesAssumptionH1Step_one_iff_of_mul_eq_zero (by norm_num) rfl hCΓ]
    intro y; refine ⟨WithLp.toLp 2 fun _ ↦ -y.ofLp 0 / 3, ?_⟩
    ext a; fin_cases a; rw [ofLp_toEuclideanLin]
    simp [fhnDiscrepancyObsMat, fhnDiscrepancyDriftMat, fhnDiscrepancyDiffMat, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hval : paperDisplayedOneStepCov (1 / 100) fhnDiscrepancyObsMat fhnDiscrepancyDriftMat
      fhnDiscrepancyDiffMat 0 0 = -27 / 2000 := by
    simp [paperDisplayedOneStepCov, fhnDiscrepancyObsMat, fhnDiscrepancyDriftMat,
      fhnDiscrepancyDiffMat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  exact ⟨hCΓ, hH1, hval⟩

/-- On the FitzHugh–Nagumo benchmark parameters, the `(0, 0)` entry of `paperDisplayedOneStepCov`
is strictly negative. -/
theorem paperDisplayedOneStepCov_fhn_neg :
    paperDisplayedOneStepCov (1 / 100) fhnDiscrepancyObsMat fhnDiscrepancyDriftMat
      fhnDiscrepancyDiffMat 0 0 < 0 := by
  rw [paperDisplayedOneStepCov_fhn_eq.2.2]; norm_num

/-- On the FitzHugh–Nagumo benchmark parameters, `paperDisplayedOneStepCov` is not positive
semidefinite (`¬ Matrix.PosSemidef`). -/
theorem not_posSemidef_paperDisplayedOneStepCov_fhn :
    ¬ (paperDisplayedOneStepCov (1 / 100) fhnDiscrepancyObsMat fhnDiscrepancyDriftMat
        fhnDiscrepancyDiffMat).PosSemidef := by
  intro hpsd
  linarith [hpsd.diag_nonneg (i := 0), paperDisplayedOneStepCov_fhn_neg]

/-- Scaling discrepancy theorem: even after restoring `A_nextᵀ` on the right, scaling by `Δ` instead
of `Δ ^ 3` disagrees with `laggedCovMat Δ C A_disc Γ_mat i 1` whenever `0 < Δ`, `Δ ≠ 1`, and
`C * A_next * Γ_mat i ≠ 0`. -/
theorem smul_oneStepCov_ne_laggedCovMat {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_ne : Δ ≠ 1)
    {C : Matrix ο ι ℝ} {A_disc : ℕ → Matrix ι ι ℝ} {A_next : Matrix ι ι ℝ}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {i : ℕ}
    (hA : A_disc (i + 1) = discreteTransMat Δ A_next)
    (hCΓ_curr : C * Γ_mat i = 0) (hCΓ_next : C * Γ_mat (i + 1) = 0)
    (hne : C * A_next * Γ_mat i ≠ 0) :
    Δ • (C * A_next * Γ_mat i * (Γ_mat i)ᵀ * A_nextᵀ * Cᵀ) ≠
      laggedCovMat Δ C A_disc Γ_mat i 1 := by
  rw [laggedCovMat_one hΔ_pos.le hA hCΓ_curr hCΓ_next]
  let M : Matrix ο κ ℝ := C * A_next * Γ_mat i
  have hMM_eq : C * A_next * Γ_mat i * (Γ_mat i)ᵀ * A_nextᵀ * Cᵀ = M * Mᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hMM_eq]; have hMM_ne : M * Mᵀ ≠ 0 := mul_transpose_self_ne_zero hne
  intro heq; have hsub : (Δ - Δ ^ 3) • (M * Mᵀ) = 0 := by rw [sub_smul, heq, sub_self]
  have hscalar : Δ - Δ ^ 3 = 0 := by
    by_contra hsc; apply hMM_ne; ext a b
    have hab : ((Δ - Δ ^ 3) • (M * Mᵀ)) a b = 0 := by rw [hsub]; rfl
    rw [Matrix.smul_apply, smul_eq_mul, mul_eq_zero] at hab; exact hab.resolve_left hsc
  have hfac : Δ * (1 - Δ) * (1 + Δ) = 0 := by linear_combination hscalar
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · linarith
    · exact hΔ_ne (by linarith)
  · linarith

end EllipticAndOneStepSpecializations

end Papers.arxiv_2108_05775
