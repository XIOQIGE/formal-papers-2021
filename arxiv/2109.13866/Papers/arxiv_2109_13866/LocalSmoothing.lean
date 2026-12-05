module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Shen, Yan Zhang, Scott Nivison, Zachary
   I. Bell, Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
   Residual Feedback", arXiv:2109.13866, https://arxiv.org/abs/2109.13866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.SubspaceGaussianSmoothing
public import Papers.arxiv_2109_13866.ProblemSetup

/-!
# Local Gaussian Smoothing and Approximation Error Bounds

Agent-wise block-subspace Gaussian smoothing `f_{μ_i}(x)`, preservation of global Lipschitz
continuity, `L₁`-smoothness, and global lower bounds, together with Nesterov–Spokoiny function and
projected-gradient approximation error bounds.

## Main declarations

* `Papers.arxiv_2109_13866.localSmooth`,
  `Papers.arxiv_2109_13866.localSmoothGrad`,
  `Papers.arxiv_2109_13866.le_localSmooth_of_le`,
  `Papers.arxiv_2109_13866.IsSmoothLipschitzBoundedBelow.le_localSmooth`:
  agent-wise block Gaussian smoothing `f_{μ_i}(x)` and smoothed gradient field, together with
  global lower-bound preservation.
* `Papers.arxiv_2109_13866.lemma_1_lipschitz`,
  `Papers.arxiv_2109_13866.lemma_1_hasLipschitzGrad`,
  `Papers.arxiv_2109_13866.lemma_1_localSmooth_regularity`:
  preservation of global `L₀`-Lipschitz continuity and `L₁`-smoothness under local Gaussian
  smoothing (Section 2 unlabeled lemma).
* `Papers.arxiv_2109_13866.lemma_2_function_error`,
  `Papers.arxiv_2109_13866.lemma_2_gradient_error`,
  `Papers.arxiv_2109_13866.lemma_2_gradient_error_sqrt`:
  uniform `O(μ² L₁ n_i)` function approximation bound and `O(μ L₁ (n_i + 3)^{3/2})` /
  `O(μ L₁ √n_i)` projected-gradient approximation bounds (Section 2 Lemma 2).

## Source correspondence

Formalizes Section 2 (`\eqref{local_smooth}`, unlabeled regularity lemma, and Lemma 2
``) of Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, and
Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback"
(`arXiv:2109.13866v1`, `root.tex`, lines 160–186):

* Local Gaussian smoothing (`\eqref{local_smooth}`): `localSmooth`, `localSmoothGrad`,
  `le_localSmooth_of_le`, `IsSmoothLipschitzBoundedBelow.le_localSmooth`.
* Unlabeled regularity lemma (Section 2, lines 170–172): `lemma_1_lipschitz`,
  `lemma_1_hasLipschitzGrad`, `lemma_1_localSmooth_regularity`.
* Lemma 2 (``, `\eqref{function_error}`, `\eqref{gradient_error}`):
  `lemma_2_function_error`, `lemma_2_gradient_error`, `lemma_2_gradient_error_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Agent-Wise Block Gaussian Smoothing -/

section LocalSmoothingDefs

/-- Local Gaussian smoothing of `f : BlockEuclidean N n → ℝ` along agent `i`'s coordinate block
`blockEmbed i : ℝ^{n i} →ₗᵢ[ℝ] BlockEuclidean N n` with smoothing radius `μ : ℝ`. -/
noncomputable def localSmooth {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (i : Fin N) (μ : ℝ) (x : BlockEuclidean N n) : ℝ :=
  Optimization.subspaceGaussianSmooth (blockEmbed i) f μ x

/-- Defining formula for `localSmooth`. -/
theorem localSmooth_def {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (i : Fin N) (μ : ℝ) (x : BlockEuclidean N n) :
    localSmooth f i μ x = Optimization.subspaceGaussianSmooth (blockEmbed i) f μ x := rfl

/-- Local Gaussian-smoothed gradient field of `gradf` along agent `i`'s coordinate block
`blockEmbed i` with smoothing radius `μ : ℝ`. -/
noncomputable def localSmoothGrad {N : ℕ} {n : Fin N → ℕ}
    (gradf : BlockEuclidean N n → BlockEuclidean N n) (i : Fin N) (μ : ℝ)
    (x : BlockEuclidean N n) : BlockEuclidean N n :=
  Optimization.subspaceGaussianSmoothGrad (blockEmbed i) gradf μ x

/-- Defining formula for `localSmoothGrad`. -/
theorem localSmoothGrad_def {N : ℕ} {n : Fin N → ℕ}
    (gradf : BlockEuclidean N n → BlockEuclidean N n) (i : Fin N) (μ : ℝ)
    (x : BlockEuclidean N n) :
    localSmoothGrad gradf i μ x =
      Optimization.subspaceGaussianSmoothGrad (blockEmbed i) gradf μ x := rfl

/-- Local Gaussian smoothing at radius `μ = 0` recovers `f` pointwise. -/
@[simp, grind =]
theorem localSmooth_zero {N : ℕ} {n : Fin N → ℕ} (f : BlockEuclidean N n → ℝ)
    (i : Fin N) (x : BlockEuclidean N n) :
    localSmooth f i 0 x = f x :=
  Optimization.subspaceGaussianSmooth_zero (blockEmbed i) f x

/-- Local Gaussian-smoothed gradient at radius `μ = 0` recovers `gradf` pointwise. -/
@[simp, grind =]
theorem localSmoothGrad_zero {N : ℕ} {n : Fin N → ℕ}
    (gradf : BlockEuclidean N n → BlockEuclidean N n) (i : Fin N)
    (x : BlockEuclidean N n) :
    localSmoothGrad gradf i 0 x = gradf x :=
  Optimization.subspaceGaussianSmoothGrad_zero (blockEmbed i) gradf x

/-- The continuous-linear-map Hilbert-space adjoint of `blockEmbed i` agrees with its
linear-isometry adjoint. -/
theorem clm_adjoint_blockEmbed_apply {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (v : BlockEuclidean N n) :
    (blockEmbed (n := n) i).toContinuousLinearMap.adjoint v =
      (blockEmbed (n := n) i).adjoint v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, adjoint_blockEmbed_apply]
  exact inner_blockEmbed_eq v i u

/-- Global lower bounds `fStar ≤ f y` are preserved by local Gaussian smoothing whenever the
shifted Gaussian integrand is integrable. -/
theorem le_localSmooth_of_le {N : ℕ} {n : Fin N → ℕ} {f : BlockEuclidean N n → ℝ}
    {i : Fin N} {μ fStar : ℝ}
    (hint : ∀ x : BlockEuclidean N n,
      Integrable (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ f (x + μ • blockEmbed i u))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))))
    (hf : ∀ y : BlockEuclidean N n, fStar ≤ f y) (x : BlockEuclidean N n) :
    fStar ≤ localSmooth f i μ x := by
  rw [localSmooth_def, Optimization.subspaceGaussianSmooth_def]
  calc fStar
      = ∫ _ : EuclideanSpace ℝ (Fin (n i)), fStar
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) := by simp
    _ ≤ ∫ u : EuclideanSpace ℝ (Fin (n i)), f (x + μ • blockEmbed i u)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) :=
        integral_mono (integrable_const fStar) (hint x) fun u ↦ hf _

/-- Under `IsSmoothLipschitzBoundedBelow`, `localSmooth f i μ` inherits the global lower bound
`fStar`. -/
theorem IsSmoothLipschitzBoundedBelow.le_localSmooth {N : ℕ} {n : Fin N → ℕ}
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) (μ : ℝ) (x : BlockEuclidean N n) :
    fStar ≤ localSmooth f i μ x :=
  le_localSmooth_of_le
    (fun z ↦ Optimization.integrable_subspaceGaussian_comp h.hasLipschitzGrad
      (blockEmbed i) μ z)
    h.le_apply x

end LocalSmoothingDefs

/-! ### Regularity Preservation (Lemma 1) and Approximation Error Bounds (Lemma 2) -/

section RegularityAndApproxErrors

/-- Local Gaussian smoothing preserves global `L₀`-Lipschitz continuity. -/
theorem lemma_1_lipschitz {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) (μ : ℝ) (x y : BlockEuclidean N n) :
    |localSmooth f i μ x - localSmooth f i μ y| ≤ L₀ * ‖x - y‖ := by
  let K : ℝ≥0 := ⟨L₀, h.nonneg_lip⟩
  have hfK : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact h.lipschitz_bound a b
  have hdist := (Optimization.lipschitzWith_subspaceGaussianSmooth hfK (blockEmbed i) μ).dist_le_mul
    x y
  rw [Real.dist_eq, dist_eq_norm] at hdist
  rw [localSmooth_def, localSmooth_def]
  exact hdist

/-- Local Gaussian smoothing preserves coordinate-free `L₁`-smoothness
(`TauCeti.HasLipschitzGrad`). -/
theorem lemma_1_hasLipschitzGrad {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) (μ : ℝ) :
    TauCeti.HasLipschitzGrad L₁ (localSmooth f i μ) (localSmoothGrad gradf i μ) := by
  rw [funext (localSmooth_def f i μ), funext (localSmoothGrad_def gradf i μ)]
  exact Optimization.hasLipschitzGrad_subspaceGaussianSmooth h.hasLipschitzGrad (blockEmbed i) μ

/-- Combined `L₀`-Lipschitz and `L₁`-smoothness preservation for `localSmooth f i μ`
(Section 2 unlabeled lemma). -/
theorem lemma_1_localSmooth_regularity {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) (μ : ℝ) :
    (∀ x y : BlockEuclidean N n,
      |localSmooth f i μ x - localSmooth f i μ y| ≤ L₀ * ‖x - y‖) ∧
      TauCeti.HasLipschitzGrad L₁ (localSmooth f i μ) (localSmoothGrad gradf i μ) :=
  ⟨lemma_1_lipschitz h i μ, lemma_1_hasLipschitzGrad h i μ⟩

private lemma norm_blockGradProj_sub_eq_norm_clm_adjoint {N : ℕ} {n : Fin N → ℕ} (i : Fin N)
    (a b : BlockEuclidean N n) :
    ‖blockGradProj i a - blockGradProj i b‖ =
      ‖(blockEmbed (n := n) i).toContinuousLinearMap.adjoint (a - b)‖ := by
  have hsub : blockGradProj i a - blockGradProj i b =
      blockEmbed i ((blockEmbed (n := n) i).toContinuousLinearMap.adjoint (a - b)) := by
    rw [blockGradProj_def, blockGradProj_def, ← (blockEmbed (n := n) i).map_sub,
      clm_adjoint_blockEmbed_apply (n := n), adjoint_blockEmbed_apply,
      adjoint_blockEmbed_apply, adjoint_blockEmbed_apply, PiLp.sub_apply]
  rw [hsub, (blockEmbed (n := n) i).norm_map]

/-- Uniform function approximation bound for local Gaussian smoothing (Section 2 Lemma 2, first
inequality): `|localSmooth f i μ x - f x| ≤ μ ^ 2 / 2 * L₁ * n i`. -/
theorem lemma_2_function_error {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) (μ : ℝ) (x : BlockEuclidean N n) :
    |localSmooth f i μ x - f x| ≤ μ ^ 2 / 2 * L₁ * (n i : ℝ) := by
  rw [localSmooth_def]
  simpa [finrank_euclideanSpace_fin] using
    Optimization.abs_subspaceGaussianSmooth_sub_le h.hasLipschitzGrad (blockEmbed i) μ x

/-- Cubic-moment projected gradient approximation bound for local Gaussian smoothing (Section 2
Lemma 2, second inequality):
`‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ≤`
`μ / 2 * L₁ * (n i + 3) ^ (3 / 2)` for `0 ≤ μ`. -/
theorem lemma_2_gradient_error {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) {μ : ℝ} (hμ : 0 ≤ μ) (x : BlockEuclidean N n) :
    ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ≤
      μ / 2 * L₁ * ((n i : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
  rw [localSmoothGrad_def, norm_blockGradProj_sub_eq_norm_clm_adjoint]
  simpa [finrank_euclideanSpace_fin] using
    Optimization.norm_adjoint_subspaceGaussianSmoothGrad_sub_le
      h.hasLipschitzGrad (blockEmbed i) hμ x

/-- First-moment square-root projected gradient approximation bound for local Gaussian smoothing:
`‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ≤`
`μ * L₁ * Real.sqrt (n i)` for `0 ≤ μ`. -/
theorem lemma_2_gradient_error_sqrt {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ} {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) {μ : ℝ} (hμ : 0 ≤ μ) (x : BlockEuclidean N n) :
    ‖blockGradProj i (localSmoothGrad gradf i μ x) - blockGradProj i (gradf x)‖ ≤
      μ * L₁ * Real.sqrt (n i) := by
  rw [localSmoothGrad_def, norm_blockGradProj_sub_eq_norm_clm_adjoint]
  simpa [finrank_euclideanSpace_fin] using
    Optimization.norm_adjoint_subspaceGaussianSmoothGrad_sub_le_sqrt
      h.hasLipschitzGrad (blockEmbed i) hμ x

/-- Non-vacuity witness on non-uniform `BlockEuclidean 2 ![2, 3]`: instantiates `localSmooth`,
`localSmoothGrad`, lower-bound preservation, `lemma_1_localSmooth_regularity`, and `lemma_2_*`
error bounds on a non-constant `1`-Lipschitz, `1`-smooth objective. -/
theorem exists_blockEuclidean_localSmoothing_witness :
    let n : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
    ∃ (f : BlockEuclidean 2 n → ℝ) (gradf : BlockEuclidean 2 n → BlockEuclidean 2 n),
      IsSmoothLipschitzBoundedBelow 1 1 (-1) f gradf ∧
      (∀ i : Fin 2, ∀ x : BlockEuclidean 2 n, (-1 : ℝ) ≤ localSmooth f i (1 / 2) x) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (localSmooth f i (1 / 2))
        (localSmoothGrad gradf i (1 / 2))) ∧
      (∀ i : Fin 2, ∀ x : BlockEuclidean 2 n,
        |localSmooth f i (1 / 2) x - f x| ≤ (1 / 2 : ℝ) ^ 2 / 2 * 1 * (n i : ℝ)) := by
  intro n
  let v : BlockEuclidean 2 n :=
    blockEmbed (n := n) 0 (EuclideanSpace.single (0 : Fin (n 0)) (1 : ℝ))
  have hv : ‖v‖ = 1 := by
    rw [(blockEmbed (n := n) 0).norm_map]
    simp [EuclideanSpace.single]
  let f : BlockEuclidean 2 n → ℝ := fun x ↦ Real.cos ⟪v, x⟫
  let gradf : BlockEuclidean 2 n → BlockEuclidean 2 n := fun x ↦ (-Real.sin ⟪v, x⟫) • v
  have hreg := isSmoothLipschitzBoundedBelow_cos_inner hv
  exact ⟨f, gradf, hreg, fun i x ↦ hreg.le_localSmooth i (1 / 2) x,
    fun i ↦ lemma_1_hasLipschitzGrad hreg i (1 / 2),
    fun i x ↦ lemma_2_function_error hreg i (1 / 2) x⟩

end RegularityAndApproxErrors

end Papers.arxiv_2109_13866

end
