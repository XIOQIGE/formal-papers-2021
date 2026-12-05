module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2107_01562.CollectiveObservables

import PaperLib.Probability.Distributions.GaussianConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conditional Covariance Convergence and Gaussian-Weight FDD

This module builds on `Papers.«arxiv-2107.01562».CollectiveObservables` and
`PaperLib.Probability.Distributions.GaussianConvergence` to prove:

1. **Conditional covariance convergence (`Σ_A^{(d+1)} → K_A^{(d+1)}`)**:
   `Papers.«arxiv-2107.01562».condCovMatrix_tendsto_mean_and_variance_zero`,
   `Papers.«arxiv-2107.01562».condCovMatrix_tendsto_inProb_nngpKernelMatrix`.
2. **Gaussian-weight finite-dimensional convergence**:
   `Papers.«arxiv-2107.01562».fdd_tendsto_gaussian_weights_block`,
   `Papers.«arxiv-2107.01562».fdd_tendsto_gaussian_weights`.

## Source correspondence

Formalizes Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`), Section 2.1.1 (Lemma 2.3 and Proposition 2.1 for Gaussian hidden-layer weights in
layers `ℓ ≥ 2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2107_01562

section GaussianWeightFDD

/-- Pushforward of `netMeasure` by any map is a probability measure when `μ₁` is centered with
unit variance and finite moments. -/
theorem isProbabilityMeasure_map_netMeasure {μ₁ μDeep : Measure ℝ}
    (hμ₁ : IsCenteredUnitVarAllMoments μ₁) [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {L : ℕ} (n : Fin (L + 2) → ℕ) {α : Type*} [MeasurableSpace α] (f : NetParams n → α) :
    IsProbabilityMeasure ((netMeasure μ₁ μDeep C_b n).map f) := by
  have := hμ₁.isProbabilityMeasure; exact inferInstance

private theorem condCovMatrix_tendsto_mean_and_variance_n1 {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ d : ℕ) {ι : Type*} [Finite ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    let n1 := fun w : Fin (d + 1) → ℕ ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      ∫ θ₁, condCovMatrix σ C_W C_b (n1 w) θ₁ x α β
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w)))
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β))) ∧
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β)
        (netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w)))
      (widthsFilter (d + 1)) (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι; have := hμ₁.isProbabilityMeasure
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β)
  obtain ⟨_, _, hg_meas, hg_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
  obtain ⟨hmean, hvar, _⟩ := collectiveObs_tendsto_mean_and_variance_zero hσ hμ₁ hCW C_b n₀ d x
    hg_meas hg_bd
  rw [collectiveLimit_kernelEntry hσ hμ₁ hCW C_b n₀ x α β d] at hmean
  have hcongr : ∀ᶠ (w : Fin (d + 1) → ℕ) in widthsFilter (d + 1),
      (∫ θ₁, condCovMatrix σ C_W C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) =
      ∫ θ₁, collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) g x θ₁
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))) ∧
      (variance (fun θ₁ ↦ condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β)
        (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w))) =
      variance (collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) g x)
        (netMeasure μ₁ (gaussianReal 0 1) C_b
          (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))) := by
    filter_upwards [tendsto_widthsFilter_last d (eventually_gt_atTop 0)] with w hw
    have hw_last : 0 < fullWidths n₀ (w (Fin.last d)) (Fin.init w) (Fin.last (d + 1)) := by
      rw [fullWidths_last]; exact hw
    have hpt : ∀ θ₁, condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β =
        collectiveObs σ C_W (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) g x θ₁ := fun θ₁ ↦
      condCovMatrix_eq_collectiveObs σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) hw_last θ₁ x α β
    exact ⟨integral_congr_ae (.of_forall hpt), variance_congr (.of_forall hpt)⟩
  exact ⟨hmean.congr' (hcongr.mono fun _ h ↦ h.1.symm),
    hvar.congr' (hcongr.mono fun _ h ↦ h.2.symm)⟩

/-- **Conditional covariance convergence**: under Gaussian weights in layers `ℓ ≥ 2`, every entry of
the conditional covariance matrix `condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x`
converges in mean to `nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β)` and has variance converging to
`0` along `widthsFilter (d + 1)`. -/
theorem condCovMatrix_tendsto_mean_and_variance_zero
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      ∫ θ₁, condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β
        ∂(netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init (fullWidths n₀ nOut w))))
      (widthsFilter (d + 1)) (𝓝 (nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β))) ∧
    Tendsto (fun w : Fin (d + 1) → ℕ ↦
      variance (fun θ₁ ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
        (netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init (fullWidths n₀ nOut w))))
      (widthsFilter (d + 1)) (𝓝 0) := by
  obtain ⟨hmean, hvar⟩ := condCovMatrix_tendsto_mean_and_variance_n1 hσ hμ₁ hCW C_b n₀ d x α β
  exact ⟨hmean.congr (fun w ↦ (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ (gaussianReal 0 1)
      C_W C_b w x (fun M ↦ M α β)).2.1.symm),
    hvar.congr (fun w ↦ (condCovMatrix_netMeasure_init_eq_n1 (σ := σ) μ₁ (gaussianReal 0 1) C_W
      C_b w x (fun M ↦ M α β)).2.2.symm)⟩

private theorem memLp_condCovMatrix_fullWidths_entry {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) {d n₀ nOut : ℕ} (w : Fin d → ℕ) {ι : Type*} [Finite ι]
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (α β : ι) :
    MemLp (fun θ₁ ↦ condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ₁ x α β) 2
      (netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)) := by
  classical
  let := Fintype.ofFinite ι; have := hμ₁.isProbabilityMeasure
  obtain ⟨_, _, hg_meas, hg_bd⟩ := kernelEntry_poly_spec hσ hCW C_b (ι := ι) α β
  by_cases h0 : nOut = 0
  · have hconst : (fun θ₁ ↦ condCovMatrix σ C_W C_b (fullWidths n₀ nOut w) θ₁ x α β) =
        fun _ ↦ (C_b : ℝ) := funext fun θ₁ ↦ (condCovMatrix_apply σ C_W C_b
      (fullWidths n₀ nOut w) θ₁ x α β).trans (by simp [fullWidths_last, h0])
    rw [hconst]; exact memLp_const (C_b : ℝ)
  · have hw_pos : 0 < fullWidths n₀ nOut w (Fin.last (d + 1)) := by
      rw [fullWidths_last]; exact Nat.pos_of_ne_zero h0
    refine (memLp_collectiveObs hσ hμ₁ isCenteredUnitVarAllMoments_gaussianReal C_W C_b
      (fullWidths n₀ nOut w) x hg_meas hg_bd 2).ae_eq (.of_forall fun θ₁ ↦ ?_)
    exact (condCovMatrix_eq_collectiveObs σ C_W C_b (fullWidths n₀ nOut w) hw_pos θ₁ x α β).symm

private theorem condCovMatrix_tendsto_inProb_n1 {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (n₀ d : ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    let n1 : (Fin (d + 1) → ℕ) → Fin (d + 2) → ℕ :=
      fun w ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    ∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w))
        {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ d x α β)})
      (widthsFilter (d + 1)) (𝓝 0) := by
  have := hμ₁.isProbabilityMeasure
  let n1 : (Fin (d + 1) → ℕ) → Fin (d + 2) → ℕ :=
    fun w ↦ fullWidths n₀ (w (Fin.last d)) (Fin.init w)
  refine matrix_inProb_of_entries (fun w ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w))
    (fun w θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x) (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x)
    fun α β ε hε ↦ ?_
  obtain ⟨hmean, hvar⟩ := condCovMatrix_tendsto_mean_and_variance_n1 hσ hμ₁ hCW C_b n₀ d x α β
  exact tendsto_inProb_of_tendsto_mean_variance
    (fun w ↦ netMeasure μ₁ (gaussianReal 0 1) C_b (n1 w))
    (fun w θ₁ ↦ condCovMatrix σ C_W C_b (n1 w) θ₁ x α β)
    (fun w ↦ memLp_condCovMatrix_fullWidths_entry hσ hμ₁ hCW C_b (Fin.init w) x α β)
    (nngpKernel σ μ₁ C_W C_b n₀ d (x α) (x β)) hmean hvar ε hε

private theorem condCovMatrix_dist_init_eq_n1 (σ : ℝ → ℝ) (μ₁ μDeep : Measure ℝ) (C_W : ℝ)
    (C_b : ℝ≥0) (n₀ nOut d : ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀))
    (ε : ℝ) (K : Matrix ι ι ℝ) (w : Fin (d + 1) → ℕ) :
    (netMeasure μ₁ μDeep C_b (fullWidths n₀ (w (Fin.last d)) (Fin.init w)))
      {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b
        (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) θ₁ x α β) (fun α β ↦ K α β)} =
    (netMeasure μ₁ μDeep C_b (Fin.init (fullWidths n₀ nOut w)))
      {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b
        (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β) (fun α β ↦ K α β)} := by
  let F : (n : Fin (d + 2) → ℕ) → (n 0 = n₀) → ℝ≥0∞ := fun n hn0 ↦
    (netMeasure μ₁ μDeep C_b n) {θ₁ | ε < dist (fun α β ↦ condCovMatrix σ C_W C_b n θ₁
      (fun γ ↦ WithLp.toLp 2 fun l ↦ x γ (l.cast hn0)) α β) (fun α β ↦ K α β)}
  have hnm := init_fullWidths_succ n₀ nOut w
  change F (fullWidths n₀ (w (Fin.last d)) (Fin.init w)) (fullWidths_zero _ _ _) =
    F (Fin.init (fullWidths n₀ nOut w)) (by rw [hnm, fullWidths_zero])
  congr 1; exact hnm.symm

/-- Matrix-level convergence in probability of `condCovMatrix` to `nngpKernelMatrix`. -/
theorem condCovMatrix_tendsto_inProb_nngpKernelMatrix
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    ∀ ε > 0, Tendsto (fun w : Fin (d + 1) → ℕ ↦
      (netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init (fullWidths n₀ nOut w)))
        {θ₁ | ε < dist
          (fun α β ↦ condCovMatrix σ C_W C_b (Fin.init (fullWidths n₀ nOut w)) θ₁ x α β)
          (fun α β ↦ nngpKernelMatrix σ μ₁ C_W C_b n₀ d x α β)})
      (widthsFilter (d + 1)) (𝓝 0) := fun ε hε ↦
  (condCovMatrix_tendsto_inProb_n1 hσ hμ₁ hCW C_b n₀ d x ε hε).congr
    (condCovMatrix_dist_init_eq_n1 σ μ₁ (gaussianReal 0 1) C_W C_b n₀ nOut d x ε
      (nngpKernelMatrix σ μ₁ C_W C_b n₀ d x))

/-- **Gaussian-weight FDD convergence (block form)**: for fixed depth `d + 1 ≥ 1`, input dimension
`n₀`, output dimension `nOut`, and finite input collection `x`, when weights in layers `ℓ ≥ 2` are
Gaussian `gaussianReal 0 1`, the law of the block output vector `preActOutBlock σ C_W n₀ nOut w x`
converges weakly along `widthsFilter (d + 1)` to the block pushforward of `nOut` i.i.d. centered
multivariate Gaussians with covariance `nngpKernelMatrix σ μ₁ C_W C_b n₀ d x`. -/
theorem fdd_tendsto_gaussian_weights_block
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
    let toBlock : (Fin nOut → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut × ι) :=
      fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
    let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
      ⟨(Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
    let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
      fun w ↦ ⟨(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map
          (preActOutBlock σ C_W n₀ nOut w x),
        isProbabilityMeasure_map_netMeasure hμ₁ C_b (fullWidths n₀ nOut w) _⟩
    Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim) := by
  classical
  have := hμ₁.isProbabilityMeasure; intro K toBlock μ_lim μ_w
  have hK_psd : K.PosSemidef := nngpKernelMatrix_posSemidef hσ hμ₁ hCW C_b n₀ d x
  rw [tendsto_widthsFilter_iff_seq]; intro w_seq hw_seq
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  let ξrow : Fin nOut → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 fun α ↦ ξ (i, α)
  have hto_cont : Continuous toBlock := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).comp (continuous_apply p.1))
  have hchar_lim : charFun (↑μ_lim) ξ = Complex.ofReal (Real.exp (-(∑ i : Fin nOut,
      ((ξrow i).ofLp ⬝ᵥ K.mulVec (ξrow i).ofLp)) / 2)) := by
    change charFun ((Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock) ξ = _
    rw [charFun_apply, integral_map hto_cont.measurable.aemeasurable (by fun_prop)]
    have hinner : ∀ z : Fin nOut → EuclideanSpace ℝ ι, Complex.exp ((⟪toBlock z, ξ⟫ : ℂ) *
        Complex.I) = ∏ i : Fin nOut, Complex.exp ((⟪z i, ξrow i⟫ : ℂ) * Complex.I) := fun z ↦ by
      rw [show ⟪toBlock z, ξ⟫ = ∑ i : Fin nOut, ⟪z i, ξrow i⟫ from by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toBlock, ξrow]
        exact Fintype.sum_prod_type _, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hinner, integral_fintype_prod_eq_prod (fun i (u : EuclideanSpace ℝ ι) ↦
      Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I))]
    have hcf : ∀ i : Fin nOut, ∫ u : EuclideanSpace ℝ ι,
        Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I) ∂multivariateGaussian 0 K =
        Complex.exp (-(((ξrow i).ofLp ⬝ᵥ K.mulVec (ξrow i).ofLp : ℝ) : ℂ) / 2) := fun i ↦ by
      simpa only [charFun_apply, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
        using charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hK_psd (ξrow i)
    simp_rw [hcf, ← Complex.exp_sum, Complex.ofReal_exp]
    congr 1; simp_rw [← Finset.sum_div, ← Finset.sum_neg_distrib]; push_cast; rfl
  let g_cf : (ι → ι → ℝ) → ℝ := fun M ↦
    Real.exp (-(∑ i : Fin nOut, ((ξrow i).ofLp ⬝ᵥ (Matrix.of M).mulVec (ξrow i).ofLp)) / 2)
  have hg_cont : Continuous g_cf := by dsimp only [g_cf]; fun_prop
  let nFull := fun w : Fin (d + 1) → ℕ ↦ fullWidths n₀ nOut w
  let PInit := fun w : Fin (d + 1) → ℕ ↦
    netMeasure μ₁ (gaussianReal 0 1) C_b (Fin.init (nFull w))
  let SInit := fun (w : Fin (d + 1) → ℕ) (θ₁ : NetParams (Fin.init (nFull w))) ↦
    condCovMatrix σ C_W C_b (Fin.init (nFull w)) θ₁ x
  have hchar_w : ∀ w : Fin (d + 1) → ℕ,
      charFun ((netMeasure μ₁ (gaussianReal 0 1) C_b (nFull w)).map
        (preActOutBlock σ C_W n₀ nOut w x)) ξ =
        Complex.ofReal (∫ θ₁, g_cf (fun α β ↦ SInit w θ₁ α β) ∂(PInit w)) := fun w ↦ by
    let P_last := layerMeasure (gaussianReal 0 1) C_b
      (nFull w (Fin.last (d + 1)).castSucc) (nFull w (Fin.last (d + 2)))
    rw [charFun_apply, integral_map
      (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x).aemeasurable (by fun_prop),
      netMeasure_succ]
    have hint_prod : Integrable (fun θ : NetParams (Fin.init (nFull w)) × LayerParams
        (nFull w (Fin.last (d + 1)).castSucc) (nFull w (Fin.last (d + 2))) ↦
        Complex.exp ((⟪preActOutBlock σ C_W n₀ nOut w x θ, ξ⟫ : ℂ) * Complex.I))
        ((PInit w).prod P_last) :=
      Integrable.of_bound ((Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).measurable.mul_const Complex.I)).comp
        (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x)).aestronglyMeasurable
        1 (.of_forall fun θ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    change ∫ θ : NetParams (Fin.init (nFull w)) × LayerParams _ _,
      Complex.exp ((⟪preActOutBlock σ C_W n₀ nOut w x θ, ξ⟫ : ℂ) * Complex.I)
        ∂((PInit w).prod P_last) = _
    rw [integral_prod _ hint_prod]
    have hslice : ∀ θ₁ : NetParams (Fin.init (nFull w)),
        ∫ θ₂, Complex.exp ((⟪preActOutBlock σ C_W n₀ nOut w x (θ₁, θ₂), ξ⟫ : ℂ) * Complex.I)
          ∂P_last = Complex.ofReal (g_cf (fun α β ↦ SInit w θ₁ α β)) := fun θ₁ ↦ by
      let blockFn : LayerParams (nFull w (Fin.last (d + 1)).castSucc) (nFull w (Fin.last (d + 2))) →
          EuclideanSpace ℝ (Fin (nFull w (Fin.last (d + 2))) × ι) := fun θ₂ ↦ WithLp.toLp 2
        fun p : Fin (nFull w (Fin.last (d + 2))) × ι ↦ preAct σ C_W (nFull w) (θ₁, θ₂) (x p.2) p.1
      have hblock_meas : Measurable blockFn := (WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun p ↦ by
          let f : LayerParams (nFull w (Fin.last (d + 1)).castSucc)
              (nFull w (Fin.last (d + 2))) → ℝ := fun θ₂ ↦ θ₂.2 p.1 +
            Real.sqrt (C_W / (nFull w (Fin.last (d + 1)).castSucc : ℝ)) *
            ∑ l, θ₂.1 p.1 l * σ (preAct σ C_W (Fin.init (nFull w)) θ₁ (x p.2) l)
          rw [show (fun θ₂ ↦ preAct σ C_W (nFull w) (θ₁, θ₂) (x p.2) p.1) = f from
            funext fun θ₂ ↦ preAct_succ_apply σ C_W (nFull w) (θ₁, θ₂) (x p.2) p.1]
          exact (by fun_prop : Measurable f))
      let eIdx : Fin nOut × ι ≃ Fin (nFull w (Fin.last (d + 2))) × ι :=
        Equiv.prodCongr (finCongr (fullWidths_last n₀ nOut w).symm) (Equiv.refl ι)
      let ξ' : EuclideanSpace ℝ (Fin (nFull w (Fin.last (d + 2))) × ι) :=
        WithLp.toLp 2 fun p ↦ ξ (eIdx.symm p)
      simp_rw [show ∀ θ₂, ⟪preActOutBlock σ C_W n₀ nOut w x (θ₁, θ₂), ξ⟫ = ⟪blockFn θ₂, ξ'⟫ from
        fun θ₂ ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockFn, ξ']
          refine Fintype.sum_equiv eIdx _ _ fun p ↦ ?_; congr 1]
      rw [← integral_map hblock_meas.aemeasurable (by fun_prop : Continuous
          (fun y : EuclideanSpace ℝ (Fin (nFull w (Fin.last (d + 2))) × ι) ↦
            Complex.exp ((⟪y, ξ'⟫ : ℂ) * Complex.I))).aestronglyMeasurable]
      have hcf := charFun_map_layerMeasure_preAct_block (σ := σ) C_W hCW C_b (nFull w) x θ₁ ξ'
      rw [charFun_apply] at hcf; rw [hcf]; dsimp only [g_cf]
      have hdot_eq : ∀ i : Fin nOut,
          (WithLp.toLp 2 fun α ↦ ξ' (i.cast (fullWidths_last n₀ nOut w).symm, α)).ofLp ⬝ᵥ
            (SInit w θ₁).mulVec
              (WithLp.toLp 2 fun α ↦ ξ' (i.cast (fullWidths_last n₀ nOut w).symm, α)).ofLp =
          (ξrow i).ofLp ⬝ᵥ (Matrix.of fun α β ↦ SInit w θ₁ α β).mulVec (ξrow i).ofLp := fun i ↦ by
        have h1 : ∀ α, (ξrow i).ofLp α =
            (WithLp.toLp 2 fun α ↦ ξ' (i.cast (fullWidths_last n₀ nOut w).symm, α)).ofLp α :=
          fun α ↦ by simp [ξ', ξrow, eIdx]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, h1]
      have hsum_dot : ∑ i : Fin (nFull w (Fin.last (d + 2))),
          (WithLp.toLp 2 fun α ↦ ξ' (i, α)).ofLp ⬝ᵥ (SInit w θ₁).mulVec
            (WithLp.toLp 2 fun α ↦ ξ' (i, α)).ofLp =
          ∑ i : Fin nOut, (ξrow i).ofLp ⬝ᵥ (Matrix.of fun α β ↦ SInit w θ₁ α β).mulVec
            (ξrow i).ofLp := by
        refine (Fintype.sum_equiv (finCongr (fullWidths_last n₀ nOut w).symm) _ _ fun i ↦ ?_).symm
        dsimp only [finCongr_apply]; exact (hdot_eq i).symm
      exact congr_arg (fun s ↦ Complex.ofReal (Real.exp (-s / 2))) hsum_dot
    simp_rw [hslice, integral_complex_ofReal]
  have hw_tend : Tendsto w_seq atTop (widthsFilter (d + 1)) := by
    rw [widthsFilter_def, Filter.tendsto_pi]; exact hw_seq
  have hg_inProb : ∀ ε > 0, Tendsto (fun m ↦ (PInit (w_seq m))
      {θ₁ | ε < |g_cf (fun α β ↦ SInit (w_seq m) θ₁ α β) - g_cf (fun α β ↦ K α β)|})
      atTop (𝓝 0) := fun ε hε ↦ ((tendsto_prob_comp_of_continuousWithinAt (U := Set.univ)
    (y₀ := fun α β ↦ K α β) (g := g_cf) (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ trivial)
    (condCovMatrix_tendsto_inProb_nngpKernelMatrix hσ hμ₁ hCW C_b n₀ nOut d x)
    hg_cont.continuousWithinAt) ε hε).comp hw_tend
  have hg_bdd : ∀ m θ₁, |g_cf (fun α β ↦ SInit (w_seq m) θ₁ α β)| ≤ 1 := fun m θ₁ ↦ by
    have hS := condCovMatrix_posSemidef σ hCW C_b (Fin.init (nFull (w_seq m))) θ₁ x
    have hsum_nn : 0 ≤ ∑ i : Fin nOut, (ξrow i).ofLp ⬝ᵥ
        (Matrix.of fun α β ↦ SInit (w_seq m) θ₁ α β).mulVec (ξrow i).ofLp :=
      Finset.sum_nonneg fun i _ ↦ hS.dotProduct_mulVec_nonneg (ξrow i).ofLp
    dsimp only [g_cf]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hg_L2 : ∀ m, MemLp (fun θ₁ ↦ g_cf (fun α β ↦ SInit (w_seq m) θ₁ α β)) 2
      (PInit (w_seq m)) := fun m ↦
    MemLp.of_bound ((hg_cont.measurable.comp (measurable_pi_iff.mpr fun α ↦ measurable_pi_iff.mpr
      fun β ↦ (measurable_pi_apply β).comp ((measurable_pi_apply α).comp
        (measurable_condCovMatrix hσ.measurable C_W C_b (Fin.init (nFull (w_seq m)))
          x)))).aestronglyMeasurable)
      1 (.of_forall fun θ₁ ↦ by simpa [Real.norm_eq_abs] using hg_bdd m θ₁)
  have hg_sq_bdd : ∃ M : ℝ, ∀ᶠ m in atTop,
      ∫ θ₁, (g_cf (fun α β ↦ SInit (w_seq m) θ₁ α β)) ^ 2 ∂(PInit (w_seq m)) ≤ M := by
    refine ⟨1, .of_forall fun m ↦ ?_⟩
    have hint2 : Integrable (fun θ₁ ↦ (g_cf (fun α β ↦ SInit (w_seq m) θ₁ α β)) ^ 2)
        (PInit (w_seq m)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hg_L2 m).integrable_norm_pow two_ne_zero
    exact (integral_mono hint2 (integrable_const 1) fun θ₁ ↦ by
      have h := abs_le.mp (hg_bdd m θ₁); nlinarith [h.1, h.2]).trans_eq (by simp)
  have hg_mean := tendsto_integral_of_tendsto_prob_const_of_bdd_sq hg_L2 hg_sq_bdd hg_inProb
  rw [hchar_lim]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hg_mean).congr fun m ↦
    (hchar_w (w_seq m)).symm

/-- **Gaussian-weight FDD convergence**: the joint law of `preActOut σ C_W n₀ nOut w x` under
Gaussian weights in layers `ℓ ≥ 2` converges weakly along `widthsFilter (d + 1)` to `nOut` i.i.d.
centered multivariate Gaussians with covariance `nngpKernelMatrix σ μ₁ C_W C_b n₀ d x`. -/
theorem fdd_tendsto_gaussian_weights
    {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) (n₀ nOut d : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    let K := nngpKernelMatrix σ μ₁ C_W C_b n₀ d x
    let μ_lim : ProbabilityMeasure (Fin nOut → EuclideanSpace ℝ ι) :=
      ⟨Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K, inferInstance⟩
    let μ_w : (Fin (d + 1) → ℕ) → ProbabilityMeasure (Fin nOut → EuclideanSpace ℝ ι) :=
      fun w ↦ ⟨(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map
          (preActOut σ C_W n₀ nOut w x),
        isProbabilityMeasure_map_netMeasure hμ₁ C_b (fullWidths n₀ nOut w) _⟩
    Tendsto μ_w (widthsFilter (d + 1)) (𝓝 μ_lim) := by
  classical
  have := hμ₁.isProbabilityMeasure; intro K μ_lim μ_w
  let toBlock : (Fin nOut → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin nOut × ι) :=
    fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
  have hto_cont : Continuous toBlock := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.2).comp (continuous_apply p.1))
  let fromBlock : EuclideanSpace ℝ (Fin nOut × ι) → (Fin nOut → EuclideanSpace ℝ ι) :=
    fun z i ↦ WithLp.toLp 2 fun α ↦ z (i, α)
  have hfrom_cont : Continuous fromBlock := continuous_pi fun i ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ PiLp.continuous_apply 2 _ (i, α))
  let μ_b : (Fin (d + 1) → ℕ) → ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
    fun w ↦ ⟨(netMeasure μ₁ (gaussianReal 0 1) C_b (fullWidths n₀ nOut w)).map
      (preActOutBlock σ C_W n₀ nOut w x),
      isProbabilityMeasure_map_netMeasure hμ₁ C_b (fullWidths n₀ nOut w) _⟩
  let μ_b_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin nOut × ι)) :=
    ⟨(Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock, inferInstance⟩
  have hpush : Tendsto (fun w ↦ ProbabilityMeasure.map (μ_b w) fromBlock)
      (widthsFilter (d + 1)) (𝓝 (ProbabilityMeasure.map μ_b_lim fromBlock)) :=
    (ProbabilityMeasure.continuous_map hfrom_cont).continuousAt.tendsto.comp
      (fdd_tendsto_gaussian_weights_block hσ hμ₁ hCW C_b n₀ nOut d x)
  have hlim_eq : ProbabilityMeasure.map μ_b_lim fromBlock = μ_lim := by
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
    change ((Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K).map toBlock).map fromBlock =
      Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 K
    rw [Measure.map_map hfrom_cont.measurable hto_cont.measurable,
      show fromBlock ∘ toBlock = id from by ext z i α; rfl, Measure.map_id]
  rw [hlim_eq] at hpush; refine hpush.congr fun w ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
  dsimp only [μ_b, μ_w, ProbabilityMeasure.coe_mk]
  rw [Measure.map_map hfrom_cont.measurable
    (measurable_preActOutBlock hσ.measurable C_W n₀ nOut w x)]
  rfl

end GaussianWeightFDD

end Papers.arxiv_2107_01562
