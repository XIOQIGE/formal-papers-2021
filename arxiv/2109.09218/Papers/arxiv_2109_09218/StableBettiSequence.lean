module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Johnson and Jae-Hun Jung,
   "Instability of the Betti Sequence for Persistent Homology and a Stabilized Version of the
   Betti Sequence", arXiv:2109.09218 (v1), https://arxiv.org/abs/2109.09218. Original paper
   copyright (c) 2021 Megan Johnson and Jae-Hun Jung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramWasserstein
public import PaperLib.Probability.Distributions.GaussianLipschitz
public import Papers.arxiv_2109_09218.BettiSequence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stabilized Betti Sequence, Bijective Wasserstein Stability, and Cumulative Vectorization

Formalization of Sections 3 and 4 of Megan Johnson and Jae-Hun Jung, *Instability of the Betti
Sequence for Persistent Homology and a Stabilized Version of the Betti Sequence*
(`arXiv:2109.09218v1`): the Gaussian-smoothed stable Betti sequence $\vec{v}^s(B)$ using 2D
multivariate Gaussian densities centered at $\mu_i = (\tau_i, \tau_{i+1})$ with positive-definite
covariance matrices $\Sigma_i$ and weights $w_i = 1/N$, the diagonal-matching boundary
counterexample to unrestricted $W_1$-stability alongside the sharp repaired Lipschitz stability
theorem under bijective $1$-Wasserstein distance $W_{1,\mathrm{bij}}$, the explicit two-point
diagram calculation with $C = 0.2$, the boundary-extended truncated-Gaussian Betti sequence
$\vec{v}^{\mathrm{new}}(B)$, and the normalized cumulative Betti sequence
$\hat{v}^{\mathrm{cum}}(B)$.

## Main declarations

- `Papers.«arxiv-2109.09218».gridGaussianMean`,
  `Papers.«arxiv-2109.09218».stableBettiWeight`,
  `Papers.«arxiv-2109.09218».gaussianKernel2D`,
  `Papers.«arxiv-2109.09218».stableBettiSequence`,
  `Papers.«arxiv-2109.09218».isotropicCovariance2D`,
  `Papers.«arxiv-2109.09218».isotropicStableBettiSequence`: Gaussian-smoothed stable Betti
  sequence and its isotropic specialization $\Sigma_i = \Delta\tau \cdot I_2$.
- `Papers.«arxiv-2109.09218».not_stableBettiSequence_lipschitz_wasserstein`: counterexample
  showing unrestricted $W_1$-stability fails when off-diagonal points are matched to the diagonal.
- `Papers.«arxiv-2109.09218».stableBettiLipschitzConst`,
  `Papers.«arxiv-2109.09218».stableBettiSequence_dist_le_bijectionWasserstein`,
  `Papers.«arxiv-2109.09218».isotropicStableBettiSequence_dist_le_bijectionWasserstein`: sharp
  repaired Lipschitz stability under $W_{1,\mathrm{bij}}$ on equal-size off-diagonal diagrams.
- `Papers.«arxiv-2109.09218».example34BaseDiagram`,
  `Papers.«arxiv-2109.09218».example34PerturbedDiagram`,
  `Papers.«arxiv-2109.09218».isotropicStableBettiSequence_example34_sub`,
  `Papers.«arxiv-2109.09218».seqLInfDist_example34_le`: two-point example verification with
  $C = 0.2$.
- `Papers.«arxiv-2109.09218».boundaryExtensionSet`,
  `Papers.«arxiv-2109.09218».extendedDiagramRegion`,
  `Papers.«arxiv-2109.09218».defaultBoundaryGamma`,
  `Papers.«arxiv-2109.09218».extendedBettiSequence`,
  `Papers.«arxiv-2109.09218».cumulativeBettiSequence`,
  `Papers.«arxiv-2109.09218».normalizedCumulativeBettiSequence`,
  `Papers.«arxiv-2109.09218».normalizedCumulativeBettiSequence_boundary_jump`: truncated-Gaussian
  boundary extension and normalized cumulative Betti sequence.

## Source correspondence

- Source: `Betti_Sequence_arXiv.tex` (`arXiv:2109.09218v1`).
- Section 3, Definition 3.1: `gridGaussianMean`, `stableBettiWeight`, `gaussianKernel2D`,
  `stableBettiSequence`, `isotropicCovariance2D`, `isotropicStableBettiSequence`,
  `isotropicStableBettiSequence_apply`.
- Section 3, Theorem 3.3: `not_stableBettiSequence_lipschitz_wasserstein`,
  `stableBettiLipschitzConst`, `stableBettiSequence_dist_le_bijectionWasserstein`,
  `isotropicStableBettiSequence_dist_le_bijectionWasserstein`.
- Section 3, Example 3.4 (Figures 4–6):
  `example34BaseDiagram`, `example34PerturbedDiagram`,
  `isotropicStableBettiSequence_example34Base`, `isotropicStableBettiSequence_example34Perturbed`,
  `isotropicStableBettiSequence_example34_sub`, `seqLInfDist_example34_le`.
- Section 4: `boundaryExtensionSet`, `extendedDiagramRegion`, `defaultBoundaryGamma`,
  `extendedBettiSequence`, `extendedBettiSequence_zero_eq_diagramBettiSequence`,
  `cumulativeBettiSequence`, `cumulativeBettiSequence_eq_sum`,
  `normalizedCumulativeBettiSequence`, `normalizedCumulativeBettiSequence_boundary_jump`.

## Formalization notes

In Section 3 (Theorem 3.3) of `arXiv:2109.09218v1`, Definition 3.1 defines
$\vec{v}^s(B)$ by summing the strictly positive Gaussian density $p_i(x_j \mid \mu_i, \Sigma_i)$
over the off-diagonal points of $B$, whereas the proof treats a $1$-Wasserstein partial matching
$\eta : B \to B'$ as a bijection between off-diagonal points without accounting for points matched
to the diagonal $\Delta$ (where $p_i(\pi_\Delta(x)) > 0$). For $B = \emptyset$ and
$B' = \{(\varepsilon, 2\varepsilon)\}$, $W_1(B, B') \le \varepsilon / 2 \to 0$ while
$\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \to \max_i w_i p_i(0, 0) > 0$
(`not_stableBettiSequence_lipschitz_wasserstein`). Restricting to equal-size diagrams under the
bijective $1$-Wasserstein metric $W_{1,\mathrm{bij}}$ repairs the theorem with explicit constant
$C = \max_i w_i L_i$ (`stableBettiSequence_dist_le_bijectionWasserstein`). For Definition 3.1's
isotropic squared-norm clarification and Example 3.4's intermediate display adjustments, see
`Papers/arxiv-2109.09218/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2109_09218

open AlgebraicTopology ProbabilityTheory Real
open scoped MatrixOrder NNReal

section StableBettiDef

/-- Gaussian mean $\mu_i = (\tau_i, \tau_{i+1}) \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`)
for the $i$-th subinterval ($0$-indexed `i : Fin N`). -/
noncomputable def gridGaussianMean (τMax : ℝ) (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![filtrationNode τMax N i.val, filtrationNode τMax N (i.val + 1)]

/-- Subinterval weight $w_i = 1 / N$. -/
noncomputable def stableBettiWeight (N : ℕ) : ℝ := (N : ℝ)⁻¹

lemma stableBettiWeight_def (N : ℕ) : stableBettiWeight N = (N : ℝ)⁻¹ := rfl

lemma stableBettiWeight_nonneg (N : ℕ) : 0 ≤ stableBettiWeight N :=
  inv_nonneg.mpr (Nat.cast_nonneg N)

/-- Positivity of $w_i = 1 / N$ for $0 < N$. -/
theorem stableBettiWeight_pos {N : ℕ} (hN : 0 < N) : 0 < stableBettiWeight N :=
  inv_pos.mpr (Nat.cast_pos.mpr hN)

/-- The subinterval weights sum to $1$: $\sum_{i : \mathrm{Fin}\,N} w_i = 1$ for $0 < N$. -/
theorem sum_stableBettiWeight_eq_one {N : ℕ} (hN : 0 < N) :
    ∑ _i : Fin N, stableBettiWeight N = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stableBettiWeight_def]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Planar 2D Gaussian probability density $p(x \mid \mu, \Sigma)$ at $x \in \mathbb{R}^2$. -/
noncomputable def gaussianKernel2D (μ : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ S (WithLp.toLp 2 ![x.1, x.2])

lemma gaussianKernel2D_def (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) : gaussianKernel2D μ S x =
      TauCeti.Probability.multivariateGaussianPDFReal μ S (WithLp.toLp 2 ![x.1, x.2]) := rfl

lemma gaussianKernel2D_nonneg (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) : 0 ≤ gaussianKernel2D μ S x :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S _

/-- Stabilized Betti sequence $\vec{v}^s(B) \in \mathbb{R}^N$ summing weighted 2D Gaussian
densities over the off-diagonal points of $B$. -/
noncomputable def stableBettiSequence {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) (τMax : ℝ)
    (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ) : Fin N → ℝ :=
  fun i ↦ stableBettiWeight N *
    ∑ j : ι, if (B j).1 ≠ (B j).2 then gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j)
      else 0

lemma stableBettiSequence_apply {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) (τMax : ℝ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin N) :
    stableBettiSequence B τMax N S i = stableBettiWeight N *
      ∑ j : ι, if (B j).1 ≠ (B j).2 then gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j)
        else 0 := rfl

/-- Isotropic $2 \times 2$ covariance matrix $v \cdot I_2$. -/
noncomputable def isotropicCovariance2D (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  v • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Isotropic stabilized Betti sequence with $\Sigma_i = \Delta\tau \cdot I_2$. -/
noncomputable def isotropicStableBettiSequence {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ)
    (τMax : ℝ) (N : ℕ) : Fin N → ℝ :=
  stableBettiSequence B τMax N fun _ ↦ isotropicCovariance2D (filtrationStep τMax N)

/-- Closed-form evaluation of the isotropic 2D Gaussian kernel for $0 < v$. -/
theorem gaussianKernel2D_isotropicCovariance2D (μ : EuclideanSpace ℝ (Fin 2)) {v : ℝ}
    (hv : 0 < v) (x : ℝ × ℝ) :
    gaussianKernel2D μ (isotropicCovariance2D v) x =
      (2 * π * v)⁻¹ * Real.exp (-((x.1 - μ.ofLp 0) ^ 2 + (x.2 - μ.ofLp 1) ^ 2) / (2 * v)) := by
  let S := isotropicCovariance2D v
  have hS_det : S.det = v ^ 2 := by simp [S, isotropicCovariance2D]
  have hS_inv : S⁻¹ = v⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsmul : (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (v⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul, mul_one]
    exact Matrix.inv_eq_right_inv hsmul
  rw [gaussianKernel2D_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hS_det, hS_inv]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hpow : (2 * π) ^ (-(2 : ℝ) / 2) * (v ^ 2) ^ (-(1 : ℝ) / 2) = (2 * π * v)⁻¹ := by
    have hv_pow : (v ^ 2) ^ (-(1 : ℝ) / 2) = v⁻¹ := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le]
      norm_num
      exact Real.rpow_neg_one v
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, hv_pow]
    field_simp
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.1, x.2] - μ
  have hquad : inner ℝ d ((v⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin d) =
      v⁻¹ * ((x.1 - μ.ofLp 0) ^ 2 + (x.2 - μ.ofLp 1) ^ 2) := by
    have hlin : (v⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin d = v⁻¹ • d := by
      rw [map_smul, LinearMap.smul_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq,
      PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ) d, Fin.sum_univ_two]
    simp [d, Real.norm_eq_abs, sq_abs]
  rw [hpow, hquad]
  congr 2
  field_simp [hv.ne']

/-- Closed-form evaluation of `isotropicStableBettiSequence` when $0 < \tau_{\max}$ and $0 < N$. -/
theorem isotropicStableBettiSequence_apply {ι : Type*} [Fintype ι] (B : ι → ℝ × ℝ) {τMax : ℝ}
    (hτ : 0 < τMax) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    isotropicStableBettiSequence B τMax N i =
      (N : ℝ)⁻¹ * ∑ j : ι, if (B j).1 ≠ (B j).2 then
        (2 * π * filtrationStep τMax N)⁻¹ *
          Real.exp (-(((B j).1 - filtrationNode τMax N i.val) ^ 2 +
            ((B j).2 - filtrationNode τMax N (i.val + 1)) ^ 2) / (2 * filtrationStep τMax N))
      else 0 := by
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ hN
  rw [isotropicStableBettiSequence, stableBettiSequence_apply, stableBettiWeight_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hoff
  · rw [gaussianKernel2D_isotropicCovariance2D _ hΔ]
    simp [gridGaussianMean]
  · rfl

end StableBettiDef

section StabilityAndCounterexample

/-- **Diagonal-matching boundary counterexample to unrestricted $W_1$-stability**: for any
$\tau_{\max} > 0$, $N \ge 1$, and positive-definite covariance matrices $\Sigma_i$, there is no
non-negative constant $C$ such that
$\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \le C \cdot W_1(B, B')$ across arbitrary finite
off-diagonal persistence diagrams $B, B'$ of varying cardinalities (witnessed by $B = \emptyset$ and
$B' = \{(\varepsilon, 2\varepsilon)\}$ as $\varepsilon \to 0^+$). -/
theorem not_stableBettiSequence_lipschitz_wasserstein {τMax : ℝ} (_hτ : 0 < τMax) {N : ℕ}
    (hN : 0 < N) (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ i : Fin N, (S i).PosDef) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M₁ M₂ : ℕ) (B : Fin M₁ → ℝ × ℝ) (B' : Fin M₂ → ℝ × ℝ),
        (∀ j : Fin M₁, (B j).1 ≠ (B j).2) → (∀ j : Fin M₂, (B' j).1 ≠ (B' j).2) →
        seqLInfDist (stableBettiSequence B τMax N S) (stableBettiSequence B' τMax N S) ≤
          C * diagramWassersteinDist 1 B B' := by
  rintro ⟨C, hC0, hC⟩
  let i₀ : Fin N := ⟨0, hN⟩
  let μ₀ := gridGaussianMean τMax N i₀
  let S₀ := S i₀
  have hS₀ : S₀.PosDef := hS i₀
  let f : ℝ × ℝ → ℝ := gaussianKernel2D μ₀ S₀
  have hf0 : 0 < f (0, 0) := by
    dsimp only [f]
    rw [gaussianKernel2D_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : 0 < S₀.det := hS₀.det_pos
    positivity
  have hcont : Continuous f := by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_multivariateGaussianPDFReal_prod μ₀ hS₀
    exact hL.continuous
  have htend : Filter.Tendsto (fun ε : ℝ ↦ f (ε, 2 * ε)) (nhds 0) (nhds (f (0, 0))) := by
    have hpair : Filter.Tendsto (fun ε : ℝ ↦ (ε, 2 * ε)) (nhds 0)
        (nhds ((0 : ℝ), 2 * (0 : ℝ))) :=
      Filter.Tendsto.prodMk_nhds Filter.tendsto_id
        (tendsto_const_nhds.mul Filter.tendsto_id)
    have hcomp := hcont.continuousAt.tendsto.comp hpair
    simpa only [Function.comp_def, mul_zero] using hcomp
  have hev := (tendsto_order.mp htend).1 (f (0, 0) / 2) (by linarith)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ0, hδ⟩ := hev
  let ε : ℝ := min (δ / 2) ((N : ℝ)⁻¹ * (f (0, 0) / 2) / (C + 1))
  have hε0 : 0 < ε := by
    refine lt_min (by positivity) ?_
    have hw : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    positivity
  have hfε : f (0, 0) / 2 < f (ε, 2 * ε) := by
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (by linarith)
  let B₀ : Fin 0 → ℝ × ℝ := Fin.elim0
  let B₁ : Fin 1 → ℝ × ℝ := fun _ ↦ (ε, 2 * ε)
  have hbound := hC 0 1 B₀ B₁ (fun j ↦ Fin.elim0 j) (fun _ ↦ by dsimp [B₁]; linarith)
  have hdist_w1 : diagramWassersteinDist 1 B₀ B₁ ≤ ε / 2 := by
    let m : Fin 0 ≃. Fin 1 :=
      { toFun := Fin.elim0
        invFun := fun _ ↦ none
        inv := fun i _ ↦ Fin.elim0 i }
    refine (diagramWassersteinDist_le_diagramWassersteinCost 1 B₀ B₁ m).trans ?_
    rw [diagramWassersteinCost_one_eq, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one]
    have hsym : m.symm 0 = none := rfl
    rw [hsym]
    dsimp only [B₁]
    rw [dist_diagonalProj, show |(2 * ε - ε)| / 2 = ε / 2 by
      rw [show 2 * ε - ε = ε by ring, abs_of_pos hε0]]
  have hseq_ge : (N : ℝ)⁻¹ * (f (0, 0) / 2) ≤
      seqLInfDist (stableBettiSequence B₀ τMax N S) (stableBettiSequence B₁ τMax N S) := by
    refine (abs_sub_le_seqLInfDist _ _ i₀).trans' ?_
    rw [stableBettiSequence_apply, stableBettiSequence_apply, Fin.sum_univ_zero, mul_zero,
      zero_sub, abs_neg, Fin.sum_univ_one, stableBettiWeight_def]
    have hoff : (B₁ 0).1 ≠ (B₁ 0).2 := by dsimp [B₁]; linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoff h)]
    have hnn : 0 ≤ (N : ℝ)⁻¹ * gaussianKernel2D (gridGaussianMean τMax N i₀) (S i₀) (B₁ 0) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (gaussianKernel2D_nonneg _ _ _)
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hfε.le (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hε_le : ε ≤ (N : ℝ)⁻¹ * (f (0, 0) / 2) / (C + 1) := min_le_right _ _
  have hmul : C * diagramWassersteinDist 1 B₀ B₁ < (N : ℝ)⁻¹ * (f (0, 0) / 2) := by
    calc C * diagramWassersteinDist 1 B₀ B₁
        ≤ C * (ε / 2) := mul_le_mul_of_nonneg_left hdist_w1 hC0
      _ ≤ C * ε := mul_le_mul_of_nonneg_left (by linarith) hC0
      _ ≤ C * ((N : ℝ)⁻¹ * (f (0, 0) / 2) / (C + 1)) :=
          mul_le_mul_of_nonneg_left hε_le hC0
      _ < (N : ℝ)⁻¹ * (f (0, 0) / 2) := by
          have hw : 0 < (N : ℝ)⁻¹ * (f (0, 0) / 2) := by
            have : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
            positivity
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  linarith

/-- Explicit bijective $1$-Wasserstein Lipschitz constant
$C = \max_{i : \mathrm{Fin}\,N} \frac{1}{N} (2\pi)^{-1} (\det \Sigma_i)^{-1/2}
\|\Sigma_i^{-1/2}\|_{\mathrm{op}} \sqrt{2}$ ($0 < N$). -/
noncomputable def stableBettiLipschitzConst {N : ℕ} (hN : 0 < N)
    (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, hN⟩ : Fin N), Finset.mem_univ _⟩ fun i : Fin N ↦
    stableBettiWeight N *
      ((2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ * Real.sqrt 2)

/-- Nonnegativity of `stableBettiLipschitzConst` when every $\Sigma_i$ is positive definite. -/
theorem stableBettiLipschitzConst_nonneg {N : ℕ} (hN : 0 < N)
    (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (hS : ∀ i : Fin N, (S i).PosDef) :
    0 ≤ stableBettiLipschitzConst hN S := by
  have h0 : 0 ≤ stableBettiWeight N *
      ((2 * π) ^ (-(2 : ℝ) / 2) * (S ⟨0, hN⟩).det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S ⟨0, hN⟩))⁻¹‖ * Real.sqrt 2) := by
    refine mul_nonneg (stableBettiWeight_nonneg N) ?_
    have hdet : 0 < (S ⟨0, hN⟩).det := (hS ⟨0, hN⟩).det_pos
    positivity
  rw [stableBettiLipschitzConst]
  exact h0.trans (Finset.le_sup'
    (fun i : Fin N ↦ stableBettiWeight N *
      ((2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ * Real.sqrt 2))
    (Finset.mem_univ (⟨0, hN⟩ : Fin N)))

/-- **Repaired Lipschitz stability theorem under bijective $1$-Wasserstein distance**:
for any equal-size off-diagonal persistence diagrams
$B, B' : \mathrm{Fin}\,M \to \mathbb{R} \times \mathbb{R}$ and positive-definite covariance
matrices $\Sigma_i$,
$$\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \le C \cdot W_{1,\mathrm{bij}}(B, B')$$
where $C = \mathrm{stableBettiLipschitzConst}\,hN\,\Sigma$. -/
theorem stableBettiSequence_dist_le_bijectionWasserstein {M N : ℕ} (hN : 0 < N)
    (B B' : Fin M → ℝ × ℝ) (hB : ∀ j : Fin M, (B j).1 ≠ (B j).2)
    (hB' : ∀ j : Fin M, (B' j).1 ≠ (B' j).2)
    (τMax : ℝ) (S : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ i : Fin N, (S i).PosDef) :
    seqLInfDist (stableBettiSequence B τMax N S) (stableBettiSequence B' τMax N S) ≤
      stableBettiLipschitzConst hN S * diagramBijectionWassersteinDist 1 B B' := by
  have hC_nonneg := stableBettiLipschitzConst_nonneg hN S hS
  rw [seqLInfDist_def, seqSupDist_le_iff]
  refine ⟨mul_nonneg hC_nonneg (diagramBijectionWassersteinDist_nonneg 1 B B'), fun i ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq 1 B B'
  let Kᵢ : ℝ≥0 :=
    ((2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖).toNNReal * (Real.sqrt 2).toNNReal
  have hlip_eucl := lipschitzWith_multivariateGaussianPDFReal (gridGaussianMean τMax N i) (hS i)
  have hlip_prod : LipschitzWith Kᵢ (gaussianKernel2D (gridGaussianMean τMax N i) (S i)) := by
    have hcomp : LipschitzWith
        (((2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖).toNNReal *
          (Real.sqrt 2).toNNReal)
        (TauCeti.Probability.multivariateGaussianPDFReal (gridGaussianMean τMax N i) (S i) ∘
          fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        hlip_eucl.comp lipschitzWith_toLp_fin_two
    exact hcomp
  let Li : ℝ := stableBettiWeight N *
    ((2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ * Real.sqrt 2)
  have hKi_eq : (Kᵢ : ℝ) * stableBettiWeight N = Li := by
    dsimp only [Kᵢ, Li]
    rw [NNReal.coe_mul]
    have hdet : 0 < (S i).det := (hS i).det_pos
    have h1 : 0 ≤ (2 * π) ^ (-(2 : ℝ) / 2) * (S i).det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ := by positivity
    rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
    ring
  rw [stableBettiSequence_apply, stableBettiSequence_apply]
  have hsum_perm : (∑ j : Fin M, if (B' j).1 ≠ (B' j).2 then
      gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' j) else 0) =
      ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' (σ j)) := by
    have h1 : (∑ j : Fin M, if (B' j).1 ≠ (B' j).2 then
        gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' j) else 0) =
        ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' j) :=
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hB' j) h)
    rw [h1]
    exact (Fintype.sum_equiv σ
      (fun j ↦ gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' (σ j)))
      (fun j ↦ gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' j))
      fun _ ↦ rfl).symm
  have hsum_B : (∑ j : Fin M, if (B j).1 ≠ (B j).2 then
      gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j) else 0) =
      ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j) :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hB j) h)
  rw [hsum_B, hsum_perm, ← mul_sub, abs_mul,
    abs_of_nonneg (stableBettiWeight_nonneg N), ← Finset.sum_sub_distrib]
  calc stableBettiWeight N *
        |∑ j : Fin M, (gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j) -
          gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' (σ j)))|
      ≤ stableBettiWeight N *
          ∑ j : Fin M, |gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B j) -
            gaussianKernel2D (gridGaussianMean τMax N i) (S i) (B' (σ j))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (stableBettiWeight_nonneg N)
    _ ≤ stableBettiWeight N *
          ∑ j : Fin M, ((Kᵢ : ℝ) * dist (B j) (B' (σ j))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (stableBettiWeight_nonneg N)
        simpa [Real.dist_eq] using hlip_prod.dist_le_mul (B j) (B' (σ j))
    _ = Li * diagramBijectionWassersteinCost 1 B B' σ := by
        rw [← Finset.mul_sum, diagramBijectionWassersteinCost_one_eq, ← hKi_eq]
        ring
    _ = Li * diagramBijectionWassersteinDist 1 B B' := by rw [hσ]
    _ ≤ stableBettiLipschitzConst hN S * diagramBijectionWassersteinDist 1 B B' :=
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k : Fin N ↦ stableBettiWeight N *
            ((2 * π) ^ (-(2 : ℝ) / 2) * (S k).det ^ (-(1 : ℝ) / 2) *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S k))⁻¹‖ * Real.sqrt 2))
            (Finset.mem_univ i))
          (diagramBijectionWassersteinDist_nonneg 1 B B')

/-- **Isotropic specialization of repaired bijective $1$-Wasserstein stability**:
for $\Sigma_i = \Delta\tau \cdot I_2$ ($0 < \tau_{\max}$, $0 < N$),
$$\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \le
\frac{\sqrt{2}}{2\pi N (\Delta\tau)^{3/2}} \cdot W_{1,\mathrm{bij}}(B, B').$$ -/
theorem isotropicStableBettiSequence_dist_le_bijectionWasserstein {M N : ℕ} (hN : 0 < N)
    (B B' : Fin M → ℝ × ℝ) (hB : ∀ j : Fin M, (B j).1 ≠ (B j).2)
    (hB' : ∀ j : Fin M, (B' j).1 ≠ (B' j).2)
    {τMax : ℝ} (hτ : 0 < τMax) :
    seqLInfDist (isotropicStableBettiSequence B τMax N)
      (isotropicStableBettiSequence B' τMax N) ≤
      ((N : ℝ)⁻¹ * ((2 * π * filtrationStep τMax N)⁻¹ *
        filtrationStep τMax N ^ (-(1 : ℝ) / 2) * Real.sqrt 2)) *
        diagramBijectionWassersteinDist 1 B B' := by
  have hΔ : 0 < filtrationStep τMax N := filtrationStep_pos hτ hN
  set C : ℝ := (N : ℝ)⁻¹ * ((2 * π * filtrationStep τMax N)⁻¹ *
    filtrationStep τMax N ^ (-(1 : ℝ) / 2) * Real.sqrt 2)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  rw [seqLInfDist_def, seqSupDist_le_iff]
  refine ⟨mul_nonneg hC_nn (diagramBijectionWassersteinDist_nonneg 1 B B'), fun i ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq 1 B B'
  let Kᵢ : ℝ≥0 :=
    ((2 * π * filtrationStep τMax N) ^ (-(2 : ℝ) / 2) *
      filtrationStep τMax N ^ (-(1 : ℝ) / 2)).toNNReal * (Real.sqrt 2).toNNReal
  have hlip_eucl := lipschitzWith_multivariateGaussianPDFReal_smul_one
    (gridGaussianMean τMax N i) hΔ
  have hlip_prod : LipschitzWith Kᵢ
      (gaussianKernel2D (gridGaussianMean τMax N i)
        (isotropicCovariance2D (filtrationStep τMax N))) := by
    have hcomp : LipschitzWith
        (((2 * π * filtrationStep τMax N) ^ (-(2 : ℝ) / 2) *
          filtrationStep τMax N ^ (-(1 : ℝ) / 2)).toNNReal * (Real.sqrt 2).toNNReal)
        (TauCeti.Probability.multivariateGaussianPDFReal (gridGaussianMean τMax N i)
          (filtrationStep τMax N • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∘
          fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        hlip_eucl.comp lipschitzWith_toLp_fin_two
    exact hcomp
  have hKi_eq : (Kᵢ : ℝ) * stableBettiWeight N = C := by
    dsimp only [Kᵢ, C]
    rw [NNReal.coe_mul]
    have h1 : 0 ≤ (2 * π * filtrationStep τMax N) ^ (-(2 : ℝ) / 2) *
        filtrationStep τMax N ^ (-(1 : ℝ) / 2) := by positivity
    rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ (Real.sqrt_nonneg 2),
      show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, stableBettiWeight_def]
    ring
  rw [isotropicStableBettiSequence, isotropicStableBettiSequence,
    stableBettiSequence_apply, stableBettiSequence_apply]
  have hsum_perm : (∑ j : Fin M, if (B' j).1 ≠ (B' j).2 then
      gaussianKernel2D (gridGaussianMean τMax N i) (isotropicCovariance2D (filtrationStep τMax N))
        (B' j) else 0) =
      ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i)
        (isotropicCovariance2D (filtrationStep τMax N)) (B' (σ j)) := by
    have h1 : (∑ j : Fin M, if (B' j).1 ≠ (B' j).2 then
        gaussianKernel2D (gridGaussianMean τMax N i)
          (isotropicCovariance2D (filtrationStep τMax N)) (B' j) else 0) =
        ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i)
          (isotropicCovariance2D (filtrationStep τMax N)) (B' j) :=
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hB' j) h)
    rw [h1]
    exact (Fintype.sum_equiv σ
      (fun j ↦ gaussianKernel2D (gridGaussianMean τMax N i)
        (isotropicCovariance2D (filtrationStep τMax N)) (B' (σ j)))
      (fun j ↦ gaussianKernel2D (gridGaussianMean τMax N i)
        (isotropicCovariance2D (filtrationStep τMax N)) (B' j))
      fun _ ↦ rfl).symm
  have hsum_B : (∑ j : Fin M, if (B j).1 ≠ (B j).2 then
      gaussianKernel2D (gridGaussianMean τMax N i) (isotropicCovariance2D (filtrationStep τMax N))
        (B j) else 0) =
      ∑ j : Fin M, gaussianKernel2D (gridGaussianMean τMax N i)
        (isotropicCovariance2D (filtrationStep τMax N)) (B j) :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hB j) h)
  rw [hsum_B, hsum_perm, ← mul_sub, abs_mul,
    abs_of_nonneg (stableBettiWeight_nonneg N), ← Finset.sum_sub_distrib]
  calc stableBettiWeight N *
        |∑ j : Fin M, (gaussianKernel2D (gridGaussianMean τMax N i)
            (isotropicCovariance2D (filtrationStep τMax N)) (B j) -
          gaussianKernel2D (gridGaussianMean τMax N i)
            (isotropicCovariance2D (filtrationStep τMax N)) (B' (σ j)))|
      ≤ stableBettiWeight N *
          ∑ j : Fin M, |gaussianKernel2D (gridGaussianMean τMax N i)
            (isotropicCovariance2D (filtrationStep τMax N)) (B j) -
          gaussianKernel2D (gridGaussianMean τMax N i)
            (isotropicCovariance2D (filtrationStep τMax N)) (B' (σ j))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (stableBettiWeight_nonneg N)
    _ ≤ stableBettiWeight N *
          ∑ j : Fin M, ((Kᵢ : ℝ) * dist (B j) (B' (σ j))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (stableBettiWeight_nonneg N)
        simpa [Real.dist_eq] using hlip_prod.dist_le_mul (B j) (B' (σ j))
    _ = C * diagramBijectionWassersteinCost 1 B B' σ := by
        rw [← Finset.mul_sum, diagramBijectionWassersteinCost_one_eq, ← hKi_eq]
        ring
    _ = C * diagramBijectionWassersteinDist 1 B B' := by rw [hσ]

end StabilityAndCounterexample

section Example34

/-- Base two-point persistence diagram $B = [(0.25, 0.5 - \varepsilon / 2), (0.75, 0.8)]$
in Example 3.4 (Figure 4). -/
noncomputable def example34BaseDiagram (ε : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(0.25, 0.5 - ε / 2), (0.75, 0.8)]

/-- Perturbed two-point persistence diagram $B' = [(0.25, 0.5 + \varepsilon / 2), (0.75, 0.8)]$
in Example 3.4 (Figure 5). -/
noncomputable def example34PerturbedDiagram (ε : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(0.25, 0.5 + ε / 2), (0.75, 0.8)]

/-- Exact evaluation of $\vec{v}^s(B)$ at $\tau_{\max} = 1$, $N = 2$ for `example34BaseDiagram`
($0 < \varepsilon < 0.5$). -/
theorem isotropicStableBettiSequence_example34Base {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 0.5) :
    isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 0 =
      (2 * π)⁻¹ * (Real.exp (-1 / 16 - ε ^ 2 / 4) + Real.exp (-261 / 400)) ∧
    isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 1 =
      (2 * π)⁻¹ * (Real.exp (-5 / 16 - ε / 2 - ε ^ 2 / 4) + Real.exp (-41 / 400)) := by
  have hstep : filtrationStep 1 2 = 0.5 := by rw [filtrationStep_def]; norm_num
  have hn0 : filtrationNode 1 2 0 = 0 := by rw [filtrationNode_def, hstep]; norm_num
  have hn1 : filtrationNode 1 2 1 = 0.5 := by rw [filtrationNode_def, hstep]; norm_num
  have hn2 : filtrationNode 1 2 2 = 1 := by rw [filtrationNode_def, hstep]; norm_num
  have hoff0 : (example34BaseDiagram ε 0).1 ≠ (example34BaseDiagram ε 0).2 := by
    dsimp [example34BaseDiagram]; linarith
  have hoff1 : (example34BaseDiagram ε 1).1 ≠ (example34BaseDiagram ε 1).2 := by
    dsimp [example34BaseDiagram]; norm_num
  constructor
  · rw [isotropicStableBettiSequence_apply _ zero_lt_one (by omega) 0, Fin.sum_univ_two,
      ite_eq_left_iff.mpr (fun h ↦ absurd hoff0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hoff1 h)]
    dsimp [example34BaseDiagram]
    rw [hstep, hn0, hn1]
    have e1 : -(((0.25 : ℝ) - 0) ^ 2 + (0.5 - ε / 2 - 0.5) ^ 2) / (2 * 0.5) =
        -1 / 16 - ε ^ 2 / 4 := by ring
    have e2 : -(((0.75 : ℝ) - 0) ^ 2 + (0.8 - 0.5) ^ 2) / (2 * 0.5) = -261 / 400 := by norm_num
    rw [e1, e2]; norm_num; ring
  · rw [isotropicStableBettiSequence_apply _ zero_lt_one (by omega) 1, Fin.sum_univ_two,
      ite_eq_left_iff.mpr (fun h ↦ absurd hoff0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hoff1 h)]
    dsimp [example34BaseDiagram]
    rw [hstep, hn1, hn2]
    have e1 : -(((0.25 : ℝ) - 0.5) ^ 2 + (0.5 - ε / 2 - 1) ^ 2) / (2 * 0.5) =
        -5 / 16 - ε / 2 - ε ^ 2 / 4 := by ring
    have e2 : -(((0.75 : ℝ) - 0.5) ^ 2 + (0.8 - 1) ^ 2) / (2 * 0.5) = -41 / 400 := by norm_num
    rw [e1, e2]; norm_num; ring

/-- Exact evaluation of $\vec{v}^s(B')$ at $\tau_{\max} = 1$, $N = 2$ for
`example34PerturbedDiagram` ($0 < \varepsilon$). -/
theorem isotropicStableBettiSequence_example34Perturbed {ε : ℝ} (hε0 : 0 < ε) :
    isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 0 =
      (2 * π)⁻¹ * (Real.exp (-1 / 16 - ε ^ 2 / 4) + Real.exp (-261 / 400)) ∧
    isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 1 =
      (2 * π)⁻¹ * (Real.exp (-5 / 16 + ε / 2 - ε ^ 2 / 4) + Real.exp (-41 / 400)) := by
  have hstep : filtrationStep 1 2 = 0.5 := by rw [filtrationStep_def]; norm_num
  have hn0 : filtrationNode 1 2 0 = 0 := by rw [filtrationNode_def, hstep]; norm_num
  have hn1 : filtrationNode 1 2 1 = 0.5 := by rw [filtrationNode_def, hstep]; norm_num
  have hn2 : filtrationNode 1 2 2 = 1 := by rw [filtrationNode_def, hstep]; norm_num
  have hoff0 : (example34PerturbedDiagram ε 0).1 ≠ (example34PerturbedDiagram ε 0).2 := by
    dsimp [example34PerturbedDiagram]; linarith
  have hoff1 : (example34PerturbedDiagram ε 1).1 ≠ (example34PerturbedDiagram ε 1).2 := by
    dsimp [example34PerturbedDiagram]; norm_num
  constructor
  · rw [isotropicStableBettiSequence_apply _ zero_lt_one (by omega) 0, Fin.sum_univ_two,
      ite_eq_left_iff.mpr (fun h ↦ absurd hoff0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hoff1 h)]
    dsimp [example34PerturbedDiagram]
    rw [hstep, hn0, hn1]
    have e1 : -(((0.25 : ℝ) - 0) ^ 2 + (0.5 + ε / 2 - 0.5) ^ 2) / (2 * 0.5) =
        -1 / 16 - ε ^ 2 / 4 := by ring
    have e2 : -(((0.75 : ℝ) - 0) ^ 2 + (0.8 - 0.5) ^ 2) / (2 * 0.5) = -261 / 400 := by norm_num
    rw [e1, e2]; norm_num; ring
  · rw [isotropicStableBettiSequence_apply _ zero_lt_one (by omega) 1, Fin.sum_univ_two,
      ite_eq_left_iff.mpr (fun h ↦ absurd hoff0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hoff1 h)]
    dsimp [example34PerturbedDiagram]
    rw [hstep, hn1, hn2]
    have e1 : -(((0.25 : ℝ) - 0.5) ^ 2 + (0.5 + ε / 2 - 1) ^ 2) / (2 * 0.5) =
        -5 / 16 + ε / 2 - ε ^ 2 / 4 := by ring
    have e2 : -(((0.75 : ℝ) - 0.5) ^ 2 + (0.8 - 1) ^ 2) / (2 * 0.5) = -41 / 400 := by norm_num
    rw [e1, e2]; norm_num; ring

/-- Exact difference vector $\vec{v}^s(B) - \vec{v}^s(B')$ and $W_1 / W_{1,\mathrm{bij}}$ bounds
in Example 3.4 ($0 < \varepsilon < 0.5$). -/
theorem isotropicStableBettiSequence_example34_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.5) :
    isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 0 -
      isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 0 = 0 ∧
    isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 1 -
      isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 1 =
      (2 * π)⁻¹ *
        (Real.exp (-5 / 16 - ε / 2 - ε ^ 2 / 4) - Real.exp (-5 / 16 + ε / 2 - ε ^ 2 / 4)) ∧
    diagramBijectionWassersteinDist 1 (example34BaseDiagram ε) (example34PerturbedDiagram ε) ≤ ε ∧
    diagramWassersteinDist 1 (example34BaseDiagram ε) (example34PerturbedDiagram ε) ≤ ε := by
  obtain ⟨hb0, hb1⟩ := isotropicStableBettiSequence_example34Base hε0 hε1
  obtain ⟨hp0, hp1⟩ := isotropicStableBettiSequence_example34Perturbed hε0
  have hbij : diagramBijectionWassersteinDist 1 (example34BaseDiagram ε)
      (example34PerturbedDiagram ε) ≤ ε := by
    refine (diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost 1
      (example34BaseDiagram ε) (example34PerturbedDiagram ε) (Equiv.refl (Fin 2))).trans ?_
    rw [diagramBijectionWassersteinCost_one_eq, Fin.sum_univ_two]
    dsimp [example34BaseDiagram, example34PerturbedDiagram]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self, add_zero]
    have hx : |(0.25 : ℝ) - 0.25| = 0 := by norm_num
    have hy : |(0.5 - ε / 2) - (0.5 + ε / 2)| = ε := by
      rw [show (0.5 - ε / 2) - (0.5 + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε0]
    rw [hx, hy, max_eq_right hε0.le]
  refine ⟨by linarith, ?_, hbij,
    (diagramWassersteinDist_le_diagramBijectionWassersteinDist zero_lt_one _ _).trans hbij⟩
  rw [hb1, hp1]; ring

/-- Explicit Lipschitz stability bound
$\|\vec{v}^s(B) - \vec{v}^s(B')\|_\infty \le 0.2 \cdot \varepsilon$
for Example 3.4 ($0 < \varepsilon < 0.5$). -/
theorem seqLInfDist_example34_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.5) :
    seqLInfDist (isotropicStableBettiSequence (example34BaseDiagram ε) 1 2)
      (isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2) ≤ 0.2 * ε := by
  obtain ⟨hd0, hd1, _, _⟩ := isotropicStableBettiSequence_example34_sub hε0 hε1
  rw [seqLInfDist_def, seqSupDist_le_iff]
  refine ⟨by positivity, fun i ↦ ?_⟩
  fin_cases i
  · change |isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 0 -
        isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 0| ≤ 0.2 * ε
    rw [hd0, abs_zero]; positivity
  · change |isotropicStableBettiSequence (example34BaseDiagram ε) 1 2 1 -
        isotropicStableBettiSequence (example34PerturbedDiagram ε) 1 2 1| ≤ 0.2 * ε
    rw [hd1]
    have hdiff_nonpos :
        Real.exp (-5 / 16 - ε / 2 - ε ^ 2 / 4) - Real.exp (-5 / 16 + ε / 2 - ε ^ 2 / 4) ≤ 0 := by
      rw [sub_nonpos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_mul, abs_of_pos (by positivity), abs_of_nonpos hdiff_nonpos, neg_sub]
    have hbase_le : Real.exp (-5 / 16 - ε ^ 2 / 4) ≤ 16 / 21 := by
      calc Real.exp (-5 / 16 - ε ^ 2 / 4)
          ≤ Real.exp (-(5 / 16 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp (5 / 16))⁻¹ := Real.exp_neg (5 / 16)
        _ ≤ (1 + 5 / 16 : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_le_exp (5 / 16 : ℝ)]
        _ = 16 / 21 := by norm_num
    have hexp_half_le : Real.exp (ε / 2) ≤ 4 / 3 := by
      calc Real.exp (ε / 2)
          ≤ Real.exp (-(-(1 / 4 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := Real.exp_neg (-(1 / 4 : ℝ))
        _ ≤ (1 + (-1 / 4 : ℝ))⁻¹ := by
            rw [inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
        _ = 4 / 3 := by norm_num
    have h1_sub_le : 1 - Real.exp (-ε) ≤ ε := by
      linarith [Real.add_one_le_exp (-ε)]
    have hfac : Real.exp (-5 / 16 + ε / 2 - ε ^ 2 / 4) - Real.exp (-5 / 16 - ε / 2 - ε ^ 2 / 4) =
        Real.exp (-5 / 16 - ε ^ 2 / 4) * Real.exp (ε / 2) * (1 - Real.exp (-ε)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hpi_inv : (2 * π)⁻¹ ≤ 100 / 628 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    rw [hfac]
    have hnn1 : 0 ≤ Real.exp (-5 / 16 - ε ^ 2 / 4) * Real.exp (ε / 2) * (1 - Real.exp (-ε)) := by
      have : 0 ≤ 1 - Real.exp (-ε) := by
        rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr (by linarith)
      positivity
    calc (2 * π)⁻¹ *
          (Real.exp (-5 / 16 - ε ^ 2 / 4) * Real.exp (ε / 2) * (1 - Real.exp (-ε)))
        ≤ (100 / 628) * ((16 / 21) * (4 / 3) * ε) := by
          refine mul_le_mul hpi_inv ?_ hnn1 (by norm_num)
          refine mul_le_mul (mul_le_mul hbase_le hexp_half_le (Real.exp_pos _).le (by norm_num))
            h1_sub_le ?_ (by norm_num)
          rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr (by linarith)
      _ ≤ 0.2 * ε := by linarith

end Example34

section ExtendedAndCumulativeBetti

/-- Boundary extension set $X_i = \{(b, d) \mid \tau_{i+1} < b < \tau_{i+1} + \gamma_i \Delta\tau\}
\cup \{(b, d) \mid \tau_i - \gamma_i \Delta\tau < d < \tau_i\}$ ($0$-indexed `i : Fin N`). -/
noncomputable def boundaryExtensionSet (τMax : ℝ) (N : ℕ) (γ : Fin N → ℝ) (i : Fin N) :
    Set (ℝ × ℝ) :=
  {p | filtrationNode τMax N (i.val + 1) < p.1 ∧
      p.1 < filtrationNode τMax N (i.val + 1) + γ i * filtrationStep τMax N} ∪
    {p | filtrationNode τMax N i.val - γ i * filtrationStep τMax N < p.2 ∧
      p.2 < filtrationNode τMax N i.val}

/-- Extended persistence-diagram region $\tilde{D}_i = D_i \cup X_i$. -/
noncomputable def extendedDiagramRegion (τMax : ℝ) (N : ℕ) (γ : Fin N → ℝ) (i : Fin N) :
    Set (ℝ × ℝ) :=
  diagramRegion τMax N i ∪ boundaryExtensionSet τMax N γ i

/-- Default boundary extension weight $\gamma_i = (N - i) / 10$ ($0$-indexed `i : Fin N`). -/
noncomputable def defaultBoundaryGamma (N : ℕ) (i : Fin N) : ℝ :=
  ((N - i.val : ℕ) : ℝ) / 10

/-- Truncated-Gaussian extended Betti sequence $\vec{v}^{\mathrm{new}}(B) \in \mathbb{R}^N$
counting off-diagonal points in $\tilde{D}_i = D_i \cup X_i$. -/
noncomputable def extendedBettiSequence {ι : Type*} (B : ι → ℝ × ℝ) (τMax : ℝ) (N : ℕ)
    (γ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (Nat.card {j : ι // (B j).1 ≠ (B j).2 ∧ B j ∈ extendedDiagramRegion τMax N γ i} : ℝ)

/-- When $\gamma = 0$, $X_i = \emptyset$ and $\tilde{D}_i = D_i$. -/
@[simp, grind =] theorem extendedDiagramRegion_zero (τMax : ℝ) (N : ℕ) (i : Fin N) :
    extendedDiagramRegion τMax N 0 i = diagramRegion τMax N i := by
  ext p
  simp only [extendedDiagramRegion, boundaryExtensionSet, Pi.zero_apply, zero_mul, add_zero,
    sub_zero, Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith

/-- When $\gamma = 0$, $\vec{v}^{\mathrm{new}}(B)$ reduces identically to $\vec{v}(B)$. -/
@[simp, grind =] theorem extendedBettiSequence_zero_eq_diagramBettiSequence {ι : Type*}
    (B : ι → ℝ × ℝ) (τMax : ℝ) (N : ℕ) :
    extendedBettiSequence B τMax N 0 = diagramBettiSequence B τMax N := by
  ext i
  simp [extendedBettiSequence, diagramBettiSequence_apply]

/-- Recursive helper defining the $k$-th entry of the cumulative Betti sequence for $k < N$. -/
noncomputable def cumulativeBettiAux {N : ℕ} (v : Fin N → ℝ) : (k : ℕ) → k < N → ℝ
  | 0, hk => v ⟨0, hk⟩
  | k + 1, hk => v ⟨k + 1, hk⟩ + cumulativeBettiAux v k (Nat.lt_of_succ_lt hk)

/-- Cumulative Betti sequence $\vec{v}^{\mathrm{cum}} \in \mathbb{R}^N$ defined recursively by
$v^{\mathrm{cum}}_0 = v_0$ and $v^{\mathrm{cum}}_{i+1} = v_{i+1} + v^{\mathrm{cum}}_i$. -/
noncomputable def cumulativeBettiSequence {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  cumulativeBettiAux v i.val i.isLt

@[simp, grind =] lemma cumulativeBettiSequence_zero {N : ℕ} (v : Fin N → ℝ) (h0 : 0 < N) :
    cumulativeBettiSequence v ⟨0, h0⟩ = v ⟨0, h0⟩ := rfl

@[simp, grind =] lemma cumulativeBettiSequence_succ {N : ℕ} (v : Fin N → ℝ) {k : ℕ}
    (hk : k + 1 < N) :
    cumulativeBettiSequence v ⟨k + 1, hk⟩ =
      v ⟨k + 1, hk⟩ + cumulativeBettiSequence v ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

lemma cumulativeBettiAux_eq_sum {N : ℕ} (v : Fin N → ℝ) (k : ℕ) (hk : k < N) :
    cumulativeBettiAux v k hk =
      ∑ j : Fin N, if j.val ≤ k then v j else 0 := by
  induction k with
  | zero =>
    rw [cumulativeBettiAux, Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ k ih =>
    rw [cumulativeBettiAux, ih (Nat.lt_of_succ_lt hk)]
    have hsingle : v ⟨k + 1, hk⟩ =
        ∑ j : Fin N, if j = ⟨k + 1, hk⟩ then v j else 0 := by
      rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = ⟨k + 1, hk⟩
    · subst hj; simp
    · have hne : j.val ≠ k + 1 := fun h ↦ hj (Fin.ext h)
      have hiff : j.val ≤ k + 1 ↔ j.val ≤ k := by omega
      simp [hj, hiff]

/-- Closed-form partial-sum formula $v^{\mathrm{cum}}_i = \sum_{j \le i} v_j$. -/
theorem cumulativeBettiSequence_eq_sum {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    cumulativeBettiSequence v i = ∑ j : Fin N, if j ≤ i then v j else 0 :=
  cumulativeBettiAux_eq_sum v i.val i.isLt

/-- Sequence $L^\infty$ norm $\|v\|_\infty = \max_i |v_i|$ on `Fin N → ℝ`. -/
noncomputable def seqLInfNorm {N : ℕ} (v : Fin N → ℝ) : ℝ := seqSupDist v 0

lemma seqLInfNorm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ seqLInfNorm v := seqSupDist_nonneg v 0

/-- Normalized cumulative Betti sequence $\hat{v}^{\mathrm{cum}} = \vec{v}^{\mathrm{cum}} /
\|\vec{v}^{\mathrm{cum}}\|_\infty$. -/
noncomputable def normalizedCumulativeBettiSequence {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  cumulativeBettiSequence v i / seqLInfNorm (cumulativeBettiSequence v)

/-- **Section 4 boundary-shift jump of the normalized cumulative Betti sequence**:
for $N = 20$ bins and $m > 0$ bars, shifting from $v = \langle 0, m, 0, \dots, 0 \rangle$ to
$v' = \langle m, m, 0, \dots, 0 \rangle$ jumps the first normalized cumulative coordinate from
$0$ to $0.5$ while all coordinates $i \ge 1$ equal $1$. -/
theorem normalizedCumulativeBettiSequence_boundary_jump {m : ℝ} (hm : 0 < m) :
    let v : Fin 20 → ℝ := fun i ↦ if i.val = 1 then m else 0
    let v' : Fin 20 → ℝ := fun i ↦ if i.val ≤ 1 then m else 0
    normalizedCumulativeBettiSequence v 0 = 0 ∧
      (∀ i : Fin 20, 1 ≤ i.val → normalizedCumulativeBettiSequence v i = 1) ∧
      normalizedCumulativeBettiSequence v' 0 = 0.5 ∧
      (∀ i : Fin 20, 1 ≤ i.val → normalizedCumulativeBettiSequence v' i = 1) := by
  intro v v'
  have hcum_v (i : Fin 20) : cumulativeBettiSequence v i = if 1 ≤ i.val then m else 0 := by
    rw [cumulativeBettiSequence_eq_sum]
    fin_cases i <;> simp [v, Fin.sum_univ_succ]
  have hcum_v' (i : Fin 20) : cumulativeBettiSequence v' i = if 1 ≤ i.val then 2 * m else m := by
    rw [cumulativeBettiSequence_eq_sum]
    fin_cases i <;> simp [v', Fin.sum_univ_succ] <;> ring
  have hnorm_v : seqLInfNorm (cumulativeBettiSequence v) = m := by
    apply le_antisymm
    · rw [seqLInfNorm, seqSupDist_le_iff]
      refine ⟨hm.le, fun i ↦ ?_⟩
      rw [hcum_v i, Pi.zero_apply, sub_zero]
      split_ifs <;> simp [abs_of_pos hm]; linarith
    · calc m = |cumulativeBettiSequence v ⟨1, by omega⟩ - 0| := by
            rw [hcum_v ⟨1, by omega⟩]; simp [abs_of_pos hm]
        _ ≤ seqLInfNorm (cumulativeBettiSequence v) :=
            abs_sub_le_seqSupDist (cumulativeBettiSequence v) 0 ⟨1, by omega⟩
  have hnorm_v' : seqLInfNorm (cumulativeBettiSequence v') = 2 * m := by
    apply le_antisymm
    · rw [seqLInfNorm, seqSupDist_le_iff]
      refine ⟨by linarith, fun i ↦ ?_⟩
      rw [hcum_v' i, Pi.zero_apply, sub_zero]
      split_ifs <;> simp [abs_of_pos hm, abs_of_pos (show 0 < 2 * m by linarith)]; linarith
    · calc 2 * m = |cumulativeBettiSequence v' ⟨1, by omega⟩ - 0| := by
            rw [hcum_v' ⟨1, by omega⟩]; simp [abs_of_pos (show 0 < 2 * m by linarith)]
        _ ≤ seqLInfNorm (cumulativeBettiSequence v') :=
            abs_sub_le_seqSupDist (cumulativeBettiSequence v') 0 ⟨1, by omega⟩
  refine ⟨?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [normalizedCumulativeBettiSequence, hcum_v 0]; simp
  · rw [normalizedCumulativeBettiSequence, hcum_v i,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hnorm_v, div_self hm.ne']
  · rw [normalizedCumulativeBettiSequence, hcum_v' 0, hnorm_v']
    simp [div_eq_mul_inv, mul_comm, hm.ne']
    norm_num
  · rw [normalizedCumulativeBettiSequence, hcum_v' i,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hnorm_v', div_self (by linarith)]

end ExtendedAndCumulativeBetti

end Papers.arxiv_2109_09218
