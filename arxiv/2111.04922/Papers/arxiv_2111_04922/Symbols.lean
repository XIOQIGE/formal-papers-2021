module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "Novel mass-based multigrid
   relaxation schemes for the Stokes equations", arXiv:2111.04922 (arXiv:2111.04922v1),
   https://arxiv.org/abs/2111.04922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Local Fourier Analysis Symbols and Mass-Laplacian Smoothing Bounds

This module formalizes under standard Lean axioms the local Fourier analysis (LFA) foundation
for staggered Marker-and-Cell (MAC) multigrid relaxation of the two-dimensional Stokes equations:
standard-coarsening low- and high-frequency domains, matrix-spectrum and scalar LFA local and
optimal smoothing factors, matrix-pencil spectral characterizations over $\mathbb{C}$, the Fourier
symbols of the scalar Laplacian, bilinear finite-element mass stencil, MAC Stokes operator, and
distributive transformation, the exact high-frequency range $[8/9, 16/9]$ of the mass-Laplacian
product symbol, and the optimal smoothing factor $1/3$ (uniquely achieved at $\omega = 3/4$) of
mass-based scalar Poisson relaxation.

## Main declarations

* `Papers.arxiv_2111_04922.lowFreqSet`, `Papers.arxiv_2111_04922.highFreqSet`:
  standard-coarsening low-frequency domain $[-\pi/2, \pi/2)^2$ and high-frequency domain
  $[-\pi/2, 3\pi/2)^2 \setminus [-\pi/2, \pi/2)^2$.
* `Papers.arxiv_2111_04922.highFreqEigModuli`, `Papers.arxiv_2111_04922.locSmoothingFactor`,
  `Papers.arxiv_2111_04922.optSmoothingFactor`: matrix-spectrum LFA local and optimal smoothing
  factors $\mu_{\mathrm{loc}}$ and $\mu_{\mathrm{opt}}$.
* `Papers.arxiv_2111_04922.scalarHighFreqModuli`,
  `Papers.arxiv_2111_04922.scalarLocSmoothingFactor`,
  `Papers.arxiv_2111_04922.scalarOptSmoothingFactor`: scalar LFA local and optimal smoothing
  factors.
* `Papers.arxiv_2111_04922.spectrum_matrix_nonempty`,
  `Papers.arxiv_2111_04922.mem_spectrum_matrix_iff_det_eq_zero`,
  `Papers.arxiv_2111_04922.mem_spectrum_one_sub_smul_iff`,
  `Papers.arxiv_2111_04922.mem_spectrum_one_sub_real_smul_iff`,
  `Papers.arxiv_2111_04922.mem_spectrum_inv_mul_iff_det_eq_zero`,
  `Papers.arxiv_2111_04922.spectrum_mul_mul_of_isUnit`: determinant and generalized matrix-pencil
  characterizations of complex matrix spectra.
* `Papers.arxiv_2111_04922.scaledLaplacianSymbol`,
  `Papers.arxiv_2111_04922.scalarLaplacianSymbol`, `Papers.arxiv_2111_04922.massSymbol`,
  `Papers.arxiv_2111_04922.scaledInvMassSymbol`, `Papers.arxiv_2111_04922.massLaplacianRatio`:
  scalar LFA symbols $m(\boldsymbol{\theta})$, $\widetilde{A}_s$, $\widetilde{Q}$,
  $m_s(\boldsymbol{\theta})$, and
  $m_r(\boldsymbol{\theta}) = 4m(\boldsymbol{\theta}) / m_s(\boldsymbol{\theta})$.
* `Papers.arxiv_2111_04922.stokesSymbol`, `Papers.arxiv_2111_04922.distributiveRightSymbol`,
  `Papers.arxiv_2111_04922.distributedSymbol`,
  `Papers.arxiv_2111_04922.stokesSymbol_mul_distributiveRightSymbol`: $3 \times 3$ MAC Stokes
  symbol $\widetilde{\mathcal{L}}$, distributive right-preconditioner symbol $\widetilde{P}$, and
  distributed symbol $\widetilde{\mathcal{K}} = \widetilde{\mathcal{L}}\widetilde{P}$.
* `Papers.arxiv_2111_04922.eta1`, `Papers.arxiv_2111_04922.eta2`,
  `Papers.arxiv_2111_04922.massLaplacianRatio_mem_Icc_of_mem_highFreqSet`,
  `Papers.arxiv_2111_04922.image_massLaplacianRatio_highFreqSet`: tight high-frequency range
  $m_r(T^{\mathrm{high}}) = [8/9, 16/9]$.
* `Papers.arxiv_2111_04922.scalarMassErrorSymbol`,
  `Papers.arxiv_2111_04922.scalarLocSmoothingFactor_scalarMassErrorSymbol`,
  `Papers.arxiv_2111_04922.scalarOptSmoothingFactor_scalarMassErrorSymbol`,
  `Papers.arxiv_2111_04922.scalarLocSmoothingFactor_scalarMassErrorSymbol_eq_one_third_iff`:
  optimal smoothing factor $1/3$ for mass-based scalar Laplacian relaxation and unique optimal
  damping $\omega = 3/4$.

## Source correspondence

* `MAC_mass.tex`, Section 3 (`\label{sec:smoothing-analysis}`):
  * Standard-coarsening frequency sets $T^{\mathrm{low}}$ and $T^{\mathrm{high}}$ ->
    `lowFreqSet`, `highFreqSet`.
  * Definition 3.1 -> `highFreqEigModuli`, `locSmoothingFactor`.
  * Definition 3.2 (`\label{def-opt}`) -> `optSmoothingFactor`.
  * Scaled and scalar Laplacian symbols (`\label{eq:scaled-symbol-Ah}`,
    `\label{eq:scalar-symbol-Laplace}`) -> `scaledLaplacianSymbol`,
    `scaledLaplacianSymbol_eq_cos`, `scalarLaplacianSymbol`.
  * Bilinear mass symbol, scaled inverse mass symbol, and ratio
    (`\label{eq:scaled-symbol-Q-inverse}`, `\label{eq:ratio-mr}`) -> `massSymbol`,
    `scaledInvMassSymbol`, `massLaplacianRatio`, `massSymbol_mul_scalarLaplacianSymbol`.
  * MAC Stokes, distributive right-preconditioner, and distributed $3 \times 3$ symbols ->
    `stokesSymbol`, `distributiveRightSymbol`, `distributedSymbol`,
    `stokesSymbol_mul_distributiveRightSymbol`.
  * Lemma 3.1 (`\label{lem:range-mr}`) -> `eta1`, `eta2`,
    `massLaplacianRatio_mem_Icc_of_mem_highFreqSet`, `image_massLaplacianRatio_highFreqSet`.
  * Lemma 3.2 (`\label{lemma:mass-smoothing-factor}`, `\label{eq:smoothing-mass-Laplace}`) ->
    `scalarMassErrorSymbol`, `scalarLocSmoothingFactor_scalarMassErrorSymbol`,
    `scalarOptSmoothingFactor_scalarMassErrorSymbol`,
    `scalarLocSmoothingFactor_scalarMassErrorSymbol_eq_one_third_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_04922

/-! ### Standard-coarsening frequency domains -/

/-- Standard-coarsening low-frequency domain $T^{\mathrm{low}} = [-\pi/2, \pi/2)^2$ in two spatial
dimensions. -/
noncomputable def lowFreqSet : Set (ℝ × ℝ) :=
  Set.Ico (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ico (-(Real.pi / 2)) (Real.pi / 2)

/-- Unfolding identity for `lowFreqSet`. -/
theorem lowFreqSet_def :
    lowFreqSet =
      Set.Ico (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) := by
  rfl

/-- Standard-coarsening high-frequency domain
$T^{\mathrm{high}} = [-\pi/2, 3\pi/2)^2 \setminus T^{\mathrm{low}}$ in two spatial dimensions. -/
noncomputable def highFreqSet : Set (ℝ × ℝ) :=
  (Set.Ico (-(Real.pi / 2)) (3 * Real.pi / 2) ×ˢ Set.Ico (-(Real.pi / 2)) (3 * Real.pi / 2)) \
    lowFreqSet

/-- Unfolding identity for `highFreqSet`. -/
theorem highFreqSet_def :
    highFreqSet =
      (Set.Ico (-(Real.pi / 2)) (3 * Real.pi / 2) ×ˢ
          Set.Ico (-(Real.pi / 2)) (3 * Real.pi / 2)) \
        lowFreqSet := by
  rfl

@[simp, grind =]
theorem mem_lowFreqSet {θ : ℝ × ℝ} :
    θ ∈ lowFreqSet ↔
      (-(Real.pi / 2) ≤ θ.1 ∧ θ.1 < Real.pi / 2) ∧
        (-(Real.pi / 2) ≤ θ.2 ∧ θ.2 < Real.pi / 2) := by
  simp [lowFreqSet_def]

@[simp, grind =]
theorem mem_highFreqSet {θ : ℝ × ℝ} :
    θ ∈ highFreqSet ↔
      ((-(Real.pi / 2) ≤ θ.1 ∧ θ.1 < 3 * Real.pi / 2) ∧
          (-(Real.pi / 2) ≤ θ.2 ∧ θ.2 < 3 * Real.pi / 2)) ∧
        ¬((-(Real.pi / 2) ≤ θ.1 ∧ θ.1 < Real.pi / 2) ∧
            (-(Real.pi / 2) ≤ θ.2 ∧ θ.2 < Real.pi / 2)) := by
  simp [highFreqSet_def]

/-- Every diagonal frequency $(t, t)$ with $t \in [\pi/2, \pi]$ belongs to `highFreqSet`. -/
theorem diag_mem_highFreqSet {t : ℝ} (ht : t ∈ Set.Icc (Real.pi / 2) Real.pi) :
    (t, t) ∈ highFreqSet := by
  rcases ht with ⟨ht₁, ht₂⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mem_highFreqSet, not_and]
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  intro h
  linarith [h.2]

/-- The frequency $(\pi, \pi)$ belongs to `highFreqSet`. -/
theorem pi_pi_mem_highFreqSet : (Real.pi, Real.pi) ∈ highFreqSet :=
  diag_mem_highFreqSet ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- The frequency $(\pi/2, \pi/2)$ belongs to `highFreqSet`. -/
theorem half_pi_half_pi_mem_highFreqSet : (Real.pi / 2, Real.pi / 2) ∈ highFreqSet :=
  diag_mem_highFreqSet ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- The zero frequency $(0, 0)$ belongs to `lowFreqSet`. -/
theorem zero_mem_lowFreqSet : ((0 : ℝ), (0 : ℝ)) ∈ lowFreqSet := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mem_lowFreqSet]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The zero frequency $(0, 0)$ does not belong to `highFreqSet`. -/
theorem zero_notMem_highFreqSet : ((0 : ℝ), (0 : ℝ)) ∉ highFreqSet := by
  rw [highFreqSet_def]
  exact fun h ↦ h.2 zero_mem_lowFreqSet

/-- The standard-coarsening high-frequency set `highFreqSet` is nonempty. -/
theorem highFreqSet_nonempty : highFreqSet.Nonempty :=
  ⟨(Real.pi, Real.pi), pi_pi_mem_highFreqSet⟩

/-- Any frequency in `highFreqSet` has at least one coordinate in $[\pi/2, 3\pi/2)$. -/
theorem mem_Ico_of_mem_highFreqSet {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    (Real.pi / 2 ≤ θ.1 ∧ θ.1 < 3 * Real.pi / 2) ∨
      (Real.pi / 2 ≤ θ.2 ∧ θ.2 < 3 * Real.pi / 2) := by
  rw [mem_highFreqSet] at hθ
  rcases hθ with ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hnot⟩
  by_contra! h
  have h1lt : θ.1 < Real.pi / 2 := by
    by_contra! hge
    exact absurd (h.1 hge) (not_le_of_gt h1u)
  have h2lt : θ.2 < Real.pi / 2 := by
    by_contra! hge
    exact absurd (h.2 hge) (not_le_of_gt h2u)
  exact hnot ⟨⟨h1l, h1lt⟩, ⟨h2l, h2lt⟩⟩

/-! ### Matrix-spectrum helpers over $\mathbb{C}$ -/

section MatrixSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every nonempty-dimensional complex square matrix has nonempty spectrum over $\mathbb{C}$. -/
theorem spectrum_matrix_nonempty [Nonempty n] (A : Matrix n n ℂ) : (spectrum ℂ A).Nonempty := by
  have hdeg : 0 < A.charpoly.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp
      (by rw [A.charpoly_natDegree_eq_dim]; exact Fintype.card_pos)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root A.charpoly hdeg.ne'
  exact ⟨r, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr⟩

/-- A complex scalar $\mu$ belongs to the spectrum of a complex matrix $M$ if and only if
$\det(M - \mu I) = 0$. -/
theorem mem_spectrum_matrix_iff_det_eq_zero {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ (M - μ • 1).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub M (μ • 1), IsUnit.neg_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Spectral mapping identity for error-propagation matrices $I - c A$ over $\mathbb{C}$:
$\mu \in \sigma(I - c A)$ if and only if $\mu = 1 - c \lambda$ for some $\lambda \in \sigma(A)$. -/
theorem mem_spectrum_one_sub_smul_iff [Nonempty n] {A : Matrix n n ℂ} {c μ : ℂ} :
    μ ∈ spectrum ℂ (1 - c • A) ↔ ∃ lam ∈ spectrum ℂ A, μ = 1 - c * lam := by
  have h1 : (1 : Matrix n n ℂ) = algebraMap ℂ (Matrix n n ℂ) 1 := by simp
  rw [h1, ← spectrum.singleton_sub_eq (c • A) 1,
    spectrum.smul_eq_smul c A (spectrum_matrix_nonempty A)]
  constructor
  · rintro ⟨a, ha, b, ⟨lam, hlam, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    exact ⟨lam, hlam, by simp [ha]⟩
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨1, Set.mem_singleton 1, c * lam, ⟨lam, hlam, rfl⟩, rfl⟩

/-- Real-scalar specialization of `mem_spectrum_one_sub_smul_iff` for $I - \omega A$. -/
theorem mem_spectrum_one_sub_real_smul_iff [Nonempty n] {A : Matrix n n ℂ} {ω : ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (1 - ω • A) ↔ ∃ lam ∈ spectrum ℂ A, μ = 1 - (ω : ℂ) * lam := by
  have hsmul : (ω • A : Matrix n n ℂ) = (ω : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul, mem_spectrum_one_sub_smul_iff]

/-- Generalized matrix-pencil spectral characterization: when $M$ is invertible,
$\lambda \in \sigma(M^{-1} L)$ if and only if $\det(L - \lambda M) = 0$. -/
theorem mem_spectrum_inv_mul_iff_det_eq_zero {M L : Matrix n n ℂ} (hM : IsUnit M) {lam : ℂ} :
    lam ∈ spectrum ℂ (M⁻¹ * L) ↔ (L - lam • M).det = 0 := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [mem_spectrum_matrix_iff_det_eq_zero]
  have hmul : M * (M⁻¹ * L - lam • 1) = L - lam • M := by
    rw [mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [← hmul, Matrix.det_mul, mul_eq_zero_iff_left hMdet.ne_zero]

/-- Similarity invariance for right-preconditioned products: when $P$ is invertible,
$\sigma(P B L) = \sigma(B (L P))$. -/
theorem spectrum_mul_mul_of_isUnit {P B L : Matrix n n ℂ} (hP : IsUnit P) :
    spectrum ℂ (P * B * L) = spectrum ℂ (B * (L * P)) := by
  let u : (Matrix n n ℂ)ˣ := hP.unit
  have hu : (u : Matrix n n ℂ) * (B * (L * P)) * (↑u⁻¹ : Matrix n n ℂ) = P * B * L := by
    have hu_val : (u : Matrix n n ℂ) = P := rfl
    have hmul : P * (↑u⁻¹ : Matrix n n ℂ) = 1 := u.mul_inv
    calc
      (u : Matrix n n ℂ) * (B * (L * P)) * (↑u⁻¹ : Matrix n n ℂ)
          = P * B * L * (P * (↑u⁻¹ : Matrix n n ℂ)) := by simp [hu_val, Matrix.mul_assoc]
      _ = P * B * L := by rw [hmul, Matrix.mul_one]
  rw [← hu]
  exact spectrum.units_conjugate

end MatrixSpectrum

/-! ### LFA local and optimal smoothing factors -/

section SmoothingFactors

/-- Set of eigenvalue moduli $\{|\mu| : \boldsymbol{\theta} \in T^{\mathrm{high}},\,
\mu \in \sigma(\widetilde{\mathcal{S}}(\boldsymbol{\theta}))\}$ of a matrix symbol over the
standard-coarsening high-frequency set. -/
def highFreqEigModuli {n : Type*} [Fintype n] [DecidableEq n]
    (S : ℝ × ℝ → Matrix n n ℂ) : Set ℝ :=
  {r : ℝ | ∃ θ ∈ highFreqSet, ∃ μ ∈ spectrum ℂ (S θ), r = ‖μ‖}

/-- Unfolding identity for `highFreqEigModuli`. -/
theorem highFreqEigModuli_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : ℝ × ℝ → Matrix n n ℂ) :
    highFreqEigModuli S = {r : ℝ | ∃ θ ∈ highFreqSet, ∃ μ ∈ spectrum ℂ (S θ), r = ‖μ‖} := by
  rfl

@[simp, grind =]
theorem mem_highFreqEigModuli_iff {n : Type*} [Fintype n] [DecidableEq n]
    {S : ℝ × ℝ → Matrix n n ℂ} {r : ℝ} :
    r ∈ highFreqEigModuli S ↔ ∃ θ ∈ highFreqSet, ∃ μ ∈ spectrum ℂ (S θ), r = ‖μ‖ := by
  rfl

/-- Local Fourier analysis smoothing factor
$\mu_{\mathrm{loc}} = \sup \{|\mu| : \boldsymbol{\theta} \in T^{\mathrm{high}},\,
\mu \in \sigma(\widetilde{\mathcal{S}}(\boldsymbol{\theta}))\}$ of an error-propagation matrix
symbol. -/
noncomputable def locSmoothingFactor {n : Type*} [Fintype n] [DecidableEq n]
    (S : ℝ × ℝ → Matrix n n ℂ) : ℝ :=
  sSup (highFreqEigModuli S)

/-- Unfolding identity for `locSmoothingFactor`. -/
theorem locSmoothingFactor_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : ℝ × ℝ → Matrix n n ℂ) :
    locSmoothingFactor S = sSup (highFreqEigModuli S) := by
  rfl

/-- Optimal LFA smoothing factor
$\mu_{\mathrm{opt}} = \inf_{\boldsymbol{p} \in \Theta} \mu_{\mathrm{loc}}(\boldsymbol{p})$ over an
allowable parameter set $\Theta$. -/
noncomputable def optSmoothingFactor {P n : Type*} [Fintype n] [DecidableEq n]
    (S : P → ℝ × ℝ → Matrix n n ℂ) (Θ : Set P) : ℝ :=
  sInf ((fun p ↦ locSmoothingFactor (S p)) '' Θ)

/-- Unfolding identity for `optSmoothingFactor`. -/
theorem optSmoothingFactor_def {P n : Type*} [Fintype n] [DecidableEq n]
    (S : P → ℝ × ℝ → Matrix n n ℂ) (Θ : Set P) :
    optSmoothingFactor S Θ = sInf ((fun p ↦ locSmoothingFactor (S p)) '' Θ) := by
  rfl

/-- When the matrix index type is nonempty, `highFreqEigModuli S` is nonempty. -/
theorem highFreqEigModuli_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : ℝ × ℝ → Matrix n n ℂ) : (highFreqEigModuli S).Nonempty := by
  obtain ⟨θ, hθ⟩ := highFreqSet_nonempty
  obtain ⟨μ, hμ⟩ := spectrum_matrix_nonempty (S θ)
  exact ⟨‖μ‖, θ, hθ, μ, hμ, rfl⟩

/-- The LFA local smoothing factor of any matrix symbol is nonnegative. -/
theorem locSmoothingFactor_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (S : ℝ × ℝ → Matrix n n ℂ) : 0 ≤ locSmoothingFactor S := by
  rw [locSmoothingFactor_def]
  apply Real.sSup_nonneg
  rintro r ⟨_, _, μ, _, rfl⟩
  exact norm_nonneg μ

/-- The image of `locSmoothingFactor` over any parameter set is bounded below by $0$. -/
theorem bddBelow_image_locSmoothingFactor {P n : Type*} [Fintype n] [DecidableEq n]
    (S : P → ℝ × ℝ → Matrix n n ℂ) (Θ : Set P) :
    BddBelow ((fun p ↦ locSmoothingFactor (S p)) '' Θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, -, rfl⟩
  exact locSmoothingFactor_nonneg (S p)

/-- If $M$ is the greatest element of `highFreqEigModuli S`, then `locSmoothingFactor S = M`. -/
theorem IsGreatest.locSmoothingFactor_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S : ℝ × ℝ → Matrix n n ℂ} {M : ℝ} (h : IsGreatest (highFreqEigModuli S) M) :
    locSmoothingFactor S = M := by
  rw [locSmoothingFactor_def]
  exact h.csSup_eq

/-- Every high-frequency eigenvalue modulus is bounded above by `locSmoothingFactor S` when
`highFreqEigModuli S` is bounded above. -/
theorem le_locSmoothingFactor_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {S : ℝ × ℝ → Matrix n n ℂ} (hbdd : BddAbove (highFreqEigModuli S)) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (S θ)) :
    ‖μ‖ ≤ locSmoothingFactor S := by
  rw [locSmoothingFactor_def]
  exact le_csSup hbdd ⟨θ, hθ, μ, hμ, rfl⟩

/-- Upper bound criterion for `locSmoothingFactor` on nonempty matrix index types. -/
theorem locSmoothingFactor_le_of_forall {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : ℝ × ℝ → Matrix n n ℂ} {M : ℝ}
    (hM : ∀ θ ∈ highFreqSet, ∀ μ ∈ spectrum ℂ (S θ), ‖μ‖ ≤ M) :
    locSmoothingFactor S ≤ M := by
  rw [locSmoothingFactor_def]
  refine csSup_le (highFreqEigModuli_nonempty S) ?_
  rintro _ ⟨θ, hθ, μ, hμ, rfl⟩
  exact hM θ hθ μ hμ

/-- If $m$ is the least element of the parameter image of `locSmoothingFactor`, then
`optSmoothingFactor S Θ = m`. -/
theorem IsLeast.optSmoothingFactor_eq {P n : Type*} [Fintype n] [DecidableEq n]
    {S : P → ℝ × ℝ → Matrix n n ℂ} {Θ : Set P} {m : ℝ}
    (h : IsLeast ((fun p ↦ locSmoothingFactor (S p)) '' Θ) m) :
    optSmoothingFactor S Θ = m := by
  rw [optSmoothingFactor_def]
  exact h.csInf_eq

/-- For any parameter $p \in \Theta$, `optSmoothingFactor S Θ ≤ locSmoothingFactor (S p)`. -/
theorem optSmoothingFactor_le_of_mem {P n : Type*} [Fintype n] [DecidableEq n]
    {S : P → ℝ × ℝ → Matrix n n ℂ} {Θ : Set P}
    (hbdd : BddBelow ((fun p ↦ locSmoothingFactor (S p)) '' Θ)) {p : P} (hp : p ∈ Θ) :
    optSmoothingFactor S Θ ≤ locSmoothingFactor (S p) := by
  rw [optSmoothingFactor_def]
  exact csInf_le hbdd ⟨p, hp, rfl⟩

/-- Lower-bound characterization for `optSmoothingFactor S Θ` over a nonempty parameter set. -/
theorem le_optSmoothingFactor_iff {P n : Type*} [Fintype n] [DecidableEq n]
    {S : P → ℝ × ℝ → Matrix n n ℂ} {Θ : Set P} (hne : Θ.Nonempty)
    (hbdd : BddBelow ((fun p ↦ locSmoothingFactor (S p)) '' Θ)) {c : ℝ} :
    c ≤ optSmoothingFactor S Θ ↔ ∀ p ∈ Θ, c ≤ locSmoothingFactor (S p) := by
  rw [optSmoothingFactor_def, le_csInf_iff hbdd (hne.image _)]
  simp

/-- Set of moduli $\{|s(\boldsymbol{\theta})| : \boldsymbol{\theta} \in T^{\mathrm{high}}\}$ of a
scalar symbol over the standard-coarsening high-frequency set. -/
noncomputable def scalarHighFreqModuli (s : ℝ × ℝ → ℂ) : Set ℝ :=
  (fun θ ↦ ‖s θ‖) '' highFreqSet

/-- Unfolding identity for `scalarHighFreqModuli`. -/
theorem scalarHighFreqModuli_def (s : ℝ × ℝ → ℂ) :
    scalarHighFreqModuli s = (fun θ ↦ ‖s θ‖) '' highFreqSet := by
  rfl

@[simp, grind =]
theorem mem_scalarHighFreqModuli_iff {s : ℝ × ℝ → ℂ} {r : ℝ} :
    r ∈ scalarHighFreqModuli s ↔ ∃ θ ∈ highFreqSet, ‖s θ‖ = r := by
  simp [scalarHighFreqModuli_def]

/-- Scalar LFA local smoothing factor
$\mu_{s,\mathrm{loc}} = \sup_{\boldsymbol{\theta} \in T^{\mathrm{high}}} |s(\boldsymbol{\theta})|$.
-/
noncomputable def scalarLocSmoothingFactor (s : ℝ × ℝ → ℂ) : ℝ :=
  sSup (scalarHighFreqModuli s)

/-- Unfolding identity for `scalarLocSmoothingFactor`. -/
theorem scalarLocSmoothingFactor_def (s : ℝ × ℝ → ℂ) :
    scalarLocSmoothingFactor s = sSup (scalarHighFreqModuli s) := by
  rfl

/-- Scalar LFA optimal smoothing factor
$\mu_{s,\mathrm{opt}} = \inf_{p \in \Theta} \mu_{s,\mathrm{loc}}(p)$. -/
noncomputable def scalarOptSmoothingFactor {P : Type*} (s : P → ℝ × ℝ → ℂ) (Θ : Set P) : ℝ :=
  sInf ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ)

/-- Unfolding identity for `scalarOptSmoothingFactor`. -/
theorem scalarOptSmoothingFactor_def {P : Type*} (s : P → ℝ × ℝ → ℂ) (Θ : Set P) :
    scalarOptSmoothingFactor s Θ = sInf ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ) := by
  rfl

/-- The set `scalarHighFreqModuli s` is nonempty for every scalar symbol $s$. -/
theorem scalarHighFreqModuli_nonempty (s : ℝ × ℝ → ℂ) : (scalarHighFreqModuli s).Nonempty := by
  rw [scalarHighFreqModuli_def]
  exact highFreqSet_nonempty.image _

/-- The scalar local smoothing factor of any scalar symbol is nonnegative. -/
theorem scalarLocSmoothingFactor_nonneg (s : ℝ × ℝ → ℂ) : 0 ≤ scalarLocSmoothingFactor s := by
  rw [scalarLocSmoothingFactor_def]
  apply Real.sSup_nonneg
  intro r hr
  obtain ⟨θ, -, rfl⟩ := mem_scalarHighFreqModuli_iff.mp hr
  exact norm_nonneg (s θ)

/-- The image of `scalarLocSmoothingFactor` over any parameter set is bounded below by $0$. -/
theorem bddBelow_image_scalarLocSmoothingFactor {P : Type*} (s : P → ℝ × ℝ → ℂ) (Θ : Set P) :
    BddBelow ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, -, rfl⟩
  exact scalarLocSmoothingFactor_nonneg (s p)

/-- If $M$ is the greatest element of `scalarHighFreqModuli s`, then
`scalarLocSmoothingFactor s = M`. -/
theorem IsGreatest.scalarLocSmoothingFactor_eq {s : ℝ × ℝ → ℂ} {M : ℝ}
    (h : IsGreatest (scalarHighFreqModuli s) M) :
    scalarLocSmoothingFactor s = M := by
  rw [scalarLocSmoothingFactor_def]
  exact h.csSup_eq

/-- Every high-frequency modulus `‖s θ‖` is bounded above by `scalarLocSmoothingFactor s` when
`scalarHighFreqModuli s` is bounded above. -/
theorem le_scalarLocSmoothingFactor_of_mem {s : ℝ × ℝ → ℂ}
    (hbdd : BddAbove (scalarHighFreqModuli s)) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    ‖s θ‖ ≤ scalarLocSmoothingFactor s := by
  rw [scalarLocSmoothingFactor_def]
  exact le_csSup hbdd (mem_scalarHighFreqModuli_iff.mpr ⟨θ, hθ, rfl⟩)

/-- Upper bound criterion for `scalarLocSmoothingFactor`. -/
theorem scalarLocSmoothingFactor_le_of_forall {s : ℝ × ℝ → ℂ} {M : ℝ}
    (hM : ∀ θ ∈ highFreqSet, ‖s θ‖ ≤ M) :
    scalarLocSmoothingFactor s ≤ M := by
  rw [scalarLocSmoothingFactor_def]
  refine csSup_le (scalarHighFreqModuli_nonempty s) ?_
  intro r hr
  obtain ⟨θ, hθ, rfl⟩ := mem_scalarHighFreqModuli_iff.mp hr
  exact hM θ hθ

/-- If $m$ is the least element of the parameter image of `scalarLocSmoothingFactor`, then
`scalarOptSmoothingFactor s Θ = m`. -/
theorem IsLeast.scalarOptSmoothingFactor_eq {P : Type*} {s : P → ℝ × ℝ → ℂ} {Θ : Set P} {m : ℝ}
    (h : IsLeast ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ) m) :
    scalarOptSmoothingFactor s Θ = m := by
  rw [scalarOptSmoothingFactor_def]
  exact h.csInf_eq

/-- For any parameter $p \in \Theta$, `scalarOptSmoothingFactor s Θ` is at most
`scalarLocSmoothingFactor (s p)`. -/
theorem scalarOptSmoothingFactor_le_of_mem {P : Type*} {s : P → ℝ × ℝ → ℂ} {Θ : Set P}
    (hbdd : BddBelow ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ)) {p : P} (hp : p ∈ Θ) :
    scalarOptSmoothingFactor s Θ ≤ scalarLocSmoothingFactor (s p) := by
  rw [scalarOptSmoothingFactor_def]
  exact csInf_le hbdd ⟨p, hp, rfl⟩

/-- Lower-bound characterization for `scalarOptSmoothingFactor s Θ` over a nonempty parameter set.
-/
theorem le_scalarOptSmoothingFactor_iff {P : Type*} {s : P → ℝ × ℝ → ℂ} {Θ : Set P}
    (hne : Θ.Nonempty) (hbdd : BddBelow ((fun p ↦ scalarLocSmoothingFactor (s p)) '' Θ))
    {c : ℝ} :
    c ≤ scalarOptSmoothingFactor s Θ ↔ ∀ p ∈ Θ, c ≤ scalarLocSmoothingFactor (s p) := by
  rw [scalarOptSmoothingFactor_def, le_csInf_iff hbdd (hne.image _)]
  simp

end SmoothingFactors

/-! ### Scalar and $3 \times 3$ matrix LFA symbols -/

private lemma sin_half_sq (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by
  have hcos : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  rw [hcos, Real.cos_two_mul', Real.cos_sq']
  ring

private lemma half_le_sin_half_sq_of_mem_Ico {x : ℝ}
    (hx : Real.pi / 2 ≤ x ∧ x < 3 * Real.pi / 2) :
    1 / 2 ≤ Real.sin (x / 2) ^ 2 := by
  have hcos_nonneg : 0 ≤ Real.cos (x - Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_x : Real.cos x = -Real.cos (x - Real.pi) := by
    have hsplit : x = x - Real.pi + Real.pi := by ring
    conv_lhs => rw [hsplit]
    exact Real.cos_add_pi (x - Real.pi)
  rw [sin_half_sq, hcos_x]
  linarith

/-- Scaled five-point Laplacian symbol $m(\boldsymbol{\theta}) = \sin^2(\theta_1 / 2) +
\sin^2(\theta_2 / 2)$. -/
noncomputable def scaledLaplacianSymbol (θ : ℝ × ℝ) : ℝ :=
  Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2

/-- Unfolding identity for `scaledLaplacianSymbol`. -/
theorem scaledLaplacianSymbol_def (θ : ℝ × ℝ) :
    scaledLaplacianSymbol θ = Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem scaledLaplacianSymbol_apply (θ₁ θ₂ : ℝ) :
    scaledLaplacianSymbol (θ₁, θ₂) = Real.sin (θ₁ / 2) ^ 2 + Real.sin (θ₂ / 2) ^ 2 := by
  rfl

/-- Cosine-form identity $m(\boldsymbol{\theta}) = (4 - 2\cos\theta_1 - 2\cos\theta_2) / 4$. -/
theorem scaledLaplacianSymbol_eq_cos (θ : ℝ × ℝ) :
    scaledLaplacianSymbol θ = (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) / 4 := by
  rw [scaledLaplacianSymbol_def, sin_half_sq, sin_half_sq]
  ring

/-- The scaled Laplacian symbol $m(\boldsymbol{\theta})$ is everywhere nonnegative. -/
theorem scaledLaplacianSymbol_nonneg (θ : ℝ × ℝ) : 0 ≤ scaledLaplacianSymbol θ := by
  rw [scaledLaplacianSymbol_def]
  positivity

/-- The scaled Laplacian symbol satisfies $m(\boldsymbol{\theta}) \le 2$ for all frequencies. -/
theorem scaledLaplacianSymbol_le_two (θ : ℝ × ℝ) : scaledLaplacianSymbol θ ≤ 2 := by
  rw [scaledLaplacianSymbol_def]
  linarith [Real.sin_sq_le_one (θ.1 / 2), Real.sin_sq_le_one (θ.2 / 2)]

/-- On the high-frequency set $T^{\mathrm{high}}$, $m(\boldsymbol{\theta}) \ge 1/2$. -/
theorem half_le_scaledLaplacianSymbol_of_mem_highFreqSet {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    1 / 2 ≤ scaledLaplacianSymbol θ := by
  rw [scaledLaplacianSymbol_def]
  rcases mem_Ico_of_mem_highFreqSet hθ with h1 | h2
  · linarith [half_le_sin_half_sq_of_mem_Ico h1, sq_nonneg (Real.sin (θ.2 / 2))]
  · linarith [half_le_sin_half_sq_of_mem_Ico h2, sq_nonneg (Real.sin (θ.1 / 2))]

/-- On the high-frequency set $T^{\mathrm{high}}$, $m(\boldsymbol{\theta}) > 0$. -/
theorem scaledLaplacianSymbol_pos_of_mem_highFreqSet {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    0 < scaledLaplacianSymbol θ :=
  lt_of_lt_of_le (by norm_num) (half_le_scaledLaplacianSymbol_of_mem_highFreqSet hθ)

/-- Scalar five-point Laplacian symbol $\widetilde{A}_s(\boldsymbol{\theta}) =
4 m(\boldsymbol{\theta}) / h^2$. -/
noncomputable def scalarLaplacianSymbol (h : ℝ) (θ : ℝ × ℝ) : ℝ :=
  4 * scaledLaplacianSymbol θ / h ^ 2

/-- Unfolding identity for `scalarLaplacianSymbol`. -/
theorem scalarLaplacianSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    scalarLaplacianSymbol h θ = 4 * scaledLaplacianSymbol θ / h ^ 2 := by
  rfl

@[simp, grind =]
theorem scalarLaplacianSymbol_apply (h : ℝ) (θ : ℝ × ℝ) :
    scalarLaplacianSymbol h θ = 4 * scaledLaplacianSymbol θ / h ^ 2 := by
  rfl

/-- Bilinear finite-element mass stencil symbol $\widetilde{Q}(\boldsymbol{\theta}) =
\frac{h^2}{9} (2 + \cos\theta_1)(2 + \cos\theta_2)$. -/
noncomputable def massSymbol (h : ℝ) (θ : ℝ × ℝ) : ℝ :=
  h ^ 2 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2)

/-- Unfolding identity for `massSymbol`. -/
theorem massSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    massSymbol h θ = h ^ 2 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by
  rfl

@[simp, grind =]
theorem massSymbol_apply (h : ℝ) (θ : ℝ × ℝ) :
    massSymbol h θ = h ^ 2 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by
  rfl

/-- Scaled inverse mass symbol
$m_s(\boldsymbol{\theta}) = \left(\frac{1}{9}(2 + \cos\theta_1)(2 + \cos\theta_2)\right)^{-1}$. -/
noncomputable def scaledInvMassSymbol (θ : ℝ × ℝ) : ℝ :=
  (1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2))⁻¹

/-- Unfolding identity for `scaledInvMassSymbol`. -/
theorem scaledInvMassSymbol_def (θ : ℝ × ℝ) :
    scaledInvMassSymbol θ = (1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2))⁻¹ := by
  rfl

@[simp, grind =]
theorem scaledInvMassSymbol_apply (θ₁ θ₂ : ℝ) :
    scaledInvMassSymbol (θ₁, θ₂) = (1 / 9 * (2 + Real.cos θ₁) * (2 + Real.cos θ₂))⁻¹ := by
  rfl

/-- Lower bound $1 \le m_s(\boldsymbol{\theta})$ for all frequencies $\boldsymbol{\theta}$. -/
theorem one_le_scaledInvMassSymbol (θ : ℝ × ℝ) : 1 ≤ scaledInvMassSymbol θ := by
  rw [scaledInvMassSymbol_def]
  have hc1l : -1 ≤ Real.cos θ.1 := Real.neg_one_le_cos θ.1
  have hc1u : Real.cos θ.1 ≤ 1 := Real.cos_le_one θ.1
  have hc2l : -1 ≤ Real.cos θ.2 := Real.neg_one_le_cos θ.2
  have hc2u : Real.cos θ.2 ≤ 1 := Real.cos_le_one θ.2
  have hpos : 0 < 1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by
    have h1 : 0 < 2 + Real.cos θ.1 := by linarith
    have h2 : 0 < 2 + Real.cos θ.2 := by linarith
    positivity
  have hle : 1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) ≤ 1 := by nlinarith
  exact one_le_inv₀ hpos |>.mpr hle

/-- Upper bound $m_s(\boldsymbol{\theta}) \le 9$ for all frequencies $\boldsymbol{\theta}$. -/
theorem scaledInvMassSymbol_le_nine (θ : ℝ × ℝ) : scaledInvMassSymbol θ ≤ 9 := by
  rw [scaledInvMassSymbol_def]
  have hc1l : -1 ≤ Real.cos θ.1 := Real.neg_one_le_cos θ.1
  have hc2l : -1 ≤ Real.cos θ.2 := Real.neg_one_le_cos θ.2
  have hge : 1 / 9 ≤ 1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by nlinarith
  calc
    (1 / 9 * (2 + Real.cos θ.1) * (2 + Real.cos θ.2))⁻¹ ≤ (1 / 9 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 9) hge
    _ = 9 := by norm_num

/-- Strict positivity $0 < m_s(\boldsymbol{\theta})$ for all frequencies $\boldsymbol{\theta}$. -/
theorem scaledInvMassSymbol_pos (θ : ℝ × ℝ) : 0 < scaledInvMassSymbol θ :=
  lt_of_lt_of_le zero_lt_one (one_le_scaledInvMassSymbol θ)

/-- Nonvanishing $m_s(\boldsymbol{\theta}) \ne 0$ for all frequencies $\boldsymbol{\theta}$. -/
theorem scaledInvMassSymbol_ne_zero (θ : ℝ × ℝ) : scaledInvMassSymbol θ ≠ 0 :=
  (scaledInvMassSymbol_pos θ).ne'

/-- Mass-Laplacian product symbol
$m_r(\boldsymbol{\theta}) = 4 m(\boldsymbol{\theta}) / m_s(\boldsymbol{\theta})$. -/
noncomputable def massLaplacianRatio (θ : ℝ × ℝ) : ℝ :=
  4 * scaledLaplacianSymbol θ / scaledInvMassSymbol θ

/-- Unfolding identity for `massLaplacianRatio`. -/
theorem massLaplacianRatio_def (θ : ℝ × ℝ) :
    massLaplacianRatio θ = 4 * scaledLaplacianSymbol θ / scaledInvMassSymbol θ := by
  rfl

/-- Explicit trigonometric formula
$m_r(\boldsymbol{\theta}) = \frac{4}{9} (\sin^2(\theta_1/2) + \sin^2(\theta_2/2))
(2 + \cos\theta_1)(2 + \cos\theta_2)$. -/
theorem massLaplacianRatio_eq_sin_cos (θ : ℝ × ℝ) :
    massLaplacianRatio θ =
      4 / 9 * (Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2) *
        (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by
  rw [massLaplacianRatio_def, scaledLaplacianSymbol_def, scaledInvMassSymbol_def, div_inv_eq_mul]
  ring

/-- Mesh-independent product identity $\widetilde{Q}(\boldsymbol{\theta})
\widetilde{A}_s(\boldsymbol{\theta}) = m_r(\boldsymbol{\theta})$ for $h \ne 0$. -/
theorem massSymbol_mul_scalarLaplacianSymbol {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    massSymbol h θ * scalarLaplacianSymbol h θ = massLaplacianRatio θ := by
  rw [massSymbol_def, scalarLaplacianSymbol_def, scaledLaplacianSymbol_def,
    massLaplacianRatio_eq_sin_cos]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp

/-- $3 \times 3$ Fourier symbol $\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ of the staggered MAC
Stokes operator with mesh size $h$. -/
noncomputable def stokesSymbol (h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨0, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨1, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨2, _⟩ => 0

/-- Unfolding identity for `stokesSymbol`. -/
theorem stokesSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨0, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨1, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨2, _⟩ => 0 := by
  rfl

@[simp, grind =]
theorem stokesSymbol_zero_zero (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 0 0 = ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_zero_one (h : ℝ) (θ : ℝ × ℝ) : stokesSymbol h θ 0 1 = 0 := by rfl

@[simp, grind =]
theorem stokesSymbol_zero_two (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 0 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_one_zero (h : ℝ) (θ : ℝ × ℝ) : stokesSymbol h θ 1 0 = 0 := by rfl

@[simp, grind =]
theorem stokesSymbol_one_one (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 1 1 = ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_one_two (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 1 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_two_zero (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_two_one (h : ℝ) (θ : ℝ × ℝ) :
    stokesSymbol h θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem stokesSymbol_two_two (h : ℝ) (θ : ℝ × ℝ) : stokesSymbol h θ 2 2 = 0 := by rfl

/-- $3 \times 3$ Fourier symbol $\widetilde{P}(\boldsymbol{\theta})$ of the right transformation
operator $P$ used in distributive relaxation. -/
noncomputable def distributiveRightSymbol (h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ => Complex.I * ((2 * Real.sin (θ.1 / 2) / h : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => Complex.I * ((2 * Real.sin (θ.2 / 2) / h : ℝ) : ℂ)
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨2, _⟩ => -((4 * scaledLaplacianSymbol θ / h ^ 2 : ℝ) : ℂ)

/-- Unfolding identity for `distributiveRightSymbol`. -/
theorem distributiveRightSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ => Complex.I * ((2 * Real.sin (θ.1 / 2) / h : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => 1
        | ⟨1, _⟩, ⟨2, _⟩ => Complex.I * ((2 * Real.sin (θ.2 / 2) / h : ℝ) : ℂ)
        | ⟨2, _⟩, ⟨0, _⟩ => 0
        | ⟨2, _⟩, ⟨1, _⟩ => 0
        | ⟨2, _⟩, ⟨2, _⟩ => -((4 * scaledLaplacianSymbol θ / h ^ 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_zero_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 0 0 = 1 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_zero_one (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 0 1 = 0 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_zero_two (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 0 2 = Complex.I * ((2 * Real.sin (θ.1 / 2) / h : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_one_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 1 0 = 0 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_one_one (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 1 1 = 1 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_one_two (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 1 2 = Complex.I * ((2 * Real.sin (θ.2 / 2) / h : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_two_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 2 0 = 0 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_two_one (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 2 1 = 0 := by
  rfl

@[simp, grind =]
theorem distributiveRightSymbol_two_two (h : ℝ) (θ : ℝ × ℝ) :
    distributiveRightSymbol h θ 2 2 = -((4 * scaledLaplacianSymbol θ / h ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Determinant formula $\det \widetilde{P}(\boldsymbol{\theta}) =
-4 m(\boldsymbol{\theta}) / h^2$. -/
theorem det_distributiveRightSymbol (h : ℝ) (θ : ℝ × ℝ) :
    (distributiveRightSymbol h θ).det = -((4 * scaledLaplacianSymbol θ / h ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp

/-- For $h \ne 0$ and $\boldsymbol{\theta} \in T^{\mathrm{high}}$, the distributive transformation
symbol $\widetilde{P}(\boldsymbol{\theta})$ is invertible. -/
theorem isUnit_distributiveRightSymbol {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqSet) : IsUnit (distributiveRightSymbol h θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_distributiveRightSymbol, IsUnit.neg_iff,
    isUnit_iff_ne_zero]
  norm_cast
  have hm : 0 < scaledLaplacianSymbol θ := scaledLaplacianSymbol_pos_of_mem_highFreqSet hθ
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  positivity

/-- $3 \times 3$ Fourier symbol $\widetilde{\mathcal{K}}(\boldsymbol{\theta})$ of the distributed
operator $\mathcal{K} = \mathcal{L} P$. -/
noncomputable def distributedSymbol (h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨1, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨2, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)

/-- Unfolding identity for `distributedSymbol`. -/
theorem distributedSymbol_def (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨1, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨2, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributedSymbol_zero_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 0 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributedSymbol_zero_one (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 0 1 = 0 := by rfl

@[simp, grind =]
theorem distributedSymbol_zero_two (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 0 2 = 0 := by rfl

@[simp, grind =]
theorem distributedSymbol_one_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 1 0 = 0 := by rfl

@[simp, grind =]
theorem distributedSymbol_one_one (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 1 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem distributedSymbol_one_two (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 1 2 = 0 := by rfl

@[simp, grind =]
theorem distributedSymbol_two_zero (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem distributedSymbol_two_one (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem distributedSymbol_two_two (h : ℝ) (θ : ℝ × ℝ) :
    distributedSymbol h θ 2 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((4 * scaledLaplacianSymbol θ : ℝ) : ℂ) := by
  rfl

/-- Exact matrix-symbol factorization $\widetilde{\mathcal{L}}(\boldsymbol{\theta})
\widetilde{P}(\boldsymbol{\theta}) = \widetilde{\mathcal{K}}(\boldsymbol{\theta})$ for $h \ne 0$. -/
theorem stokesSymbol_mul_distributiveRightSymbol {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    stokesSymbol h θ * distributiveRightSymbol h θ = distributedSymbol h θ := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · change (stokesSymbol h θ * distributiveRightSymbol h θ) 0 2 = distributedSymbol h θ 0 2
    rw [Matrix.mul_apply, Fin.sum_univ_three, stokesSymbol_zero_zero,
      distributiveRightSymbol_zero_two, stokesSymbol_zero_one, distributiveRightSymbol_one_two,
      stokesSymbol_zero_two, distributiveRightSymbol_two_two, distributedSymbol_zero_two]
    set s₁ : ℝ := Real.sin (θ.1 / 2)
    set m : ℝ := scaledLaplacianSymbol θ
    push_cast
    field_simp
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · change (stokesSymbol h θ * distributiveRightSymbol h θ) 1 2 = distributedSymbol h θ 1 2
    rw [Matrix.mul_apply, Fin.sum_univ_three, stokesSymbol_one_zero,
      distributiveRightSymbol_zero_two, stokesSymbol_one_one, distributiveRightSymbol_one_two,
      stokesSymbol_one_two, distributiveRightSymbol_two_two, distributedSymbol_one_two]
    set s₂ : ℝ := Real.sin (θ.2 / 2)
    set m : ℝ := scaledLaplacianSymbol θ
    push_cast
    field_simp
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · change (stokesSymbol h θ * distributiveRightSymbol h θ) 2 2 = distributedSymbol h θ 2 2
    rw [Matrix.mul_apply, Fin.sum_univ_three, stokesSymbol_two_zero,
      distributiveRightSymbol_zero_two, stokesSymbol_two_one, distributiveRightSymbol_one_two,
      stokesSymbol_two_two, distributiveRightSymbol_two_two, distributedSymbol_two_two,
      scaledLaplacianSymbol_def]
    set s₁ : ℝ := Real.sin (θ.1 / 2)
    set s₂ : ℝ := Real.sin (θ.2 / 2)
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### High-frequency range $[8/9, 16/9]$ of the mass-Laplacian ratio -/

/-- Lower endpoint $\eta_1 = 8/9$ of the high-frequency mass-Laplacian ratio range. -/
noncomputable def eta1 : ℝ := 8 / 9

/-- Unfolding identity for `eta1`. -/
theorem eta1_def : eta1 = 8 / 9 := by rfl

@[simp, grind =]
theorem eta1_val : eta1 = 8 / 9 := by rfl

/-- Upper endpoint $\eta_2 = 16/9$ of the high-frequency mass-Laplacian ratio range. -/
noncomputable def eta2 : ℝ := 16 / 9

/-- Unfolding identity for `eta2`. -/
theorem eta2_def : eta2 = 16 / 9 := by rfl

@[simp, grind =]
theorem eta2_val : eta2 = 16 / 9 := by rfl

private lemma cubic_factor_mem_Icc {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁ ∧ u₁ ≤ 2)
    (hu₂ : 1 ≤ u₂ ∧ u₂ ≤ 3) :
    4 ≤ (6 - u₁ - u₂) * u₁ * u₂ ∧ (6 - u₁ - u₂) * u₁ * u₂ ≤ 8 := by
  rcases hu₁ with ⟨hu₁l, hu₁u⟩
  rcases hu₂ with ⟨hu₂l, hu₂u⟩
  constructor
  · have hid1 :
        (6 - u₁ - u₂) * u₁ * u₂ - 4 =
          u₁ * (u₂ - 1) * (3 - u₂) + (3 - u₂) / 2 * (u₁ - 1) * (4 - u₁) +
            (u₂ - 1) / 2 * (2 + 3 * (u₁ - 1) * (2 - u₁)) := by ring
    have hterm1 : 0 ≤ u₁ * (u₂ - 1) * (3 - u₂) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hterm2 : 0 ≤ (3 - u₂) / 2 * (u₁ - 1) * (4 - u₁) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hterm3 : 0 ≤ (u₂ - 1) / 2 * (2 + 3 * (u₁ - 1) * (2 - u₁)) := by
      refine mul_nonneg (by linarith) ?_
      have hsub : 0 ≤ (u₁ - 1) * (2 - u₁) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  · have hid2 :
        8 - (6 - u₁ - u₂) * u₁ * u₂ =
          u₁ * (u₂ - (6 - u₁) / 2) ^ 2 + (8 - u₁) * (u₁ - 2) ^ 2 / 4 := by ring
    have hterm1 : 0 ≤ u₁ * (u₂ - (6 - u₁) / 2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hterm2 : 0 ≤ (8 - u₁) * (u₁ - 2) ^ 2 / 4 :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
    linarith

/-- For every high-frequency mode $\boldsymbol{\theta} \in T^{\mathrm{high}}$, the mass-Laplacian
ratio satisfies $m_r(\boldsymbol{\theta}) \in [8/9, 16/9]$. -/
theorem massLaplacianRatio_mem_Icc_of_mem_highFreqSet {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    massLaplacianRatio θ ∈ Set.Icc (8 / 9) (16 / 9) := by
  let s₁ : ℝ := Real.sin (θ.1 / 2) ^ 2
  let s₂ : ℝ := Real.sin (θ.2 / 2) ^ 2
  let u₁ : ℝ := 3 - 2 * s₁
  let u₂ : ℝ := 3 - 2 * s₂
  have hs₁ : 0 ≤ s₁ ∧ s₁ ≤ 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hs₂ : 0 ≤ s₂ ∧ s₂ ≤ 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hc₁ : 2 + Real.cos θ.1 = u₁ := by
    dsimp [u₁, s₁]
    rw [sin_half_sq]
    ring
  have hc₂ : 2 + Real.cos θ.2 = u₂ := by
    dsimp [u₂, s₂]
    rw [sin_half_sq]
    ring
  have hmr : massLaplacianRatio θ = 2 / 9 * ((6 - u₁ - u₂) * u₁ * u₂) := by
    rw [massLaplacianRatio_eq_sin_cos, hc₁, hc₂]
    dsimp [u₁, u₂, s₁, s₂]
    ring
  rw [hmr]
  rcases mem_Ico_of_mem_highFreqSet hθ with h1 | h2
  · have hs₁_half : 1 / 2 ≤ s₁ := half_le_sin_half_sq_of_mem_Ico h1
    have hb := cubic_factor_mem_Icc (u₁ := u₁) (u₂ := u₂)
      ⟨by linarith [hs₁.2], by linarith [hs₁_half]⟩ ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · have hs₂_half : 1 / 2 ≤ s₂ := half_le_sin_half_sq_of_mem_Ico h2
    have hb := cubic_factor_mem_Icc (u₁ := u₂) (u₂ := u₁)
      ⟨by linarith [hs₂.2], by linarith [hs₂_half]⟩ ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
    have hsym : (6 - u₁ - u₂) * u₁ * u₂ = (6 - u₂ - u₁) * u₂ * u₁ := by ring
    rw [hsym]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- At $\boldsymbol{\theta} = (\pi, \pi)$, the mass-Laplacian ratio attains its minimum $8/9$. -/
theorem massLaplacianRatio_pi_pi : massLaplacianRatio (Real.pi, Real.pi) = 8 / 9 := by
  rw [massLaplacianRatio_def, scaledLaplacianSymbol_eq_cos]
  simp [Real.cos_pi]
  norm_num

/-- At $\boldsymbol{\theta} = (\pi/2, \pi/2)$, the mass-Laplacian ratio attains its maximum
$16/9$. -/
theorem massLaplacianRatio_half_pi_half_pi :
    massLaplacianRatio (Real.pi / 2, Real.pi / 2) = 16 / 9 := by
  rw [massLaplacianRatio_def, scaledLaplacianSymbol_eq_cos]
  simp [Real.cos_pi_div_two]
  norm_num

/-- The exact image of `highFreqSet` under `massLaplacianRatio` is the closed interval
$[8/9, 16/9]$. -/
theorem image_massLaplacianRatio_highFreqSet :
    massLaplacianRatio '' highFreqSet = Set.Icc (8 / 9) (16 / 9) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    exact massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ
  · intro y hy
    let g : ℝ → ℝ := fun t ↦ massLaplacianRatio (t, t)
    have hg_cont : Continuous g := by
      have h_eq :
          g = fun t ↦
            4 / 9 * (Real.sin (t / 2) ^ 2 + Real.sin (t / 2) ^ 2) *
              (2 + Real.cos t) * (2 + Real.cos t) := by
        ext t
        exact massLaplacianRatio_eq_sin_cos (t, t)
      rw [h_eq]
      fun_prop
    have hab : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hy' : y ∈ Set.Icc (g Real.pi) (g (Real.pi / 2)) := by
      simpa [g, massLaplacianRatio_pi_pi, massLaplacianRatio_half_pi_half_pi] using hy
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hab hg_cont.continuousOn hy'
    exact ⟨(t, t), diag_mem_highFreqSet ht, hgt⟩

/-! ### Optimal smoothing factor of mass-based scalar Laplacian relaxation -/

/-- Error-propagation scalar symbol $1 - \omega \widetilde{Q}(\boldsymbol{\theta})
\widetilde{A}_s(\boldsymbol{\theta})$ for mass-based relaxation of the scalar Laplacian. -/
noncomputable def scalarMassErrorSymbol (h ω : ℝ) (θ : ℝ × ℝ) : ℂ :=
  ((1 - ω * (massSymbol h θ * scalarLaplacianSymbol h θ) : ℝ) : ℂ)

/-- Unfolding identity for `scalarMassErrorSymbol`. -/
theorem scalarMassErrorSymbol_def (h ω : ℝ) (θ : ℝ × ℝ) :
    scalarMassErrorSymbol h ω θ =
      ((1 - ω * (massSymbol h θ * scalarLaplacianSymbol h θ) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem scalarMassErrorSymbol_apply (h ω : ℝ) (θ : ℝ × ℝ) :
    scalarMassErrorSymbol h ω θ =
      ((1 - ω * (massSymbol h θ * scalarLaplacianSymbol h θ) : ℝ) : ℂ) := by
  rfl

private lemma abs_le_max_abs_of_mem_Icc {a b y : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    |y| ≤ max |a| |b| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · calc
      -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
      _ ≤ a := neg_abs_le a
      _ ≤ y := hay
  · calc
      y ≤ b := hyb
      _ ≤ |b| := le_abs_self b
      _ ≤ max |a| |b| := le_max_right _ _

/-- The high-frequency modulus set of `scalarMassErrorSymbol h ω` attains its maximum
$\max(|1 - \frac{8}{9}\omega|, |1 - \frac{16}{9}\omega|)$ whenever $h \ne 0$. -/
theorem isGreatest_scalarHighFreqModuli_scalarMassErrorSymbol {h : ℝ} (hh : h ≠ 0) (ω : ℝ) :
    IsGreatest (scalarHighFreqModuli (scalarMassErrorSymbol h ω))
      (max |1 - 8 / 9 * ω| |1 - 16 / 9 * ω|) := by
  have hnorm : ∀ θ, ‖scalarMassErrorSymbol h ω θ‖ = |1 - ω * massLaplacianRatio θ| := by
    intro θ
    rw [scalarMassErrorSymbol_def, massSymbol_mul_scalarLaplacianSymbol hh θ, Complex.norm_real,
      Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · rcases le_total |1 - 8 / 9 * ω| |1 - 16 / 9 * ω| with hle | hle
    · rw [max_eq_right hle, mem_scalarHighFreqModuli_iff]
      refine ⟨(Real.pi / 2, Real.pi / 2), half_pi_half_pi_mem_highFreqSet, ?_⟩
      rw [hnorm, massLaplacianRatio_half_pi_half_pi]
      ring_nf
    · rw [max_eq_left hle, mem_scalarHighFreqModuli_iff]
      refine ⟨(Real.pi, Real.pi), pi_pi_mem_highFreqSet, ?_⟩
      rw [hnorm, massLaplacianRatio_pi_pi]
      ring_nf
  · intro r hr
    obtain ⟨θ, hθ, rfl⟩ := mem_scalarHighFreqModuli_iff.mp hr
    rw [hnorm]
    obtain ⟨hl, hu⟩ := massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ
    rcases le_total 0 ω with hω | hω
    · rw [max_comm]
      exact abs_le_max_abs_of_mem_Icc (by nlinarith) (by nlinarith)
    · exact abs_le_max_abs_of_mem_Icc (by nlinarith) (by nlinarith)

/-- Closed-form local smoothing factor $\mu_{s,\mathrm{loc}}(\omega) =
\max(|1 - \frac{8}{9}\omega|, |1 - \frac{16}{9}\omega|)$ for mass-based scalar Laplacian
relaxation when $h \ne 0$. -/
theorem scalarLocSmoothingFactor_scalarMassErrorSymbol {h : ℝ} (hh : h ≠ 0) (ω : ℝ) :
    scalarLocSmoothingFactor (scalarMassErrorSymbol h ω) =
      max |1 - 8 / 9 * ω| |1 - 16 / 9 * ω| :=
  IsGreatest.scalarLocSmoothingFactor_eq
    (isGreatest_scalarHighFreqModuli_scalarMassErrorSymbol hh ω)

private lemma one_third_le_max_abs_mass (ω : ℝ) :
    1 / 3 ≤ max |1 - 8 / 9 * ω| |1 - 16 / 9 * ω| := by
  by_contra! hlt
  have h1 : |1 - 8 / 9 * ω| < 1 / 3 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : |1 - 16 / 9 * ω| < 1 / 3 := lt_of_le_of_lt (le_max_right _ _) hlt
  rw [abs_lt] at h1 h2
  linarith

/-- The value $1/3$ is the least element of the set of scalar local smoothing factors of
`scalarMassErrorSymbol h ω` over $\omega \in \mathbb{R}$ when $h \ne 0$. -/
theorem isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    IsLeast ((fun ω ↦ scalarLocSmoothingFactor (scalarMassErrorSymbol h ω)) '' Set.univ)
      (1 / 3) := by
  refine ⟨⟨3 / 4, Set.mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    rw [scalarLocSmoothingFactor_scalarMassErrorSymbol hh (3 / 4)]
    norm_num
  · rintro _ ⟨ω, -, rfl⟩
    dsimp only
    rw [scalarLocSmoothingFactor_scalarMassErrorSymbol hh ω]
    exact one_third_le_max_abs_mass ω

/-- The optimal LFA smoothing factor of mass-based scalar Laplacian relaxation over all
$\omega \in \mathbb{R}$ is $1/3$ whenever $h \ne 0$. -/
theorem scalarOptSmoothingFactor_scalarMassErrorSymbol {h : ℝ} (hh : h ≠ 0) :
    scalarOptSmoothingFactor (scalarMassErrorSymbol h) Set.univ = 1 / 3 :=
  IsLeast.scalarOptSmoothingFactor_eq
    (isLeast_scalarLocSmoothingFactor_scalarMassErrorSymbol hh)

/-- For $h \ne 0$, the scalar local smoothing factor of `scalarMassErrorSymbol h ω` equals the
optimal value $1/3$ if and only if $\omega = 3/4$. -/
theorem scalarLocSmoothingFactor_scalarMassErrorSymbol_eq_one_third_iff {h : ℝ} (hh : h ≠ 0)
    (ω : ℝ) :
    scalarLocSmoothingFactor (scalarMassErrorSymbol h ω) = 1 / 3 ↔ ω = 3 / 4 := by
  rw [scalarLocSmoothingFactor_scalarMassErrorSymbol hh ω]
  constructor
  · intro heq
    have h1 : |1 - 8 / 9 * ω| ≤ 1 / 3 := heq ▸ le_max_left _ _
    have h2 : |1 - 16 / 9 * ω| ≤ 1 / 3 := heq ▸ le_max_right _ _
    rw [abs_le] at h1 h2
    linarith
  · rintro rfl
    norm_num

end Papers.arxiv_2111_04922
