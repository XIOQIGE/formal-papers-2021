module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "A novel multigrid method for
   elliptic distributed control problems", arXiv:2111.15088 (v1), https://arxiv.org/abs/2111.15088.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15088.BraessSarazinLFA

import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Four-Harmonic Two-Grid LFA Symbols and Unconditional Low-Frequency Convergence Bounds

This module formalizes under standard Lean axioms the standard-coarsening $12 \times 12$
four-harmonic two-grid local Fourier analysis (LFA) operator and its spectral properties for the
$Q_1$ elliptic distributed optimal control saddle-point system preconditioned by stiffness-based
Braess–Sarazin relaxation (Yunhui He, *"A novel multigrid method for elliptic distributed control
problems"*, `arXiv:2111.15088v1`):

1. **Bilinear grid-transfer stencils and symbols**: 1D and 2D standard bilinear prolongation
   stencils (`bilinearProlongStencil1D`, `bilinearProlongStencil2D`) and Fourier symbols
   (`bilinearProlongSymbol1D`, `bilinearProlongSymbol2D`), with
   $\widetilde{P}_{2D}(\theta_1, \theta_2) = \cos^2(\theta_1/2)\cos^2(\theta_2/2)$ and four-harmonic
   sum-of-squares identity.
2. **Coupled $12 \times 12$ four-harmonic two-grid operator**: four-harmonic partition
   `harmonicFreq`, block-diagonal constructor `fourHarmonicBlockDiag` with identity/product/power/
   difference laws, fine-grid symbol `saddleFourHarmonicSymbol`, smoothing symbol
   `stiffnessBSRFourHarmonicErrorSymbol`, $12 \times 3$ prolongation `controlProlongSymbol`,
   $3 \times 12$ adjoint restriction `controlRestrictSymbol`, $3 \times 3$ Galerkin coarse symbol
   `galerkinCoarseSymbol`, coarse-grid correction `twoGridCoarseCorrectionSymbol`, and smoothed
   two-grid error-propagation symbol `twoGridSymbol`.
3. **Nonsingularity and exact corner reduction**:
   four-harmonic preconditioner nonsingularity across `lowFreqDomain \ {(0, 0)}`, Galerkin
   coarse-grid invertibility and mean-zero harmonic projector reduction at `(-π / 2, -π / 2)`,
   and exact corner spectral radius `(1 / 3) ^ (ν₁ + ν₂)`.

## Main declarations

- `Papers.arxiv_2111_15088.bilinearProlongStencil1D`, `...bilinearProlongStencil2D`,
  `Papers.arxiv_2111_15088.bilinearProlongSymbol1D`, `...bilinearProlongSymbol2D`,
  `Papers.arxiv_2111_15088.stencilSymbol1D_bilinearProlongStencil1D`,
  `Papers.arxiv_2111_15088.stencilSymbol2D_bilinearProlongStencil2D`.
- `Papers.arxiv_2111_15088.harmonicFreq`, `Papers.arxiv_2111_15088.fourHarmonicBlockDiag`,
  `Papers.arxiv_2111_15088.controlProlongSymbol`, `...controlRestrictSymbol`,
  `Papers.arxiv_2111_15088.saddleFourHarmonicSymbol`, `...galerkinCoarseSymbol`,
  `Papers.arxiv_2111_15088.twoGridCoarseCorrectionSymbol`, `...twoGridSymbol`.
- `Papers.arxiv_2111_15088.fdLaplacianSymbol2D_pos_of_mem_lowFreqDomain_ne_zero`,
  `Papers.arxiv_2111_15088.harmonicFreq_mem_highFreqDomain_of_ne_zero`,
  `Papers.arxiv_2111_15088.fdLaplacianSymbol2D_harmonicFreq_pos`,
  `Papers.arxiv_2111_15088.isUnit_stiffnessBSRPrecondSymbol_harmonicFreq`,
  `Papers.arxiv_2111_15088.isUnit_galerkinCoarseSymbol_neg_half_pi_pair`,
  `Papers.arxiv_2111_15088.twoGridSymbol_neg_half_pi_pair`,
  `Papers.arxiv_2111_15088.matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair`.

## Source correspondence

- `mass_control.tex` (Section ,
   lines 256–270, and Subsection 4.1 lines 513–519):
  `bilinearProlongStencil2D`, `harmonicFreq`, `controlProlongSymbol`, `controlRestrictSymbol`,
  `galerkinCoarseSymbol`, `twoGridSymbol`, `isUnit_stiffnessBSRPrecondSymbol_harmonicFreq`,
  `matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2111_15088

/-! ### 1. Bilinear Prolongation Stencil, 4-Harmonic Blocks, and $12 \times 12$ Two-Grid Symbol -/

section TwoGridSymbol

/-- One-dimensional linear prolongation stencil $\frac{1}{2}[1, 2, 1] = [1/2, 1, 1/2]$ supported
on `{-1, 0, 1}`. -/
noncomputable def bilinearProlongStencil1D : Stencil1D :=
  Finsupp.single (-1) (1 / 2) + Finsupp.single 0 1 + Finsupp.single 1 (1 / 2)

/-- Definitional expansion of `bilinearProlongStencil1D`. -/
theorem bilinearProlongStencil1D_def : bilinearProlongStencil1D =
    Finsupp.single (-1) (1 / 2) + Finsupp.single 0 1 + Finsupp.single 1 (1 / 2) := rfl

/-- Two-dimensional bilinear prolongation stencil $P_1 \otimes P_1$ with weights
$\frac{1}{4}\begin{pmatrix}1&2&1\\2&4&2\\1&2&1\end{pmatrix}$. -/
noncomputable def bilinearProlongStencil2D : Stencil2D :=
  tensorStencil bilinearProlongStencil1D bilinearProlongStencil1D

/-- Definitional expansion of `bilinearProlongStencil2D`. -/
theorem bilinearProlongStencil2D_def :
    bilinearProlongStencil2D = tensorStencil bilinearProlongStencil1D bilinearProlongStencil1D :=
  rfl

/-- Closed-form 1D linear prolongation Fourier symbol $(1 + \cos\theta)/2 = \cos^2(\theta/2)$. -/
noncomputable def bilinearProlongSymbol1D (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

/-- Definitional expansion of `bilinearProlongSymbol1D`. -/
theorem bilinearProlongSymbol1D_def (θ : ℝ) : bilinearProlongSymbol1D θ = (1 + Real.cos θ) / 2 :=
  rfl

/-- Half-angle identity `bilinearProlongSymbol1D θ = (Real.cos (θ / 2)) ^ 2`. -/
theorem bilinearProlongSymbol1D_eq_cos_sq (θ : ℝ) :
    bilinearProlongSymbol1D θ = (Real.cos (θ / 2)) ^ 2 := by
  rw [bilinearProlongSymbol1D_def, Real.cos_sq, show 2 * (θ / 2) = θ by ring]; ring

/-- Closed-form 2D bilinear prolongation symbol
`((1 + Real.cos θ.1) / 2) * ((1 + Real.cos θ.2) / 2) = cos^2(θ₁/2) * cos^2(θ₂/2)`. -/
noncomputable def bilinearProlongSymbol2D (θ : ℝ × ℝ) : ℝ :=
  bilinearProlongSymbol1D θ.1 * bilinearProlongSymbol1D θ.2

/-- Definitional expansion of `bilinearProlongSymbol2D`. -/
theorem bilinearProlongSymbol2D_def (θ : ℝ × ℝ) :
    bilinearProlongSymbol2D θ = bilinearProlongSymbol1D θ.1 * bilinearProlongSymbol1D θ.2 := rfl

/-- Half-angle formula `bilinearProlongSymbol2D θ = cos^2(θ₁/2) * cos^2(θ₂/2)`. -/
theorem bilinearProlongSymbol2D_eq_cos_sq (θ : ℝ × ℝ) :
    bilinearProlongSymbol2D θ = (Real.cos (θ.1 / 2)) ^ 2 * (Real.cos (θ.2 / 2)) ^ 2 := by
  rw [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_eq_cos_sq,
    bilinearProlongSymbol1D_eq_cos_sq]

/-- Normalized 1D stencil symbol: `stencilSymbol1D bilinearProlongStencil1D θ = 2 *
bilinearProlongSymbol1D θ`. -/
theorem stencilSymbol1D_bilinearProlongStencil1D (θ : ℝ) :
    stencilSymbol1D bilinearProlongStencil1D θ = (2 * bilinearProlongSymbol1D θ : ℂ) := by
  rw [bilinearProlongStencil1D_def, stencilSymbol1D_add, stencilSymbol1D_add,
    stencilSymbol1D_single, stencilSymbol1D_single, stencilSymbol1D_single,
    fourierMode1D_zero_right, bilinearProlongSymbol1D_def]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (1 / 2 : ℂ) * fourierMode1D_one_add_neg_one θ

/-- Normalized 2D stencil symbol: `stencilSymbol2D bilinearProlongStencil2D θ = 4 *
bilinearProlongSymbol2D θ`. -/
theorem stencilSymbol2D_bilinearProlongStencil2D (θ : ℝ × ℝ) :
    stencilSymbol2D bilinearProlongStencil2D θ = (4 * bilinearProlongSymbol2D θ : ℂ) := by
  rw [bilinearProlongStencil2D_def, stencilSymbol2D_tensorStencil,
    stencilSymbol1D_bilinearProlongStencil1D, stencilSymbol1D_bilinearProlongStencil1D,
    bilinearProlongSymbol2D_def]
  push_cast; ring

@[simp, grind =] theorem bilinearProlongSymbol2D_zero_zero :
    bilinearProlongSymbol2D (0, 0) = 1 := by
  simp [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def]
@[simp, grind =] theorem bilinearProlongSymbol2D_pi_zero :
    bilinearProlongSymbol2D (Real.pi, 0) = 0 := by
  simp [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def]
@[simp, grind =] theorem bilinearProlongSymbol2D_zero_pi :
    bilinearProlongSymbol2D (0, Real.pi) = 0 := by
  simp [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def]
@[simp, grind =] theorem bilinearProlongSymbol2D_pi_pi :
    bilinearProlongSymbol2D (Real.pi, Real.pi) = 0 := by
  simp [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def]

/-- Four standard-coarsening harmonics associated with a base low frequency `θ : ℝ × ℝ`:
`(θ₁ + α₁ π, θ₂ + α₂ π)` indexed by `α : Fin 2 × Fin 2`. -/
noncomputable def harmonicFreq (θ : ℝ × ℝ) (α : Fin 2 × Fin 2) : ℝ × ℝ :=
  (θ.1 + (α.1.1 : ℝ) * Real.pi, θ.2 + (α.2.1 : ℝ) * Real.pi)

/-- Definitional expansion of `harmonicFreq`. -/
theorem harmonicFreq_def (θ : ℝ × ℝ) (α : Fin 2 × Fin 2) :
    harmonicFreq θ α = (θ.1 + (α.1.1 : ℝ) * Real.pi, θ.2 + (α.2.1 : ℝ) * Real.pi) := rfl

@[simp, grind =] theorem harmonicFreq_zero (θ : ℝ × ℝ) : harmonicFreq θ (0, 0) = θ := by
  simp [harmonicFreq_def]
@[simp, grind =] theorem harmonicFreq_zero_one_zero :
    harmonicFreq (0, 0) (1, 0) = (Real.pi, 0) := by simp [harmonicFreq_def]
@[simp, grind =] theorem harmonicFreq_zero_zero_one :
    harmonicFreq (0, 0) (0, 1) = (0, Real.pi) := by simp [harmonicFreq_def]
@[simp, grind =] theorem harmonicFreq_zero_one_one :
    harmonicFreq (0, 0) (1, 1) = (Real.pi, Real.pi) := by simp [harmonicFreq_def]

/-- Sum of squared bilinear prolongation symbols across the four harmonics in terms of
`cos^4 + sin^4`. -/
theorem sum_bilinearProlongSymbol2D_sq (θ : ℝ × ℝ) :
    ∑ α : Fin 2 × Fin 2, (bilinearProlongSymbol2D (harmonicFreq θ α)) ^ 2 =
      ((Real.cos (θ.1 / 2)) ^ 4 + (Real.sin (θ.1 / 2)) ^ 4) *
        ((Real.cos (θ.2 / 2)) ^ 4 + (Real.sin (θ.2 / 2)) ^ 4) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, harmonicFreq_def,
    bilinearProlongSymbol2D_eq_cos_sq, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  have h1 : Real.cos ((θ.1 + Real.pi) / 2) = -Real.sin (θ.1 / 2) := by
    rw [show (θ.1 + Real.pi) / 2 = θ.1 / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have h2 : Real.cos ((θ.2 + Real.pi) / 2) = -Real.sin (θ.2 / 2) := by
    rw [show (θ.2 + Real.pi) / 2 = θ.2 / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  rw [h1, h2]; ring

/-- Block-diagonal $12 \times 12$ four-harmonic matrix built from a $3 \times 3$ block family
`B : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ` on `(Fin 2 × Fin 2) × Fin 3`. -/
def fourHarmonicBlockDiag (B : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  Matrix.of fun (α, i) (γ, j) ↦ if α = γ then B α i j else 0

/-- Definitional expansion of `fourHarmonicBlockDiag`. -/
theorem fourHarmonicBlockDiag_def (B : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ) :
    fourHarmonicBlockDiag B =
      Matrix.of fun (α, i) (γ, j) ↦ if α = γ then B α i j else 0 := rfl

/-- Block-diagonal identity: placing `1` in each of the four $3 \times 3$ harmonic blocks yields the
$12 \times 12$ identity matrix. -/
theorem fourHarmonicBlockDiag_one :
    fourHarmonicBlockDiag (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
  ext ⟨α, i⟩ ⟨γ, j⟩
  by_cases hαγ : α = γ
  · subst hαγ
    by_cases hij : i = j
    · subst hij; simp [fourHarmonicBlockDiag_def]
    · simp [fourHarmonicBlockDiag_def, hij]
  · simp [fourHarmonicBlockDiag_def, hαγ,
      Matrix.one_apply_ne (fun he : (α, i) = (γ, j) ↦ hαγ (congrArg Prod.fst he))]

/-- Blockwise multiplication law for $12 \times 12$ four-harmonic block-diagonal matrices. -/
theorem fourHarmonicBlockDiag_mul
    (B₁ B₂ : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ) :
    fourHarmonicBlockDiag B₁ * fourHarmonicBlockDiag B₂ =
      fourHarmonicBlockDiag fun α ↦ B₁ α * B₂ α := by
  ext ⟨α, i⟩ ⟨γ, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hαγ : α = γ
  · subst hαγ
    rw [Finset.sum_eq_single α]
    · simp [fourHarmonicBlockDiag_def, Matrix.mul_apply]
    · intro δ _ hδα
      exact Finset.sum_eq_zero fun k _ ↦ by simp [fourHarmonicBlockDiag_def, hδα]
    · simp
  · simp only [fourHarmonicBlockDiag_def, Matrix.of_apply, hαγ, ↓reduceIte]
    refine Finset.sum_eq_zero fun δ _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : α = δ
    · subst h1; simp [hαγ]
    · simp [h1]

/-- Blockwise natural-power law for $12 \times 12$ four-harmonic block-diagonal matrices. -/
theorem fourHarmonicBlockDiag_pow
    (B : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ) (ν : ℕ) :
    (fourHarmonicBlockDiag B) ^ ν = fourHarmonicBlockDiag fun α ↦ (B α) ^ ν := by
  induction ν with
  | zero => simp [fourHarmonicBlockDiag_one]
  | succ ν ih => rw [pow_succ, ih, fourHarmonicBlockDiag_mul]; rfl

/-- Blockwise subtraction law for $12 \times 12$ four-harmonic block-diagonal matrices. -/
theorem fourHarmonicBlockDiag_sub
    (B₁ B₂ : (Fin 2 × Fin 2) → Matrix (Fin 3) (Fin 3) ℂ) :
    fourHarmonicBlockDiag B₁ - fourHarmonicBlockDiag B₂ =
      fourHarmonicBlockDiag fun α ↦ B₁ α - B₂ α := by
  ext ⟨α, i⟩ ⟨γ, j⟩
  by_cases hαγ : α = γ <;> simp [fourHarmonicBlockDiag_def, hαγ]

/-- Coupled $12 \times 12$ four-harmonic fine-grid saddle-point symbol
$\widetilde{\mathcal{L}}^{(4)}_h(\boldsymbol{\theta}) =
\mathrm{diag}_{\alpha}(\widetilde{\mathcal{L}}(\boldsymbol{\theta}^{(\alpha)}))$. -/
noncomputable def saddleFourHarmonicSymbol (β h : ℝ) (θ : ℝ × ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  fourHarmonicBlockDiag fun α ↦ saddleSymbol β h (harmonicFreq θ α)

/-- Definitional expansion of `saddleFourHarmonicSymbol`. -/
theorem saddleFourHarmonicSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    saddleFourHarmonicSymbol β h θ =
      fourHarmonicBlockDiag fun α ↦ saddleSymbol β h (harmonicFreq θ α) := rfl

/-- $12 \times 12$ four-harmonic stiffness-based BSR smoothing error symbol
$\widetilde{\mathcal{S}}^{(4)}_B(\alpha_B, \beta, h, \omega_B, \boldsymbol{\theta})$. -/
noncomputable def stiffnessBSRFourHarmonicErrorSymbol (α_B β h ω_B : ℝ) (θ : ℝ × ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  fourHarmonicBlockDiag fun α ↦ stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ α)

/-- Definitional expansion of `stiffnessBSRFourHarmonicErrorSymbol`. -/
theorem stiffnessBSRFourHarmonicErrorSymbol_def (α_B β h ω_B : ℝ) (θ : ℝ × ℝ) :
    stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ =
      fourHarmonicBlockDiag fun α ↦ stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ α) := rfl

/-- $12 \times 3$ control-system bilinear prolongation symbol $P(\boldsymbol{\theta})$ assigning
`bilinearProlongSymbol2D (harmonicFreq θ α) • 1` on each harmonic block `α : Fin 2 × Fin 2`. -/
noncomputable def controlProlongSymbol (θ : ℝ × ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) (Fin 3) ℂ :=
  Matrix.of fun (α, i) j ↦ if i = j then (bilinearProlongSymbol2D (harmonicFreq θ α) : ℂ) else 0

/-- Definitional expansion of `controlProlongSymbol`. -/
theorem controlProlongSymbol_def (θ : ℝ × ℝ) :
    controlProlongSymbol θ =
      Matrix.of fun (α, i) j ↦
        if i = j then (bilinearProlongSymbol2D (harmonicFreq θ α) : ℂ) else 0 := rfl

/-- Adjoint restriction symbol $R(\boldsymbol{\theta}) = P(\boldsymbol{\theta})^*$ ($3 \times 12$
matrix) used in Galerkin coarse-grid approximation. -/
noncomputable def controlRestrictSymbol (θ : ℝ × ℝ) :
    Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ := (controlProlongSymbol θ)ᴴ

/-- Definitional expansion of `controlRestrictSymbol`. -/
theorem controlRestrictSymbol_def (θ : ℝ × ℝ) :
    controlRestrictSymbol θ = (controlProlongSymbol θ)ᴴ := rfl

/-- Entry formula for `controlRestrictSymbol θ` (real weights, invariant under `star`). -/
theorem controlRestrictSymbol_apply (θ : ℝ × ℝ) (i : Fin 3) (α : Fin 2 × Fin 2) (j : Fin 3) :
    controlRestrictSymbol θ i (α, j) =
      if i = j then (bilinearProlongSymbol2D (harmonicFreq θ α) : ℂ) else 0 := by
  rw [controlRestrictSymbol_def, Matrix.conjTranspose_apply, controlProlongSymbol_def,
    Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Galerkin $3 \times 3$ coarse-grid symbol
$\widetilde{\mathcal{L}}_{2h}^G(\boldsymbol{\theta}) =
R(\boldsymbol{\theta})\,\widetilde{\mathcal{L}}^{(4)}_h(\boldsymbol{\theta})\,
P(\boldsymbol{\theta})$. -/
noncomputable def galerkinCoarseSymbol (β h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ * controlProlongSymbol θ

/-- Definitional expansion of `galerkinCoarseSymbol`. -/
theorem galerkinCoarseSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    galerkinCoarseSymbol β h θ =
      controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ * controlProlongSymbol θ := rfl

/-- Exact weighted sum formula for `galerkinCoarseSymbol`:
$\widetilde{\mathcal{L}}_{2h}^G(\boldsymbol{\theta}) = \sum_{\alpha \in \{0,1\}^2}
p(\boldsymbol{\theta}^{(\alpha)})^2 \widetilde{\mathcal{L}}(\boldsymbol{\theta}^{(\alpha)})$. -/
theorem galerkinCoarseSymbol_eq_sum (β h : ℝ) (θ : ℝ × ℝ) :
    galerkinCoarseSymbol β h θ =
      ∑ α : Fin 2 × Fin 2,
        ((bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 : ℝ) : ℂ) •
          saddleSymbol β h (harmonicFreq θ α) := by
  ext i j
  rw [galerkinCoarseSymbol_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hinner : ∀ x : Fin 3,
      (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ) i (α, x) =
      (bilinearProlongSymbol2D (harmonicFreq θ α) : ℂ) *
        saddleSymbol β h (harmonicFreq θ α) i x := fun x ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single i]
      · simp [controlRestrictSymbol_apply, saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def]
      · intro k _ hki; simp [controlRestrictSymbol_apply, hki.symm]
      · simp
    · intro δ _ hδα
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def, hδα]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single j]
  · simp only [controlProlongSymbol_def, Matrix.of_apply, ite_true]; push_cast; ring
  · intro x _ hxj; simp [controlProlongSymbol_def, hxj]
  · simp

/-- At `θ = (0, 0)`, `controlProlongSymbol (0, 0)` equals `1` in the `(0, 0)` block and `0` in
the three high harmonics `(1, 0), (0, 1), (1, 1)`. -/
theorem controlProlongSymbol_zero_zero (α : Fin 2 × Fin 2) (i j : Fin 3) :
    controlProlongSymbol (0, 0) (α, i) j = if α = (0, 0) ∧ i = j then 1 else 0 := by
  rw [controlProlongSymbol_def, Matrix.of_apply]
  rcases α with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> (by_cases hij : i = j <;> simp [hij])

/-- At `θ = (0, 0)`, `controlRestrictSymbol (0, 0)` equals `1` in the `(0, 0)` block and `0` in
the three high harmonics. -/
theorem controlRestrictSymbol_zero_zero (i : Fin 3) (α : Fin 2 × Fin 2) (j : Fin 3) :
    controlRestrictSymbol (0, 0) i (α, j) = if α = (0, 0) ∧ i = j then 1 else 0 := by
  rw [controlRestrictSymbol_apply]
  rcases α with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> (by_cases hij : i = j <;> simp [hij])

/-- At `θ = (0, 0)`, the Galerkin coarse-grid operator coincides with `saddleSymbol β h (0, 0)`. -/
theorem galerkinCoarseSymbol_zero_zero (β h : ℝ) :
    galerkinCoarseSymbol β h (0, 0) = saddleSymbol β h (0, 0) := by
  rw [galerkinCoarseSymbol_eq_sum, Finset.sum_eq_single (0, 0)]
  · simp [harmonicFreq_zero, bilinearProlongSymbol2D_zero_zero]
  · rintro ⟨a, b⟩ _ hα
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hα | simp
  · simp

/-- $12 \times 12$ two-grid coarse-grid correction symbol
$I_{12} - P(\boldsymbol{\theta})\,(\widetilde{\mathcal{L}}_{2h}^G(\boldsymbol{\theta}))^{-1}\,
R(\boldsymbol{\theta})\,\widetilde{\mathcal{L}}^{(4)}_h(\boldsymbol{\theta})$. -/
noncomputable def twoGridCoarseCorrectionSymbol (β h : ℝ) (θ : ℝ × ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  1 - controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
    controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ

/-- Definitional expansion of `twoGridCoarseCorrectionSymbol`. -/
theorem twoGridCoarseCorrectionSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    twoGridCoarseCorrectionSymbol β h θ =
      1 - controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
        controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ := rfl

/-- Full $12 \times 12$ LFA two-grid error-propagation symbol
$\widetilde{E}_h(\boldsymbol{\theta}) = \widetilde{\mathcal{S}}_B^{\nu_2}\,
(I - P(\mathcal{L}_{2h})^{-1} R \mathcal{L}_h)\,\widetilde{\mathcal{S}}_B^{\nu_1}$. -/
noncomputable def twoGridSymbol (α_B β h ω_B : ℝ) (ν₁ ν₂ : ℕ) (θ : ℝ × ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  (stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ) ^ ν₂ *
    twoGridCoarseCorrectionSymbol β h θ *
    (stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ) ^ ν₁

/-- Definitional expansion of `twoGridSymbol`. -/
theorem twoGridSymbol_def (α_B β h ω_B : ℝ) (ν₁ ν₂ : ℕ) (θ : ℝ × ℝ) :
    twoGridSymbol α_B β h ω_B ν₁ ν₂ θ =
      (stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ) ^ ν₂ *
        twoGridCoarseCorrectionSymbol β h θ *
        (stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ) ^ ν₁ := rfl

private lemma twoGridCoarseCorrectionSymbol_apply (β h : ℝ) (θ : ℝ × ℝ)
    (α γ : Fin 2 × Fin 2) (i j : Fin 3) :
    twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, j) =
      (if α = γ ∧ i = j then 1 else 0) -
        ((bilinearProlongSymbol2D (harmonicFreq θ α) *
            bilinearProlongSymbol2D (harmonicFreq θ γ) : ℝ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) i j := by
  have hRL : ∀ s : Fin 3,
      (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ) s (γ, j) =
        (bilinearProlongSymbol2D (harmonicFreq θ γ) : ℂ) *
          saddleSymbol β h (harmonicFreq θ γ) s j := fun s ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single γ]
    · rw [Finset.sum_eq_single s]
      · simp [controlRestrictSymbol_apply, saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def]
      · intro k _ hks; simp [controlRestrictSymbol_apply, hks.symm]
      · simp
    · intro δ _ hδγ
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def, hδγ]
    · simp
  have hinvRL : ∀ r : Fin 3,
      ((galerkinCoarseSymbol β h θ)⁻¹ *
        (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ)) r (γ, j) =
        (bilinearProlongSymbol2D (harmonicFreq θ γ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) r j := fun r ↦ by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hRL s]; ring
  have hprod : (controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
      controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ) (α, i) (γ, j) =
      ((bilinearProlongSymbol2D (harmonicFreq θ α) *
          bilinearProlongSymbol2D (harmonicFreq θ γ) : ℝ) : ℂ) *
        ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) i j := by
    have hassoc : controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
        controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ =
        controlProlongSymbol θ * ((galerkinCoarseSymbol β h θ)⁻¹ *
          (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hinvRL i, controlProlongSymbol_def, Matrix.of_apply]
      dsimp only
      simp only [↓reduceIte]
      push_cast; ring
    · intro r _ hri
      simp [controlProlongSymbol_def, hri.symm]
    · simp
  rw [twoGridCoarseCorrectionSymbol_def, Matrix.sub_apply, hprod, Matrix.one_apply]
  simp only [Prod.mk.injEq]

/-- At `θ = (0, 0)`, the Galerkin coarse-grid correction annihilates the `(0, 0)` harmonic block
and acts as the identity on the three high harmonics `(1, 0), (0, 1), (1, 1)`. -/
theorem twoGridCoarseCorrectionSymbol_zero_zero {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) :
    twoGridCoarseCorrectionSymbol β h (0, 0) =
      fourHarmonicBlockDiag fun α ↦ if α = (0, 0) then 0 else 1 := by
  have hinvL : (saddleSymbol β h (0, 0))⁻¹ * saddleSymbol β h (0, 0) = 1 :=
    Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_saddleSymbol hβ hh (0, 0)))
  have hp0 : ∀ δ : Fin 2 × Fin 2,
      bilinearProlongSymbol2D (harmonicFreq (0, 0) δ) = if δ = (0, 0) then 1 else 0 := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  ext ⟨α, i⟩ ⟨γ, j⟩
  rw [twoGridCoarseCorrectionSymbol_apply, galerkinCoarseSymbol_zero_zero, hp0 α, hp0 γ,
    fourHarmonicBlockDiag_def, Matrix.of_apply]
  by_cases hγ : γ = (0, 0)
  · subst hγ
    rw [harmonicFreq_zero, hinvL, Matrix.one_apply]
    by_cases hα : α = (0, 0) <;> by_cases hij : i = j <;> simp [hα, hij]
  · by_cases hαγ : α = γ <;> by_cases hij : i = j <;> simp [hγ, hαγ, hij, Matrix.one_apply]

private lemma cos_eq_one_of_mem_Ico_neg_half_pi {t : ℝ}
    (ht : -Real.pi / 2 ≤ t ∧ t < Real.pi / 2) (hcos : Real.cos t = 1) : t = 0 := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hlt1 : Real.cos (-t) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_neg, Real.cos_zero, hcos] at hlt1; exact absurd hlt1 (lt_irrefl _)
  · rfl
  · have hlt1 : Real.cos t < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hgt.le, by linarith⟩ hgt
    rw [Real.cos_zero, hcos] at hlt1; exact absurd hlt1 (lt_irrefl _)

/-- **Strict positivity of `fdLaplacianSymbol2D` on the punctured low-frequency domain**
`lowFreqDomain \ {(0, 0)}` for `h ≠ 0`. -/
theorem fdLaplacianSymbol2D_pos_of_mem_lowFreqDomain_ne_zero {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ lowFreqDomain) (hne : θ ≠ (0, 0)) :
    0 < fdLaplacianSymbol2D h θ := by
  refine lt_of_le_of_ne (fdLaplacianSymbol2D_nonneg h θ) fun h0 ↦ hne ?_
  obtain ⟨hc1, hc2⟩ := (fdLaplacianSymbol2D_eq_zero_iff hh θ).mp h0.symm
  rw [mem_lowFreqDomain_iff] at hθ
  exact Prod.ext (cos_eq_one_of_mem_Ico_neg_half_pi hθ.1 hc1)
    (cos_eq_one_of_mem_Ico_neg_half_pi hθ.2 hc2)

/-- Every nonzero standard-coarsening harmonic `α ≠ (0, 0)` maps `lowFreqDomain` into
`highFreqDomain`. -/
theorem harmonicFreq_mem_highFreqDomain_of_ne_zero {θ : ℝ × ℝ} (hθ : θ ∈ lowFreqDomain)
    {α : Fin 2 × Fin 2} (hα : α ≠ (0, 0)) :
    harmonicFreq θ α ∈ highFreqDomain := by
  obtain ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩ := mem_lowFreqDomain_iff.mp hθ
  rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
  have hpi := Real.pi_pos
  rcases α with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hα
  · simp only [harmonicFreq_def, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    exact ⟨⟨⟨h1lo, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.2.2]⟩
  · simp only [harmonicFreq_def, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2lo, by linarith⟩⟩, fun h ↦ by linarith [h.1.2]⟩
  · simp only [harmonicFreq_def, Nat.cast_one, one_mul]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.1.2]⟩

/-- **Punctured four-harmonic Laplacian positivity**: for `h ≠ 0` and `θ ∈ lowFreqDomain` with
`θ ≠ (0, 0)`, all four harmonics `harmonicFreq θ α` have strictly positive 5-point Laplacian
symbol. -/
theorem fdLaplacianSymbol2D_harmonicFreq_pos {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ lowFreqDomain) (hne : θ ≠ (0, 0)) (α : Fin 2 × Fin 2) :
    0 < fdLaplacianSymbol2D h (harmonicFreq θ α) := by
  by_cases hα : α = (0, 0)
  · rw [hα, harmonicFreq_zero]; exact fdLaplacianSymbol2D_pos_of_mem_lowFreqDomain_ne_zero hh hθ hne
  · exact fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh
      (harmonicFreq_mem_highFreqDomain_of_ne_zero hθ hα)

/-- **Punctured four-harmonic preconditioner nonsingularity**: for `α_B ≠ 0`, `0 < β`, `h ≠ 0`,
and `θ ∈ lowFreqDomain` with `θ ≠ (0, 0)`, every harmonic block
`stiffnessBSRPrecondSymbol α_B β h (harmonicFreq θ α)` is invertible. -/
theorem isUnit_stiffnessBSRPrecondSymbol_harmonicFreq {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : h ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ lowFreqDomain) (hne : θ ≠ (0, 0)) (α : Fin 2 × Fin 2) :
    IsUnit (stiffnessBSRPrecondSymbol α_B β h (harmonicFreq θ α)) :=
  isUnit_stiffnessBSRPrecondSymbol hαB hβ hh
    (fdLaplacianSymbol2D_harmonicFreq_pos hh hθ hne α).ne'

/-- The corner frequency `(-π / 2, -π / 2)` is nonzero. -/
theorem neg_half_pi_pair_ne_zero : (-Real.pi / 2, -Real.pi / 2) ≠ (0, 0) := fun h ↦ by
  have := congrArg Prod.fst h; linarith [Real.pi_pos]

/-- First-coordinate cosine of `harmonicFreq (-π / 2, -π / 2) α` vanishes for every harmonic `α`. -/
theorem cos_harmonicFreq_neg_half_pi_pair_fst (α : Fin 2 × Fin 2) :
    Real.cos (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α).1 = 0 := by
  rcases α with ⟨a, _⟩; fin_cases a
  · simp [harmonicFreq_def, show -Real.pi / 2 = -(Real.pi / 2) by ring]
  · simp only [harmonicFreq_def, Nat.cast_one, one_mul,
      show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- Second-coordinate cosine of `harmonicFreq (-π / 2, -π / 2) α` vanishes for every harmonic
`α`. -/
theorem cos_harmonicFreq_neg_half_pi_pair_snd (α : Fin 2 × Fin 2) :
    Real.cos (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α).2 = 0 := by
  rcases α with ⟨_, b⟩; fin_cases b
  · simp [harmonicFreq_def, show -Real.pi / 2 = -(Real.pi / 2) by ring]
  · simp only [harmonicFreq_def, Nat.cast_one, one_mul,
      show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- At `(-π / 2, -π / 2)`, all four standard-coarsening harmonics have bilinear prolongation
symbol `1 / 4`. -/
theorem bilinearProlongSymbol2D_harmonicFreq_neg_half_pi_pair (α : Fin 2 × Fin 2) :
    bilinearProlongSymbol2D (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) = 1 / 4 := by
  rw [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def, bilinearProlongSymbol1D_def,
    cos_harmonicFreq_neg_half_pi_pair_fst, cos_harmonicFreq_neg_half_pi_pair_snd]; norm_num

private lemma q1MassSymbol2D_harmonicFreq_neg_half_pi_pair (h : ℝ) (α : Fin 2 × Fin 2) :
    q1MassSymbol2D h (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      q1MassSymbol2D h (Real.pi / 2, Real.pi / 2) := by
  rw [q1MassSymbol2D_def, q1MassSymbol2D_def, cos_harmonicFreq_neg_half_pi_pair_fst,
    cos_harmonicFreq_neg_half_pi_pair_snd, Real.cos_pi_div_two]

private lemma q1StiffnessSymbol2D_harmonicFreq_neg_half_pi_pair (α : Fin 2 × Fin 2) :
    q1StiffnessSymbol2D (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      q1StiffnessSymbol2D (Real.pi / 2, Real.pi / 2) := by
  rw [q1StiffnessSymbol2D_def, q1StiffnessSymbol2D_def, cos_harmonicFreq_neg_half_pi_pair_fst,
    cos_harmonicFreq_neg_half_pi_pair_snd, Real.cos_pi_div_two]

private lemma fdLaplacianInvSymbol2D_harmonicFreq_neg_half_pi_pair (h : ℝ)
    (α : Fin 2 × Fin 2) :
    fdLaplacianInvSymbol2D h (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      fdLaplacianInvSymbol2D h (Real.pi / 2, Real.pi / 2) := by
  rw [fdLaplacianInvSymbol2D_def, fdLaplacianInvSymbol2D_def, fdLaplacianSymbol2D_def,
    fdLaplacianSymbol2D_def, cos_harmonicFreq_neg_half_pi_pair_fst,
    cos_harmonicFreq_neg_half_pi_pair_snd, Real.cos_pi_div_two]

/-- At `(-π / 2, -π / 2)`, all four harmonics share the same $3 \times 3$ saddle-point symbol
`saddleSymbol β h (π / 2, π / 2)`. -/
theorem saddleSymbol_harmonicFreq_neg_half_pi_pair (β h : ℝ) (α : Fin 2 × Fin 2) :
    saddleSymbol β h (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      saddleSymbol β h (Real.pi / 2, Real.pi / 2) := by
  rw [saddleSymbol_def, saddleSymbol_def, q1MassSymbol2D_harmonicFreq_neg_half_pi_pair,
    q1StiffnessSymbol2D_harmonicFreq_neg_half_pi_pair]

/-- At `(-π / 2, -π / 2)`, all four harmonics share the same stiffness-based BSR preconditioner
symbol `stiffnessBSRPrecondSymbol α_B β h (π / 2, π / 2)`. -/
theorem stiffnessBSRPrecondSymbol_harmonicFreq_neg_half_pi_pair (α_B β h : ℝ)
    (α : Fin 2 × Fin 2) :
    stiffnessBSRPrecondSymbol α_B β h (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      stiffnessBSRPrecondSymbol α_B β h (Real.pi / 2, Real.pi / 2) := by
  rw [stiffnessBSRPrecondSymbol_def, stiffnessBSRPrecondSymbol_def,
    fdLaplacianInvSymbol2D_harmonicFreq_neg_half_pi_pair,
    q1MassSymbol2D_harmonicFreq_neg_half_pi_pair,
    q1StiffnessSymbol2D_harmonicFreq_neg_half_pi_pair]

/-- At `(-π / 2, -π / 2)`, all four harmonics share the same stiffness-based BSR relaxation error
symbol `stiffnessBSRErrorSymbol α_B β h ω_B (π / 2, π / 2)`. -/
theorem stiffnessBSRErrorSymbol_harmonicFreq_neg_half_pi_pair (α_B β h ω_B : ℝ)
    (α : Fin 2 × Fin 2) :
    stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α) =
      stiffnessBSRErrorSymbol α_B β h ω_B (Real.pi / 2, Real.pi / 2) := by
  rw [stiffnessBSRErrorSymbol_def, stiffnessBSRErrorSymbol_def,
    stiffnessBSRPrecondSymbol_harmonicFreq_neg_half_pi_pair,
    saddleSymbol_harmonicFreq_neg_half_pi_pair]

/-- At the nonsingular corner `(-π / 2, -π / 2)`, the Galerkin coarse-grid symbol equals
`(1 / 4) • saddleSymbol β h (π / 2, π / 2)`. -/
theorem galerkinCoarseSymbol_neg_half_pi_pair (β h : ℝ) :
    galerkinCoarseSymbol β h (-Real.pi / 2, -Real.pi / 2) =
      (1 / 4 : ℂ) • saddleSymbol β h (Real.pi / 2, Real.pi / 2) := by
  rw [galerkinCoarseSymbol_eq_sum]
  simp_rw [bilinearProlongSymbol2D_harmonicFreq_neg_half_pi_pair,
    saddleSymbol_harmonicFreq_neg_half_pi_pair]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

private lemma smul_one_quarter_mul_four_smul_inv {L₀ : Matrix (Fin 3) (Fin 3) ℂ}
    (hL₀ : IsUnit L₀) :
    ((1 / 4 : ℂ) • L₀) * ((4 : ℂ) • L₀⁻¹) = 1 ∧
      ((4 : ℂ) • L₀⁻¹) * ((1 / 4 : ℂ) • L₀) = 1 := by
  have hdet : IsUnit L₀.det := (Matrix.isUnit_iff_isUnit_det L₀).mp hL₀
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv L₀ hdet]
    norm_num
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul L₀ hdet]
    norm_num

/-- Nonsingularity of `galerkinCoarseSymbol` at `(-π / 2, -π / 2)` for `0 < β` and `h ≠ 0`. -/
theorem isUnit_galerkinCoarseSymbol_neg_half_pi_pair {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) :
    IsUnit (galerkinCoarseSymbol β h (-Real.pi / 2, -Real.pi / 2)) := by
  rw [galerkinCoarseSymbol_neg_half_pi_pair]
  obtain ⟨hr, hl⟩ := smul_one_quarter_mul_four_smul_inv
    (isUnit_saddleSymbol hβ hh (Real.pi / 2, Real.pi / 2))
  exact ⟨⟨_, _, hr, hl⟩, rfl⟩

private lemma inv_galerkinCoarseSymbol_neg_half_pi_pair {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) :
    (galerkinCoarseSymbol β h (-Real.pi / 2, -Real.pi / 2))⁻¹ =
      (4 : ℂ) • (saddleSymbol β h (Real.pi / 2, Real.pi / 2))⁻¹ := by
  rw [galerkinCoarseSymbol_neg_half_pi_pair]
  exact Matrix.inv_eq_right_inv
    (smul_one_quarter_mul_four_smul_inv (isUnit_saddleSymbol hβ hh (Real.pi / 2, Real.pi / 2))).1

/-- At `(-π / 2, -π / 2)`, the coarse-grid correction symbol acts as the mean-zero harmonic
projector `(I_4 - (1 / 4) 1 1ᵀ) ⊗ I_3`. -/
theorem twoGridCoarseCorrectionSymbol_neg_half_pi_pair {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) :
    twoGridCoarseCorrectionSymbol β h (-Real.pi / 2, -Real.pi / 2) =
      Matrix.of fun (α, i) (γ, j) ↦
        if i = j then (if α = γ then 1 else 0) - (1 / 4 : ℂ) else 0 := by
  have hinvL : (saddleSymbol β h (Real.pi / 2, Real.pi / 2))⁻¹ *
      saddleSymbol β h (Real.pi / 2, Real.pi / 2) = 1 :=
    Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_saddleSymbol hβ hh (Real.pi / 2, Real.pi / 2)))
  ext ⟨α, i⟩ ⟨γ, j⟩
  rw [twoGridCoarseCorrectionSymbol_apply, inv_galerkinCoarseSymbol_neg_half_pi_pair hβ hh,
    bilinearProlongSymbol2D_harmonicFreq_neg_half_pi_pair,
    bilinearProlongSymbol2D_harmonicFreq_neg_half_pi_pair,
    saddleSymbol_harmonicFreq_neg_half_pi_pair, Matrix.smul_mul, hinvL, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  by_cases hij : i = j <;> by_cases hαγ : α = γ <;>
    simp only [hij, hαγ, and_self, and_false, false_and, ↓reduceIte] <;> push_cast <;> ring

private def fourHarmonicKron (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix ((Fin 2 × Fin 2) × Fin 3) ((Fin 2 × Fin 2) × Fin 3) ℂ :=
  Matrix.of fun (α, i) (γ, j) ↦ C α γ * A i j

private noncomputable def fourHarmonicMeanZeroProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun α γ ↦ (if α = γ then (1 : ℂ) else 0) - 1 / 4

private lemma fourHarmonicBlockDiag_const (A : Matrix (Fin 3) (Fin 3) ℂ) :
    fourHarmonicBlockDiag (fun _ ↦ A) = fourHarmonicKron 1 A := by
  ext ⟨α, i⟩ ⟨γ, j⟩
  by_cases hαγ : α = γ <;> simp [fourHarmonicBlockDiag_def, fourHarmonicKron, hαγ]

private lemma fourHarmonicKron_mul
    (C₁ C₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    fourHarmonicKron C₁ A₁ * fourHarmonicKron C₂ A₂ =
      fourHarmonicKron (C₁ * C₂) (A₁ * A₂) := by
  ext ⟨α, i⟩ ⟨γ, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [fourHarmonicKron, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact $12 \times 12$ two-grid symbol at `(-π / 2, -π / 2)` as the Kronecker product of the
mean-zero harmonic projector with
`(stiffnessBSRErrorSymbol α_B β h ω_B (π / 2, π / 2)) ^ (ν₁ + ν₂)`. -/
theorem twoGridSymbol_neg_half_pi_pair {α_B β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ)
    (ν₁ ν₂ : ℕ) :
    twoGridSymbol α_B β h ω_B ν₁ ν₂ (-Real.pi / 2, -Real.pi / 2) =
      Matrix.of fun (α, i) (γ, j) ↦
        ((if α = γ then (1 : ℂ) else 0) - 1 / 4) *
          ((stiffnessBSRErrorSymbol α_B β h ω_B (Real.pi / 2, Real.pi / 2)) ^ (ν₁ + ν₂)) i j := by
  set S : Matrix (Fin 3) (Fin 3) ℂ :=
    stiffnessBSRErrorSymbol α_B β h ω_B (Real.pi / 2, Real.pi / 2)
  have hS4 : stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B (-Real.pi / 2, -Real.pi / 2) =
      fourHarmonicBlockDiag (fun _ ↦ S) := by
    rw [stiffnessBSRFourHarmonicErrorSymbol_def]
    exact congrArg fourHarmonicBlockDiag
      (funext fun α ↦ stiffnessBSRErrorSymbol_harmonicFreq_neg_half_pi_pair α_B β h ω_B α)
  have hC : twoGridCoarseCorrectionSymbol β h (-Real.pi / 2, -Real.pi / 2) =
      fourHarmonicKron fourHarmonicMeanZeroProj 1 := by
    rw [twoGridCoarseCorrectionSymbol_neg_half_pi_pair hβ hh]
    ext ⟨α, i⟩ ⟨γ, j⟩
    by_cases hij : i = j <;> simp [fourHarmonicKron, fourHarmonicMeanZeroProj, hij]
  rw [twoGridSymbol_def, hS4, fourHarmonicBlockDiag_pow, fourHarmonicBlockDiag_pow,
    fourHarmonicBlockDiag_const, fourHarmonicBlockDiag_const, hC, fourHarmonicKron_mul,
    fourHarmonicKron_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, ← pow_add, add_comm ν₂ ν₁]
  rfl

private lemma fourHarmonicKron_meanZeroProj_mulVec_apply
    (A : Matrix (Fin 3) (Fin 3) ℂ) (v : (Fin 2 × Fin 2) × Fin 3 → ℂ)
    (α : Fin 2 × Fin 2) (i : Fin 3) :
    (fourHarmonicKron fourHarmonicMeanZeroProj A *ᵥ v) (α, i) =
      (A *ᵥ fun j ↦ v (α, j)) i -
        (1 / 4 : ℂ) * (A *ᵥ fun j ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) i := by
  change (∑ x : (Fin 2 × Fin 2) × Fin 3,
      fourHarmonicKron fourHarmonicMeanZeroProj A (α, i) x * v x) =
    (∑ j : Fin 3, A i j * v (α, j)) -
      (1 / 4 : ℂ) * ∑ j : Fin 3, A i j * ∑ γ : Fin 2 × Fin 2, v (γ, j)
  rw [Fintype.sum_prod_type]
  simp only [fourHarmonicKron, fourHarmonicMeanZeroProj, Matrix.of_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hγα
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hγα.symm]
    · simp
  · rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring

private lemma sum_fourHarmonicKron_meanZeroProj_mulVec
    (A : Matrix (Fin 3) (Fin 3) ℂ) (v : (Fin 2 × Fin 2) × Fin 3 → ℂ) (i : Fin 3) :
    ∑ α : Fin 2 × Fin 2, (fourHarmonicKron fourHarmonicMeanZeroProj A *ᵥ v) (α, i) = 0 := by
  simp_rw [fourHarmonicKron_meanZeroProj_mulVec_apply]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ α : Fin 2 × Fin 2, (A *ᵥ fun j ↦ v (α, j)) i) =
      (A *ᵥ fun j ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : (∑ _ : Fin 2 × Fin 2,
      (1 / 4 : ℂ) * (A *ᵥ fun j ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) i) =
      (A *ᵥ fun j ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) i := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    ring
  rw [h1, h2, sub_self]

private lemma mem_spectrum_of_mem_spectrum_fourHarmonicKron_meanZeroProj
    (A : Matrix (Fin 3) (Fin 3) ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (fourHarmonicKron fourHarmonicMeanZeroProj A)) (hμ0 : μ ≠ 0) :
    μ ∈ spectrum ℂ A := by
  obtain ⟨v, hv, hMv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hsum0 : ∀ j : Fin 3, ∑ γ : Fin 2 × Fin 2, v (γ, j) = 0 := fun j ↦ by
    have h0 := sum_fourHarmonicKron_meanZeroProj_mulVec A v j
    have hrhs : (∑ α : Fin 2 × Fin 2,
        (fourHarmonicKron fourHarmonicMeanZeroProj A *ᵥ v) (α, j)) =
        μ * ∑ α : Fin 2 × Fin 2, v (α, j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simpa using congrFun hMv (α, j)
    rw [hrhs] at h0
    exact (mul_eq_zero.mp h0).resolve_left hμ0
  have hne : ∃ α : Fin 2 × Fin 2, (fun j : Fin 3 ↦ v (α, j)) ≠ 0 := by
    by_contra hnot; push Not at hnot
    apply hv; ext ⟨α, j⟩; exact congrFun (hnot α) j
  obtain ⟨α, hα⟩ := hne
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun j ↦ v (α, j), hα, ?_⟩
  ext i
  have hi := congrFun hMv (α, i)
  rw [fourHarmonicKron_meanZeroProj_mulVec_apply] at hi
  have hzero_vec : (fun j : Fin 3 ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) = 0 := funext hsum0
  rw [hzero_vec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, sub_zero] at hi
  exact hi

private lemma mem_spectrum_fourHarmonicKron_meanZeroProj_of_mem
    (A : Matrix (Fin 3) (Fin 3) ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    μ ∈ spectrum ℂ (fourHarmonicKron fourHarmonicMeanZeroProj A) := by
  obtain ⟨u, hu, hAu⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let c : Fin 2 × Fin 2 → ℂ := fun γ ↦
    if γ = (0, 0) then 1 else if γ = (1, 0) then -1 else 0
  let v : (Fin 2 × Fin 2) × Fin 3 → ℂ := fun (γ, j) ↦ c γ * u j
  have hv : v ≠ 0 := fun hv0 ↦ hu <| funext fun j ↦ by
    simpa [v, c] using congrFun hv0 ((0, 0), j)
  have hsumc : (fun j : Fin 3 ↦ ∑ γ : Fin 2 × Fin 2, v (γ, j)) = 0 := by
    ext j
    simp only [v, Fintype.sum_prod_type, Fin.sum_univ_two, c]
    norm_num
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
  ext ⟨α, i⟩
  rw [fourHarmonicKron_meanZeroProj_mulVec_apply, hsumc, Matrix.mulVec_zero, Pi.zero_apply,
    mul_zero, sub_zero]
  change (A *ᵥ (c α • u)) i = μ * (c α * u i)
  rw [Matrix.mulVec_smul, hAu]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma matrixSpectralRadius_fourHarmonicKron_meanZeroProj
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    matrixSpectralRadius (fourHarmonicKron fourHarmonicMeanZeroProj A) =
      matrixSpectralRadius A := by
  apply le_antisymm
  · rw [matrixSpectralRadius_le_iff]
    intro μ hμ
    by_cases hμ0 : μ = 0
    · rw [hμ0, norm_zero]
      exact matrixSpectralRadius_nonneg A
    · exact norm_le_matrixSpectralRadius_of_mem_spectrum
        (mem_spectrum_of_mem_spectrum_fourHarmonicKron_meanZeroProj A hμ hμ0)
  · obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius A
    rw [← hnorm]
    exact norm_le_matrixSpectralRadius_of_mem_spectrum
      (mem_spectrum_fourHarmonicKron_meanZeroProj_of_mem A hμ)

/-- **Exact $12 \times 12$ two-grid spectral radius at the nonsingular corner
`(-π / 2, -π / 2)`**: for `0 < β`, `0 < h`, `ω_B = 3 / 4`, and `α_B = 1`,
`matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂ (-π / 2, -π / 2)) =
(1 / 3) ^ (ν₁ + ν₂)`. -/
theorem matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (ν₁ ν₂ : ℕ) :
    matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂ (-Real.pi / 2, -Real.pi / 2)) =
      (1 / 3 : ℝ) ^ (ν₁ + ν₂) := by
  rw [twoGridSymbol_neg_half_pi_pair hβ hh.ne' (3 / 4) ν₁ ν₂]
  change matrixSpectralRadius
      (fourHarmonicKron fourHarmonicMeanZeroProj
        ((stiffnessBSRErrorSymbol 1 β h (3 / 4) (Real.pi / 2, Real.pi / 2)) ^ (ν₁ + ν₂))) =
    (1 / 3 : ℝ) ^ (ν₁ + ν₂)
  have hfd :=
    (fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh.ne' half_pi_pair_mem_highFreqDomain).ne'
  rw [matrixSpectralRadius_fourHarmonicKron_meanZeroProj,
    matrixSpectralRadius_stiffnessBSRErrorSymbol_pow one_ne_zero hβ hh.ne' (3 / 4) (ν₁ + ν₂) hfd,
    matrixSpectralRadius_stiffnessBSRErrorSymbol one_ne_zero hβ hh.ne' (3 / 4) hfd,
    ratio_q1Mass_fdLaplacianInv_half_pi_pair hh.ne']
  have hmax : max |(1 : ℝ) - 3 / 4| |1 - 3 / 4 / 1 * (16 / 9)| = 1 / 3 := by norm_num
  rw [hmax]

end TwoGridSymbol

end Papers.arxiv_2111_15088


