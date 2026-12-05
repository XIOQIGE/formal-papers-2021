module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DecimationAliasing
public import Papers.arxiv_2101_06434.BlockToeplitz

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Block-Circulant Matrix Algebra and Spectral Properties

Formalization of Fourier grid points $\theta_i^{(n)} = 2\pi i / n$ and the block-circulant matrix
algebra $\mathcal{A}_n(\mathbf{f})$ of Section 3.1 (lines 330–345) of Bolten, Donatelli, Ferrari,
and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `fourierGridPoint`, `blockDiagGrid`, `blockCirculant`: Fourier grid points, grid block-diagonal
  matrices, and block-circulant matrices $\mathcal{A}_n(\mathbf{f}) = (F_n \otimes I_d)\,
  \mathrm{diag}_{i < n}(\mathbf{f}(\theta_i^{(n)}))\,(F_n^{\mathrm{H}} \otimes I_d)$.
* `isHermitian_blockCirculant_iff`, `posSemidef_blockCirculant_iff`, `posDef_blockCirculant_iff`,
  `opNorm_blockCirculant_le`, `exists_nontrivial_posDef_blockToeplitz_fin_two`: star-algebra,
  spectral-order, norm, and non-vacuity theorems.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sec:proposal_block_circ}`
(lines 330–345):
* `fourierGridPoint`, `blockDiagGrid`, `blockCirculant`, `isHermitian_blockCirculant_iff`,
  `posSemidef_blockCirculant_iff`, `posDef_blockCirculant_iff`, `opNorm_blockCirculant_le`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### Fourier Grid Points and Block-Circulant Algebra -/

section BlockCirculant

/-- The $i$-th Fourier grid point $\theta_i^{(n)} = \frac{2\pi i}{n}$ for `i : Fin n`. -/
noncomputable def fourierGridPoint (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)

/-- Unfolded definition of `fourierGridPoint`. -/
theorem fourierGridPoint_def (n : ℕ) (i : Fin n) :
    fourierGridPoint n i = 2 * Real.pi * (i.val : ℝ) / (n : ℝ) := by rfl

/-- The zeroth Fourier grid point vanishes. -/
@[simp]
theorem fourierGridPoint_zero (n : ℕ) [NeZero n] : fourierGridPoint n 0 = 0 := by
  simp [fourierGridPoint]

/-- Halving the coarse Fourier grid point $\theta_i^{(k)} / 2$ yields $\theta_i^{(2k)}$. -/
theorem fourierGridPoint_div_two {k : ℕ} (i : Fin k) :
    fourierGridPoint k i / 2 = fourierGridPoint (2 * k) ⟨i.val, by omega⟩ := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
  simp only [fourierGridPoint]; push_cast; field_simp [hk]

/-- Half-period shift on the fine grid: $\theta_{i + k}^{(2k)} = \theta_i^{(2k)} + \pi$. -/
theorem fourierGridPoint_add_half {k : ℕ} (i : Fin k) :
    fourierGridPoint (2 * k) ⟨i.val + k, by omega⟩ =
      fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
  simp only [fourierGridPoint]; push_cast; field_simp [hk]

/-- Block-diagonal matrix $\mathrm{diag}_{i < n}(\mathbf{f}(\theta_i^{(n)}))$ on `Fin n × Fin d`. -/
noncomputable def blockDiagGrid (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
  of fun p q ↦ if p.1 = q.1 then f (fourierGridPoint n p.1) p.2 q.2 else 0

/-- Unfolded definition of `blockDiagGrid`. -/
theorem blockDiagGrid_def (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagGrid n f =
      of fun p q ↦ if p.1 = q.1 then f (fourierGridPoint n p.1) p.2 q.2 else 0 := by rfl

/-- Entrywise formula for `blockDiagGrid`. -/
@[simp, grind =]
theorem blockDiagGrid_apply (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin n × Fin d) :
    blockDiagGrid n f p q = if p.1 = q.1 then f (fourierGridPoint n p.1) p.2 q.2 else 0 := by rfl

private lemma blockDiagGrid_one (n d : ℕ) :
    blockDiagGrid n (1 : ℝ → Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩; by_cases hij : i = j <;> simp [hij, Prod.ext_iff, Matrix.one_apply]

private lemma blockDiagGrid_add (n : ℕ) {d : ℕ} (f g : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagGrid n (f + g) = blockDiagGrid n f + blockDiagGrid n g := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

private lemma blockDiagGrid_smul (n : ℕ) {d : ℕ} (c : ℂ) (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagGrid n (c • f) = c • blockDiagGrid n f := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

private lemma blockDiagGrid_mul (n : ℕ) {d : ℕ} (f g : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagGrid n (fun θ ↦ f θ * g θ) = blockDiagGrid n f * blockDiagGrid n g := by
  ext ⟨i, α⟩ ⟨j, β⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro m _ hm; simp [hm.symm]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  · simp only [blockDiagGrid_apply, hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_).symm
    by_cases him : i = m
    · subst him; simp [hij]
    · simp [him]

private lemma blockDiagGrid_conjTranspose (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (blockDiagGrid n f)ᴴ = blockDiagGrid n (fun θ ↦ (f θ)ᴴ) := by
  ext ⟨i, α⟩ ⟨j, β⟩; by_cases hij : i = j
  · subst hij; simp [conjTranspose_apply]
  · simp [conjTranspose_apply, hij, Ne.symm hij]

private lemma dotProduct_blockDiagGrid_mulVec (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (x : Fin n × Fin d → ℂ) : star x ⬝ᵥ (blockDiagGrid n f *ᵥ x) =
      ∑ i : Fin n, star (fun α ↦ x (i, α)) ⬝ᵥ (f (fourierGridPoint n i) *ᵥ fun α ↦ x (i, α)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, blockDiagGrid_apply]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro habs; exact absurd (Finset.mem_univ i) habs

private lemma opNorm_blockDiagGrid_le (n : ℕ) {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hf : ∀ i : Fin n, ‖f (fourierGridPoint n i)‖ ≤ M) (hM : 0 ≤ M) :
    ‖blockDiagGrid n f‖ ≤ M := by
  let T := toEuclideanCLM (n := Fin n × Fin d) (𝕜 := ℂ) (blockDiagGrid n f)
  rw [← l2_opNorm_toEuclideanCLM]; refine ContinuousLinearMap.opNorm_le_bound T hM fun x ↦ ?_
  have hmul : ∀ (i : Fin n) (α : Fin d),
      (T x).ofLp (i, α) = (f (fourierGridPoint n i) *ᵥ fun β ↦ x.ofLp (i, β)) α := fun i α ↦ by
    rw [show (T x).ofLp (i, α) = toEuclideanCLM (𝕜 := ℂ) (blockDiagGrid n f) x (i, α) from rfl,
      toEuclideanCLM_apply_apply]; simp only [mulVec, dotProduct, blockDiagGrid_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hblock : ∀ i : Fin n, ∑ α : Fin d, ‖(T x).ofLp (i, α)‖ ^ 2 ≤
        M ^ 2 * ∑ α : Fin d, ‖x.ofLp (i, α)‖ ^ 2 := fun i ↦ by
      let xi : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun β ↦ x.ofLp (i, β)
      let yi : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (f (fourierGridPoint n i) *ᵥ xi.ofLp)
      have hsq_i := pow_le_pow_left₀ (norm_nonneg yi)
        (((f (fourierGridPoint n i)).l2_opNorm_mulVec xi).trans
          (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg xi))) 2
      rw [EuclideanSpace.norm_sq_eq] at hsq_i
      calc ∑ α : Fin d, ‖(T x).ofLp (i, α)‖ ^ 2
          = ∑ α : Fin d, ‖yi.ofLp α‖ ^ 2 := Finset.sum_congr rfl fun α _ ↦ by rw [hmul]
        _ ≤ (M * ‖xi‖) ^ 2 := hsq_i
        _ = M ^ 2 * ∑ α : Fin d, ‖x.ofLp (i, α)‖ ^ 2 := by rw [mul_pow, EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ hblock i).trans_eq ?_
    conv_rhs => rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp hsq

/-- Block-circulant matrix $\mathcal{A}_n(\mathbf{f}) = (F_n \otimes I_d)\,
\mathrm{diag}_{i < n}(\mathbf{f}(\theta_i^{(n)}))\,(F_n^{\mathrm{H}} \otimes I_d)$. -/
noncomputable def blockCirculant (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
  (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * blockDiagGrid n f *
    ((unitaryDFT1D n)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))

/-- Unfolded definition of `blockCirculant`. -/
theorem blockCirculant_def (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockCirculant n f = (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * blockDiagGrid n f *
      ((unitaryDFT1D n)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by rfl

/-- Right unitarity $(F_n \otimes I_d)(F_n \otimes I_d)^{\mathrm{H}} = I$. -/
@[simp]
theorem unitaryDFT1D_kronecker_one_mul_conjTranspose (n d : ℕ) [NeZero n] :
    (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
      (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    unitaryDFT1D_mul_conjTranspose, Matrix.mul_one, one_kronecker_one]

/-- Left unitarity $(F_n \otimes I_d)^{\mathrm{H}}(F_n \otimes I_d) = I$. -/
@[simp]
theorem conjTranspose_mul_unitaryDFT1D_kronecker_one (n d : ℕ) [NeZero n] :
    (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
      (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    conjTranspose_mul_unitaryDFT1D, Matrix.mul_one, one_kronecker_one]

/-- Spectral block-diagonalization of `blockCirculant n f` by $F_n^{\mathrm{H}} \otimes I_d$. -/
theorem conjTranspose_unitaryDFT1D_kronecker_mul_blockCirculant (n : ℕ) [NeZero n] {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    ((unitaryDFT1D n)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * blockCirculant n f *
      (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = blockDiagGrid n f := by
  have hL : ((unitaryDFT1D n)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
      (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    rw [← mul_kronecker_mul, conjTranspose_mul_unitaryDFT1D, Matrix.mul_one, one_kronecker_one]
  rw [blockCirculant_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul,
    Matrix.mul_assoc, hL, Matrix.mul_one]

/-- Additivity of `blockCirculant`. -/
theorem blockCirculant_add (n : ℕ) {d : ℕ} (f g : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockCirculant n (f + g) = blockCirculant n f + blockCirculant n g := by
  rw [blockCirculant_def, blockDiagGrid_add, Matrix.mul_add, Matrix.add_mul]; rfl

/-- Scalar linearity of `blockCirculant`. -/
theorem blockCirculant_smul (n : ℕ) {d : ℕ} (c : ℂ) (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockCirculant n (c • f) = c • blockCirculant n f := by
  rw [blockCirculant_def, blockDiagGrid_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- Conjugate transpose of `blockCirculant` conjugates the symbol pointwise. -/
theorem blockCirculant_conjTranspose (n : ℕ) {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (blockCirculant n f)ᴴ = blockCirculant n (fun θ ↦ (f θ)ᴴ) := by
  rw [blockCirculant_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
    blockDiagGrid_conjTranspose, ← Matrix.mul_assoc, blockCirculant_def]

/-- Multiplicativity $\mathcal{A}_n(\mathbf{f}\mathbf{g}) =
\mathcal{A}_n(\mathbf{f})\mathcal{A}_n(\mathbf{g})$. -/
theorem blockCirculant_mul (n : ℕ) [NeZero n] {d : ℕ} (f g : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockCirculant n (fun θ ↦ f θ * g θ) = blockCirculant n f * blockCirculant n g := by
  have hM : ((unitaryDFT1D n)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
      (unitaryDFT1D n ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    rw [← mul_kronecker_mul, conjTranspose_mul_unitaryDFT1D, Matrix.mul_one, one_kronecker_one]
  calc blockCirculant n (fun θ ↦ f θ * g θ)
      = (unitaryDFT1D n ⊗ₖ 1) * (blockDiagGrid n f * 1 * blockDiagGrid n g) *
          ((unitaryDFT1D n)ᴴ ⊗ₖ 1) := by rw [blockCirculant_def, blockDiagGrid_mul, Matrix.mul_one]
    _ = blockCirculant n f * blockCirculant n g := by
          rw [← hM, blockCirculant_def, blockCirculant_def]; simp only [Matrix.mul_assoc]

/-- Block-circulant matrix of the unit symbol `1` is the identity matrix. -/
@[simp]
theorem blockCirculant_one (n d : ℕ) [NeZero n] :
    blockCirculant n (1 : ℝ → Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [blockCirculant_def, blockDiagGrid_one, Matrix.mul_one, ← mul_kronecker_mul,
    unitaryDFT1D_mul_conjTranspose, Matrix.mul_one, one_kronecker_one]

private lemma isHermitian_blockDiagGrid_of_forall (n : ℕ) {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} (h : ∀ i : Fin n, (f (fourierGridPoint n i)).IsHermitian) :
    (blockDiagGrid n f).IsHermitian := by
  rw [IsHermitian, blockDiagGrid_conjTranspose]; ext ⟨i, α⟩ ⟨j, β⟩; by_cases hij : i = j
  · subst hij; simpa only [blockDiagGrid_apply, ↓reduceIte] using congr_fun₂ (h i) α β
  · simp [hij]

private lemma exists_isUnit_conj_blockDiagGrid (n : ℕ) [NeZero n] {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    ∃ U : Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ,
      IsUnit U ∧ blockCirculant n f = U * blockDiagGrid n f * star U :=
  ⟨unitaryDFT1D n ⊗ₖ 1, isUnit_iff_exists.mpr ⟨(unitaryDFT1D n ⊗ₖ 1)ᴴ,
      unitaryDFT1D_kronecker_one_mul_conjTranspose n d,
      conjTranspose_mul_unitaryDFT1D_kronecker_one n d⟩,
    by simp only [blockCirculant_def, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one]⟩

/-- `blockCirculant n f` is Hermitian iff `f` is Hermitian at every Fourier grid point. -/
theorem isHermitian_blockCirculant_iff (n : ℕ) [NeZero n] {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (blockCirculant n f).IsHermitian ↔ ∀ i : Fin n, (f (fourierGridPoint n i)).IsHermitian := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hd : (blockDiagGrid n f).IsHermitian := by
      rw [← conjTranspose_unitaryDFT1D_kronecker_mul_blockCirculant n f, IsHermitian,
        conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_conjTranspose, conjTranspose_one, h.eq, ← Matrix.mul_assoc]
    ext α β
    simpa only [conjTranspose_apply, blockDiagGrid_apply, ↓reduceIte] using
      congr_fun₂ hd (i, α) (i, β)
  · rw [IsHermitian, blockCirculant_conjTranspose, blockCirculant_def, blockCirculant_def,
      ← blockDiagGrid_conjTranspose, (isHermitian_blockDiagGrid_of_forall n h).eq]

/-- `blockCirculant n f` is positive semidefinite iff `f` is PSD at every Fourier grid point. -/
theorem posSemidef_blockCirculant_iff (n : ℕ) [NeZero n] {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (blockCirculant n f).PosSemidef ↔ ∀ i : Fin n, (f (fourierGridPoint n i)).PosSemidef := by
  rcases exists_isUnit_conj_blockDiagGrid n f with ⟨U, hU, hBC⟩
  rw [hBC, Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU]
  refine ⟨fun h i ↦ ?_, fun h ↦ PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagGrid_of_forall n fun i ↦ (h i).isHermitian) fun x ↦ ?_⟩
  · convert h.submatrix (fun α : Fin d ↦ (i, α)) using 1; ext α β; simp
  · rw [dotProduct_blockDiagGrid_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ (h i).dotProduct_mulVec_nonneg _

/-- `blockCirculant n f` is positive definite iff `f` is PD at every Fourier grid point. -/
theorem posDef_blockCirculant_iff (n : ℕ) [NeZero n] {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    (blockCirculant n f).PosDef ↔ ∀ i : Fin n, (f (fourierGridPoint n i)).PosDef := by
  rcases exists_isUnit_conj_blockDiagGrid n f with ⟨U, hU, hBC⟩
  rw [hBC, Matrix.IsUnit.posDef_star_right_conjugate_iff hU]
  refine ⟨fun h i ↦ ?_, fun h ↦ PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagGrid_of_forall n fun i ↦ (h i).isHermitian) fun x hx ↦ ?_⟩
  · convert h.submatrix (fun _ _ h' ↦ (Prod.mk.inj h').2 :
      Function.Injective fun α : Fin d ↦ (i, α)) using 1; ext α β; simp
  · obtain ⟨⟨i₀, α₀⟩, hx₀⟩ := Function.ne_iff.mp hx; rw [dotProduct_blockDiagGrid_mulVec]
    exact Finset.sum_pos' (fun i _ ↦ (h i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, (h i₀).dotProduct_mulVec_pos fun h0 ↦ hx₀ (congrFun h0 α₀)⟩

/-- Spectral norm bound `‖blockCirculant n f‖ ≤ M` when `‖f (fourierGridPoint n i)‖ ≤ M` for all
`i : Fin n` (`0 ≤ M`). -/
theorem opNorm_blockCirculant_le (n : ℕ) [NeZero n] {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hf : ∀ i : Fin n, ‖f (fourierGridPoint n i)‖ ≤ M) (hM : 0 ≤ M) :
    ‖blockCirculant n f‖ ≤ M := by
  let u : unitary (Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ) :=
    ⟨unitaryDFT1D n ⊗ₖ 1, mem_unitaryGroup_iff.mpr
      (unitaryDFT1D_kronecker_one_mul_conjTranspose n d)⟩
  have hBC : blockCirculant n f =
      (u : Matrix _ _ ℂ) * blockDiagGrid n f * ((star u : unitary _) : Matrix _ _ ℂ) := by
    rw [Unitary.coe_star]; simp only [blockCirculant_def, u, star_eq_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one]
  rw [hBC, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  exact opNorm_blockDiagGrid_le n hf hM

end BlockCirculant

/-! ### Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 × Fin 2`: a continuous Hermitian symbol generating non-diagonal
strictly positive-definite `blockToeplitz 2 f` and `blockCirculant 2 f`. -/
theorem exists_nontrivial_posDef_blockToeplitz_fin_two :
    ∃ f : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (blockToeplitz 2 f).PosDef ∧ (blockCirculant 2 f).PosDef ∧
      blockToeplitz 2 f ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) ≠ 0 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • 1
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
    Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • (if k = 0 then A₀ else A₁)
  have hf_eq : ∀ θ : ℝ, f θ = ((3 + 2 * Real.cos θ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro θ
    have hexp_sum : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) +
        Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) = (2 * Real.cos θ : ℂ) := by
      have hconj : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) =
          (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, Int.cast_one]; ring
      rw [hconj, show Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring]
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, two_mul]
    have hsum : f θ = Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) • A₁ + A₀ +
        Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) • A₁ := by
      dsimp only [f]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; simp [add_assoc]
    rw [hsum]; ext α β; by_cases hαβ : α = β
    · subst hαβ; simp only [A₀, A₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_ofNat,
        Complex.ofReal_mul]; linear_combination hexp_sum
    · simp [A₀, A₁, hαβ]
  refine ⟨f, ?_, ?_, ?_⟩
  · have hf_cont : Continuous f := by
      rw [funext hf_eq]
      exact (by fun_prop : Continuous fun θ : ℝ ↦ ((3 + 2 * Real.cos θ : ℝ) : ℂ)).smul
        continuous_const
    have hpsd : ∀ θ : ℝ, (f θ).PosSemidef := fun θ ↦ by
      rw [hf_eq θ]; exact PosSemidef.one.smul (RCLike.nonneg_iff.mpr
        ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re]; linarith [Real.neg_one_le_cos θ],
         by simp⟩)
    have hpd₀ : (f 0).PosDef := by
      rw [hf_eq 0, Real.cos_zero]; exact PosDef.one.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
    exact posDef_blockToeplitz 2 hf_cont hpsd
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpd₀⟩
  · rw [posDef_blockCirculant_iff]; intro i; rw [hf_eq]
    exact PosDef.one.smul (RCLike.pos_iff.mpr
      ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re]
          linarith [Real.neg_one_le_cos (fourierGridPoint 2 i)], by simp⟩)
  · dsimp only [f]; rw [blockToeplitz_apply, symbolFourierCoeff_trigPoly]; simp [A₁]


end Witnesses

end Papers.arxiv_2101_06434
