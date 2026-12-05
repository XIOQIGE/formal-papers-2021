module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import «Papers».arxiv_2102_10393.«TProduct»

/-!
# Tensor Spectral Norm and Tensor Nuclear Norm

Formalization of Section 2.4 of Bentbib, El Hachimi, Jbilou, and Ratnani (`arXiv:2102.10393`):

- **Tensor spectral norm & tensor nuclear norm (`\eqref{eq 26}`)**:
  `tensorSpectralNorm A := ‖bcirc A‖` and
  `tensorNuclearNorm A := n₃⁻¹ * Matrix.nuclearNorm (bcirc A)`, together with Frobenius
  inner-product identities on `bcirc`, orthogonal invariance under the t-product, Fourier-domain
  block-diagonal characterizations (`tensorSpectralNorm_eq_bdiag_dft`,
  `tensorNuclearNorm_eq_bdiag_dft`), first-slice T-SVD formula
  (`tensorNuclearNorm_eq_sum_tsvd_first_slice`), and Hölder trace duality
  `tensorNuclearNorm A = sSup {tensorInner A B | tensorSpectralNorm B ≤ 1}`.
  (Theorem 2 `\label{theo 12}` on the convex envelope of average rank is formalized in
  `Papers/arxiv-2102.10393/ConvexEnvelope.lean`.)

## Main declarations

- `tensorSpectralNorm`, `tensorNuclearNorm`, `frobeniusBilin_bcirc`,
  `abs_tensorInner_le_spectralNorm_mul_nuclearNorm`, `exists_dual_polar_tensor`,
  `tensorNuclearNorm_eq_sSup_inner`, `tensorSpectralNorm_eq_bdiag_dft`,
  `tensorNuclearNorm_eq_sum_tsvd_first_slice`, `tensorNuclearNorm_eq_bdiag_dft`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Section 2.4):

- Section 2.4 (`\eqref{eq 26}`): `tensorSpectralNorm`, `tensorNuclearNorm`,
  `abs_tensorInner_le_spectralNorm_mul_nuclearNorm`, `exists_dual_polar_tensor`,
  `tensorNuclearNorm_eq_sSup_inner`, `tensorSpectralNorm_eq_bdiag_dft`,
  `tensorNuclearNorm_eq_sum_tsvd_first_slice`, `tensorNuclearNorm_eq_bdiag_dft`.
  (Theorem 2 `\label{theo 12}` is proved in `Papers/arxiv-2102.10393/ConvexEnvelope.lean`.)

## Formalization Notes

None in this module (see `Papers/arxiv-2102.10393/TSVT.lean` for Theorem 3 / `\label{theo 8}`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexConjugate Kronecker RealInnerProductSpace

/-! ### 1. Tensor Spectral Norm and Tensor Nuclear Norm (`\eqref{eq 26}`) -/

section TensorNuclearNorm

variable {n₁ n₂ n₃ : ℕ}

/-- **Tensor spectral norm (Section 2.4, `\label{sec 2}`)**:
`‖A‖ = ‖bcirc(A)‖`, the spectral (`L²` operator) norm of the block-circulant matrix `bcirc A`. -/
noncomputable def tensorSpectralNorm (A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖bcirc A‖

/-- **Tensor nuclear norm (Section 2.4, `\eqref{eq 26}`)**:
`‖A‖_* = n₃⁻¹ ‖bcirc(A)‖_*`. -/
noncomputable def tensorNuclearNorm (A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  (n₃ : ℝ)⁻¹ * Matrix.nuclearNorm (bcirc A)

/-- Nonnegativity of `tensorSpectralNorm`. -/
theorem tensorSpectralNorm_nonneg (A : Tensor3 n₁ n₂ n₃ ℝ) : 0 ≤ tensorSpectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg (bcirc A)

/-- `tensorSpectralNorm 0 = 0`. -/
@[simp, grind =]
theorem tensorSpectralNorm_zero : tensorSpectralNorm (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hb0 : bcirc (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp [tensorSpectralNorm, hb0]

/-- Homogeneity of `tensorSpectralNorm`. -/
@[simp, grind =]
theorem tensorSpectralNorm_smul (c : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorSpectralNorm (c • A) = |c| * tensorSpectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  have hbs : bcirc (c • A) = c • bcirc A := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp [tensorSpectralNorm, hbs, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `tensorSpectralNorm`. -/
theorem tensorSpectralNorm_add_le (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorSpectralNorm (A + B) ≤ tensorSpectralNorm A + tensorSpectralNorm B := by
  open scoped Matrix.Norms.L2Operator in
  have hba : bcirc (A + B) = bcirc A + bcirc B := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp only [tensorSpectralNorm, hba]
  exact norm_add_le (bcirc A) (bcirc B)

/-- Nonnegativity of `tensorNuclearNorm`. -/
theorem tensorNuclearNorm_nonneg (A : Tensor3 n₁ n₂ n₃ ℝ) :
    0 ≤ tensorNuclearNorm A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n₃)) (Matrix.nuclearNorm_nonneg (bcirc A))

/-- `tensorNuclearNorm 0 = 0`. -/
@[simp, grind =]
theorem tensorNuclearNorm_zero :
    tensorNuclearNorm (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 := by
  have hb0 : bcirc (0 : Tensor3 n₁ n₂ n₃ ℝ) = 0 := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp [tensorNuclearNorm, hb0]

/-- `tensorNuclearNorm A = 0 ↔ A = 0`. -/
@[simp]
theorem tensorNuclearNorm_eq_zero_iff [NeZero n₃] {A : Tensor3 n₁ n₂ n₃ ℝ} :
    tensorNuclearNorm A = 0 ↔ A = 0 := by
  have hinv_ne : ((n₃ : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n₃))
  simp only [tensorNuclearNorm, mul_eq_zero, hinv_ne, false_or, Matrix.nuclearNorm_eq_zero_iff]
  refine ⟨fun hb ↦ ?_, fun h0 ↦ by subst h0; ext ⟨k, i⟩ ⟨s, j⟩; simp⟩
  ext k i j
  have h0 := congrFun (congrFun hb (k, i)) (0, j)
  simpa using h0

/-- Homogeneity of `tensorNuclearNorm`. -/
@[simp, grind =]
theorem tensorNuclearNorm_smul (c : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm (c • A) = |c| * tensorNuclearNorm A := by
  have hbs : bcirc (c • A) = c • bcirc A := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp only [tensorNuclearNorm, hbs, Matrix.nuclearNorm_smul]
  ring

/-- Subadditivity of `tensorNuclearNorm`. -/
theorem tensorNuclearNorm_add_le (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm (A + B) ≤ tensorNuclearNorm A + tensorNuclearNorm B := by
  have hba : bcirc (A + B) = bcirc A + bcirc B := by ext ⟨k, i⟩ ⟨s, j⟩; simp
  simp only [tensorNuclearNorm, hba]
  calc (n₃ : ℝ)⁻¹ * Matrix.nuclearNorm (bcirc A + bcirc B)
      ≤ (n₃ : ℝ)⁻¹ * (Matrix.nuclearNorm (bcirc A) + Matrix.nuclearNorm (bcirc B)) :=
        mul_le_mul_of_nonneg_left (Matrix.nuclearNorm_add_le _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg n₃))
    _ = (n₃ : ℝ)⁻¹ * Matrix.nuclearNorm (bcirc A) +
          (n₃ : ℝ)⁻¹ * Matrix.nuclearNorm (bcirc B) := by ring

/-- Convexity of `tensorNuclearNorm` on `Tensor3 n₁ n₂ n₃ ℝ`. -/
theorem convexOn_tensorNuclearNorm :
    ConvexOn ℝ (Set.univ : Set (Tensor3 n₁ n₂ n₃ ℝ)) tensorNuclearNorm := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc tensorNuclearNorm (a • A + b • B)
      ≤ tensorNuclearNorm (a • A) + tensorNuclearNorm (b • B) := tensorNuclearNorm_add_le _ _
    _ = a * tensorNuclearNorm A + b * tensorNuclearNorm B := by
        rw [tensorNuclearNorm_smul, tensorNuclearNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Exact Frobenius pairing relation on block-circulant matrices:
`Matrix.frobeniusBilin (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) (bcirc A) (bcirc B)` equals
`n₃ * tensorInner A B`. -/
theorem frobeniusBilin_bcirc [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    Matrix.frobeniusBilin (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) (bcirc A) (bcirc B) =
      (n₃ : ℝ) * tensorInner A B := by
  simp only [Matrix.frobeniusBilin_apply, Fintype.sum_prod_type, bcirc_apply]
  have hswap :
      (∑ r : Fin n₃, ∑ i : Fin n₁, ∑ s : Fin n₃, ∑ j : Fin n₂,
        A (r - s) i j * B (r - s) i j) =
      ∑ s : Fin n₃, ∑ r : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        A (r - s) i j * B (r - s) i j := by
    calc (∑ r : Fin n₃, ∑ i : Fin n₁, ∑ s : Fin n₃, ∑ j : Fin n₂,
            A (r - s) i j * B (r - s) i j)
        = ∑ r : Fin n₃, ∑ s : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
            A (r - s) i j * B (r - s) i j :=
          Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₃)) = Finset.univ) fun _ _ ↦
            Finset.sum_comm
      _ = ∑ s : Fin n₃, ∑ r : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
            A (r - s) i j * B (r - s) i j := Finset.sum_comm
  have hcol (s : Fin n₃) :
      ∑ r : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, A (r - s) i j * B (r - s) i j =
        tensorInner A B :=
    (Fintype.sum_equiv (Equiv.subRight s) _ _ fun _ ↦ rfl).trans (tensorInner_apply A B).symm
  rw [hswap]
  simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Trace inner-product relation:
`tensorInner A B = n₃⁻¹ * ((bcirc B)ᵀ * bcirc A).trace`. -/
theorem tensorInner_eq_bcirc [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A B = (n₃ : ℝ)⁻¹ * ((bcirc B)ᵀ * bcirc A).trace := by
  have hnne : (n₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_bcirc,
    tensorInner_comm B A, inv_mul_cancel_left₀ hnne]

/-- Squared Frobenius norm via `bcirc`:
`tensorFrobNorm A ^ 2 = n₃⁻¹ * Matrix.frobeniusBilin ... (bcirc A) (bcirc A)`. -/
theorem tensorFrobNorm_sq_eq_bcirc [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm A ^ 2 =
      (n₃ : ℝ)⁻¹ *
        Matrix.frobeniusBilin (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) (bcirc A) (bcirc A) := by
  rw [tensorFrobNorm_sq_eq_tensorInner, tensorInner_eq_bcirc,
    Matrix.frobeniusBilin_eq_trace_transpose_mul]

/-- Left t-product by an orthogonal tensor preserves `tensorNuclearNorm`. -/
theorem tensorNuclearNorm_tprod_left_orthogonal [NeZero n₃]
    {U : Tensor3 n₁ n₁ n₃ ℝ} (hU : IsOrthogonalTensor U) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm (tprod U A) = tensorNuclearNorm A := by
  have hUtU : (bcirc U)ᵀ * bcirc U = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hU.2, bcirc_tensorEye]
  simp only [tensorNuclearNorm, bcirc_tprod,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hUtU]

/-- Right t-product by the transpose of an orthogonal tensor preserves `tensorNuclearNorm`. -/
theorem tensorNuclearNorm_tprod_right_transpose_orthogonal [NeZero n₃]
    {V : Tensor3 n₂ n₂ n₃ ℝ} (hV : IsOrthogonalTensor V) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm (tprod A (tensorTranspose V)) = tensorNuclearNorm A := by
  have hVtV : (bcirc V)ᵀ * bcirc V = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hV.2, bcirc_tensorEye]
  simp only [tensorNuclearNorm, bcirc_tprod, bcirc_tensorTranspose,
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVtV]

/-- **Hölder tensor inner-product bound (`\eqref{eq 26}`)**:
`|⟨A, B⟩| ≤ ‖B‖ * ‖A‖_*`. -/
theorem abs_tensorInner_le_spectralNorm_mul_nuclearNorm [NeZero n₃]
    (B A : Tensor3 n₁ n₂ n₃ ℝ) :
    |tensorInner A B| ≤ tensorSpectralNorm B * tensorNuclearNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [tensorInner_eq_bcirc, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n₃)),
    tensorSpectralNorm, tensorNuclearNorm]
  calc (n₃ : ℝ)⁻¹ * |((bcirc B)ᵀ * bcirc A).trace|
      ≤ (n₃ : ℝ)⁻¹ * (‖bcirc B‖ * Matrix.nuclearNorm (bcirc A)) :=
        mul_le_mul_of_nonneg_left
          (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (bcirc B) (bcirc A))
          (inv_nonneg.mpr (Nat.cast_nonneg n₃))
    _ = ‖bcirc B‖ * ((n₃ : ℝ)⁻¹ * Matrix.nuclearNorm (bcirc A)) := by ring

/-- Rectangular f-diagonal unit tensor `I_{p,q} ∈ ℝ^{p × q × n₃}` with `1` on `(0, d, d)` for
`d < min p q` and `0` elsewhere. -/
def rectEye (p q n₃ : ℕ) [NeZero n₃] : Tensor3 p q n₃ ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if k = 0 ∧ (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0

/-- Preservation of `∑ a, ‖(U *ᵥ v) a‖ ^ 2` by any isometric complex matrix `Uᴴ * U = 1`. -/
private lemma sum_norm_sq_mulVec_of_conjTranspose_mul_self
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {U : Matrix α β ℂ} (hU : Uᴴ * U = 1) (v : β → ℂ) :
    ∑ a : α, ‖(U *ᵥ v) a‖ ^ 2 = ∑ b : β, ‖v b‖ ^ 2 := by
  have hdot : (∑ a : α, star (U *ᵥ v) a * (U *ᵥ v) a) = ∑ b : β, star (v b) * v b := by
    change star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have hre_z (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    have hc : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
    have hre_c := congrArg Complex.re hc
    rw [Complex.ofReal_re, ← Complex.sq_norm] at hre_c
    exact hre_c.symm
  have hre := congrArg Complex.re hdot
  simp only [Complex.re_sum, Pi.star_apply, hre_z] at hre
  exact hre

/-- For any real vector `w : Fin n₃ × Fin q → ℝ` and unitary `UF = dftMatrix n₃ ⊗ₖ I_q`,
`∑ a, ‖(UF *ᵥ w) a‖² = w ⬝ᵥ w`. -/
private lemma dftKron_norm_sq [NeZero n₃] (q : ℕ) (w : Fin n₃ × Fin q → ℝ) :
    let UF : Matrix (Fin n₃ × Fin q) (Fin n₃ × Fin q) ℂ :=
      Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
    ∑ a : Fin n₃ × Fin q, ‖(UF *ᵥ fun b ↦ (w b : ℂ)) a‖ ^ 2 = w ⬝ᵥ w := by
  intro UF
  have hUF1 : UFᴴ * UF = 1 := by
    dsimp only [UF]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  rw [sum_norm_sq_mulVec_of_conjTranspose_mul_self hUF1]
  simp [dotProduct, Complex.norm_real, Real.norm_eq_abs, sq]

/-- Reindexing helper: summing a nonnegative function over `i < min p q` inside `Fin p` is at
most its sum over `Fin q`. -/
private lemma sum_lt_min_le_sum_right {p q : ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ i : Fin p, if (i : ℕ) < min p q then f i.1 else 0) ≤ ∑ j : Fin q, f j.1 := by
  have h1 : (∑ i : Fin p, if (i : ℕ) < min p q then f i.1 else 0) =
      ∑ d : Fin (min p q), f d.1 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (min p q)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min p q) → ℕ) h))
      (fun d _ ↦ ⟨⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∑ d : Fin (min p q), f d.1) =
      ∑ j : Fin q, if (j : ℕ) < min p q then f j.1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun d _ ↦ (⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩ : Fin q))
      (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (min p q)))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
  rw [h1, h2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hf j.1

/-- Spectral norm bound `‖bcirc D‖ ≤ B` for any rectangular f-diagonal `D : Tensor3 p q n₃ ℝ`
whose Fourier slices satisfy `0 ≤ (tensorDFT D k i j).re ≤ B` and `(tensorDFT D k i j).im = 0`. -/
theorem l2_opNorm_bcirc_fDiagonal_le [NeZero n₃]
    {p q : ℕ} {D : Tensor3 p q n₃ ℝ} (hdiag : IsFDiagonal D) {B : ℝ} (hB : 0 ≤ B)
    (hnonneg : ∀ (k : Fin n₃) (i : Fin p) (j : Fin q),
      0 ≤ (tensorDFT D k i j).re ∧ (tensorDFT D k i j).im = 0)
    (hle : ∀ (k : Fin n₃) (i : Fin p) (j : Fin q),
      (tensorDFT D k i j).re ≤ B) :
    open scoped Matrix.Norms.L2Operator in ‖bcirc D‖ ≤ B := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  let UF₁ : Matrix (Fin n₃ × Fin p) (Fin n₃ × Fin p) ℂ :=
    Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)
  let UF₂ : Matrix (Fin n₃ × Fin q) (Fin n₃ × Fin q) ℂ :=
    Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  have hUF₁_1 : UF₁ᴴ * UF₁ = 1 := by
    dsimp only [UF₁]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hUF₁_2 : (UF₁ᴴ)ᴴ * UF₁ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hUF₁_1
  have hUF₂_1 : UF₂ᴴ * UF₂ = 1 := by
    dsimp only [UF₂]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hD_conj : (bcirc D).map Complex.ofReal = UF₁ᴴ * bdiag (tensorDFT D) * UF₂ := by
    calc (bcirc D).map Complex.ofReal
        = (UF₁ᴴ * UF₁) * (bcirc D).map Complex.ofReal * (UF₂ᴴ * UF₂) := by
            rw [hUF₁_1, hUF₂_1, Matrix.one_mul, Matrix.mul_one]
      _ = UF₁ᴴ * (UF₁ * (bcirc D).map Complex.ofReal * UF₂ᴴ) * UF₂ := by
            simp only [Matrix.mul_assoc]
      _ = UF₁ᴴ * bdiag (tensorDFT D) * UF₂ := by
            dsimp only [UF₁, UF₂]
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
            rw [bcirc_unitary_dft_diagonalize]
  let w : Fin n₃ × Fin q → ℝ := x.ofLp
  let wc : Fin n₃ × Fin q → ℂ := fun b ↦ (w b : ℂ)
  let y : Fin n₃ × Fin q → ℂ := UF₂ *ᵥ wc
  let z : Fin n₃ × Fin p → ℂ := bdiag (tensorDFT D) *ᵥ y
  have hz_eq : ((bcirc D).map Complex.ofReal) *ᵥ wc = UF₁ᴴ *ᵥ z := by
    dsimp only [z, y]
    rw [hD_conj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hlhs_sq : ‖(Matrix.toEuclideanLin (bcirc D)) x‖ ^ 2 = ∑ a : Fin n₃ × Fin p, ‖z a‖ ^ 2 := by
    have hnorm_w : ‖(Matrix.toEuclideanLin (bcirc D)) x‖ ^ 2 =
        ∑ a : Fin n₃ × Fin p, ‖(((bcirc D).map Complex.ofReal) *ᵥ wc) a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      change (∑ a : Fin n₃ × Fin p, (bcirc D *ᵥ x.ofLp) a * (bcirc D *ᵥ x.ofLp) a) =
        ∑ a : Fin n₃ × Fin p, ‖(((bcirc D).map Complex.ofReal) *ᵥ wc) a‖ ^ 2
      simp only [w, wc, Matrix.mulVec, dotProduct, Matrix.map_apply,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq,
        abs_mul_abs_self]
    rw [hnorm_w, hz_eq, sum_norm_sq_mulVec_of_conjTranspose_mul_self hUF₁_2 z]
  have hx_sq : ‖x‖ ^ 2 = w ⬝ᵥ w := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, w]
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg x))
  change ‖(Matrix.toEuclideanLin (bcirc D)) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2
  rw [mul_pow, hlhs_sq, hx_sq, ← dftKron_norm_sq q w]
  change ∑ a : Fin n₃ × Fin p, ‖z a‖ ^ 2 ≤ B ^ 2 * ∑ a : Fin n₃ × Fin q, ‖y a‖ ^ 2
  rw [Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrow_le (i : Fin p) :
      ‖z (k, i)‖ ^ 2 ≤
        if hlt : (i : ℕ) < min p q then
          B ^ 2 * ‖y (k, ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩)‖ ^ 2
        else 0 := by
    split_ifs with hlt
    · let j₀ : Fin q := ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
      have hz_val : z (k, i) = tensorDFT D k i j₀ * y (k, j₀) := by
        simp only [z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bdiag_apply]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single j₀]
          · intro j _ hj0
            have h0 : tensorDFT D k i j = 0 := by
              simp only [tensorDFT_apply]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp [hdiag r i j (fun h ↦ hj0 (Fin.ext h.symm))]
            simp only [h0, zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
        · intro s _ hsk; simp [Ne.symm hsk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hd_re : 0 ≤ (tensorDFT D k i j₀).re ∧ (tensorDFT D k i j₀).re ≤ B :=
        ⟨(hnonneg k i j₀).1, hle k i j₀⟩
      have hnorm_d : ‖tensorDFT D k i j₀‖ = (tensorDFT D k i j₀).re := by
        have hc : tensorDFT D k i j₀ = ((tensorDFT D k i j₀).re : ℂ) :=
          Complex.ext rfl (hnonneg k i j₀).2
        conv_lhs => rw [hc]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd_re.1]
      rw [hz_val, norm_mul, mul_pow, hnorm_d]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_re.1 hd_re.2 2) (sq_nonneg _)
    · have hz0 : z (k, i) = 0 := by
        simp only [z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bdiag_apply]
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hsk
        · have h0 : tensorDFT D k i j = 0 := by
            simp only [tensorDFT_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp [hdiag r i j (fun h ↦ hlt (lt_min i.2 (h ▸ j.2)))]
          simp only [h0, zero_mul]
        · simp
      rw [hz0]; simp
  refine (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans ?_
  have h1 :
      (∑ i : Fin p,
        if hlt : (i : ℕ) < min p q then
          B ^ 2 * ‖y (k, ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩)‖ ^ 2
        else 0) =
      ∑ i : Fin p,
        if (i : ℕ) < min p q then
          (if hm : (i : ℕ) < q then B ^ 2 * ‖y (k, ⟨i.1, hm⟩)‖ ^ 2 else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hlt hm
    · rfl
    · exact absurd (lt_of_lt_of_le hlt (min_le_right _ _)) hm
    · rfl
  have h2 :
      (∑ j : Fin q, if hm : (j : ℕ) < q then B ^ 2 * ‖y (k, ⟨j.1, hm⟩)‖ ^ 2 else 0) =
      ∑ j : Fin q, B ^ 2 * ‖y (k, j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  rw [h1, ← h2]
  exact sum_lt_min_le_sum_right (p := p) (q := q)
    (fun m ↦ if hm : m < q then B ^ 2 * ‖y (k, ⟨m, hm⟩)‖ ^ 2 else 0)
    (fun m ↦ by split_ifs <;> positivity)

/-- Operator-norm submultiplicativity for `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    open scoped Matrix.Norms.L2Operator in ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  have hcomp : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A * B) =
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).comp
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B) := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Real inverse tube DFT `realIDFT XHat r = Re(tensorIDFT XHat r)`. -/
noncomputable def realIDFT [NeZero n₃] {a b : ℕ} (XHat : Tensor3 a b n₃ ℂ) :
    Tensor3 a b n₃ ℝ :=
  fun r ↦ (tensorIDFT XHat r).map Complex.re

/-- For any conjugate-symmetric Fourier tensor `XHat`, `tensorDFT (realIDFT XHat) = XHat`. -/
theorem tensorDFT_realIDFT_of_conj_symm [NeZero n₃] {a b : ℕ}
    (XHat : Tensor3 a b n₃ ℂ)
    (hsym : ∀ k : Fin n₃, (XHat k).map star = XHat (-k)) :
    tensorDFT (realIDFT XHat) = XHat := by
  ext k i j
  obtain ⟨v, hv_dft, _⟩ := exists_real_circulant_of_conj_symm (fun s ↦ XHat s i j) fun s ↦
    congrFun (congrFun (hsym s) i) j
  have hv_eq (r : Fin n₃) : realIDFT XHat r i j = v r := by
    have hmul := congrArg (unnormDftInv n₃ *ᵥ ·) hv_dft
    rw [Matrix.mulVec_mulVec, unnormDftInv_mul_self, Matrix.one_mulVec] at hmul
    have hr := congrArg Complex.re (congrFun hmul r)
    simpa [realIDFT, tensorIDFT_apply, Matrix.mulVec, dotProduct] using hr.symm
  have h1 := congrFun hv_dft k
  simp only [tensorDFT_apply, hv_eq, Matrix.mulVec, dotProduct] at h1 ⊢
  exact h1

/-- Exact nuclear norm of any rectangular f-diagonal tensor `D : Tensor3 p q n₃ ℝ` whose Fourier
diagonal is real and nonnegative (`Matrix.nuclearNorm (bcirc D) = n₃ * tensorInner E D`), and
`tensorSpectralNorm (rectEye p q n₃) ≤ 1`. -/
theorem nuclearNorm_bcirc_fDiagonal [NeZero n₃]
    {p q : ℕ} {D : Tensor3 p q n₃ ℝ} (hdiag : IsFDiagonal D)
    (hnonneg : ∀ (k : Fin n₃) (d : Fin (min p q)),
      0 ≤ (tensorDFT D k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT D k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0) :
    tensorSpectralNorm (rectEye p q n₃) ≤ 1 ∧
      Matrix.nuclearNorm (bcirc D) = (n₃ : ℝ) * tensorInner (rectEye p q n₃) D := by
  open scoped Matrix.Norms.L2Operator in
  let E := rectEye p q n₃
  have hE_diag : IsFDiagonal E := fun r i j hij ↦ by
    simp only [E, rectEye, Matrix.of_apply]
    split_ifs with h
    · exact absurd h.2 hij
    · rfl
  have hE_dft : ∀ (k : Fin n₃) (i : Fin p) (j : Fin q),
      tensorDFT E k i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    intro k i j
    simp only [tensorDFT_apply, E, rectEye, Matrix.of_apply]
    rw [Finset.sum_eq_single 0]
    · simp only [unnormDftMatrix_apply, true_and]; split_ifs <;> simp
    · intro r _ hr; simp [hr]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hE_spec : tensorSpectralNorm E ≤ 1 :=
    l2_opNorm_bcirc_fDiagonal_le hE_diag zero_le_one
      (fun k i j ↦ by rw [hE_dft]; split_ifs <;> simp)
      (fun k i j ↦ by rw [hE_dft]; split_ifs <;> norm_num)
  have hlower : (n₃ : ℝ) * tensorInner E D ≤ Matrix.nuclearNorm (bcirc D) := by
    have htr : (n₃ : ℝ) * tensorInner E D = ((bcirc E)ᵀ * bcirc D).trace := by
      rw [tensorInner_comm, tensorInner_eq_bcirc,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
    rw [htr]
    exact (le_abs_self _).trans
      ((Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (bcirc E) (bcirc D)).trans
        (mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg (bcirc D)) hE_spec))
  let DHat₁ : Tensor3 p (min p q) n₃ ℂ := fun k ↦ Matrix.of fun i d ↦
    if (i : ℕ) = (d : ℕ) then
      ((Real.sqrt (tensorDFT D k i ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re : ℝ) : ℂ)
    else 0
  let DHat₂ : Tensor3 q (min p q) n₃ ℂ := fun k ↦ Matrix.of fun j d ↦
    if (j : ℕ) = (d : ℕ) then
      ((Real.sqrt (tensorDFT D k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩ j).re : ℝ) : ℂ)
    else 0
  have hsymD := (tensorDFT_conj_symm D).2
  have hre_sym (k : Fin n₃) (i : Fin p) (j : Fin q) :
      (tensorDFT D (-k) i j).re = (tensorDFT D k i j).re := by
    have h1 := congrFun (congrFun (hsymD k) i) j
    simp only [Matrix.map_apply, RCLike.star_def] at h1
    rw [← h1, Complex.conj_re]
  have hsym₁ : ∀ k : Fin n₃, (DHat₁ k).map star = DHat₁ (-k) := by
    intro k; ext i d
    simp only [Matrix.map_apply, DHat₁, Matrix.of_apply]
    split_ifs with h
    · simp only [RCLike.star_def, Complex.conj_ofReal, hre_sym]
    · simp
  have hsym₂ : ∀ k : Fin n₃, (DHat₂ k).map star = DHat₂ (-k) := by
    intro k; ext j d
    simp only [Matrix.map_apply, DHat₂, Matrix.of_apply]
    split_ifs with h
    · simp only [RCLike.star_def, Complex.conj_ofReal, hre_sym]
    · simp
  let D₁ := realIDFT DHat₁
  let D₂ := realIDFT DHat₂
  have hD₁_dft : tensorDFT D₁ = DHat₁ := tensorDFT_realIDFT_of_conj_symm DHat₁ hsym₁
  have hD₂_dft : tensorDFT D₂ = DHat₂ := tensorDFT_realIDFT_of_conj_symm DHat₂ hsym₂
  have hD_prod : D = tprod D₁ (tensorTranspose D₂) := by
    rw [tprod_eq_iff_bdiag_dft]
    ext ⟨k, i⟩ ⟨s, j⟩
    simp only [bdiag_apply]
    split_ifs with hks
    · subst hks
      rw [bdiag_mul_bdiag, bdiag_apply]
      simp only [↓reduceIte, tensorDFT_tensorTranspose,
        hD₁_dft, hD₂_dft, Matrix.mul_apply, Matrix.conjTranspose_apply, DHat₁, DHat₂,
        Matrix.of_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hlt : (i : ℕ) < min p q := lt_min i.2 (hij ▸ j.2)
        let d₀ : Fin (min p q) := ⟨i.1, hlt⟩
        rw [Finset.sum_eq_single d₀]
        · have hj_eq : (⟨d₀.1, lt_of_lt_of_le d₀.2 (min_le_right _ _)⟩ : Fin q) = j := Fin.ext hij
          have hi_eq : (⟨d₀.1, lt_of_lt_of_le d₀.2 (min_le_left _ _)⟩ : Fin p) = i := Fin.ext rfl
          have hre_ge := (hnonneg k d₀).1
          have him_eq := (hnonneg k d₀).2
          rw [hi_eq, hj_eq] at hre_ge him_eq
          simp only [d₀, hj_eq, hi_eq, hij.symm, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt hre_ge]
          exact Complex.ext rfl him_eq
        · intro d _ hd0
          simp [show (i : ℕ) ≠ (d : ℕ) from fun h ↦ hd0 (Fin.ext h.symm)]
        · intro hd; exact absurd (Finset.mem_univ d₀) hd
      · have hD0 : tensorDFT D k i j = 0 := by
          simp only [tensorDFT_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by simp [hdiag r i j hij]
        rw [hD0]
        symm
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases hid : (i : ℕ) = (d : ℕ)
        · simp [hid, show (j : ℕ) ≠ (d : ℕ) from fun h ↦ hij (hid.trans h.symm)]
        · simp [hid]
    · rw [bdiag_mul_bdiag, bdiag_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hks).symm
  have hupper : Matrix.nuclearNorm (bcirc D) ≤ (n₃ : ℝ) * tensorInner E D := by
    have hbD : bcirc D₁ * (bcirc D₂)ᵀ = bcirc D := by
      rw [← bcirc_tensorTranspose, ← bcirc_tprod, ← hD_prod]
    have hbm := Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hbD
    have hdiag_sum (k : Fin n₃) :
        (∑ i : Fin p, ∑ j : Fin q,
          (starRingEnd ℂ) (if (i : ℕ) = (j : ℕ) then 1 else 0) * tensorDFT D k i j) =
        ∑ d : Fin (min p q),
          tensorDFT D k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
            ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩ := by
      have hrow (i : Fin p) :
          (∑ j : Fin q,
            (starRingEnd ℂ) (if (i : ℕ) = (j : ℕ) then 1 else 0) * tensorDFT D k i j) =
          if hlt : (i : ℕ) < min p q then
            tensorDFT D k i ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
          else 0 := by
        split_ifs with hlt
        · let j₀ : Fin q := ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
          rw [Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro j _ hj0; simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj0 (Fin.ext h.symm)]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
        · exact Finset.sum_eq_zero fun j _ ↦ by
            simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hlt (lt_min i.2 (h ▸ j.2))]
      simp_rw [hrow]
      rw [Finset.sum_dite]
      simp only [Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij
        (fun x _ ↦ (⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩ : Fin (min p q)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (min p q) → ℕ) h)))
        (fun d _ ↦ ⟨⟨⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hfrob_sum : (n₃ : ℝ) * tensorInner E D =
        (n₃ : ℝ) * (tensorFrobNorm D₁ ^ 2 + tensorFrobNorm D₂ ^ 2) / 2 := by
      have h1 : complexTensorInner (tensorDFT D₁) (tensorDFT D₁) =
          complexTensorInner (tensorDFT E) (tensorDFT D) := by
        simp only [complexTensorInner, hD₁_dft, hE_dft, DHat₁, Matrix.of_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdiag_sum k, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        let i₀ : Fin p := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        rw [Finset.sum_eq_single i₀]
        · simp only [i₀, ↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt (hnonneg k d).1]
          exact Complex.ext rfl (hnonneg k d).2.symm
        · intro i _ hi0; simp [show (i : ℕ) ≠ (d : ℕ) from fun h ↦ hi0 (Fin.ext h)]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have h2 : complexTensorInner (tensorDFT D₂) (tensorDFT D₂) =
          complexTensorInner (tensorDFT E) (tensorDFT D) := by
        simp only [complexTensorInner, hD₂_dft, hE_dft, DHat₂, Matrix.of_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdiag_sum k, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        let j₀ : Fin q := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [j₀, ↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt (hnonneg k d).1]
          exact Complex.ext rfl (hnonneg k d).2.symm
        · intro j _ hj0; simp [show (j : ℕ) ≠ (d : ℕ) from fun h ↦ hj0 (Fin.ext h)]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [tensorFrobNorm_sq_eq_tensorInner, tensorFrobNorm_sq_eq_tensorInner,
        tensorDFT_inner E D, tensorDFT_inner D₁ D₁, tensorDFT_inner D₂ D₂, h1, h2]
      ring
    open scoped Matrix.Norms.Frobenius in
    have hbm1 : ‖bcirc D₁‖ ^ 2 = (n₃ : ℝ) * tensorFrobNorm D₁ ^ 2 := by
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq, frobeniusBilin_bcirc,
        tensorFrobNorm_sq_eq_tensorInner]
    open scoped Matrix.Norms.Frobenius in
    have hbm2 : ‖bcirc D₂‖ ^ 2 = (n₃ : ℝ) * tensorFrobNorm D₂ ^ 2 := by
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq, frobeniusBilin_bcirc,
        tensorFrobNorm_sq_eq_tensorInner]
    open scoped Matrix.Norms.Frobenius in
    linarith [hbm, hfrob_sum, hbm1, hbm2]
  exact ⟨hE_spec, le_antisymm hupper hlower⟩

/-- **Dual attainment for `tensorNuclearNorm` (`\eqref{eq 26}`)**:
every `A : Tensor3 n₁ n₂ n₃ ℝ` admits `B : Tensor3 n₁ n₂ n₃ ℝ` with `tensorSpectralNorm B ≤ 1` and
`tensorInner A B = tensorNuclearNorm A`. -/
theorem exists_dual_polar_tensor [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    ∃ B : Tensor3 n₁ n₂ n₃ ℝ,
      tensorSpectralNorm B ≤ 1 ∧ tensorInner A B = tensorNuclearNorm A := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨U, S, V, hU, hV, hdiag, hnonneg, _, hA⟩ := exists_tsvd A
  obtain ⟨hE_spec, hnn_S⟩ := nuclearNorm_bcirc_fDiagonal hdiag hnonneg
  let E := rectEye n₁ n₂ n₃
  let B : Tensor3 n₁ n₂ n₃ ℝ := tprod U (tprod E (tensorTranspose V))
  have hUtU : (bcirc U)ᵀ * bcirc U = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hU.2, bcirc_tensorEye]
  have hVtV : (bcirc V)ᵀ * bcirc V = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hV.2, bcirc_tensorEye]
  have hbB : bcirc B = bcirc U * bcirc E * (bcirc V)ᵀ := by
    rw [bcirc_tprod, bcirc_tprod, bcirc_tensorTranspose, Matrix.mul_assoc]
  have hbA : bcirc A = bcirc U * bcirc S * (bcirc V)ᵀ := by
    rw [hA, bcirc_tprod, bcirc_tprod, bcirc_tensorTranspose]
  have htr : ((bcirc B)ᵀ * bcirc A).trace = ((bcirc E)ᵀ * bcirc S).trace := by
    rw [hbB, hbA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (bcirc V * ((bcirc E)ᵀ * (bcirc U)ᵀ) * (bcirc U * bcirc S * (bcirc V)ᵀ)).trace
        = (bcirc V * (bcirc E)ᵀ * ((bcirc U)ᵀ * bcirc U) * bcirc S * (bcirc V)ᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((bcirc V)ᵀ * (bcirc V * ((bcirc E)ᵀ * bcirc S))).trace := by
            rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((bcirc E)ᵀ * bcirc S).trace := by
            rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  have hnn_A : Matrix.nuclearNorm (bcirc A) = Matrix.nuclearNorm (bcirc S) := by
    rw [hbA, Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVtV,
      Matrix.nuclearNorm_mul_left_of_transpose_mul_self hUtU]
  refine ⟨B, ?_, ?_⟩
  · simp only [tensorSpectralNorm, hbB]
    have hI1 : (1 : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₁) ℝ)ᵀ * 1 = 1 := by simp
    have hI2 : (1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ)ᵀ * 1 = 1 := by simp
    have hU_le : ‖bcirc U‖ ≤ 1 := by
      simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hUtU hI1
    have hVt_le : ‖(bcirc V)ᵀ‖ ≤ 1 := by
      have hV_le : ‖bcirc V‖ ≤ 1 := by
        simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hVtV hI2
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (bcirc V)).trans_le hV_le
    calc ‖bcirc U * bcirc E * (bcirc V)ᵀ‖
        ≤ ‖bcirc U * bcirc E‖ * ‖(bcirc V)ᵀ‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖bcirc U‖ * ‖bcirc E‖) * ‖(bcirc V)ᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by
          have : ‖bcirc E‖ ≤ 1 := hE_spec
          gcongr
      _ = 1 := by norm_num
  · rw [tensorInner_eq_bcirc, htr, ← tensorInner_eq_bcirc, tensorInner_comm S E, tensorNuclearNorm,
      hnn_A, hnn_S, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]

/-- `tensorNuclearNorm A` is the greatest inner product `tensorInner A B` over the unit
spectral ball `{B | tensorSpectralNorm B ≤ 1}`. -/
theorem isGreatest_tensorInner_unitBall_nuclearNorm [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    IsGreatest {t : ℝ | ∃ B : Tensor3 n₁ n₂ n₃ ℝ,
      tensorSpectralNorm B ≤ 1 ∧ t = tensorInner A B} (tensorNuclearNorm A) := by
  refine ⟨?_, fun _ ⟨B, hB, ht⟩ ↦ ?_⟩
  · obtain ⟨B, hB, htr⟩ := exists_dual_polar_tensor A
    exact ⟨B, hB, htr.symm⟩
  · rw [ht]
    exact (le_abs_self _).trans
      ((abs_tensorInner_le_spectralNorm_mul_nuclearNorm B A).trans
        (mul_le_of_le_one_left (tensorNuclearNorm_nonneg A) hB))

/-- **Variational dual norm formula (`\eqref{eq 26}`)**:
`‖A‖_* = sup_{‖B‖ ≤ 1} ⟨A, B⟩`. -/
theorem tensorNuclearNorm_eq_sSup_inner [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm A = sSup {t : ℝ | ∃ B : Tensor3 n₁ n₂ n₃ ℝ,
      tensorSpectralNorm B ≤ 1 ∧ t = tensorInner A B} :=
  (isGreatest_tensorInner_unitBall_nuclearNorm A).csSup_eq.symm

/-- Unitary Kronecker factor `dftMatrix n₃ ⊗ₖ I_p` satisfies `UFᴴ * UF = 1`. -/
private lemma dftKron_conjTranspose_mul_self [NeZero n₃] (p : ℕ) :
    let UF : Matrix (Fin n₃ × Fin p) (Fin n₃ × Fin p) ℂ :=
      Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)
    UFᴴ * UF = 1 := by
  dsimp only
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.dftMatrix_conjTranspose_mul_self, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Embedding a real matrix into `ℂ` preserves the `L²` operator norm. -/
private lemma l2_opNorm_map_ofReal {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hnormC_p (u : EuclideanSpace ℂ p) :
      ‖u‖ ^ 2 = ∑ i : p, ((u.ofLp i).re ^ 2 + (u.ofLp i).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hnormC_q (u : EuclideanSpace ℂ q) :
      ‖u‖ ^ 2 = ∑ i : q, ((u.ofLp i).re ^ 2 + (u.ofLp i).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hnormR_p (u : EuclideanSpace ℝ p) : ‖u‖ ^ 2 = ∑ i : p, u.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hnormR_q (u : EuclideanSpace ℝ q) : ‖u‖ ^ 2 = ∑ i : q, u.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
    let x : EuclideanSpace ℝ q := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let y : EuclideanSpace ℝ q := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have hre_i (i : p) :
        ((Matrix.toEuclideanLin (M.map Complex.ofReal) z).ofLp i).re =
          (Matrix.toEuclideanLin M x).ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, x]
    have him_i (i : p) :
        ((Matrix.toEuclideanLin (M.map Complex.ofReal) z).ofLp i).im =
          (Matrix.toEuclideanLin M y).ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, y]
    have hsq_lhs : ‖Matrix.toEuclideanLin (M.map Complex.ofReal) z‖ ^ 2 =
        ‖Matrix.toEuclideanLin M x‖ ^ 2 + ‖Matrix.toEuclideanLin M y‖ ^ 2 := by
      rw [hnormC_p, hnormR_p, hnormR_p, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hre_i, him_i]
    have hsq_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [hnormC_q, hnormR_q, hnormR_q, ← Finset.sum_add_distrib]
    have hx_le : ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ :=
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm x
    have hy_le : ‖Matrix.toEuclideanLin M y‖ ≤ ‖M‖ * ‖y‖ :=
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm y
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg z))
    change ‖Matrix.toEuclideanLin (M.map Complex.ofReal) z‖ ^ 2 ≤ (‖M‖ * ‖z‖) ^ 2
    rw [mul_pow, hsq_lhs, hsq_z, mul_add]
    exact add_le_add
      (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx_le 2)
      (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy_le 2)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M.map Complex.ofReal)) fun x ↦ ?_
    let z : EuclideanSpace ℂ q := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
    have hz_norm : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [EuclideanSpace.norm_sq_eq, z, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hval_norm : ‖Matrix.toEuclideanLin (M.map Complex.ofReal) z‖ =
        ‖Matrix.toEuclideanLin M x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, z, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs, sq_abs])
    change ‖Matrix.toEuclideanLin M x‖ ≤ ‖M.map Complex.ofReal‖ * ‖x‖
    rw [← hval_norm, ← hz_norm]
    exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (M.map Complex.ofReal)).le_opNorm z

/-- Left multiplication by an isometric complex matrix preserves the `L²` operator norm. -/
private lemma l2_opNorm_unitary_mul_left {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    {U : Matrix p p ℂ} (hU : Uᴴ * U = 1) (X : Matrix p q ℂ) :
    open scoped Matrix.Norms.L2Operator in ‖U * X‖ = ‖X‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hvec (z : EuclideanSpace ℂ q) :
      ‖Matrix.toEuclideanLin (U * X) z‖ = ‖Matrix.toEuclideanLin X z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    change ∑ a : p, ‖((U * X) *ᵥ z.ofLp) a‖ ^ 2 = ∑ b : p, ‖(X *ᵥ z.ofLp) b‖ ^ 2
    rw [← Matrix.mulVec_mulVec]
    exact sum_norm_sq_mulVec_of_conjTranspose_mul_self hU _
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun z ↦ ?_
    change ‖Matrix.toEuclideanLin (U * X) z‖ ≤ ‖X‖ * ‖z‖
    rw [hvec]; exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X).le_opNorm z
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U * X)) fun z ↦ ?_
    change ‖Matrix.toEuclideanLin X z‖ ≤ ‖U * X‖ * ‖z‖
    rw [← hvec]
    exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (U * X)).le_opNorm z

/-- **Fourier-domain characterization of tensor spectral norm (`Tensor-completion.tex:348`)**:
`‖A‖ = ‖bdiag(Â)‖`. -/
theorem tensorSpectralNorm_eq_bdiag_dft [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    open scoped Matrix.Norms.L2Operator in
    tensorSpectralNorm A = ‖bdiag (tensorDFT A)‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hdiag : bdiag (tensorDFT A) =
      (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) * (bcirc A).map Complex.ofReal *
        (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact (bcirc_unitary_dft_diagonalize A).symm
  rw [hdiag, ← Matrix.l2_opNorm_conjTranspose _,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    l2_opNorm_unitary_mul_left (dftKron_conjTranspose_mul_self n₂),
    Matrix.l2_opNorm_conjTranspose,
    l2_opNorm_unitary_mul_left (dftKron_conjTranspose_mul_self n₁),
    l2_opNorm_map_ofReal, tensorSpectralNorm]

/-- Reindexing diagonal entries `(i, j)` of a `Fin p × Fin q` table to `d : Fin (min p q)`. -/
private lemma sum_diag_eq_sum_min {p q : ℕ} (g : Fin p → Fin q → ℝ) :
    (∑ i : Fin p, ∑ j : Fin q, if (i : ℕ) = (j : ℕ) then g i j else 0) =
      ∑ d : Fin (min p q),
        g ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
          ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩ := by
  have hrow (i : Fin p) :
      (∑ j : Fin q, if (i : ℕ) = (j : ℕ) then g i j else 0) =
        if hlt : (i : ℕ) < min p q then
          g i ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
        else 0 := by
    split_ifs with hlt
    · let j₀ : Fin q := ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj0; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj0
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (lt_min i.2 (h ▸ j.2)) hlt
  simp_rw [hrow]
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij
    (fun x _ ↦ (⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩ : Fin (min p q)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (min p q) → ℕ) h)))
    (fun d _ ↦ ⟨⟨⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **First-slice T-SVD formula for `tensorNuclearNorm` (`Tensor-completion.tex:364`)**:
for any ordered T-SVD `A = U * S * Vᵀ`, `‖A‖_* = ∑_{d < rank_t(A)} S(0, d, d)`. -/
theorem tensorNuclearNorm_eq_sum_tsvd_first_slice [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃ ℝ} {U : Tensor3 n₁ n₁ n₃ ℝ} {S : Tensor3 n₁ n₂ n₃ ℝ}
    {V : Tensor3 n₂ n₂ n₃ ℝ}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) (hS : IsFDiagonal S)
    (hnonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0)
    (hanti : ∀ k : Fin n₃, Antitone fun d : Fin (min n₁ n₂) ↦
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re)
    (hA : A = tprod (tprod U S) (tensorTranspose V)) :
    tensorNuclearNorm A =
      ∑ d : Fin (tubalRank A),
        S 0 ⟨d.1, lt_of_lt_of_le (lt_of_lt_of_le d.2 (tubalRank_le_min A)) (min_le_left _ _)⟩
          ⟨d.1, lt_of_lt_of_le (lt_of_lt_of_le d.2 (tubalRank_le_min A)) (min_le_right _ _)⟩ := by
  let embL (d : Fin (min n₁ n₂)) : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
  let embR (d : Fin (min n₁ n₂)) : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
  have hnnA : tensorNuclearNorm A = tensorInner (rectEye n₁ n₂ n₃) S := by
    rw [hA, tensorNuclearNorm_tprod_right_transpose_orthogonal hV,
      tensorNuclearNorm_tprod_left_orthogonal hU, tensorNuclearNorm,
      (nuclearNorm_bcirc_fDiagonal hS hnonneg).2,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
  have hinner_sum : tensorInner (rectEye n₁ n₂ n₃) S =
      ∑ d : Fin (min n₁ n₂), S 0 (embL d) (embR d) := by
    simp only [tensorInner_apply, rectEye, Matrix.of_apply]
    rw [Finset.sum_eq_single 0]
    · simp only [true_and, ite_mul, one_mul, zero_mul]
      exact sum_diag_eq_sum_min (fun i j ↦ S 0 i j)
    · intro r _ hr; simp [hr]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hzero_ge (d : Fin (min n₁ n₂)) (hd : tubalRank A ≤ d.1) :
      S 0 (embL d) (embR d) = 0 := by
    have htr := tubalRank_eq_card_nonzero_tubes hU hV hS hnonneg hanti hA
    by_contra hne
    have hle_rank : d.1 + 1 ≤ tubalRank A := by
      rw [htr]
      let f : Fin (d.1 + 1) → Fin (min n₁ n₂) := fun x ↦ ⟨x.1, by omega⟩
      have hcard : (Finset.univ : Finset (Fin (d.1 + 1))).card ≤
          (Finset.univ.filter fun d' : Fin (min n₁ n₂) ↦
            ∃ r : Fin n₃, S r (embL d') (embR d') ≠ 0).card := by
        refine Finset.card_le_card_of_injOn f (fun x _ ↦ ?_) (fun a _ b _ hab ↦ ?_)
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          by_contra hzero_x
          push Not at hzero_x
          have hdft0 (k : Fin n₃) :
              (tensorDFT S k (embL (f x)) (embR (f x))).re = 0 := by
            simp [tensorDFT_apply, hzero_x]
          have hd_dft0 (k : Fin n₃) : tensorDFT S k (embL d) (embR d) = 0 := by
            have hle0 : (tensorDFT S k (embL d) (embR d)).re ≤ 0 := by
              calc (tensorDFT S k (embL d) (embR d)).re
                  ≤ (tensorDFT S k (embL (f x)) (embR (f x))).re :=
                    hanti k (Nat.lt_succ_iff.mp x.2)
                _ = 0 := hdft0 k
            exact Complex.ext (le_antisymm hle0 (hnonneg k d).1) (hnonneg k d).2
          have hidft := congrFun (congrFun (congrFun (tensorIDFT_tensorDFT S) 0) (embL d)) (embR d)
          simp only [tensorIDFT_apply, Matrix.map_apply] at hidft
          have hsum0 : ∑ k : Fin n₃, unnormDftInv n₃ 0 k * tensorDFT S k (embL d) (embR d) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hd_dft0 k, mul_zero]
          rw [hsum0] at hidft
          exact hne (Complex.ofReal_eq_zero.mp hidft.symm)
        · exact Fin.ext (congrArg (Fin.val : Fin (min n₁ n₂) → ℕ) hab)
      simpa using hcard
    omega
  rw [hnnA, hinner_sum, ← Finset.sum_subset (Finset.filter_subset (fun d : Fin (min n₁ n₂) ↦
      d.1 < tubalRank A) Finset.univ)]
  · refine Finset.sum_bij
      (fun d hd ↦ (⟨d.1, (Finset.mem_filter.mp hd).2⟩ : Fin (tubalRank A)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (tubalRank A) → ℕ) h))
      (fun x _ ↦ ⟨⟨x.1, lt_of_lt_of_le x.2 (tubalRank_le_min A)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · intro d _ hnot; exact hzero_ge d (Nat.not_lt.mp (by simpa using hnot))

/-- Isometric complex matrix multiplication on the left preserves `LinearMap.singularValues`. -/
private lemma singularValues_unitary_mul_left {p q r : Type*} [Fintype p] [Fintype q]
    [Fintype r] [DecidableEq q] [DecidableEq r]
    {U : Matrix p r ℂ} (hU : Uᴴ * U = 1) (X : Matrix r q ℂ) :
    (Matrix.toEuclideanLin (U * X)).singularValues = (Matrix.toEuclideanLin X).singularValues := by
  classical
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun z ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq]
  change ∑ a : p, ‖((U * X) *ᵥ z.ofLp) a‖ ^ 2 = ∑ b : r, ‖(X *ᵥ z.ofLp) b‖ ^ 2
  rw [← Matrix.mulVec_mulVec]
  exact sum_norm_sq_mulVec_of_conjTranspose_mul_self hU _

/-- Right multiplication by the conjugate transpose of an isometric complex matrix preserves
`LinearMap.singularValues`. -/
private lemma singularValues_mul_unitary_conjTranspose {p q r : Type*} [Fintype p] [Fintype q]
    [Fintype r] [DecidableEq q] [DecidableEq r]
    {V : Matrix q r ℂ} (hV : Vᴴ * V = 1) (X : Matrix p r ℂ) :
    (Matrix.toEuclideanLin (X * Vᴴ)).singularValues = (Matrix.toEuclideanLin X).singularValues := by
  classical
  have hadj₁ :
      LinearMap.adjoint (Matrix.toEuclideanLin (X * Vᴴ)) =
        Matrix.toEuclideanLin ((X * Vᴴ)ᴴ) := by
    refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    change ∑ i : p, v.ofLp i * star (((X * Vᴴ) *ᵥ u.ofLp) i) =
      ∑ j : q, (((X * Vᴴ)ᴴ *ᵥ v.ofLp) j) * star (u.ofLp j)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hadj₂ :
      LinearMap.adjoint (Matrix.toEuclideanLin X) = Matrix.toEuclideanLin Xᴴ := by
    refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    change ∑ i : p, v.ofLp i * star ((X *ᵥ u.ofLp) i) =
      ∑ j : r, ((Xᴴ *ᵥ v.ofLp) j) * star (u.ofLp j)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [(LinearMap.singularValues_adjoint _).symm, hadj₁, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, singularValues_unitary_mul_left hV, ← hadj₂,
    LinearMap.singularValues_adjoint]

/-- **Fourier-domain nuclear norm identity (`Tensor-completion.tex:360`)**:
`‖A‖_* = n₃⁻¹ ‖bdiag(Â)‖_*`. -/
theorem tensorNuclearNorm_eq_bdiag_dft [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorNuclearNorm A =
      (n₃ : ℝ)⁻¹ *
        TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
          (EuclideanSpace ℂ (Fin n₃ × Fin n₂))
          (EuclideanSpace ℂ (Fin n₃ × Fin n₁))
          (Matrix.toEuclideanLin (bdiag (tensorDFT A))) := by
  have hdiag : bdiag (tensorDFT A) =
      (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) * (bcirc A).map Complex.ofReal *
        (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact (bcirc_unitary_dft_diagonalize A).symm
  obtain ⟨U, V, σ, hU, hV, hσ, hsvd⟩ := Matrix.exists_compactSVD_pos (bcirc A)
  have hmap_svd : (bcirc A).map Complex.ofReal =
      U.map Complex.ofReal * Matrix.diagonal (fun k : Fin (bcirc A).rank ↦ (σ k : ℂ)) *
        (V.map Complex.ofReal)ᴴ := by
    ext a b
    have hab := congrFun (congrFun hsvd a) b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hab
    have habC := congrArg Complex.ofReal hab
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
      at habC ⊢
    exact habC
  have hU_iso : (U.map Complex.ofReal)ᴴ * U.map Complex.ofReal = 1 := by
    ext i j
    have hij := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply,
      Matrix.transpose_apply] at hij ⊢
    split_ifs with h <;> simp [h] at hij <;> simp [h, hij]
  have hV_iso : (V.map Complex.ofReal)ᴴ * V.map Complex.ofReal = 1 := by
    ext i j
    have hij := congrFun (congrFun hV i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply,
      Matrix.transpose_apply] at hij ⊢
    split_ifs with h <;> simp [h] at hij <;> simp [h, hij]
  have hsv_eq : (Matrix.toEuclideanLin (bdiag (tensorDFT A))).singularValues =
      (Matrix.toEuclideanLin
        (Matrix.diagonal (fun k : Fin (bcirc A).rank ↦ (σ k : ℂ)))).singularValues := by
    rw [hdiag, singularValues_mul_unitary_conjTranspose (dftKron_conjTranspose_mul_self n₂),
      singularValues_unitary_mul_left (dftKron_conjTranspose_mul_self n₁),
      hmap_svd, Matrix.mul_assoc (U.map Complex.ofReal),
      singularValues_unitary_mul_left hU_iso,
      singularValues_mul_unitary_conjTranspose hV_iso]
  let dC : Fin (bcirc A).rank → ℂ := fun k ↦ (σ k : ℂ)
  let π : Fin (bcirc A).rank ≃ Fin (bcirc A).rank :=
    Fin.revPerm.trans (Tuple.sort fun k ↦ ‖dC k‖)
  have hπ : Antitone fun k : Fin (bcirc A).rank ↦ ‖dC (π k)‖ := fun _ _ hab ↦
    Tuple.monotone_sort (fun k ↦ ‖dC k‖) (Fin.rev_le_rev.mpr hab)
  have hdiag_sv (k : Fin (bcirc A).rank) :
      (Matrix.toEuclideanLin (Matrix.diagonal dC)).singularValues k = ‖dC (π k)‖ := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin (bcirc A).rank) ℂ)
        dC π hπ k
  have hsupp :
      (Matrix.toEuclideanLin (Matrix.diagonal dC)).singularValues.support ⊆
        Finset.range (bcirc A).rank := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin (bcirc A).rank)) ≤ k := by
      simpa using hge
    exact hk (LinearMap.singularValues_of_finrank_le
      (Matrix.toEuclideanLin (Matrix.diagonal dC)) hfin)
  have hnucC :
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (Fin n₃ × Fin n₂))
        (EuclideanSpace ℂ (Fin n₃ × Fin n₁))
        (Matrix.toEuclideanLin (bdiag (tensorDFT A))) =
      Matrix.nuclearNorm (bcirc A) := by
    rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, hsv_eq,
      Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl), Finset.sum_range]
    simp_rw [hdiag_sv]
    rw [Fintype.sum_equiv π (fun k ↦ ‖dC (π k)‖) (fun k ↦ ‖dC k‖) fun _ ↦ rfl]
    have hsum_σ : ∑ k : Fin (bcirc A).rank, ‖dC k‖ = ∑ k : Fin (bcirc A).rank, σ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp [dC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ k)]
    rw [hsum_σ]
    conv_rhs => rw [hsvd]
    exact (Matrix.nuclearNorm_of_svd hU hV fun k ↦ (hσ k).le).symm
  rw [tensorNuclearNorm, hnucC]

end TensorNuclearNorm

end Papers.arxiv_2102_10393
