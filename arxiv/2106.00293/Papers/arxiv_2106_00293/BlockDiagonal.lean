module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00293.MMUAlgorithm

/-!
# Block-Diagonal PSD Factorizations and Lee-Seung's NMF Algorithm

This module formalizes the block-diagonal equivariance and nonnegative matrix factorization (NMF)
parts of Section 5 of Soh and Varvitsiotis (`arXiv:2106.00293v1`) under standard Lean axioms:

1. **Block-Diagonal PSD Factorizations and MMU Equivariance**: preservation of `PosSemidef`,
   `PosDef`, matrix inversion, and `TauCeti.geometricMean` under `Matrix.blockDiagonal` and
   `Matrix.blockDiagonal'`; equivariance of `adjointMatrix`, `normalMatrix`, `mmuWeight`, `mmuStep`,
   `mmuUpdateA`, `mmuUpdateB`, `mmuAltStep`, and `mmuAltIter`; and blockwise positive-definite
   invariance, monotonicity, and convergence along `blockDiagMMUAltIter`.
2. **Recovering Lee-Seung's Multiplicative Update Algorithm for NMF**: closed-form diagonal
   geometric mean `geometricMean_diagonal`, diagonal MMU reductions with proved denominator
   positivity, Lee-Seung updates `leeSeungUpdateA` / `leeSeungUpdateB`, alternating trajectory
   `leeSeungAltIter`, commutation with `diagRowFactors` / `diagColFactors`, and
   `leeSeungAltIter_pos_and_antitone_nmfLoss`.

## Main declarations

- **Block-diagonal**: `posSemidef_blockDiagonal_iff`, `posDef_blockDiagonal_iff`,
  `inv_blockDiagonal`, `posSemidef_blockDiagonal'_iff`, `posDef_blockDiagonal'_iff`,
  `inv_blockDiagonal'`, `geometricMean_blockDiagonal`, `geometricMean_blockDiagonal'`,
  `blockDiagNormalMatrix`, `blockDiagMMUWeight`, `blockDiagMMUStep`, `blockDiagMMUUpdateA`,
  `blockDiagMMUUpdateB`, `blockDiagMMUAltStep`, `blockDiagMMUAltIter`, `blockDiagLoss`,
  `mmuAltIter_blockDiagonal`, `blockDiagMMUAltIter_posDef_and_antitone_loss`,
  `exists_tendsto_blockDiagLoss_blockDiagMMUAltIter`.
- **Lee-Seung NMF**: `geometricMean_diagonal`, `diagonalMMUDenom_pos`, `adjointMatrix_diagonal`,
  `normalMatrix_diagonal`, `mmuWeight_diagonal`, `mmuStep_diagonal_eq_diagonal`,
  `mmuStep_diagonal_eq_mul_inv_mul`, `leeSeungUpdateA`, `leeSeungUpdateB`, `leeSeungAltStep`,
  `leeSeungAltIter`, `nmfLoss`, `diagRowFactors`, `diagColFactors`, `mmuUpdateA_diagRowFactors`,
  `mmuUpdateB_diagColFactors`, `mmuAltStep_diag`, `mmuAltIter_diag`,
  `leeSeungAltIter_pos_and_antitone_nmfLoss`, `leeSeungAltIter_denom_pos`,
  `exists_tendsto_nmfLoss_leeSeungAltIter`, `leeSeungAltIter_pos_and_antitone_nmfLoss_of_pos`.

## Source correspondence

- Section 5 (`sec_nmf.tex`, lines 2-5): block-diagonal preservation and geometric mean commutation.
- Section 5 (`sec_nmf.tex`, lines 8-27, ``): diagonal MMU and Lee-Seung NMF.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2106_00293

/-! ### 1. Block-Diagonal PSD Factorizations and MMU Equivariance -/

section BlockDiagonal

private lemma trace_mul_pos_of_posDef {κ : Type*} [Fintype κ] [Nonempty κ]
    {M N : Matrix κ κ ℝ} (hM : M.PosDef) (hN : N.PosDef) : 0 < (M * N).trace := by
  classical
  let R : Matrix κ κ ℝ := CFC.sqrt N
  have hRR : R * R = N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hR_pd : R.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg N)).posDef_iff_det_ne_zero.mpr fun h0 ↦
      hN.det_pos.ne' (by rw [← hRR, Matrix.det_mul, h0, zero_mul])
  have hR_H : Rᴴ = R := (Matrix.isHermitian_iff_isSymm.mp hR_pd.isHermitian).eq
  have hsand : (R * M * R).PosDef := by
    simpa only [hR_H] using hM.conjTranspose_mul_mul_same hR_pd.mulVec_injective
  have htr : (M * N).trace = (R * M * R).trace := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * R) R, ← Matrix.mul_assoc]
  rw [htr, Matrix.trace]; exact Finset.sum_pos (fun k _ ↦ hsand.diag_pos) Finset.univ_nonempty

private lemma trace_blockDiagonal' {β : Type*} [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)] (M : ∀ b, Matrix (κ b) (κ b) ℝ) :
    (Matrix.blockDiagonal' M).trace = ∑ b : β, (M b).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply_eq]

private lemma isHermitian_blockDiagonal {β κ : Type*} [DecidableEq β] {M : β → Matrix κ κ ℝ}
    (hM : ∀ b, (M b).IsHermitian) : (Matrix.blockDiagonal M).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.blockDiagonal_transpose]
  congr 1; ext b p q; exact (Matrix.isHermitian_iff_isSymm.mp (hM b)).apply p q

private lemma dotProduct_blockDiagonal_mulVec {β κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype κ] (M : β → Matrix κ κ ℝ) (x : κ × β → ℝ) :
    star x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x) =
      ∑ b : β, star (fun p ↦ x (p, b)) ⬝ᵥ (M b *ᵥ fun p ↦ x (p, b)) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma isHermitian_blockDiagonal' {β : Type*} [DecidableEq β] {κ : β → Type*}
    {M : ∀ b, Matrix (κ b) (κ b) ℝ} (hM : ∀ b, (M b).IsHermitian) :
    (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; ext b p q; exact (Matrix.isHermitian_iff_isSymm.mp (hM b)).apply p q

private lemma dotProduct_blockDiagonal'_mulVec {β : Type*} [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)] (M : ∀ b, Matrix (κ b) (κ b) ℝ)
    (x : (Σ b, κ b) → ℝ) :
    star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ b : β, star (fun p ↦ x ⟨b, p⟩) ⬝ᵥ (M b *ᵥ fun p ↦ x ⟨b, p⟩) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun q _ ↦ by simp [Matrix.blockDiagonal'_apply_ne M p q hb'.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- A uniform block-diagonal matrix `Matrix.blockDiagonal M` is positive semidefinite if and only if
every block `M b` is positive semidefinite. -/
theorem posSemidef_blockDiagonal_iff {β κ : Type*} [Finite β] [DecidableEq β] [Finite κ]
    {M : β → Matrix κ κ ℝ} : (Matrix.blockDiagonal M).PosSemidef ↔ ∀ b : β, (M b).PosSemidef := by
  let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite κ
  refine ⟨fun h b ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_blockDiagonal fun b ↦ (h b).isHermitian) fun x ↦ by
        rw [dotProduct_blockDiagonal_mulVec]
        exact Finset.sum_nonneg fun b _ ↦ (h b).dotProduct_mulVec_nonneg _⟩
  exact (by ext p q; exact Matrix.blockDiagonal_apply_eq M p q b :
    (Matrix.blockDiagonal M).submatrix (fun p : κ ↦ (p, b)) (fun p : κ ↦ (p, b)) = M b) ▸
    h.submatrix fun p ↦ (p, b)

/-- A uniform block-diagonal matrix `Matrix.blockDiagonal M` is positive definite if and only if
every block `M b` is positive definite. -/
theorem posDef_blockDiagonal_iff {β κ : Type*} [Finite β] [DecidableEq β] [Finite κ]
    {M : β → Matrix κ κ ℝ} : (Matrix.blockDiagonal M).PosDef ↔ ∀ b : β, (M b).PosDef := by
  let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite κ
  refine ⟨fun h b ↦ ?_, fun h ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_blockDiagonal fun b ↦ (h b).isHermitian) fun x hx ↦ by
        rw [dotProduct_blockDiagonal_mulVec]; obtain ⟨⟨p₀, b₀⟩, hpb⟩ := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun b _ ↦ (h b).posSemidef.dotProduct_mulVec_nonneg _)
          ⟨b₀, Finset.mem_univ b₀, (h b₀).dotProduct_mulVec_pos fun h0 ↦ hpb (congrFun h0 p₀)⟩⟩
  have he : Function.Injective (fun p : κ ↦ (p, b)) := fun _ _ hpq ↦ (Prod.ext_iff.mp hpq).1
  exact (by ext p q; exact Matrix.blockDiagonal_apply_eq M p q b :
    (Matrix.blockDiagonal M).submatrix (fun p : κ ↦ (p, b)) (fun p : κ ↦ (p, b)) = M b) ▸
    h.submatrix he

/-- Blockwise inversion of a uniform block-diagonal matrix with positive definite blocks. -/
theorem inv_blockDiagonal {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {C : β → Matrix κ κ ℝ} (hC : ∀ b, (C b).PosDef) :
    (Matrix.blockDiagonal C)⁻¹ = Matrix.blockDiagonal fun b ↦ (C b)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [← Matrix.blockDiagonal_mul]
  have h1 : (fun b ↦ C b * (C b)⁻¹) = 1 := funext fun b ↦ by
    let _ := (hC b).isUnit.invertible; exact Matrix.mul_inv_of_invertible (C b)
  rw [h1, Matrix.blockDiagonal_one]

/-- A heterogeneous block-diagonal matrix `Matrix.blockDiagonal' M` is positive semidefinite if and
only if every block `M b` is positive semidefinite. -/
theorem posSemidef_blockDiagonal'_iff {β : Type*} [Finite β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Finite (κ b)] {M : ∀ b, Matrix (κ b) (κ b) ℝ} :
    (Matrix.blockDiagonal' M).PosSemidef ↔ ∀ b : β, (M b).PosSemidef := by
  let _ := Fintype.ofFinite β; let _ := fun b ↦ Fintype.ofFinite (κ b)
  refine ⟨fun h b ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_blockDiagonal' fun b ↦ (h b).isHermitian) fun x ↦ by
        rw [dotProduct_blockDiagonal'_mulVec]
        exact Finset.sum_nonneg fun b _ ↦ (h b).dotProduct_mulVec_nonneg _⟩
  exact (by ext p q; exact Matrix.blockDiagonal'_apply_eq M b p q :
    (Matrix.blockDiagonal' M).submatrix (fun p : κ b ↦ ⟨b, p⟩) (fun p : κ b ↦ ⟨b, p⟩) = M b) ▸
    h.submatrix fun p ↦ ⟨b, p⟩

/-- A heterogeneous block-diagonal matrix `Matrix.blockDiagonal' M` is positive definite if and only
if every block `M b` is positive definite. -/
theorem posDef_blockDiagonal'_iff {β : Type*} [Finite β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Finite (κ b)] {M : ∀ b, Matrix (κ b) (κ b) ℝ} :
    (Matrix.blockDiagonal' M).PosDef ↔ ∀ b : β, (M b).PosDef := by
  let _ := Fintype.ofFinite β; let _ := fun b ↦ Fintype.ofFinite (κ b)
  refine ⟨fun h b ↦ ?_, fun h ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_blockDiagonal' fun b ↦ (h b).isHermitian) fun x hx ↦ by
        rw [dotProduct_blockDiagonal'_mulVec]; obtain ⟨⟨b₀, p₀⟩, hbp⟩ := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun b _ ↦ (h b).posSemidef.dotProduct_mulVec_nonneg _)
          ⟨b₀, Finset.mem_univ b₀, (h b₀).dotProduct_mulVec_pos fun h0 ↦ hbp (congrFun h0 p₀)⟩⟩
  have he : Function.Injective (fun p : κ b ↦ (⟨b, p⟩ : Σ q, κ q)) := fun _ _ h ↦ by cases h; rfl
  exact (by ext p q; exact Matrix.blockDiagonal'_apply_eq M b p q :
    (Matrix.blockDiagonal' M).submatrix (fun p : κ b ↦ ⟨b, p⟩) (fun p : κ b ↦ ⟨b, p⟩) = M b) ▸
    h.submatrix he

/-- Blockwise inversion of a heterogeneous block-diagonal matrix with positive definite blocks. -/
theorem inv_blockDiagonal' {β : Type*} [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
    {C : ∀ b, Matrix (κ b) (κ b) ℝ} (hC : ∀ b, (C b).PosDef) :
    (Matrix.blockDiagonal' C)⁻¹ = Matrix.blockDiagonal' fun b ↦ (C b)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun b ↦ C b * (C b)⁻¹) = 1 := funext fun b ↦ by
    let _ := (hC b).isUnit.invertible; exact Matrix.mul_inv_of_invertible (C b)
  rw [h1, Matrix.blockDiagonal'_one]

/-- Commutation of `TauCeti.geometricMean` with uniform `Matrix.blockDiagonal`. -/
theorem geometricMean_blockDiagonal {β κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] {C D : β → Matrix κ κ ℝ}
    (hC : ∀ b, (C b).PosDef) (hD : ∀ b, (D b).PosSemidef) :
    TauCeti.geometricMean (Matrix.blockDiagonal C) (Matrix.blockDiagonal D) =
      Matrix.blockDiagonal fun b ↦ TauCeti.geometricMean (C b) (D b) := by
  symm; refine eq_geometricMean_of_posSemidef_mul_inv_mul (posDef_blockDiagonal_iff.mpr hC)
    (posSemidef_blockDiagonal_iff.mpr fun b ↦ posSemidef_geometricMean (C b) (D b)) ?_
  rw [inv_blockDiagonal hC, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1; ext b p q
  exact congrFun (congrFun (geometricMean_mul_inv_mul_geometricMean (hC b) (hD b)) p) q

/-- Commutation of `TauCeti.geometricMean` with heterogeneous `Matrix.blockDiagonal'`. -/
theorem geometricMean_blockDiagonal' {β : Type*} [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
    {C D : ∀ b, Matrix (κ b) (κ b) ℝ} (hC : ∀ b, (C b).PosDef) (hD : ∀ b, (D b).PosSemidef) :
    TauCeti.geometricMean (Matrix.blockDiagonal' C) (Matrix.blockDiagonal' D) =
      Matrix.blockDiagonal' fun b ↦ TauCeti.geometricMean (C b) (D b) := by
  symm; refine eq_geometricMean_of_posSemidef_mul_inv_mul (posDef_blockDiagonal'_iff.mpr hC)
    (posSemidef_blockDiagonal'_iff.mpr fun b ↦ posSemidef_geometricMean (C b) (D b)) ?_
  rw [inv_blockDiagonal' hC, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; ext b p q
  exact congrFun (congrFun (geometricMean_mul_inv_mul_geometricMean (hC b) (hD b)) p) q

private lemma blockDiagonal_sum {ι β κ : Type*} [DecidableEq β] (s : Finset ι)
    (f : ι → β → Matrix κ κ ℝ) :
    Matrix.blockDiagonal (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.blockDiagonal (f i) := by
  ext ⟨p, b⟩ ⟨q, b'⟩; simp only [Matrix.blockDiagonal_apply, Matrix.sum_apply, Finset.sum_apply]
  split_ifs with h <;> simp [h]

private lemma blockDiagonal'_sum {ι β : Type*} [DecidableEq β] {κ : β → Type*} (s : Finset ι)
    (f : ι → ∀ b, Matrix (κ b) (κ b) ℝ) :
    Matrix.blockDiagonal' (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.blockDiagonal' (f i) := by
  ext ⟨b, p⟩ ⟨b', q⟩; simp only [Matrix.blockDiagonal'_apply, Matrix.sum_apply, Finset.sum_apply]
  split_ifs <;> simp

/-- Block `b` of $[\mathcal{A}^\top \mathcal{A}](Z)$ for block-diagonal `A i` and `Z`. -/
def blockDiagNormalMatrix {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ]
    (A : ι → β → Matrix κ κ ℝ) (Z : β → Matrix κ κ ℝ) (b : β) : Matrix κ κ ℝ :=
  ∑ i, (∑ b', (A i b' * Z b').trace) • A i b

lemma blockDiagNormalMatrix_def {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ]
    (A : ι → β → Matrix κ κ ℝ) (Z : β → Matrix κ κ ℝ) (b : β) :
    blockDiagNormalMatrix A Z b = ∑ i, (∑ b', (A i b' * Z b').trace) • A i b := rfl

/-- Each block `blockDiagNormalMatrix A Z b` is positive definite when all factor blocks `A i b'`
and `Z b'` are positive definite and `ι` is nonempty. -/
theorem posDef_blockDiagNormalMatrix {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ]
    [Nonempty ι] {A : ι → β → Matrix κ κ ℝ} (hA : ∀ i b', (A i b').PosDef)
    {Z : β → Matrix κ κ ℝ} (hZ : ∀ b', (Z b').PosDef) (b : β) :
    (blockDiagNormalMatrix A Z b).PosDef := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨Matrix.IsHermitian.ext fun p ↦ isEmptyElim p,
      fun y hy ↦ (hy (Subsingleton.elim y 0)).elim⟩
  · refine Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ (hA i b).smul ?_
    exact Finset.sum_pos' (fun b' _ ↦ (trace_mul_pos_of_posDef (hA i b') (hZ b')).le)
      ⟨b, Finset.mem_univ b, trace_mul_pos_of_posDef (hA i b) (hZ b)⟩

/-- Block `b` of the MMU geometric-mean scaling weight for block-diagonal factors. -/
def blockDiagMMUWeight {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ] [DecidableEq κ]
    (A : ι → β → Matrix κ κ ℝ) (B_old : β → Matrix κ κ ℝ) (b : β) : Matrix κ κ ℝ :=
  TauCeti.geometricMean (blockDiagNormalMatrix A B_old b)⁻¹ (B_old b)

lemma blockDiagMMUWeight_def {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ] [DecidableEq κ]
    (A : ι → β → Matrix κ κ ℝ) (B_old : β → Matrix κ κ ℝ) (b : β) :
    blockDiagMMUWeight A B_old b =
      TauCeti.geometricMean (blockDiagNormalMatrix A B_old b)⁻¹ (B_old b) := rfl

/-- Block `b` of the single-column MMU step for block-diagonal factors. -/
def blockDiagMMUStep {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ] [DecidableEq κ]
    (A : ι → β → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old : β → Matrix κ κ ℝ) (b : β) :
    Matrix κ κ ℝ :=
  blockDiagMMUWeight A B_old b * adjointMatrix (fun i ↦ A i b) x * blockDiagMMUWeight A B_old b

lemma blockDiagMMUStep_def {ι β κ : Type*} [Fintype ι] [Fintype β] [Fintype κ] [DecidableEq κ]
    (A : ι → β → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B_old : β → Matrix κ κ ℝ) (b : β) :
    blockDiagMMUStep A x B_old b =
      blockDiagMMUWeight A B_old b * adjointMatrix (fun i ↦ A i b) x *
        blockDiagMMUWeight A B_old b := rfl

/-- Block-diagonal parallel MMU update of row factor blocks `A`. -/
def blockDiagMMUUpdateA {m n β κ : Type*} [Fintype n] [Fintype β] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (B : n → β → Matrix κ κ ℝ) (A : m → β → Matrix κ κ ℝ) (i : m) (b : β) :
    Matrix κ κ ℝ := blockDiagMMUStep B (rowVec X i) (A i) b

lemma blockDiagMMUUpdateA_def {m n β κ : Type*} [Fintype n] [Fintype β] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (B : n → β → Matrix κ κ ℝ)
    (A : m → β → Matrix κ κ ℝ) :
    blockDiagMMUUpdateA X B A = fun i b ↦ blockDiagMMUStep B (rowVec X i) (A i) b := rfl

@[simp, grind =] lemma blockDiagMMUUpdateA_apply {m n β κ : Type*} [Fintype n] [Fintype β]
    [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ) (B : n → β → Matrix κ κ ℝ)
    (A : m → β → Matrix κ κ ℝ) (i : m) (b : β) :
    blockDiagMMUUpdateA X B A i b = blockDiagMMUStep B (rowVec X i) (A i) b := rfl

/-- Block-diagonal parallel MMU update of column factor blocks `B`. -/
def blockDiagMMUUpdateB {m n β κ : Type*} [Fintype m] [Fintype β] [Fintype κ] [DecidableEq κ]
    (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ) (B : n → β → Matrix κ κ ℝ) (j : n) (b : β) :
    Matrix κ κ ℝ := blockDiagMMUStep A (colVec X j) (B j) b

lemma blockDiagMMUUpdateB_def {m n β κ : Type*} [Fintype m] [Fintype β] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ)
    (B : n → β → Matrix κ κ ℝ) :
    blockDiagMMUUpdateB X A B = fun j b ↦ blockDiagMMUStep A (colVec X j) (B j) b := rfl

@[simp, grind =] lemma blockDiagMMUUpdateB_apply {m n β κ : Type*} [Fintype m] [Fintype β]
    [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ)
    (B : n → β → Matrix κ κ ℝ) (j : n) (b : β) :
    blockDiagMMUUpdateB X A B j b = blockDiagMMUStep A (colVec X j) (B j) b := rfl

/-- One Gauss-Seidel alternating block-diagonal MMU step updating `A` and then `B`. -/
def blockDiagMMUAltStep {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (AB : (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ)) :
    (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ) :=
  let A_new := blockDiagMMUUpdateA X AB.2 AB.1; (A_new, blockDiagMMUUpdateB X A_new AB.2)

lemma blockDiagMMUAltStep_def {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β]
    [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ)
    (AB : (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ)) :
    blockDiagMMUAltStep X AB =
      (blockDiagMMUUpdateA X AB.2 AB.1,
        blockDiagMMUUpdateB X (blockDiagMMUUpdateA X AB.2 AB.1) AB.2) := rfl

@[simp, grind =] lemma blockDiagMMUAltStep_fst {m n β κ : Type*} [Fintype m] [Fintype n]
    [Fintype β] [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ)
    (AB : (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ)) :
    (blockDiagMMUAltStep X AB).1 = blockDiagMMUUpdateA X AB.2 AB.1 := rfl

@[simp, grind =] lemma blockDiagMMUAltStep_snd {m n β κ : Type*} [Fintype m] [Fintype n]
    [Fintype β] [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ)
    (AB : (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ)) :
    (blockDiagMMUAltStep X AB).2 =
      blockDiagMMUUpdateB X (blockDiagMMUUpdateA X AB.2 AB.1) AB.2 := rfl

/-- Trajectory `(blockDiagMMUAltStep X)^[t] (A₀, B₀)` of block-diagonal alternating MMU updates. -/
def blockDiagMMUAltIter {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (A₀ : m → β → Matrix κ κ ℝ) (B₀ : n → β → Matrix κ κ ℝ)
    (t : ℕ) : (m → β → Matrix κ κ ℝ) × (n → β → Matrix κ κ ℝ) :=
  (blockDiagMMUAltStep X)^[t] (A₀, B₀)

lemma blockDiagMMUAltIter_def {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β]
    [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ) (A₀ : m → β → Matrix κ κ ℝ)
    (B₀ : n → β → Matrix κ κ ℝ) (t : ℕ) :
    blockDiagMMUAltIter X A₀ B₀ t = (blockDiagMMUAltStep X)^[t] (A₀, B₀) := rfl

@[simp, grind =] lemma blockDiagMMUAltIter_zero {m n β κ : Type*} [Fintype m] [Fintype n]
    [Fintype β] [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ) (A₀ : m → β → Matrix κ κ ℝ)
    (B₀ : n → β → Matrix κ κ ℝ) : blockDiagMMUAltIter X A₀ B₀ 0 = (A₀, B₀) := rfl

/-- One-step recurrence for the alternating block-diagonal MMU trajectory `blockDiagMMUAltIter`. -/
theorem blockDiagMMUAltIter_succ {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β]
    [Fintype κ] [DecidableEq κ] (X : Matrix m n ℝ) (A₀ : m → β → Matrix κ κ ℝ)
    (B₀ : n → β → Matrix κ κ ℝ) (t : ℕ) :
    blockDiagMMUAltIter X A₀ B₀ (t + 1) =
      blockDiagMMUAltStep X (blockDiagMMUAltIter X A₀ B₀ t) :=
  Function.iterate_succ_apply' (blockDiagMMUAltStep X) t (A₀, B₀)

/-- Squared-loss objective for block-diagonal positive semidefinite factorizations. -/
def blockDiagLoss {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ) (B : n → β → Matrix κ κ ℝ) : ℝ :=
  ∑ i, ∑ j, (X i j - ∑ b, (A i b * B j b).trace) ^ 2

lemma blockDiagLoss_def {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ) (B : n → β → Matrix κ κ ℝ) :
    blockDiagLoss X A B = ∑ i, ∑ j, (X i j - ∑ b, (A i b * B j b).trace) ^ 2 := rfl

/-- Nonnegativity of the block-diagonal squared-loss objective `blockDiagLoss`. -/
theorem blockDiagLoss_nonneg {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ) (B : n → β → Matrix κ κ ℝ) :
    0 ≤ blockDiagLoss X A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Agreement of `blockDiagLoss` with `psdFactorizationLoss` evaluated on uniform block-diagonal
factor embeddings. -/
theorem blockDiagLoss_eq_psdFactorizationLoss_blockDiagonal {m n β κ : Type*}
    [Fintype m] [Fintype n] [Fintype β] [DecidableEq β] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → β → Matrix κ κ ℝ) (B : n → β → Matrix κ κ ℝ) :
    blockDiagLoss X A B = psdFactorizationLoss X (fun i ↦ Matrix.blockDiagonal (A i))
        (fun j ↦ Matrix.blockDiagonal (B j)) := by
  rw [blockDiagLoss_def, psdFactorizationLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]

/-- Uniform block-diagonal equivariance of `adjointMatrix`. -/
theorem adjointMatrix_blockDiagonal {ι β κ : Type*} [Fintype ι] [DecidableEq β]
    (A : ι → β → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    adjointMatrix (fun i ↦ Matrix.blockDiagonal (A i)) x =
      Matrix.blockDiagonal fun b ↦ adjointMatrix (fun i ↦ A i b) x := by
  rw [adjointMatrix_def]; simp_rw [← Matrix.blockDiagonal_smul, ← blockDiagonal_sum]
  congr 1; ext b p q; simp [Matrix.sum_apply, Finset.sum_apply]

/-- Heterogeneous block-diagonal equivariance of `adjointMatrix`. -/
theorem adjointMatrix_blockDiagonal' {ι β : Type*} [Fintype ι] [DecidableEq β]
    {κ : β → Type*} (A : ι → ∀ b, Matrix (κ b) (κ b) ℝ) (x : EuclideanSpace ℝ ι) :
    adjointMatrix (fun i ↦ Matrix.blockDiagonal' (A i)) x =
      Matrix.blockDiagonal' fun b ↦ adjointMatrix (fun i ↦ A i b) x := by
  rw [adjointMatrix_def]; simp_rw [← Matrix.blockDiagonal'_smul, ← blockDiagonal'_sum]
  congr 1; ext b p q; simp [Matrix.sum_apply, Finset.sum_apply]

/-- Uniform block-diagonal equivariance of `normalMatrix`. -/
theorem normalMatrix_blockDiagonal {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    [Fintype κ] (A : ι → β → Matrix κ κ ℝ) (Z : β → Matrix κ κ ℝ) :
    normalMatrix (fun i ↦ Matrix.blockDiagonal (A i)) (Matrix.blockDiagonal Z) =
      Matrix.blockDiagonal (blockDiagNormalMatrix A Z) := by
  rw [normalMatrix_def]
  simp_rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal, ← Matrix.blockDiagonal_smul,
    ← blockDiagonal_sum]
  congr 1; ext b p q; simp [blockDiagNormalMatrix_def, Matrix.sum_apply, Finset.sum_apply]

/-- Heterogeneous block-diagonal equivariance of `normalMatrix`. -/
theorem normalMatrix_blockDiagonal' {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)]
    (A : ι → ∀ b, Matrix (κ b) (κ b) ℝ) (Z : ∀ b, Matrix (κ b) (κ b) ℝ) :
    normalMatrix (fun i ↦ Matrix.blockDiagonal' (A i)) (Matrix.blockDiagonal' Z) =
      Matrix.blockDiagonal' fun b ↦ ∑ i, (∑ b', (A i b' * Z b').trace) • A i b := by
  rw [normalMatrix_def]
  simp_rw [← Matrix.blockDiagonal'_mul, trace_blockDiagonal', ← Matrix.blockDiagonal'_smul,
    ← blockDiagonal'_sum]
  congr 1; ext b p q; simp [Matrix.sum_apply, Finset.sum_apply]

/-- Uniform block-diagonal equivariance of `mmuWeight` for positive definite factor blocks. -/
theorem mmuWeight_blockDiagonal {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] [Nonempty ι] {A : ι → β → Matrix κ κ ℝ}
    (hA : ∀ i b, (A i b).PosDef) {B_old : β → Matrix κ κ ℝ} (hB : ∀ b, (B_old b).PosDef) :
    mmuWeight (fun i ↦ Matrix.blockDiagonal (A i)) (Matrix.blockDiagonal B_old) =
      Matrix.blockDiagonal (blockDiagMMUWeight A B_old) := by
  rw [mmuWeight_def, normalMatrix_blockDiagonal,
    inv_blockDiagonal (posDef_blockDiagNormalMatrix hA hB)]
  exact geometricMean_blockDiagonal
    (fun b ↦ (posDef_blockDiagNormalMatrix hA hB b).inv) (fun b ↦ (hB b).posSemidef)

/-- Uniform block-diagonal equivariance of `mmuStep` for positive definite factor blocks. -/
theorem mmuStep_blockDiagonal {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] [Nonempty ι] {A : ι → β → Matrix κ κ ℝ}
    (hA : ∀ i b, (A i b).PosDef) {B_old : β → Matrix κ κ ℝ} (hB : ∀ b, (B_old b).PosDef)
    (x : EuclideanSpace ℝ ι) :
    mmuStep (fun i ↦ Matrix.blockDiagonal (A i)) x (Matrix.blockDiagonal B_old) =
      Matrix.blockDiagonal (blockDiagMMUStep A x B_old) := by
  rw [mmuStep_def, mmuWeight_blockDiagonal hA hB, adjointMatrix_blockDiagonal,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]; rfl

/-- Heterogeneous block-diagonal equivariance of `mmuStep` for positive definite factor blocks. -/
theorem mmuStep_blockDiagonal' {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {κ : β → Type*} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)] [Nonempty ι]
    {A : ι → ∀ b, Matrix (κ b) (κ b) ℝ} (hA : ∀ i b, (A i b).PosDef)
    {B_old : ∀ b, Matrix (κ b) (κ b) ℝ} (hB : ∀ b, (B_old b).PosDef) (x : EuclideanSpace ℝ ι) :
    mmuStep (fun i ↦ Matrix.blockDiagonal' (A i)) x (Matrix.blockDiagonal' B_old) =
      Matrix.blockDiagonal' fun b ↦
        TauCeti.geometricMean (∑ i, (∑ b', (A i b' * B_old b').trace) • A i b)⁻¹ (B_old b) *
          adjointMatrix (fun i ↦ A i b) x *
          TauCeti.geometricMean (∑ i, (∑ b', (A i b' * B_old b').trace) • A i b)⁻¹ (B_old b) := by
  let G : ∀ b, Matrix (κ b) (κ b) ℝ := fun b ↦ ∑ i, (∑ b', (A i b' * B_old b').trace) • A i b
  have hG : ∀ b, (G b).PosDef := fun b ↦ by
    rcases isEmpty_or_nonempty (κ b) with hκ | hκ
    · exact ⟨Matrix.IsHermitian.ext fun p ↦ isEmptyElim p,
        fun y hy ↦ (hy (Subsingleton.elim y 0)).elim⟩
    · refine Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ (hA i b).smul ?_
      refine Finset.sum_pos' (fun b' _ ↦ ?_)
        ⟨b, Finset.mem_univ b, trace_mul_pos_of_posDef (hA i b) (hB b)⟩
      rcases isEmpty_or_nonempty (κ b') with hb' | hb'
      · simp [Matrix.trace]
      · exact (trace_mul_pos_of_posDef (hA i b') (hB b')).le
  have hW : mmuWeight (fun i ↦ Matrix.blockDiagonal' (A i)) (Matrix.blockDiagonal' B_old) =
      Matrix.blockDiagonal' fun b ↦ TauCeti.geometricMean (G b)⁻¹ (B_old b) := by
    rw [mmuWeight_def, normalMatrix_blockDiagonal', inv_blockDiagonal' hG]
    exact geometricMean_blockDiagonal' (fun b ↦ (hG b).inv) (fun b ↦ (hB b).posSemidef)
  rw [mmuStep_def, hW, adjointMatrix_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]

/-- Uniform block-diagonal equivariance of the row-factor MMU update `mmuUpdateA`. -/
theorem mmuUpdateA_blockDiagonal {m n β κ : Type*} [Fintype n] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] [Nonempty n] (X : Matrix m n ℝ)
    {B : n → β → Matrix κ κ ℝ} (hB : ∀ j b, (B j b).PosDef)
    {A : m → β → Matrix κ κ ℝ} (hA : ∀ i b, (A i b).PosDef) :
    mmuUpdateA X (fun j ↦ Matrix.blockDiagonal (B j)) (fun i ↦ Matrix.blockDiagonal (A i)) =
      fun i ↦ Matrix.blockDiagonal (blockDiagMMUUpdateA X B A i) := by
  ext i p q; rw [mmuUpdateA_apply, mmuStep_blockDiagonal hB (hA i)]; rfl

/-- Uniform block-diagonal equivariance of the column-factor MMU update `mmuUpdateB`. -/
theorem mmuUpdateB_blockDiagonal {m n β κ : Type*} [Fintype m] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] [Nonempty m] (X : Matrix m n ℝ)
    {A : m → β → Matrix κ κ ℝ} (hA : ∀ i b, (A i b).PosDef)
    {B : n → β → Matrix κ κ ℝ} (hB : ∀ j b, (B j b).PosDef) :
    mmuUpdateB X (fun i ↦ Matrix.blockDiagonal (A i)) (fun j ↦ Matrix.blockDiagonal (B j)) =
      fun j ↦ Matrix.blockDiagonal (blockDiagMMUUpdateB X A B j) := by
  ext j p q; rw [mmuUpdateB_apply, mmuStep_blockDiagonal hA (hB j)]; rfl

/-- Single-step uniform block-diagonal equivariance of `mmuAltStep`. -/
theorem mmuAltStep_blockDiagonal {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β]
    [DecidableEq β] [Fintype κ] [DecidableEq κ] {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A : m → β → Matrix κ κ ℝ} (hA : ∀ i b, (A i b).PosDef)
    {B : n → β → Matrix κ κ ℝ} (hB : ∀ j b, (B j b).PosDef) :
    mmuAltStep X (fun i ↦ Matrix.blockDiagonal (A i), fun j ↦ Matrix.blockDiagonal (B j)) =
      (fun i ↦ Matrix.blockDiagonal ((blockDiagMMUAltStep X (A, B)).1 i),
        fun j ↦ Matrix.blockDiagonal ((blockDiagMMUAltStep X (A, B)).2 j)) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rcases isEmpty_or_nonempty n with hn | hn
    · exact Prod.ext (funext fun i ↦ isEmptyElim i) (funext fun j ↦ isEmptyElim j)
    · obtain ⟨j₀⟩ := hn; obtain ⟨i₀, _⟩ := hcol j₀; exact isEmptyElim i₀
  · have : Nonempty m := hm; obtain ⟨i₀⟩ := hm; obtain ⟨j₀, _⟩ := hrow i₀; have : Nonempty n := ⟨j₀⟩
    have hA_upd := mmuUpdateA_blockDiagonal X hB hA
    have hA_new_pd : ∀ i b, (blockDiagMMUUpdateA X B A i b).PosDef := fun i b ↦ by
      have hpd := posDef_mmuUpdateA hX hrow (fun i ↦ posDef_blockDiagonal_iff.mpr (hA i))
        (fun j ↦ posDef_blockDiagonal_iff.mpr (hB j)) i
      rw [hA_upd] at hpd; exact posDef_blockDiagonal_iff.mp hpd b
    rw [mmuAltStep_def, hA_upd, mmuUpdateB_blockDiagonal X hA_new_pd hB]; rfl

/-- Iterated uniform block-diagonal equivariance of `mmuAltIter`. -/
theorem mmuAltIter_blockDiagonal {m n β κ : Type*} [Fintype m] [Fintype n] [Fintype β]
    [DecidableEq β] [Fintype κ] [DecidableEq κ] {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X)
    (hrow : ∀ i, ∃ j, X i j ≠ 0) (hcol : ∀ j, ∃ i, X i j ≠ 0)
    {A₀ : m → β → Matrix κ κ ℝ} (hA₀ : ∀ i b, (A₀ i b).PosDef)
    {B₀ : n → β → Matrix κ κ ℝ} (hB₀ : ∀ j b, (B₀ j b).PosDef) (t : ℕ) :
    mmuAltIter X (fun i ↦ Matrix.blockDiagonal (A₀ i)) (fun j ↦ Matrix.blockDiagonal (B₀ j)) t =
      (fun i ↦ Matrix.blockDiagonal ((blockDiagMMUAltIter X A₀ B₀ t).1 i),
        fun j ↦ Matrix.blockDiagonal ((blockDiagMMUAltIter X A₀ B₀ t).2 j)) := by
  have hpd := posDef_mmuAltIter hX hrow hcol
    (fun i ↦ posDef_blockDiagonal_iff.mpr (hA₀ i)) (fun j ↦ posDef_blockDiagonal_iff.mpr (hB₀ j))
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpdt := hpd t; rw [mmuAltIter_succ, ih, blockDiagMMUAltIter_succ]
    have hAt : ∀ i b, ((blockDiagMMUAltIter X A₀ B₀ t).1 i b).PosDef := fun i b ↦ by
      have h1 := hpdt.1 i; rw [ih] at h1; exact posDef_blockDiagonal_iff.mp h1 b
    have hBt : ∀ j b, ((blockDiagMMUAltIter X A₀ B₀ t).2 j b).PosDef := fun j b ↦ by
      have h2 := hpdt.2 j; rw [ih] at h2; exact posDef_blockDiagonal_iff.mp h2 b
    simpa only [Prod.mk.eta] using mmuAltStep_blockDiagonal hX hrow hcol hAt hBt

/-- Trajectory theorem for block-diagonal alternating MMU updates: blockwise positive definiteness
is preserved and `blockDiagLoss` is nonincreasing. -/
theorem blockDiagMMUAltIter_posDef_and_antitone_loss {m n β κ : Type*}
    [Fintype m] [Fintype n] [Fintype β] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : m → β → Matrix κ κ ℝ} (hA₀ : ∀ i b, (A₀ i b).PosDef)
    {B₀ : n → β → Matrix κ κ ℝ} (hB₀ : ∀ j b, (B₀ j b).PosDef) :
    (∀ t, (∀ i b, ((blockDiagMMUAltIter X A₀ B₀ t).1 i b).PosDef) ∧
        (∀ j b, ((blockDiagMMUAltIter X A₀ B₀ t).2 j b).PosDef)) ∧
      Antitone (fun t : ℕ ↦
        blockDiagLoss X (blockDiagMMUAltIter X A₀ B₀ t).1 (blockDiagMMUAltIter X A₀ B₀ t).2) := by
  classical
  obtain ⟨hpd, hanti⟩ := mmuAltIter_posDef_and_antitone_loss hX hrow hcol
    (fun i ↦ posDef_blockDiagonal_iff.mpr (hA₀ i)) (fun j ↦ posDef_blockDiagonal_iff.mpr (hB₀ j))
  have heq := mmuAltIter_blockDiagonal hX hrow hcol hA₀ hB₀
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hpd t; rw [heq t] at h1 h2
    exact ⟨fun i b ↦ posDef_blockDiagonal_iff.mp (h1 i) b,
      fun j b ↦ posDef_blockDiagonal_iff.mp (h2 j) b⟩
  · have hst' := hanti hst; dsimp only at hst'; rw [heq s, heq t] at hst'
    simpa only [blockDiagLoss_eq_psdFactorizationLoss_blockDiagonal] using hst'

/-- Convergence of `blockDiagLoss` along `blockDiagMMUAltIter` to a nonnegative limit `L ≥ 0`. -/
theorem exists_tendsto_blockDiagLoss_blockDiagMMUAltIter {m n β κ : Type*}
    [Fintype m] [Fintype n] [Fintype β] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : m → β → Matrix κ κ ℝ} (hA₀ : ∀ i b, (A₀ i b).PosDef)
    {B₀ : n → β → Matrix κ κ ℝ} (hB₀ : ∀ j b, (B₀ j b).PosDef) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦
        blockDiagLoss X (blockDiagMMUAltIter X A₀ B₀ t).1 (blockDiagMMUAltIter X A₀ B₀ t).2)
      atTop (𝓝 L) := by
  obtain ⟨_, hanti⟩ := blockDiagMMUAltIter_posDef_and_antitone_loss hX hrow hcol hA₀ hB₀
  have hbdd : BddBelow (Set.range fun t : ℕ ↦
      blockDiagLoss X (blockDiagMMUAltIter X A₀ B₀ t).1 (blockDiagMMUAltIter X A₀ B₀ t).2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact blockDiagLoss_nonneg X _ _⟩
  exact ⟨_, le_ciInf fun _ ↦ blockDiagLoss_nonneg X _ _, tendsto_atTop_ciInf hanti hbdd⟩

end BlockDiagonal

/-! ### 2. Recovering Lee-Seung's Multiplicative Update Algorithm for NMF -/

section LeeSeung

private lemma inv_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℝ} (hc : ∀ k, c k ≠ 0) :
    (Matrix.diagonal c)⁻¹ = Matrix.diagonal fun k ↦ (c k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext p q; rcases eq_or_ne p q with rfl | hpq
  · simp [mul_inv_cancel₀ (hc p)]
  · simp [hpq]

private lemma diagonal_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → κ → ℝ) :
    Matrix.diagonal (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.diagonal (f i) := by
  ext p q; rcases eq_or_ne p q with rfl | hpq
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, hpq]

/-- Closed-form geometric mean of diagonal matrices with positive `c` and nonnegative `d`. -/
theorem geometricMean_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c d : κ → ℝ} (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 ≤ d k) :
    TauCeti.geometricMean (Matrix.diagonal c) (Matrix.diagonal d) =
      Matrix.diagonal fun k ↦ Real.sqrt (c k * d k) := by
  symm; refine eq_geometricMean_of_posSemidef_mul_inv_mul (Matrix.posDef_diagonal_iff.mpr hc)
    (Matrix.posSemidef_diagonal_iff.mpr fun k ↦ Real.sqrt_nonneg _) ?_
  rw [inv_diagonal fun k ↦ (hc k).ne', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext k
  have hmul := Real.mul_self_sqrt (mul_nonneg (hc k).le (hd k))
  rw [mul_assoc, mul_comm (c k)⁻¹ _, ← mul_assoc, hmul, mul_comm (c k), mul_assoc,
    mul_inv_cancel₀ (hc k).ne', mul_one]

/-- Strict positivity of every denominator `∑ i, (∑ l, a i l * b l) * a i k` in diagonal MMU. -/
theorem diagonalMMUDenom_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {a : ι → κ → ℝ} (ha : ∀ i k, 0 < a i k) {b : κ → ℝ} (hb : ∀ k, 0 < b k) (k : κ) :
    0 < ∑ i, (∑ l, a i l * b l) * a i k :=
  Finset.sum_pos (fun i _ ↦ mul_pos
    (Finset.sum_pos (fun l _ ↦ mul_pos (ha i l) (hb l)) ⟨k, Finset.mem_univ k⟩) (ha i k))
    Finset.univ_nonempty

/-- Diagonal form of `adjointMatrix` for diagonal atom matrices. -/
theorem adjointMatrix_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (a : ι → κ → ℝ) (x : EuclideanSpace ℝ ι) :
    adjointMatrix (fun i ↦ Matrix.diagonal (a i)) x =
      Matrix.diagonal fun k ↦ ∑ i, x.ofLp i * a i k := by
  rw [adjointMatrix_def]; simp_rw [← Matrix.diagonal_smul, ← diagonal_sum]
  congr 1; ext k; simp [Finset.sum_apply, smul_eq_mul]

/-- Diagonal form of `normalMatrix` for diagonal atom matrices and a diagonal argument. -/
theorem normalMatrix_diagonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι → κ → ℝ) (b : κ → ℝ) :
    normalMatrix (fun i ↦ Matrix.diagonal (a i)) (Matrix.diagonal b) =
      Matrix.diagonal fun k ↦ ∑ i, (∑ l, a i l * b l) * a i k := by
  rw [normalMatrix_def]
  simp_rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Matrix.diagonal_smul,
    ← diagonal_sum]
  congr 1; ext k; simp [Finset.sum_apply, smul_eq_mul]

/-- Closed-form diagonal reduction of `mmuWeight` for strictly positive diagonal factors. -/
theorem mmuWeight_diagonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {a : ι → κ → ℝ} (ha : ∀ i k, 0 < a i k) {b : κ → ℝ} (hb : ∀ k, 0 < b k) :
    mmuWeight (fun i ↦ Matrix.diagonal (a i)) (Matrix.diagonal b) =
      Matrix.diagonal fun k ↦ Real.sqrt ((∑ i, (∑ l, a i l * b l) * a i k)⁻¹ * b k) := by
  rw [mmuWeight_def, normalMatrix_diagonal,
    inv_diagonal fun k ↦ (diagonalMMUDenom_pos ha hb k).ne']
  exact geometricMean_diagonal (fun k ↦ inv_pos.mpr (diagonalMMUDenom_pos ha hb k))
    fun k ↦ (hb k).le

/-- Exact diagonal reduction of `mmuStep` for strictly positive diagonal factors. -/
theorem mmuStep_diagonal_eq_diagonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {a : ι → κ → ℝ} (ha : ∀ i k, 0 < a i k) {b : κ → ℝ} (hb : ∀ k, 0 < b k)
    (x : EuclideanSpace ℝ ι) :
    mmuStep (fun i ↦ Matrix.diagonal (a i)) x (Matrix.diagonal b) =
      Matrix.diagonal fun k ↦
        b k * ((∑ i, x.ofLp i * a i k) / (∑ i, (∑ l, a i l * b l) * a i k)) := by
  rw [mmuStep_def, mmuWeight_diagonal ha hb, adjointMatrix_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext k
  have hden := diagonalMMUDenom_pos ha hb k
  have hsq := Real.mul_self_sqrt (mul_nonneg (inv_nonneg.mpr hden.le) (hb k).le)
  rw [mul_assoc, mul_comm (∑ i, x.ofLp i * a i k) _, ← mul_assoc, hsq, div_eq_mul_inv]; ring

/-- Matrix-product form of the diagonal MMU reduction. -/
theorem mmuStep_diagonal_eq_mul_inv_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {a : ι → κ → ℝ} (ha : ∀ i k, 0 < a i k) {b : κ → ℝ} (hb : ∀ k, 0 < b k)
    (x : EuclideanSpace ℝ ι) :
    mmuStep (fun i ↦ Matrix.diagonal (a i)) x (Matrix.diagonal b) =
      Matrix.diagonal b * (∑ i, (∑ l, a i l * b l) • Matrix.diagonal (a i))⁻¹ *
        (∑ i, x.ofLp i • Matrix.diagonal (a i)) := by
  rw [mmuStep_diagonal_eq_diagonal ha hb x]
  have hsum1 : (∑ i, (∑ l, a i l * b l) • Matrix.diagonal (a i)) =
      Matrix.diagonal fun k ↦ ∑ i, (∑ l, a i l * b l) * a i k := by
    simp_rw [← Matrix.diagonal_smul, ← diagonal_sum]; congr 1; ext k
    simp [Finset.sum_apply, smul_eq_mul]
  have hsum2 : (∑ i, x.ofLp i • Matrix.diagonal (a i)) =
      Matrix.diagonal fun k ↦ ∑ i, x.ofLp i * a i k := by
    simp_rw [← Matrix.diagonal_smul, ← diagonal_sum]; congr 1; ext k
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hsum1, hsum2, inv_diagonal fun k ↦ (diagonalMMUDenom_pos ha hb k).ne',
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; rw [div_eq_mul_inv, mul_assoc, mul_comm (∑ i, x.ofLp i * a i k)]

/-- Lee-Seung's multiplicative update rule for the left NMF factor `A`. -/
def leeSeungUpdateA {m n κ : Type*} [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (B : Matrix κ n ℝ) (A : Matrix m κ ℝ) : Matrix m κ ℝ :=
  Matrix.of fun i k ↦ A i k * ((X * Bᵀ) i k / (A * B * Bᵀ) i k)

lemma leeSeungUpdateA_def {m n κ : Type*} [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (B : Matrix κ n ℝ) (A : Matrix m κ ℝ) :
    leeSeungUpdateA X B A = Matrix.of fun i k ↦ A i k * ((X * Bᵀ) i k / (A * B * Bᵀ) i k) := rfl

@[simp, grind =] lemma leeSeungUpdateA_apply {m n κ : Type*} [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (B : Matrix κ n ℝ) (A : Matrix m κ ℝ) (i : m) (k : κ) :
    leeSeungUpdateA X B A i k = A i k * ((X * Bᵀ) i k / (A * B * Bᵀ) i k) := rfl

/-- Entrywise Hadamard-product form of `leeSeungUpdateA`. -/
theorem leeSeungUpdateA_eq_hadamard {m n κ : Type*} [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (B : Matrix κ n ℝ) (A : Matrix m κ ℝ) :
    leeSeungUpdateA X B A = A ⊙ Matrix.of fun i k ↦ (X * Bᵀ) i k / (A * B * Bᵀ) i k := rfl

/-- Lee-Seung's multiplicative update rule for the right NMF factor `B`. -/
def leeSeungUpdateB {m n κ : Type*} [Fintype m] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) : Matrix κ n ℝ :=
  Matrix.of fun k j ↦ B k j * ((Aᵀ * X) k j / (Aᵀ * A * B) k j)

lemma leeSeungUpdateB_def {m n κ : Type*} [Fintype m] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) :
    leeSeungUpdateB X A B = Matrix.of fun k j ↦ B k j * ((Aᵀ * X) k j / (Aᵀ * A * B) k j) := rfl

@[simp, grind =] lemma leeSeungUpdateB_apply {m n κ : Type*} [Fintype m] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) (k : κ) (j : n) :
    leeSeungUpdateB X A B k j = B k j * ((Aᵀ * X) k j / (Aᵀ * A * B) k j) := rfl

/-- Entrywise Hadamard-product form of `leeSeungUpdateB`. -/
theorem leeSeungUpdateB_eq_hadamard {m n κ : Type*} [Fintype m] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) :
    leeSeungUpdateB X A B = B ⊙ Matrix.of fun k j ↦ (Aᵀ * X) k j / (Aᵀ * A * B) k j := rfl

/-- Transpose duality expressing `(leeSeungUpdateA X B A)ᵀ` via `leeSeungUpdateB`. -/
theorem leeSeungUpdateA_transpose {m n κ : Type*} [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (B : Matrix κ n ℝ) (A : Matrix m κ ℝ) :
    (leeSeungUpdateA X B A)ᵀ = leeSeungUpdateB Xᵀ Bᵀ Aᵀ := by
  ext k i; simp only [Matrix.transpose_apply, leeSeungUpdateA_apply, leeSeungUpdateB_apply]
  have h1 : (X * Bᵀ) i k = (Bᵀᵀ * Xᵀ) k i := by
    rw [← Matrix.transpose_apply (X * Bᵀ) k i, Matrix.transpose_mul]
  have h2 : (A * B * Bᵀ) i k = (Bᵀᵀ * Bᵀ * Aᵀ) k i := by
    rw [← Matrix.transpose_apply (A * B * Bᵀ) k i, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, h2]

/-- Transpose duality expressing `(leeSeungUpdateB X A B)ᵀ` via `leeSeungUpdateA`. -/
theorem leeSeungUpdateB_transpose {m n κ : Type*} [Fintype m] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) :
    (leeSeungUpdateB X A B)ᵀ = leeSeungUpdateA Xᵀ Aᵀ Bᵀ := by
  simpa only [Matrix.transpose_transpose] using
    (congrArg Matrix.transpose (leeSeungUpdateA_transpose Xᵀ Aᵀ Bᵀ)).symm

/-- One full Gauss-Seidel alternating Lee-Seung NMF update `(A, B) ↦ (A_new, B_new)`. -/
def leeSeungAltStep {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (AB : Matrix m κ ℝ × Matrix κ n ℝ) : Matrix m κ ℝ × Matrix κ n ℝ :=
  let A_new := leeSeungUpdateA X AB.2 AB.1; (A_new, leeSeungUpdateB X A_new AB.2)

lemma leeSeungAltStep_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (AB : Matrix m κ ℝ × Matrix κ n ℝ) :
    leeSeungAltStep X AB =
      (leeSeungUpdateA X AB.2 AB.1, leeSeungUpdateB X (leeSeungUpdateA X AB.2 AB.1) AB.2) := rfl

@[simp, grind =] lemma leeSeungAltStep_fst {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (AB : Matrix m κ ℝ × Matrix κ n ℝ) :
    (leeSeungAltStep X AB).1 = leeSeungUpdateA X AB.2 AB.1 := rfl

@[simp, grind =] lemma leeSeungAltStep_snd {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (AB : Matrix m κ ℝ × Matrix κ n ℝ) :
    (leeSeungAltStep X AB).2 = leeSeungUpdateB X (leeSeungUpdateA X AB.2 AB.1) AB.2 := rfl

/-- Trajectory `(leeSeungAltStep X)^[t] (A₀, B₀)` of alternating Lee-Seung NMF updates. -/
def leeSeungAltIter {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A₀ : Matrix m κ ℝ) (B₀ : Matrix κ n ℝ) (t : ℕ) :
    Matrix m κ ℝ × Matrix κ n ℝ := (leeSeungAltStep X)^[t] (A₀, B₀)

lemma leeSeungAltIter_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A₀ : Matrix m κ ℝ) (B₀ : Matrix κ n ℝ) (t : ℕ) :
    leeSeungAltIter X A₀ B₀ t = (leeSeungAltStep X)^[t] (A₀, B₀) := rfl

@[simp, grind =] lemma leeSeungAltIter_zero {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A₀ : Matrix m κ ℝ) (B₀ : Matrix κ n ℝ) :
    leeSeungAltIter X A₀ B₀ 0 = (A₀, B₀) := rfl

/-- One-step recurrence for the alternating Lee-Seung NMF trajectory `leeSeungAltIter`. -/
theorem leeSeungAltIter_succ {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A₀ : Matrix m κ ℝ) (B₀ : Matrix κ n ℝ) (t : ℕ) :
    leeSeungAltIter X A₀ B₀ (t + 1) = leeSeungAltStep X (leeSeungAltIter X A₀ B₀ t) :=
  Function.iterate_succ_apply' (leeSeungAltStep X) t (A₀, B₀)

/-- Squared Frobenius-norm loss objective $\sum_{i, j} (X_{ij} - (A B)_{ij})^2$ for NMF. -/
def nmfLoss {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) : ℝ :=
  ∑ i, ∑ j, (X i j - (A * B) i j) ^ 2

lemma nmfLoss_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) :
    nmfLoss X A B = ∑ i, ∑ j, (X i j - (A * B) i j) ^ 2 := rfl

/-- Nonnegativity of the squared Frobenius-norm NMF objective `nmfLoss`. -/
theorem nmfLoss_nonneg {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) : 0 ≤ nmfLoss X A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The NMF squared loss `nmfLoss X A B` vanishes if and only if `A * B = X`. -/
theorem nmfLoss_eq_zero_iff {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : Matrix m κ ℝ} {B : Matrix κ n ℝ} :
    nmfLoss X A B = 0 ↔ A * B = X := by
  rw [nmfLoss_def]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mem_univ, forall_true_left,
    sq_eq_zero_iff, sub_eq_zero, Matrix.ext_iff, eq_comm]

/-- Diagonal row-factor embedding `i ↦ Matrix.diagonal (A i)` of `A : Matrix m κ ℝ`. -/
def diagRowFactors {m κ : Type*} [DecidableEq κ] (A : Matrix m κ ℝ) (i : m) : Matrix κ κ ℝ :=
  Matrix.diagonal (A i)

lemma diagRowFactors_def {m κ : Type*} [DecidableEq κ] (A : Matrix m κ ℝ) :
    diagRowFactors A = fun i ↦ Matrix.diagonal (A i) := rfl

/-- Diagonal column-factor embedding `j ↦ Matrix.diagonal (fun k ↦ B k j)` of `B`. -/
def diagColFactors {n κ : Type*} [DecidableEq κ] (B : Matrix κ n ℝ) (j : n) : Matrix κ κ ℝ :=
  Matrix.diagonal fun k ↦ B k j

lemma diagColFactors_def {n κ : Type*} [DecidableEq κ] (B : Matrix κ n ℝ) :
    diagColFactors B = fun j ↦ Matrix.diagonal fun k ↦ B k j := rfl

/-- Injectivity of the diagonal row-factor embedding `diagRowFactors`. -/
theorem diagRowFactors_injective {m κ : Type*} [DecidableEq κ] :
    Function.Injective (diagRowFactors (m := m) (κ := κ)) := by
  intro A₁ A₂ h; ext i k
  simpa only [diagRowFactors_def, Matrix.diagonal_apply_eq] using
    congrFun (congrFun (congrFun h i) k) k

/-- Injectivity of the diagonal column-factor embedding `diagColFactors`. -/
theorem diagColFactors_injective {n κ : Type*} [DecidableEq κ] :
    Function.Injective (diagColFactors (n := n) (κ := κ)) := by
  intro B₁ B₂ h; ext k j
  simpa only [diagColFactors_def, Matrix.diagonal_apply_eq] using
    congrFun (congrFun (congrFun h j) k) k

/-- Agreement of `nmfLoss` with `psdFactorizationLoss` evaluated on `diagRowFactors` and
`diagColFactors`. -/
theorem nmfLoss_eq_psdFactorizationLoss_diag {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] (X : Matrix m n ℝ) (A : Matrix m κ ℝ) (B : Matrix κ n ℝ) :
    nmfLoss X A B = psdFactorizationLoss X (diagRowFactors A) (diagColFactors B) := by
  rw [nmfLoss_def, psdFactorizationLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagRowFactors_def, diagColFactors_def, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Matrix.mul_apply]

/-- Entrywise strict positivity of the denominator matrix `A * B * Bᵀ` when `A` and `B` are
entrywise strictly positive over a nonempty column index type `n`. -/
theorem isEntrywisePos_mul_mul_transpose {m n κ : Type*} [Fintype n] [Fintype κ] [Nonempty n]
    {A : Matrix m κ ℝ} (hA : IsEntrywisePos A) {B : Matrix κ n ℝ} (hB : IsEntrywisePos B) :
    IsEntrywisePos (A * B * Bᵀ) := by
  intro i k; rw [Matrix.mul_apply]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact mul_pos (Finset.sum_pos (fun l _ ↦ mul_pos (hA i l) (hB l j)) ⟨k, Finset.mem_univ k⟩)
    (hB k j)

/-- Entrywise strict positivity of the denominator matrix `Aᵀ * A * B` when `A` and `B` are
entrywise strictly positive over a nonempty row index type `m`. -/
theorem isEntrywisePos_transpose_mul_mul {m n κ : Type*} [Fintype m] [Fintype κ] [Nonempty m]
    {A : Matrix m κ ℝ} (hA : IsEntrywisePos A) {B : Matrix κ n ℝ} (hB : IsEntrywisePos B) :
    IsEntrywisePos (Aᵀ * A * B) := by
  intro k j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  exact mul_pos (hA i k)
    (Finset.sum_pos (fun l _ ↦ mul_pos (hA i l) (hB l j)) ⟨k, Finset.mem_univ k⟩)

/-- Exact commutation of `mmuUpdateA` with diagonal embeddings and `leeSeungUpdateA`. -/
theorem mmuUpdateA_diagRowFactors {m n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    [Nonempty n] (X : Matrix m n ℝ) {A : Matrix m κ ℝ} (hA : IsEntrywisePos A)
    {B : Matrix κ n ℝ} (hB : IsEntrywisePos B) :
    mmuUpdateA X (diagColFactors B) (diagRowFactors A) =
      diagRowFactors (leeSeungUpdateA X B A) := by
  ext i p q
  rw [mmuUpdateA_apply, diagColFactors_def, diagRowFactors_def,
    mmuStep_diagonal_eq_diagonal (fun j k ↦ hB k j) (fun k ↦ hA i k) (rowVec X i)]
  simp only [diagRowFactors_def]
  rcases eq_or_ne p q with rfl | hpq
  · simp only [Matrix.diagonal_apply_eq, leeSeungUpdateA_apply]
    have hnum : ∑ j, (rowVec X i).ofLp j * B p j = (X * Bᵀ) i p := by
      simp [Matrix.mul_apply, rowVec_apply]
    have hden : ∑ j, (∑ l, B l j * A i l) * B p j = (A * B * Bᵀ) i p := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hnum, hden]
  · simp [hpq]

/-- Exact commutation of `mmuUpdateB` with diagonal embeddings and `leeSeungUpdateB`. -/
theorem mmuUpdateB_diagColFactors {m n κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    [Nonempty m] (X : Matrix m n ℝ) {A : Matrix m κ ℝ} (hA : IsEntrywisePos A)
    {B : Matrix κ n ℝ} (hB : IsEntrywisePos B) :
    mmuUpdateB X (diagRowFactors A) (diagColFactors B) =
      diagColFactors (leeSeungUpdateB X A B) := by
  ext j p q
  rw [mmuUpdateB_apply, diagRowFactors_def, diagColFactors_def,
    mmuStep_diagonal_eq_diagonal (fun i k ↦ hA i k) (fun k ↦ hB k j) (colVec X j)]
  simp only [diagColFactors_def]
  rcases eq_or_ne p q with rfl | hpq
  · simp only [Matrix.diagonal_apply_eq, leeSeungUpdateB_apply]
    have hnum : ∑ i, (colVec X j).ofLp i * A i p = (Aᵀ * X) p j := by
      simp [Matrix.mul_apply, colVec_apply, mul_comm]
    have hden : ∑ i, (∑ l, A i l * B l j) * A i p = (Aᵀ * A * B) p j := by
      rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, mul_comm]
    rw [hnum, hden]
  · simp [hpq]

private lemma posDef_diagRowFactors {m κ : Type*} [DecidableEq κ] {A : Matrix m κ ℝ}
    (hA : IsEntrywisePos A) (i : m) : (diagRowFactors A i).PosDef := by
  rw [diagRowFactors_def]; exact Matrix.posDef_diagonal_iff.mpr (hA i)

private lemma posDef_diagColFactors {n κ : Type*} [DecidableEq κ] {B : Matrix κ n ℝ}
    (hB : IsEntrywisePos B) (j : n) : (diagColFactors B j).PosDef := by
  rw [diagColFactors_def]; exact Matrix.posDef_diagonal_iff.mpr fun k ↦ hB k j

/-- Single-step commutation of `mmuAltStep` with diagonal embeddings and `leeSeungAltStep`. -/
theorem mmuAltStep_diag {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A : Matrix m κ ℝ} (hA : IsEntrywisePos A)
    {B : Matrix κ n ℝ} (hB : IsEntrywisePos B) :
    mmuAltStep X (diagRowFactors A, diagColFactors B) =
      (diagRowFactors (leeSeungAltStep X (A, B)).1,
        diagColFactors (leeSeungAltStep X (A, B)).2) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rcases isEmpty_or_nonempty n with hn | hn
    · exact Prod.ext (funext fun i ↦ isEmptyElim i) (funext fun j ↦ isEmptyElim j)
    · obtain ⟨j₀⟩ := hn; obtain ⟨i₀, _⟩ := hcol j₀; exact isEmptyElim i₀
  · have : Nonempty m := hm; obtain ⟨i₀⟩ := hm; obtain ⟨j₀, _⟩ := hrow i₀; have : Nonempty n := ⟨j₀⟩
    have hA_upd := mmuUpdateA_diagRowFactors X hA hB
    have hA_new_pos : IsEntrywisePos (leeSeungUpdateA X B A) := fun i ↦ by
      have hpd := posDef_mmuUpdateA hX hrow (posDef_diagRowFactors hA) (posDef_diagColFactors hB) i
      rw [hA_upd, diagRowFactors_def, Matrix.posDef_diagonal_iff] at hpd; exact hpd
    rw [mmuAltStep_def, hA_upd, mmuUpdateB_diagColFactors X hA_new_pos hB]; rfl

/-- Iterated commutation of `mmuAltIter` with diagonal embeddings and `leeSeungAltIter`. -/
theorem mmuAltIter_diag {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : Matrix m κ ℝ} (hA₀ : IsEntrywisePos A₀)
    {B₀ : Matrix κ n ℝ} (hB₀ : IsEntrywisePos B₀) (t : ℕ) :
    mmuAltIter X (diagRowFactors A₀) (diagColFactors B₀) t =
      (diagRowFactors (leeSeungAltIter X A₀ B₀ t).1,
        diagColFactors (leeSeungAltIter X A₀ B₀ t).2) := by
  have hpd := posDef_mmuAltIter hX hrow hcol
    (posDef_diagRowFactors hA₀) (posDef_diagColFactors hB₀)
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpdt := hpd t; rw [mmuAltIter_succ, ih, leeSeungAltIter_succ]
    have hAt : IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).1 := fun i ↦ by
      have h1 := hpdt.1 i; rw [ih, diagRowFactors_def, Matrix.posDef_diagonal_iff] at h1; exact h1
    have hBt : IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).2 := fun k j ↦ by
      have h2 := hpdt.2 j; rw [ih, diagColFactors_def, Matrix.posDef_diagonal_iff] at h2; exact h2 k
    simpa only [Prod.mk.eta] using mmuAltStep_diag hX hrow hcol hAt hBt

/-- **Lee-Seung's NMF strict-positivity and monotonicity theorem**: under entrywise nonnegativity of
`X` with nonzero rows and columns and strictly positive initialization `A₀`, `B₀`, all iterates of
`leeSeungAltIter` remain strictly positive and `nmfLoss` is nonincreasing. -/
theorem leeSeungAltIter_pos_and_antitone_nmfLoss {m n κ : Type*} [Fintype m] [Fintype n]
    [Fintype κ] {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : Matrix m κ ℝ} (hA₀ : IsEntrywisePos A₀)
    {B₀ : Matrix κ n ℝ} (hB₀ : IsEntrywisePos B₀) :
    (∀ t, IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).1 ∧
        IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).2) ∧
      Antitone (fun t : ℕ ↦
        nmfLoss X (leeSeungAltIter X A₀ B₀ t).1 (leeSeungAltIter X A₀ B₀ t).2) := by
  classical
  obtain ⟨hpd, hanti⟩ := mmuAltIter_posDef_and_antitone_loss hX hrow hcol
    (posDef_diagRowFactors hA₀) (posDef_diagColFactors hB₀)
  have heq := mmuAltIter_diag hX hrow hcol hA₀ hB₀
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hpd t; rw [heq t] at h1 h2
    refine ⟨fun i ↦ ?_, fun k j ↦ ?_⟩
    · have h1i := h1 i; rw [diagRowFactors_def, Matrix.posDef_diagonal_iff] at h1i; exact h1i
    · have h2j := h2 j; rw [diagColFactors_def, Matrix.posDef_diagonal_iff] at h2j; exact h2j k
  · have hst' := hanti hst; dsimp only at hst'; rw [heq s, heq t] at hst'
    simpa only [nmfLoss_eq_psdFactorizationLoss_diag] using hst'

/-- Explicit strict positivity of every division denominator along `leeSeungAltIter`. -/
theorem leeSeungAltIter_denom_pos {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : Matrix m κ ℝ} (hA₀ : IsEntrywisePos A₀)
    {B₀ : Matrix κ n ℝ} (hB₀ : IsEntrywisePos B₀) (t : ℕ) :
    let AB := leeSeungAltIter X A₀ B₀ t
    let A_next := leeSeungUpdateA X AB.2 AB.1
    IsEntrywisePos (AB.1 * AB.2 * AB.2ᵀ) ∧ IsEntrywisePos (A_nextᵀ * A_next * AB.2) := by
  obtain ⟨hpos, _⟩ := leeSeungAltIter_pos_and_antitone_nmfLoss hX hrow hcol hA₀ hB₀
  obtain ⟨hAt, hBt⟩ := hpos t; intro AB A_next; refine ⟨fun i k ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨j₀, _⟩ := hrow i; have : Nonempty n := ⟨j₀⟩
    exact isEntrywisePos_mul_mul_transpose hAt hBt i k
  · obtain ⟨i₀, _⟩ := hcol j; have : Nonempty m := ⟨i₀⟩
    have hA_next_pos : IsEntrywisePos A_next := by
      have heq := (leeSeungAltIter_pos_and_antitone_nmfLoss hX hrow hcol hA₀ hB₀).1 (t + 1)
      rw [leeSeungAltIter_succ, leeSeungAltStep_fst] at heq; exact heq.1
    exact isEntrywisePos_transpose_mul_mul hA_next_pos hBt k j

/-- Convergence of `nmfLoss` along `leeSeungAltIter` to a nonnegative limit `L ≥ 0`. -/
theorem exists_tendsto_nmfLoss_leeSeungAltIter {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) (hrow : ∀ i, ∃ j, X i j ≠ 0)
    (hcol : ∀ j, ∃ i, X i j ≠ 0) {A₀ : Matrix m κ ℝ} (hA₀ : IsEntrywisePos A₀)
    {B₀ : Matrix κ n ℝ} (hB₀ : IsEntrywisePos B₀) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦
        nmfLoss X (leeSeungAltIter X A₀ B₀ t).1 (leeSeungAltIter X A₀ B₀ t).2) atTop (𝓝 L) := by
  obtain ⟨_, hanti⟩ := leeSeungAltIter_pos_and_antitone_nmfLoss hX hrow hcol hA₀ hB₀
  have hbdd : BddBelow (Set.range fun t : ℕ ↦
      nmfLoss X (leeSeungAltIter X A₀ B₀ t).1 (leeSeungAltIter X A₀ B₀ t).2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact nmfLoss_nonneg X _ _⟩
  exact ⟨_, le_ciInf fun _ ↦ nmfLoss_nonneg X _ _, tendsto_atTop_ciInf hanti hbdd⟩

/-- Strictly positive data matrix corollary for Lee-Seung's NMF algorithm. -/
theorem leeSeungAltIter_pos_and_antitone_nmfLoss_of_pos {m n κ : Type*}
    [Fintype m] [Fintype n] [Fintype κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} (hX : IsEntrywisePos X) {A₀ : Matrix m κ ℝ} (hA₀ : IsEntrywisePos A₀)
    {B₀ : Matrix κ n ℝ} (hB₀ : IsEntrywisePos B₀) :
    (∀ t, IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).1 ∧
        IsEntrywisePos (leeSeungAltIter X A₀ B₀ t).2) ∧
      Antitone (fun t : ℕ ↦
        nmfLoss X (leeSeungAltIter X A₀ B₀ t).1 (leeSeungAltIter X A₀ B₀ t).2) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  exact leeSeungAltIter_pos_and_antitone_nmfLoss hX.isEntrywiseNonneg
    (fun i ↦ ⟨j₀, (isEntrywisePos_iff.mp hX i j₀).ne'⟩)
    (fun j ↦ ⟨i₀, (isEntrywisePos_iff.mp hX i₀ j).ne'⟩) hA₀ hB₀

end LeeSeung

end Papers.arxiv_2106_00293
