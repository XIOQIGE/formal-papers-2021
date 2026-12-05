module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2109_03338.MPCFormulation
public import Papers.arxiv_2109_03338.SparseBasisAndCholesky

/-!
# Virtual Controls for Underactuated MPC Systems

This module formalizes the virtual-control problem construction, QR-based transfer matrix
augmentation, and exact trajectory/QP equivalence from Section 5 (``,
lines 452–505) of Kai Pfeiffer and Ludovic Righetti (`arXiv:2109.03338`) on augmenting
underactuated linear MPC problems (`nu < nx`) with virtual controls
$u^* \in \mathbb{R}^{n_x - n_u}$ to obtain a square invertible transfer matrix
$B_{\hat{u},e} \in \mathbb{R}^{n_x \times n_x}$ compatible with the sparse null-space basis:

1. **Underactuated obstruction and reindexing equivalences**: `no_rightInverse_of_lt`,
   `vcControlEquiv`, and `vcIneqEquiv`.
2. **QR-based transfer matrix augmentation**: `qrLeftCols`, `qrRightCols`, `qrUpperSquare`,
   `rMinFromR`, `virtualTransferBlock`, `augTransferMat`, `augQRUpperFactor`,
   `augTransferMat_eq_mul_augQRUpperFactor`, and `exists_vcQR_transfer`.
3. **Augmented MPC formulation and exact equivalences**: `vcMPCProblem`, `vcEmbedControl`,
   `vcProjectControl`, `vcVirtualControl`, `isMPCTrajectoryFeasible_vcMPCProblem_iff`,
   `isMPCTrajectoryFeasible_vcMPCProblem_embed_iff`, `mpcObj_vcMPCProblem_eq`,
   `isMinOn_vcMPCProblem_iff`, and `isMinOn_vcMPCProblem_stacked_iff`.

Projected positive definiteness under semidefinite/zero virtual regularization, variable
dimension bounds, primal vs. primal-dual interior-point geometry, and the concrete
underactuated double-integrator witness are formalized in
`Papers.arxiv_2109_03338.VirtualControlsGeometry`.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- `no_rightInverse_of_lt`, `vcControlEquiv`, `vcIneqEquiv`.
- `qrLeftCols`, `qrRightCols`, `qrUpperSquare`, `rMinFromR`, `virtualTransferBlock`,
  `augTransferMat`, `augQRUpperFactor`, `augTransferMat_eq_mul_augQRUpperFactor`,
  `augQRUpperFactor_isUpperTriangular`, `augQRUpperFactor_isUnit`, `exists_vcQR_transfer`.
- `vcMPCProblem`, `vcEmbedControl`, `vcProjectControl`, `vcVirtualControl`,
  `vc_bUi_mulVec_apply_inl`, `vc_bUi_mulVec_apply_inr_inl`, `vc_bUi_mulVec_apply_inr_inr`,
  `vc_aXi_mulVec_apply_inl`, `vc_aXi_mulVec_apply_inr`, `vc_stageCost_eq_aux`,
  `isMPCTrajectoryFeasible_vcMPCProblem_iff`, `isMPCTrajectoryFeasible_vcMPCProblem_embed_iff`,
  `mpcObj_vcMPCProblem_eq`, `isMinOn_vcMPCProblem_iff`, `isMinOn_vcMPCProblem_stacked_iff`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 5
(``, lines 452–505):
- Underactuated non-right-invertibility (line 455): `no_rightInverse_of_lt`.
- QR decomposition and virtual control transfer block ``, ``
  (lines 456–480): `qrLeftCols`, `qrRightCols`, `qrUpperSquare`, `rMinFromR`,
  `virtualTransferBlock`, `augTransferMat`, `augQRUpperFactor`,
  `augTransferMat_eq_mul_augQRUpperFactor`, `exists_vcQR_transfer`.
- Augmented control cost and problem transcription (lines 486–492): `vcMPCProblem`,
  `vc_stageCost_eq_aux`.
- Virtual control bounds $u^* \le 0$ and $u^* \ge 0$ and exact problem equivalence
  (lines 494–504): `vcIneqEquiv`, `isMPCTrajectoryFeasible_vcMPCProblem_iff`,
  `mpcObj_vcMPCProblem_eq`, `isMinOn_vcMPCProblem_iff`, `isMinOn_vcMPCProblem_stacked_iff`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Underactuated Obstruction and Index Equivalences -/

section ObstructionAndEquivs

/-- An underactuated transfer matrix `bUe : Matrix (Fin nx) (Fin nu) ℝ` with `nu < nx` admits no
right inverse `bPinv : Matrix (Fin nu) (Fin nx) ℝ` satisfying `bUe * bPinv = 1`. -/
theorem no_rightInverse_of_lt {nx nu : ℕ} (hlt : nu < nx)
    (bUe : Matrix (Fin nx) (Fin nu) ℝ) :
    ¬ ∃ bPinv : Matrix (Fin nu) (Fin nx) ℝ, bUe * bPinv = 1 := by
  rintro ⟨bPinv, hmul⟩
  have hrank_one : (1 : Matrix (Fin nx) (Fin nx) ℝ).rank = nx := by
    simp [Matrix.rank_one]
  have hle : nx ≤ nu := by
    calc
      nx = (1 : Matrix (Fin nx) (Fin nx) ℝ).rank := hrank_one.symm
      _ = (bUe * bPinv).rank := by rw [hmul]
      _ ≤ bUe.rank := Matrix.rank_mul_le_left bUe bPinv
      _ ≤ nu := by simpa using bUe.rank_le_card_width
  omega

/-- Reindexing equivalence identifying the stacked control vector `[u; u*]` on
`Fin nu ⊕ Fin (nx - nu)` with `Fin nx` whenever `nu ≤ nx`. -/
def vcControlEquiv (nu nx : ℕ) (h : nu ≤ nx) : Fin nu ⊕ Fin (nx - nu) ≃ Fin nx where
  toFun
    | Sum.inl a => Fin.castLE h a
    | Sum.inr b => (Fin.natAdd nu b).cast (Nat.add_sub_of_le h)
  invFun i :=
    if hi : i.1 < nu then Sum.inl ⟨i.1, hi⟩
    else Sum.inr ⟨i.1 - nu, by omega⟩
  left_inv x := by
    rcases x with a | b
    · simp [a.isLt]
    · have hnot : ¬ nu + b.1 < nu := by omega
      simp [hnot]
  right_inv i := by
    by_cases hi : i.1 < nu
    · simp [hi]
    · ext; simp only [hi, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd]; omega

@[simp, grind =]
theorem vcControlEquiv_apply_inl (nu nx : ℕ) (h : nu ≤ nx) (a : Fin nu) :
    vcControlEquiv nu nx h (Sum.inl a) = Fin.castLE h a := by rfl

@[simp, grind =]
theorem vcControlEquiv_apply_inr (nu nx : ℕ) (h : nu ≤ nx) (b : Fin (nx - nu)) :
    vcControlEquiv nu nx h (Sum.inr b) = (Fin.natAdd nu b).cast (Nat.add_sub_of_le h) := by rfl

@[simp, grind =]
theorem vcControlEquiv_symm_apply_of_lt {nu nx : ℕ} (h : nu ≤ nx) {i : Fin nx}
    (hi : i.1 < nu) :
    (vcControlEquiv nu nx h).symm i = Sum.inl ⟨i.1, hi⟩ := by
  simp [vcControlEquiv, hi]

@[simp, grind =]
theorem vcControlEquiv_symm_apply_of_le {nu nx : ℕ} (h : nu ≤ nx) {i : Fin nx}
    (hi : nu ≤ i.1) :
    (vcControlEquiv nu nx h).symm i =
      Sum.inr ⟨i.1 - nu, Nat.sub_lt_left_of_lt_add hi
        (Nat.lt_of_lt_of_le i.isLt (Nat.add_sub_of_le h).symm.le)⟩ := by
  simp [vcControlEquiv, Nat.not_lt_of_ge hi]

/-- Reindexing equivalence combining original inequality constraints (`Fin mi`), lower virtual
control bounds (`u* ≥ 0`), and upper virtual control bounds (`-u* ≥ 0`) into
`Fin (mi + 2 * nStar)`. -/
def vcIneqEquiv (mi nStar : ℕ) : Fin mi ⊕ (Fin nStar ⊕ Fin nStar) ≃ Fin (mi + 2 * nStar) where
  toFun
    | Sum.inl a => Fin.castAdd (2 * nStar) a
    | Sum.inr (Sum.inl b) => (Fin.natAdd mi (Fin.castAdd nStar b)).cast (by omega)
    | Sum.inr (Sum.inr b) => (Fin.natAdd (mi + nStar) b).cast (by omega)
  invFun i :=
    if hi : i.1 < mi then Sum.inl ⟨i.1, hi⟩
    else if hi2 : i.1 < mi + nStar then Sum.inr (Sum.inl ⟨i.1 - mi, by omega⟩)
    else Sum.inr (Sum.inr ⟨i.1 - (mi + nStar), by omega⟩)
  left_inv x := by
    rcases x with a | (b | b)
    · simp [a.isLt]
    · have h1 : ¬ mi + b.1 < mi := by omega
      have h2 : mi + b.1 < mi + nStar := by omega
      simp [h1, h2]
    · have h1 : ¬ mi + nStar + b.1 < mi := by omega
      have h2 : ¬ mi + nStar + b.1 < mi + nStar := by omega
      simp [h1, h2]
  right_inv i := by
    by_cases hi : i.1 < mi
    · simp [hi]
    · by_cases hi2 : i.1 < mi + nStar
      · ext; simp only [hi, hi2, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega
      · ext; simp only [hi, hi2, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd]; omega

@[simp, grind =]
theorem vcIneqEquiv_apply_inl (mi nStar : ℕ) (a : Fin mi) :
    vcIneqEquiv mi nStar (Sum.inl a) = Fin.castAdd (2 * nStar) a := by rfl

@[simp, grind =]
theorem vcIneqEquiv_apply_inr_inl (mi nStar : ℕ) (b : Fin nStar) :
    vcIneqEquiv mi nStar (Sum.inr (Sum.inl b)) =
      (Fin.natAdd mi (Fin.castAdd nStar b)).cast (by omega) := by rfl

@[simp, grind =]
theorem vcIneqEquiv_apply_inr_inr (mi nStar : ℕ) (b : Fin nStar) :
    vcIneqEquiv mi nStar (Sum.inr (Sum.inr b)) =
      (Fin.natAdd (mi + nStar) b).cast (by omega) := by rfl

@[simp, grind =]
theorem vcIneqEquiv_symm_apply_of_lt {mi nStar : ℕ} {i : Fin (mi + 2 * nStar)}
    (hi : i.1 < mi) :
    (vcIneqEquiv mi nStar).symm i = Sum.inl ⟨i.1, hi⟩ := by
  simp [vcIneqEquiv, hi]

@[simp, grind =]
theorem vcIneqEquiv_symm_apply_of_mid {mi nStar : ℕ} {i : Fin (mi + 2 * nStar)}
    (hi1 : mi ≤ i.1) (hi2 : i.1 < mi + nStar) :
    (vcIneqEquiv mi nStar).symm i =
      Sum.inr (Sum.inl ⟨i.1 - mi, Nat.sub_lt_left_of_lt_add hi1 hi2⟩) := by
  simp [vcIneqEquiv, Nat.not_lt_of_ge hi1, hi2]

@[simp, grind =]
theorem vcIneqEquiv_symm_apply_of_ge {mi nStar : ℕ} {i : Fin (mi + 2 * nStar)}
    (hi : mi + nStar ≤ i.1) :
    (vcIneqEquiv mi nStar).symm i =
      Sum.inr (Sum.inr ⟨i.1 - (mi + nStar),
        Nat.sub_lt_left_of_lt_add hi (by have := i.isLt; omega)⟩) := by
  have h1 : ¬ i.1 < mi := by omega
  have h2 : ¬ i.1 < mi + nStar := by omega
  simp [vcIneqEquiv, h1, h2]

end ObstructionAndEquivs

/-! ### 2. Full QR Decomposition and Virtual Control Transfer Matrix -/

section QRTransfer

/-- Leading `nu` columns `Q₁` of an `nx × nx` matrix `Q` when `nu ≤ nx`. -/
def qrLeftCols {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx) :
    Matrix (Fin nx) (Fin nu) ℝ :=
  Q.submatrix id (fun j ↦ vcControlEquiv nu nx h (Sum.inl j))

/-- Definitional unfolding of `qrLeftCols`. -/
theorem qrLeftCols_def {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx) :
    qrLeftCols Q h = Q.submatrix id (fun j ↦ vcControlEquiv nu nx h (Sum.inl j)) := by rfl

@[simp, grind =]
theorem qrLeftCols_apply {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx)
    (i : Fin nx) (j : Fin nu) : qrLeftCols Q h i j = Q i (Fin.castLE h j) := by rfl

/-- Trailing `nx - nu` columns `Q₂` of an `nx × nx` matrix `Q` when `nu ≤ nx`. -/
def qrRightCols {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx) :
    Matrix (Fin nx) (Fin (nx - nu)) ℝ :=
  Q.submatrix id (fun j ↦ vcControlEquiv nu nx h (Sum.inr j))

/-- Definitional unfolding of `qrRightCols`. -/
theorem qrRightCols_def {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx) :
    qrRightCols Q h = Q.submatrix id (fun j ↦ vcControlEquiv nu nx h (Sum.inr j)) := by rfl

@[simp, grind =]
theorem qrRightCols_apply {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ) (h : nu ≤ nx)
    (i : Fin nx) (j : Fin (nx - nu)) :
    qrRightCols Q h i j = Q i ((Fin.natAdd nu j).cast (Nat.add_sub_of_le h)) := by rfl

/-- Leading `nu × nu` square block `R₁` of an upper-trapezoidal `nx × nu` factor `R` (`nu ≤ nx`). -/
def qrUpperSquare {nx nu : ℕ} (R : Matrix (Fin nx) (Fin nu) ℝ) (h : nu ≤ nx) :
    Matrix (Fin nu) (Fin nu) ℝ := R.submatrix (Fin.castLE h) id

/-- Definitional unfolding of `qrUpperSquare`. -/
theorem qrUpperSquare_def {nx nu : ℕ} (R : Matrix (Fin nx) (Fin nu) ℝ) (h : nu ≤ nx) :
    qrUpperSquare R h = R.submatrix (Fin.castLE h) id := by rfl

@[simp, grind =]
theorem qrUpperSquare_apply {nx nu : ℕ} (R : Matrix (Fin nx) (Fin nu) ℝ) (h : nu ≤ nx)
    (i j : Fin nu) : qrUpperSquare R h i j = R (Fin.castLE h i) j := by rfl

/-- If `R` is upper trapezoidal, then `qrUpperSquare R h` is upper triangular. -/
theorem qrUpperSquare_isUpperTriangular {nx nu : ℕ} {R : Matrix (Fin nx) (Fin nu) ℝ}
    (h : nu ≤ nx) (hR : R.IsUpperTrapezoidal) : (qrUpperSquare R h).IsUpperTriangular :=
  fun i j hij ↦ Matrix.isUpperTrapezoidal_iff.mp hR (Fin.castLE h i) j hij

/-- Guarded minimum diagonal magnitude `min_i |R i i|` (`0 < nu`), or `1` when `nu = 0`. -/
noncomputable def rMinFromR {nu : ℕ} (R : Matrix (Fin nu) (Fin nu) ℝ) : ℝ :=
  if hn : 0 < nu then Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin nu ↦ |R i i|
  else 1

/-- Definitional unfolding of `rMinFromR`. -/
theorem rMinFromR_def {nu : ℕ} (R : Matrix (Fin nu) (Fin nu) ℝ) :
    rMinFromR R = if hn : 0 < nu then
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin nu ↦ |R i i| else 1 := by rfl

@[simp, grind =]
theorem rMinFromR_zero_dim (R : Matrix (Fin 0) (Fin 0) ℝ) : rMinFromR R = 1 := by
  simp [rMinFromR_def]

/-- `rMinFromR R` is always nonnegative. -/
theorem rMinFromR_nonneg {nu : ℕ} (R : Matrix (Fin nu) (Fin nu) ℝ) : 0 ≤ rMinFromR R := by
  rw [rMinFromR_def]; split_ifs with hn
  · exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ abs_nonneg _
  · exact zero_le_one

/-- `rMinFromR R` bounds every diagonal entry `|R i i|` from below. -/
theorem rMinFromR_le {nu : ℕ} (R : Matrix (Fin nu) (Fin nu) ℝ) (i : Fin nu) :
    rMinFromR R ≤ |R i i| := by
  rw [rMinFromR_def]
  have hn : 0 < nu := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  simp only [hn, ↓reduceDIte]
  exact Finset.inf'_le (fun j : Fin nu ↦ |R j j|) (Finset.mem_univ i)

/-- If every diagonal entry of `R` is nonzero, then `0 < rMinFromR R`. -/
theorem rMinFromR_pos {nu : ℕ} {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : ∀ i, R i i ≠ 0) :
    0 < rMinFromR R := by
  rw [rMinFromR_def]; split_ifs with hn
  · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hR i)
  · exact zero_lt_one

/-- Virtual control transfer block `B_{u*,e} = Q₂ * diag(rMin) = Q₂ * (rMin • 1)`. -/
def virtualTransferBlock {nx nStar : ℕ} (Q2 : Matrix (Fin nx) (Fin nStar) ℝ) (rMin : ℝ) :
    Matrix (Fin nx) (Fin nStar) ℝ :=
  Q2 * (rMin • (1 : Matrix (Fin nStar) (Fin nStar) ℝ))

/-- Definitional unfolding of `virtualTransferBlock`. -/
theorem virtualTransferBlock_def {nx nStar : ℕ} (Q2 : Matrix (Fin nx) (Fin nStar) ℝ) (rMin : ℝ) :
    virtualTransferBlock Q2 rMin = Q2 * (rMin • (1 : Matrix (Fin nStar) (Fin nStar) ℝ)) := by rfl

/-- `virtualTransferBlock Q2 rMin` simplifies to scalar multiplication `rMin • Q2`. -/
theorem virtualTransferBlock_eq_smul {nx nStar : ℕ} (Q2 : Matrix (Fin nx) (Fin nStar) ℝ)
    (rMin : ℝ) : virtualTransferBlock Q2 rMin = rMin • Q2 := by
  rw [virtualTransferBlock_def, Matrix.mul_smul, Matrix.mul_one]

@[simp, grind =]
theorem virtualTransferBlock_apply {nx nStar : ℕ} (Q2 : Matrix (Fin nx) (Fin nStar) ℝ)
    (rMin : ℝ) (i : Fin nx) (j : Fin nStar) :
    virtualTransferBlock Q2 rMin i j = rMin * Q2 i j := by
  rw [virtualTransferBlock_eq_smul, Matrix.smul_apply, smul_eq_mul]

/-- Square augmented transfer matrix `B_{\hat{u},e} = [B_{u,e} | B_{u*,e}]` on
`Fin nx × Fin nx`. -/
def augTransferMat {nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ) (h : nu ≤ nx) : Matrix (Fin nx) (Fin nx) ℝ :=
  (Matrix.fromCols bUe bV).submatrix id (vcControlEquiv nu nx h).symm

section AugTransferAPI

variable {nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
  (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ) (h : nu ≤ nx)

/-- Definitional unfolding of `augTransferMat`. -/
theorem augTransferMat_def :
    augTransferMat bUe bV h =
      (Matrix.fromCols bUe bV).submatrix id (vcControlEquiv nu nx h).symm := by rfl

theorem augTransferMat_apply_inl (i : Fin nx) (a : Fin nu) :
    augTransferMat bUe bV h i (vcControlEquiv nu nx h (Sum.inl a)) = bUe i a := by
  simp [augTransferMat_def]

theorem augTransferMat_apply_inr (i : Fin nx) (b : Fin (nx - nu)) :
    augTransferMat bUe bV h i (vcControlEquiv nu nx h (Sum.inr b)) = bV i b := by
  simp [augTransferMat_def]

@[simp, grind =]
theorem augTransferMat_apply_castLE (i : Fin nx) (a : Fin nu) :
    augTransferMat bUe bV h i (Fin.castLE h a) = bUe i a :=
  augTransferMat_apply_inl bUe bV h i a

@[simp, grind =]
theorem augTransferMat_apply_natAdd (i : Fin nx) (b : Fin (nx - nu)) :
    augTransferMat bUe bV h i ((Fin.natAdd nu b).cast (Nat.add_sub_of_le h)) = bV i b :=
  augTransferMat_apply_inr bUe bV h i b

end AugTransferAPI

/-- Action of `augTransferMat bUe bV h` on a partitioned control vector `[u; u*]`. -/
theorem augTransferMat_mulVec {nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ) (h : nu ≤ nx) (u : Fin nu → ℝ)
    (uStar : Fin (nx - nu) → ℝ) :
    augTransferMat bUe bV h *ᵥ (Sum.elim u uStar ∘ (vcControlEquiv nu nx h).symm) =
      bUe *ᵥ u + bV *ᵥ uStar := by
  ext i
  simp only [Matrix.mulVec, dotProduct, augTransferMat_def, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, Pi.add_apply]
  rw [← (vcControlEquiv nu nx h).sum_comp]
  simp [Fintype.sum_sum_type]

/-- Augmented upper-triangular QR factor `R_{\hat{u},e} = [[R₁, 0], [0, rMin • 1]]`. -/
def augQRUpperFactor {nu nx : ℕ} (R1 : Matrix (Fin nu) (Fin nu) ℝ) (rMin : ℝ) (h : nu ≤ nx) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  (Matrix.fromBlocks R1 0 0 (rMin • (1 : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ))).reindex
    (vcControlEquiv nu nx h) (vcControlEquiv nu nx h)

/-- Definitional unfolding of `augQRUpperFactor`. -/
theorem augQRUpperFactor_def {nu nx : ℕ} (R1 : Matrix (Fin nu) (Fin nu) ℝ) (rMin : ℝ)
    (h : nu ≤ nx) :
    augQRUpperFactor R1 rMin h =
      (Matrix.fromBlocks R1 0 0
          (rMin • (1 : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ))).reindex
        (vcControlEquiv nu nx h) (vcControlEquiv nu nx h) := by rfl

/-- `augQRUpperFactor R1 rMin h` is upper triangular whenever `R1` is upper triangular. -/
theorem augQRUpperFactor_isUpperTriangular {nu nx : ℕ} {R1 : Matrix (Fin nu) (Fin nu) ℝ}
    (rMin : ℝ) (h : nu ≤ nx) (hR1 : R1.IsUpperTriangular) :
    (augQRUpperFactor R1 rMin h).IsUpperTriangular := by
  intro i j hij
  rw [augQRUpperFactor_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : i.1 < nu <;> by_cases hj : j.1 < nu
  · simp only [vcControlEquiv_symm_apply_of_lt h hi, vcControlEquiv_symm_apply_of_lt h hj,
      Matrix.fromBlocks_apply₁₁]
    exact hR1 hij
  · exfalso
    have hji : j.1 < i.1 := hij
    omega
  · simp only [vcControlEquiv_symm_apply_of_le h (Nat.le_of_not_lt hi),
      vcControlEquiv_symm_apply_of_lt h hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · simp only [vcControlEquiv_symm_apply_of_le h (Nat.le_of_not_lt hi),
      vcControlEquiv_symm_apply_of_le h (Nat.le_of_not_lt hj),
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hne : (⟨i.1 - nu, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
        (Nat.lt_of_lt_of_le i.isLt (Nat.add_sub_of_le h).symm.le)⟩ : Fin (nx - nu)) ≠
        ⟨j.1 - nu, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj)
          (Nat.lt_of_lt_of_le j.isLt (Nat.add_sub_of_le h).symm.le)⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hlt : j.1 < i.1 := hij
      omega
    simp [hne]

/-- `augQRUpperFactor R1 rMin h` is invertible whenever `R1` is upper triangular with nonzero
diagonal and `rMin ≠ 0`. -/
theorem augQRUpperFactor_isUnit {nu nx : ℕ} {R1 : Matrix (Fin nu) (Fin nu) ℝ} {rMin : ℝ}
    (h : nu ≤ nx) (hR1 : R1.IsUpperTriangular) (hdiag : ∀ i, R1 i i ≠ 0)
    (hrMin : rMin ≠ 0) :
    IsUnit (augQRUpperFactor R1 rMin h) := by
  rw [Matrix.isUnit_iff_isUnit_det, augQRUpperFactor_def, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_of_isUpperTriangular hR1, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, isUnit_iff_ne_zero]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i) (pow_ne_zero _ hrMin)

private lemma qrLeftCols_mul_qrUpperSquare_eq {nx nu : ℕ} {bUe : Matrix (Fin nx) (Fin nu) ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {Rtrap : Matrix (Fin nx) (Fin nu) ℝ} (h : nu ≤ nx)
    (hR : Rtrap.IsUpperTrapezoidal) (hQR : bUe = Q * Rtrap) :
    qrLeftCols Q h * qrUpperSquare Rtrap h = bUe := by
  rw [hQR]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsub : Finset.univ.image (Fin.castLE h) ⊆ (Finset.univ : Finset (Fin nx)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective h hab]
    rfl
  · intro k _ hk
    have hkn : nu ≤ k.1 := by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [Matrix.isUpperTrapezoidal_iff.mp hR k j (lt_of_lt_of_le j.isLt hkn), mul_zero]

/-- Block QR identity `B_{\hat{u},e} = Q * R_{\hat{u},e}` whenever `bUe = Q * Rtrap` with `Rtrap`
upper trapezoidal. -/
theorem augTransferMat_eq_mul_augQRUpperFactor {nx nu : ℕ} {bUe : Matrix (Fin nx) (Fin nu) ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {Rtrap : Matrix (Fin nx) (Fin nu) ℝ} (h : nu ≤ nx)
    (rMin : ℝ) (hR : Rtrap.IsUpperTrapezoidal) (hQR : bUe = Q * Rtrap) :
    augTransferMat bUe (virtualTransferBlock (qrRightCols Q h) rMin) h =
      Q * augQRUpperFactor (qrUpperSquare Rtrap h) rMin h := by
  have hbUe : qrLeftCols Q h * qrUpperSquare Rtrap h = bUe :=
    qrLeftCols_mul_qrUpperSquare_eq h hR hQR
  ext i j
  rw [augTransferMat_def, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← (vcControlEquiv nu nx h).sum_comp]
  rcases (vcControlEquiv nu nx h).surjective j with ⟨a | b, rfl⟩
  · rw [Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Fintype.sum_sum_type]
    simp only [augQRUpperFactor_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← hbUe, Matrix.mul_apply]
    rfl
  · rw [Equiv.symm_apply_apply, Matrix.fromCols_apply_inr, Fintype.sum_sum_type]
    simp only [augQRUpperFactor_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, virtualTransferBlock_apply]
    simp [Matrix.one_apply, mul_ite, mul_comm, eq_comm]

private lemma unitaryGroup_transpose_mul_self_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma unitaryGroup_mul_transpose_self_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

private lemma isUnit_of_mem_unitaryGroup_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) : IsUnit Q :=
  ⟨⟨Q, Qᵀ, unitaryGroup_mul_transpose_self_real hQ, unitaryGroup_transpose_mul_self_real hQ⟩, rfl⟩

/-- Existence of a full QR-based virtual control transfer augmentation `B_{\hat{u},e} = Q R`
and QR coupling matrix `C = -R⁻¹ Qᵀ A_{x,e} B_{\hat{u},e}` whenever `bUe.rank = nu` and
`nu ≤ nx`. -/
theorem exists_vcQR_transfer {nx nu : ℕ} (h : nu ≤ nx) (aXe : Matrix (Fin nx) (Fin nx) ℝ)
    (bUe : Matrix (Fin nx) (Fin nu) ℝ) (hrank : bUe.rank = nu) :
    ∃ (Q : Matrix (Fin nx) (Fin nx) ℝ) (R1 : Matrix (Fin nu) (Fin nu) ℝ)
      (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ) (C : Matrix (Fin nx) (Fin nx) ℝ),
      Q ∈ Matrix.unitaryGroup (Fin nx) ℝ ∧ R1.IsUpperTriangular ∧ (∀ i, 0 < R1 i i) ∧
      0 < rMinFromR R1 ∧
      bV = virtualTransferBlock (qrRightCols Q h) (rMinFromR R1) ∧
      augTransferMat bUe bV h = Q * augQRUpperFactor R1 (rMinFromR R1) h ∧
      IsUnit (augTransferMat bUe bV h) ∧
      (augQRUpperFactor R1 (rMinFromR R1) h).IsUpperTriangular ∧
      IsUnit (augQRUpperFactor R1 (rMinFromR R1) h) ∧
      C = -((augQRUpperFactor R1 (rMinFromR R1) h)⁻¹ * Qᵀ * aXe *
        augTransferMat bUe bV h) ∧
      C = nullSpaceCoupling aXe (augTransferMat bUe bV h) (augTransferMat bUe bV h)⁻¹ ∧
      augTransferMat bUe bV h * C + aXe * augTransferMat bUe bV h = 0 := by
  obtain ⟨Q, hQ, Rtrap, hRtrap, hRtrap_nn, hQR⟩ := Matrix.exists_qr_factorization bUe
  let R1 := qrUpperSquare Rtrap h
  have hR1_tri : R1.IsUpperTriangular := qrUpperSquare_isUpperTriangular h hRtrap
  have hR1_nn : ∀ i : Fin nu, 0 ≤ R1 i i := fun i ↦ hRtrap_nn (Fin.castLE h i) i rfl
  have hbUe_fac : qrLeftCols Q h * R1 = bUe := qrLeftCols_mul_qrUpperSquare_eq h hRtrap hQR
  have hR1_rank : R1.rank = nu := by
    have hle1 : bUe.rank ≤ R1.rank := hbUe_fac ▸ Matrix.rank_mul_le_right (qrLeftCols Q h) R1
    have hle2 : R1.rank ≤ nu := by simpa using R1.rank_le_card_width
    omega
  have hR1_surj : R1.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hR1_rank.trans (Fintype.card_fin nu).symm)
  have hR1_det : R1.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det R1).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hR1_surj)).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR1_tri] at hR1_det
  have hR1_pos : ∀ i : Fin nu, 0 < R1 i i := fun i ↦
    lt_of_le_of_ne (hR1_nn i)
      ((Finset.prod_ne_zero_iff.mp hR1_det) i (Finset.mem_univ i)).symm
  let rMin := rMinFromR R1
  have hrMin_pos : 0 < rMin := rMinFromR_pos fun i ↦ (hR1_pos i).ne'
  let bV := virtualTransferBlock (qrRightCols Q h) rMin
  let bUeHat := augTransferMat bUe bV h
  let Rhat := augQRUpperFactor R1 rMin h
  have hfac : bUeHat = Q * Rhat := augTransferMat_eq_mul_augQRUpperFactor h rMin hRtrap hQR
  have hRhat_tri : Rhat.IsUpperTriangular := augQRUpperFactor_isUpperTriangular rMin h hR1_tri
  have hRhat_unit : IsUnit Rhat :=
    augQRUpperFactor_isUnit h hR1_tri (fun i ↦ (hR1_pos i).ne') hrMin_pos.ne'
  have hQ_unit : IsUnit Q := isUnit_of_mem_unitaryGroup_real hQ
  have hbUeHat_unit : IsUnit bUeHat := hfac ▸ hQ_unit.mul hRhat_unit
  have hRhat_det : IsUnit Rhat.det := (Matrix.isUnit_iff_isUnit_det Rhat).mp hRhat_unit
  have hbUeHat_inv : bUeHat⁻¹ = Rhat⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_left_inv
    calc
      (Rhat⁻¹ * Qᵀ) * bUeHat = (Rhat⁻¹ * Qᵀ) * (Q * Rhat) := by rw [hfac]
      _ = Rhat⁻¹ * ((Qᵀ * Q) * Rhat) := by simp only [Matrix.mul_assoc]
      _ = Rhat⁻¹ * Rhat := by rw [unitaryGroup_transpose_mul_self_real hQ, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul Rhat hRhat_det
  let C := -(Rhat⁻¹ * Qᵀ * aXe * bUeHat)
  have hC_ns : C = nullSpaceCoupling aXe bUeHat bUeHat⁻¹ := by
    rw [nullSpaceCoupling_def, hbUeHat_inv]
  have hC_eq : bUeHat * C + aXe * bUeHat = 0 := by
    have hleft : bUeHat * (Rhat⁻¹ * Qᵀ) = 1 := by
      calc
        bUeHat * (Rhat⁻¹ * Qᵀ) = (Q * Rhat) * (Rhat⁻¹ * Qᵀ) := by rw [hfac]
        _ = Q * ((Rhat * Rhat⁻¹) * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = Q * Qᵀ := by rw [Matrix.mul_nonsing_inv Rhat hRhat_det, Matrix.one_mul]
        _ = 1 := unitaryGroup_mul_transpose_self_real hQ
    calc
      bUeHat * C + aXe * bUeHat
          = -(bUeHat * (Rhat⁻¹ * Qᵀ) * aXe * bUeHat) + aXe * bUeHat := by
            simp only [C, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(aXe * bUeHat) + aXe * bUeHat := by rw [hleft, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  exact ⟨Q, R1, bV, C, hQ, hR1_tri, hR1_pos, hrMin_pos, rfl, hfac, hbUeHat_unit, hRhat_tri,
    hRhat_unit, rfl, hC_ns, hC_eq⟩

end QRTransfer

/-! ### 3. Virtual Control Augmented Problem and Exact Equivalences -/

section AugmentedProblem

/-- Virtual-control augmented MPC problem on `MPCProblem T nx nx (mi + 2 * (nx - nu))`:
- replaces `bUe` with square `augTransferMat P.bUe bV h`;
- extends `U` to `blockDiag(P.U, rStar)`, `S` to `[P.S | 0]`, and `r` to `[P.r; 0]`;
- appends `u* ≥ 0` and `-u* ≥ 0` to stage inequality constraints with zero terminal rows. -/
noncomputable def vcMPCProblem {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi) (h : nu ≤ nx)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
    (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ) :
    MPCProblem T nx nx (mi + 2 * (nx - nu)) where
  aXe := P.aXe
  bUe := augTransferMat P.bUe bV h
  Q := P.Q
  S := (Matrix.fromCols P.S 0).submatrix id (vcControlEquiv nu nx h).symm
  U := (Matrix.fromBlocks P.U 0 0 rStar).reindex (vcControlEquiv nu nx h) (vcControlEquiv nu nx h)
  qTerm := P.qTerm
  q := P.q
  r := Sum.elim P.r 0 ∘ (vcControlEquiv nu nx h).symm
  qLinTerm := P.qLinTerm
  c := P.c
  aXi := (Matrix.fromRows P.aXi 0).submatrix (vcIneqEquiv mi (nx - nu)).symm id
  bUi := (Matrix.fromBlocks P.bUi 0 0 (Matrix.fromRows 1 (-1))).reindex
    (vcIneqEquiv mi (nx - nu)) (vcControlEquiv nu nx h)
  bXui := Sum.elim P.bXui 0 ∘ (vcIneqEquiv mi (nx - nu)).symm
  bXuif := Sum.elim P.bXuif 0 ∘ (vcIneqEquiv mi (nx - nu)).symm

section AugmentedProblemAPI

variable {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi) (h : nu ≤ nx)
  (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
  (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ)

@[simp, grind =] theorem vcMPCProblem_aXe : (vcMPCProblem P h bV rStar).aXe = P.aXe := by rfl

@[simp, grind =]
theorem vcMPCProblem_bUe : (vcMPCProblem P h bV rStar).bUe = augTransferMat P.bUe bV h := by rfl

@[simp, grind =] theorem vcMPCProblem_Q : (vcMPCProblem P h bV rStar).Q = P.Q := by rfl

theorem vcMPCProblem_S_def :
    (vcMPCProblem P h bV rStar).S =
      (Matrix.fromCols P.S 0).submatrix id (vcControlEquiv nu nx h).symm := by rfl

theorem vcMPCProblem_U_def :
    (vcMPCProblem P h bV rStar).U =
      (Matrix.fromBlocks P.U 0 0 rStar).reindex
        (vcControlEquiv nu nx h) (vcControlEquiv nu nx h) := by rfl

@[simp, grind =] theorem vcMPCProblem_qTerm : (vcMPCProblem P h bV rStar).qTerm = P.qTerm := by rfl

@[simp, grind =] theorem vcMPCProblem_q : (vcMPCProblem P h bV rStar).q = P.q := by rfl

theorem vcMPCProblem_r_def :
    (vcMPCProblem P h bV rStar).r = Sum.elim P.r 0 ∘ (vcControlEquiv nu nx h).symm := by rfl

@[simp, grind =]
theorem vcMPCProblem_qLinTerm : (vcMPCProblem P h bV rStar).qLinTerm = P.qLinTerm := by rfl

@[simp, grind =] theorem vcMPCProblem_c : (vcMPCProblem P h bV rStar).c = P.c := by rfl

theorem vcMPCProblem_aXi_def :
    (vcMPCProblem P h bV rStar).aXi =
      (Matrix.fromRows P.aXi 0).submatrix (vcIneqEquiv mi (nx - nu)).symm id := by rfl

theorem vcMPCProblem_bUi_def :
    (vcMPCProblem P h bV rStar).bUi =
      (Matrix.fromBlocks P.bUi 0 0 (Matrix.fromRows 1 (-1))).reindex
        (vcIneqEquiv mi (nx - nu)) (vcControlEquiv nu nx h) := by rfl

theorem vcMPCProblem_bXui_def :
    (vcMPCProblem P h bV rStar).bXui =
      Sum.elim P.bXui 0 ∘ (vcIneqEquiv mi (nx - nu)).symm := by rfl

theorem vcMPCProblem_bXuif_def :
    (vcMPCProblem P h bV rStar).bXuif =
      Sum.elim P.bXuif 0 ∘ (vcIneqEquiv mi (nx - nu)).symm := by rfl

end AugmentedProblemAPI

/-- Embed an original control sequence `u : Fin T → Fin nu → ℝ` into `[u; 0]`. -/
def vcEmbedControl {T nu nx : ℕ} (h : nu ≤ nx) (u : Fin T → Fin nu → ℝ) :
    Fin T → Fin nx → ℝ :=
  fun k ↦ Sum.elim (u k) 0 ∘ (vcControlEquiv nu nx h).symm

/-- Definitional unfolding of `vcEmbedControl`. -/
theorem vcEmbedControl_def {T nu nx : ℕ} (h : nu ≤ nx) (u : Fin T → Fin nu → ℝ) :
    vcEmbedControl h u = fun k ↦ Sum.elim (u k) 0 ∘ (vcControlEquiv nu nx h).symm := by rfl

/-- Project an augmented control sequence `uHat : Fin T → Fin nx → ℝ` onto its original `Fin nu`
coordinates. -/
def vcProjectControl {T nu nx : ℕ} (h : nu ≤ nx) (uHat : Fin T → Fin nx → ℝ) :
    Fin T → Fin nu → ℝ :=
  fun k a ↦ uHat k (vcControlEquiv nu nx h (Sum.inl a))

/-- Definitional unfolding of `vcProjectControl`. -/
theorem vcProjectControl_def {T nu nx : ℕ} (h : nu ≤ nx) (uHat : Fin T → Fin nx → ℝ) :
    vcProjectControl h uHat = fun k a ↦ uHat k (vcControlEquiv nu nx h (Sum.inl a)) := by rfl

/-- Extract the virtual control coordinates `u* : Fin T → Fin (nx - nu) → ℝ` from `uHat`. -/
def vcVirtualControl {T nu nx : ℕ} (h : nu ≤ nx) (uHat : Fin T → Fin nx → ℝ) :
    Fin T → Fin (nx - nu) → ℝ :=
  fun k b ↦ uHat k (vcControlEquiv nu nx h (Sum.inr b))

/-- Definitional unfolding of `vcVirtualControl`. -/
theorem vcVirtualControl_def {T nu nx : ℕ} (h : nu ≤ nx) (uHat : Fin T → Fin nx → ℝ) :
    vcVirtualControl h uHat = fun k b ↦ uHat k (vcControlEquiv nu nx h (Sum.inr b)) := by rfl

@[simp, grind =]
theorem vcProjectControl_vcEmbedControl {T nu nx : ℕ} (h : nu ≤ nx)
    (u : Fin T → Fin nu → ℝ) :
    vcProjectControl h (vcEmbedControl h u) = u := by
  ext k a; simp [vcProjectControl_def, vcEmbedControl_def]

@[simp, grind =]
theorem vcVirtualControl_vcEmbedControl {T nu nx : ℕ} (h : nu ≤ nx)
    (u : Fin T → Fin nu → ℝ) :
    vcVirtualControl h (vcEmbedControl h u) = 0 := by
  ext k b; simp [vcVirtualControl_def, vcEmbedControl_def]

theorem vcEmbedControl_apply_inl {T nu nx : ℕ} (h : nu ≤ nx) (u : Fin T → Fin nu → ℝ)
    (k : Fin T) (a : Fin nu) :
    vcEmbedControl h u k (vcControlEquiv nu nx h (Sum.inl a)) = u k a := by
  simp [vcEmbedControl_def]

theorem vcEmbedControl_apply_inr {T nu nx : ℕ} (h : nu ≤ nx) (u : Fin T → Fin nu → ℝ)
    (k : Fin T) (b : Fin (nx - nu)) :
    vcEmbedControl h u k (vcControlEquiv nu nx h (Sum.inr b)) = 0 := by
  simp [vcEmbedControl_def]

/-- `vcEmbedControl h (vcProjectControl h uHat) = uHat` if and only if all virtual controls
`vcVirtualControl h uHat` vanish identically. -/
theorem vcEmbedControl_vcProjectControl_eq_self_iff {T nu nx : ℕ} (h : nu ≤ nx)
    (uHat : Fin T → Fin nx → ℝ) :
    vcEmbedControl h (vcProjectControl h uHat) = uHat ↔
      ∀ k : Fin T, ∀ b : Fin (nx - nu), vcVirtualControl h uHat k b = 0 := by
  constructor
  · intro heq k b
    have h0 := congrFun (congrFun heq k) (vcControlEquiv nu nx h (Sum.inr b))
    rw [vcEmbedControl_apply_inr] at h0
    exact h0.symm
  · intro hz
    ext k j
    rcases (vcControlEquiv nu nx h).surjective j with ⟨a | b, rfl⟩
    · rw [vcEmbedControl_apply_inl]; rfl
    · rw [vcEmbedControl_apply_inr]; exact (hz k b).symm

/-- `vcEmbedControl` is injective. -/
theorem vcEmbedControl_injective {T nu nx : ℕ} (h : nu ≤ nx) :
    Function.Injective (vcEmbedControl (T := T) h) := by
  intro u₁ u₂ hu
  simpa using congrArg (vcProjectControl h) hu

private lemma vc_split_vec {nu nx : ℕ} (h : nu ≤ nx) (v : Fin nx → ℝ) :
    Sum.elim (fun a ↦ v (vcControlEquiv nu nx h (Sum.inl a)))
        (fun b ↦ v (vcControlEquiv nu nx h (Sum.inr b))) ∘ (vcControlEquiv nu nx h).symm = v := by
  ext j
  rcases (vcControlEquiv nu nx h).surjective j with ⟨a | b, rfl⟩ <;> simp

section MulVecAPI

variable {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi) (h : nu ≤ nx)
  (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
  (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ)

/-- Action of `(vcMPCProblem P h bV rStar).bUi` on an original inequality row `Sum.inl j`. -/
theorem vc_bUi_mulVec_apply_inl (uVec : Fin nx → ℝ) (j : Fin mi) :
    ((vcMPCProblem P h bV rStar).bUi *ᵥ uVec) (vcIneqEquiv mi (nx - nu) (Sum.inl j)) =
      (P.bUi *ᵥ fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a))) j := by
  rw [vcMPCProblem_bUi_def, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [← (vcControlEquiv nu nx h).sum_comp]
  simp [Fintype.sum_sum_type]

/-- Action of `(vcMPCProblem P h bV rStar).bUi` on a lower virtual-control row
`Sum.inr (Sum.inl b)`. -/
theorem vc_bUi_mulVec_apply_inr_inl (uVec : Fin nx → ℝ) (b : Fin (nx - nu)) :
    ((vcMPCProblem P h bV rStar).bUi *ᵥ uVec)
        (vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inl b))) =
      uVec (vcControlEquiv nu nx h (Sum.inr b)) := by
  rw [vcMPCProblem_bUi_def, Matrix.mulVec, dotProduct]
  rw [← (vcControlEquiv nu nx h).sum_comp]
  simp [Fintype.sum_sum_type, Matrix.one_apply]

/-- Action of `(vcMPCProblem P h bV rStar).bUi` on an upper virtual-control row
`Sum.inr (Sum.inr b)`. -/
theorem vc_bUi_mulVec_apply_inr_inr (uVec : Fin nx → ℝ) (b : Fin (nx - nu)) :
    ((vcMPCProblem P h bV rStar).bUi *ᵥ uVec)
        (vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inr b))) =
      -uVec (vcControlEquiv nu nx h (Sum.inr b)) := by
  rw [vcMPCProblem_bUi_def, Matrix.mulVec, dotProduct]
  rw [← (vcControlEquiv nu nx h).sum_comp]
  simp [Fintype.sum_sum_type, Matrix.one_apply]

/-- Action of `(vcMPCProblem P h bV rStar).aXi` on an original inequality row `Sum.inl j`. -/
theorem vc_aXi_mulVec_apply_inl (xVec : Fin nx → ℝ) (j : Fin mi) :
    ((vcMPCProblem P h bV rStar).aXi *ᵥ xVec) (vcIneqEquiv mi (nx - nu) (Sum.inl j)) =
      (P.aXi *ᵥ xVec) j := by
  simp [vcMPCProblem_aXi_def, Matrix.mulVec, dotProduct]

/-- Action of `(vcMPCProblem P h bV rStar).aXi` on a virtual-control inequality row
`Sum.inr s` (identically zero). -/
theorem vc_aXi_mulVec_apply_inr (xVec : Fin nx → ℝ) (s : Fin (nx - nu) ⊕ Fin (nx - nu)) :
    ((vcMPCProblem P h bV rStar).aXi *ᵥ xVec) (vcIneqEquiv mi (nx - nu) (Sum.inr s)) = 0 := by
  simp [vcMPCProblem_aXi_def, Matrix.mulVec, dotProduct]

/-- Exact trajectory feasibility equivalence between `vcMPCProblem P h bV rStar` and `P`:
`(uHat, x)` is feasible for `vcMPCProblem` if and only if all virtual controls vanish
(`vcEmbedControl h (vcProjectControl h uHat) = uHat`) and `(vcProjectControl h uHat, x)` is
feasible for `P`. -/
theorem isMPCTrajectoryFeasible_vcMPCProblem_iff (x0 : Fin nx → ℝ)
    (uHat : Fin T → Fin nx → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    IsMPCTrajectoryFeasible (vcMPCProblem P h bV rStar) x0 uHat x ↔
      vcEmbedControl h (vcProjectControl h uHat) = uHat ∧
        IsMPCTrajectoryFeasible P x0 (vcProjectControl h uHat) x := by
  rw [isMPCTrajectoryFeasible_def, isMPCTrajectoryFeasible_def,
    vcEmbedControl_vcProjectControl_eq_self_iff]
  have hterm_iff :
      (∀ r : Fin (mi + 2 * (nx - nu)),
          (vcMPCProblem P h bV rStar).bXuif r ≤
            ((vcMPCProblem P h bV rStar).aXi *ᵥ x (Fin.last T)) r) ↔
        ∀ j : Fin mi, P.bXuif j ≤ (P.aXi *ᵥ x (Fin.last T)) j := by
    rw [← (vcIneqEquiv mi (nx - nu)).forall_congr_right]
    simp only [vcMPCProblem_bXuif_def, Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨fun ht j ↦ ?_, ?_⟩
    · have h1 := ht (Sum.inl j)
      rwa [Sum.elim_inl, vc_aXi_mulVec_apply_inl] at h1
    · rintro ht (j | s)
      · rw [Sum.elim_inl, vc_aXi_mulVec_apply_inl]; exact ht j
      · rw [Sum.elim_inr, Pi.zero_apply, vc_aXi_mulVec_apply_inr]
  have hstep : ∀ k : Fin T,
      (∀ r : Fin (mi + 2 * (nx - nu)),
          (vcMPCProblem P h bV rStar).bXui r ≤
            ((vcMPCProblem P h bV rStar).aXi *ᵥ x k.castSucc +
              (vcMPCProblem P h bV rStar).bUi *ᵥ uHat k) r) ↔
        (∀ j : Fin mi,
            P.bXui j ≤ (P.aXi *ᵥ x k.castSucc + P.bUi *ᵥ vcProjectControl h uHat k) j) ∧
          (∀ b : Fin (nx - nu), vcVirtualControl h uHat k b = 0) := fun k ↦ by
    rw [← (vcIneqEquiv mi (nx - nu)).forall_congr_right]
    simp only [vcMPCProblem_bXui_def, Function.comp_apply, Equiv.symm_apply_apply, Pi.add_apply]
    constructor
    · intro hk
      refine ⟨fun j ↦ ?_, fun b ↦ ?_⟩
      · have h1 := hk (Sum.inl j)
        rwa [Sum.elim_inl, vc_aXi_mulVec_apply_inl, vc_bUi_mulVec_apply_inl] at h1
      · have hpos := hk (Sum.inr (Sum.inl b))
        have hneg := hk (Sum.inr (Sum.inr b))
        rw [Sum.elim_inr, Pi.zero_apply, vc_aXi_mulVec_apply_inr, vc_bUi_mulVec_apply_inr_inl,
          zero_add] at hpos
        rw [Sum.elim_inr, Pi.zero_apply, vc_aXi_mulVec_apply_inr, vc_bUi_mulVec_apply_inr_inr,
          zero_add] at hneg
        change uHat k (vcControlEquiv nu nx h (Sum.inr b)) = 0
        exact le_antisymm (by linarith) hpos
    · rintro ⟨h1, h2⟩ (j | (b | b))
      · rw [Sum.elim_inl, vc_aXi_mulVec_apply_inl, vc_bUi_mulVec_apply_inl]; exact h1 j
      · rw [Sum.elim_inr, Pi.zero_apply, vc_aXi_mulVec_apply_inr, vc_bUi_mulVec_apply_inr_inl,
          zero_add]
        exact (h2 b).ge
      · rw [Sum.elim_inr, Pi.zero_apply, vc_aXi_mulVec_apply_inr, vc_bUi_mulVec_apply_inr_inr,
          zero_add]
        have hb : uHat k (vcControlEquiv nu nx h (Sum.inr b)) = 0 := h2 b
        linarith
  simp_rw [hterm_iff, hstep, forall_and]
  constructor
  · rintro ⟨hx0, hdyn, ⟨horig, hvirt⟩, hterm⟩
    refine ⟨hvirt, hx0, fun k ↦ ?_, horig, hterm⟩
    have hk := hdyn k
    have hvec : uHat k = Sum.elim (vcProjectControl h uHat k) (vcVirtualControl h uHat k) ∘
        (vcControlEquiv nu nx h).symm := (vc_split_vec h (uHat k)).symm
    have hv0 : vcVirtualControl h uHat k = 0 := funext (hvirt k)
    have hsplit :
        (vcMPCProblem P h bV rStar).bUe *ᵥ uHat k = P.bUe *ᵥ vcProjectControl h uHat k := by
      rw [vcMPCProblem_bUe, hvec, augTransferMat_mulVec, hv0, Matrix.mulVec_zero, add_zero]
    rwa [vcMPCProblem_aXe, vcMPCProblem_c, hsplit] at hk
  · rintro ⟨hvirt, hx0, hdyn, horig, hterm⟩
    refine ⟨hx0, fun k ↦ ?_, ⟨horig, hvirt⟩, hterm⟩
    have hvec : uHat k = Sum.elim (vcProjectControl h uHat k) (vcVirtualControl h uHat k) ∘
        (vcControlEquiv nu nx h).symm := (vc_split_vec h (uHat k)).symm
    have hv0 : vcVirtualControl h uHat k = 0 := funext (hvirt k)
    rw [vcMPCProblem_aXe, vcMPCProblem_bUe, vcMPCProblem_c, hvec, augTransferMat_mulVec, hv0,
      Matrix.mulVec_zero, add_zero]
    exact hdyn k

/-- Trajectory feasibility equivalence specialized to embedded controls `vcEmbedControl h u`. -/
theorem isMPCTrajectoryFeasible_vcMPCProblem_embed_iff (x0 : Fin nx → ℝ)
    (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    IsMPCTrajectoryFeasible (vcMPCProblem P h bV rStar) x0 (vcEmbedControl h u) x ↔
      IsMPCTrajectoryFeasible P x0 u x := by
  rw [isMPCTrajectoryFeasible_vcMPCProblem_iff, vcProjectControl_vcEmbedControl]
  exact and_iff_right rfl

/-- Stage cost decomposition of `vcMPCProblem P h bV rStar` into the original stage cost on
`Fin nu` coordinates plus the quadratic virtual-control penalty `u*ᵀ rStar u*`. -/
theorem vc_stageCost_eq_aux (xk : Fin nx → ℝ) (uVec : Fin nx → ℝ) :
    stageCost (vcMPCProblem P h bV rStar) xk uVec =
      stageCost P xk (fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a))) +
        (fun b ↦ uVec (vcControlEquiv nu nx h (Sum.inr b))) ⬝ᵥ
          (rStar *ᵥ fun b ↦ uVec (vcControlEquiv nu nx h (Sum.inr b))) := by
  let uOrig : Fin nu → ℝ := fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a))
  let uVirt : Fin (nx - nu) → ℝ := fun b ↦ uVec (vcControlEquiv nu nx h (Sum.inr b))
  change stageCost (vcMPCProblem P h bV rStar) xk uVec =
    stageCost P xk uOrig + uVirt ⬝ᵥ (rStar *ᵥ uVirt)
  rw [stageCost_eq, stageCost_eq, vcMPCProblem_Q, vcMPCProblem_q]
  have hU : uVec ⬝ᵥ ((vcMPCProblem P h bV rStar).U *ᵥ uVec) =
      uOrig ⬝ᵥ (P.U *ᵥ uOrig) + uVirt ⬝ᵥ (rStar *ᵥ uVirt) := by
    simp only [dotProduct, Matrix.mulVec]; rw [← (vcControlEquiv nu nx h).sum_comp]
    simp only [Fintype.sum_sum_type, vcMPCProblem_U_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have h1 : ∀ a : Fin nu,
        (∑ j : Fin nx, Matrix.fromBlocks P.U 0 0 rStar (Sum.inl a)
            ((vcControlEquiv nu nx h).symm j) * uVec j) = ∑ b : Fin nu, P.U a b * uOrig b :=
      fun a ↦ by rw [← (vcControlEquiv nu nx h).sum_comp]; simp [Fintype.sum_sum_type, uOrig]
    have h2 : ∀ a : Fin (nx - nu),
        (∑ j : Fin nx, Matrix.fromBlocks P.U 0 0 rStar (Sum.inr a)
            ((vcControlEquiv nu nx h).symm j) * uVec j) =
          ∑ b : Fin (nx - nu), rStar a b * uVirt b :=
      fun a ↦ by rw [← (vcControlEquiv nu nx h).sum_comp]; simp [Fintype.sum_sum_type, uVirt]
    simp_rw [h1, h2]; rfl
  have hS : uVec ⬝ᵥ ((vcMPCProblem P h bV rStar).Sᵀ *ᵥ xk) = uOrig ⬝ᵥ (P.Sᵀ *ᵥ xk) := by
    simp only [dotProduct]; rw [← (vcControlEquiv nu nx h).sum_comp]
    simp [Fintype.sum_sum_type, vcMPCProblem_S_def, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, uOrig]
  have hr : (vcMPCProblem P h bV rStar).r ⬝ᵥ uVec = P.r ⬝ᵥ uOrig := by
    simp only [dotProduct, vcMPCProblem_r_def, Function.comp_apply]
    rw [← (vcControlEquiv nu nx h).sum_comp]; simp [Fintype.sum_sum_type, uOrig]
  rw [hU, hS, hr]; ring

/-- For any `rStar`, the horizon objective of `vcMPCProblem P h bV rStar` on embedded controls
`vcEmbedControl h u` equals `mpcObj P u x`. -/
theorem mpcObj_vcMPCProblem_eq (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    mpcObj (vcMPCProblem P h bV rStar) (vcEmbedControl h u) x = mpcObj P u x := by
  rw [mpcObj_def, mpcObj_def, terminalCost_def, terminalCost_def, vcMPCProblem_qTerm,
    vcMPCProblem_qLinTerm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vc_stageCost_eq_aux]
  have hOrig : (fun a ↦ vcEmbedControl h u k (vcControlEquiv nu nx h (Sum.inl a))) = u k :=
    funext fun a ↦ vcEmbedControl_apply_inl h u k a
  have hVirt : (fun b ↦ vcEmbedControl h u k (vcControlEquiv nu nx h (Sum.inr b))) = 0 :=
    funext fun b ↦ vcEmbedControl_apply_inr h u k b
  rw [hOrig, hVirt, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- Exact global trajectory optimality equivalence between `P` and `vcMPCProblem P h bV rStar`
for any `rStar`. -/
theorem isMinOn_vcMPCProblem_iff (x0 : Fin nx → ℝ)
    (u : Fin T → Fin nu → ℝ) (x : Fin (T + 1) → Fin nx → ℝ) :
    (IsMPCTrajectoryFeasible P x0 u x ∧
        IsMinOn (fun p : (Fin T → Fin nu → ℝ) × (Fin (T + 1) → Fin nx → ℝ) ↦
          mpcObj P p.1 p.2)
          { p | IsMPCTrajectoryFeasible P x0 p.1 p.2 } (u, x)) ↔
      (IsMPCTrajectoryFeasible (vcMPCProblem P h bV rStar) x0 (vcEmbedControl h u) x ∧
        IsMinOn (fun p : (Fin T → Fin nx → ℝ) × (Fin (T + 1) → Fin nx → ℝ) ↦
          mpcObj (vcMPCProblem P h bV rStar) p.1 p.2)
          { p | IsMPCTrajectoryFeasible (vcMPCProblem P h bV rStar) x0 p.1 p.2 }
          (vcEmbedControl h u, x)) := by
  rw [isMPCTrajectoryFeasible_vcMPCProblem_embed_iff, isMinOn_iff, isMinOn_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun ⟨uHat', x'⟩ hp' ↦ ?_⟩
    obtain ⟨hzero', hfeas'⟩ :=
      (isMPCTrajectoryFeasible_vcMPCProblem_iff P h bV rStar x0 uHat' x').mp hp'
    have hle := hmin (vcProjectControl h uHat', x') hfeas'
    dsimp only at hle ⊢
    rwa [mpcObj_vcMPCProblem_eq, ← hzero', mpcObj_vcMPCProblem_eq]
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun ⟨u', x'⟩ hp' ↦ ?_⟩
    have hp_aug := (isMPCTrajectoryFeasible_vcMPCProblem_embed_iff P h bV rStar x0 u' x').mpr hp'
    have hle := hmin (vcEmbedControl h u', x') hp_aug
    dsimp only at hle ⊢
    rwa [mpcObj_vcMPCProblem_eq, mpcObj_vcMPCProblem_eq] at hle

end MulVecAPI

/-- Stacked QP global optimality equivalence between `P` and `vcMPCProblem P h bV rStar` for
positive horizon `0 < T`. -/
theorem isMinOn_vcMPCProblem_stacked_iff {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (hT : 0 < T) (h : nu ≤ nx) (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
    (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ) {x0 : Fin nx → ℝ}
    {u : Fin T → Fin nu → ℝ} {x : Fin (T + 1) → Fin nx → ℝ} (hx0 : x 0 = x0) :
    (IsMPCTrajectoryFeasible P x0 u x ∧
        IsMinOn (fun p : (Fin T → Fin nu → ℝ) × (Fin (T + 1) → Fin nx → ℝ) ↦
          mpcObj P p.1 p.2)
          { p | IsMPCTrajectoryFeasible P x0 p.1 p.2 } (u, x)) ↔
      ((mpcEqMat (vcMPCProblem P h bV rStar) *ᵥ stackedVar (vcEmbedControl h u) x =
            mpcEqVec (vcMPCProblem P h bV rStar) x0 ∧
          ∀ r : MPCIneqIdx T (mi + 2 * (nx - nu)),
            mpcIneqVec (vcMPCProblem P h bV rStar) x0 r ≤
              (mpcIneqMat (vcMPCProblem P h bV rStar) *ᵥ
                stackedVar (vcEmbedControl h u) x) r) ∧
        IsMinOn (mpcObjStacked (vcMPCProblem P h bV rStar) x0)
          { y | mpcEqMat (vcMPCProblem P h bV rStar) *ᵥ y =
              mpcEqVec (vcMPCProblem P h bV rStar) x0 ∧
            ∀ r : MPCIneqIdx T (mi + 2 * (nx - nu)),
              mpcIneqVec (vcMPCProblem P h bV rStar) x0 r ≤
                (mpcIneqMat (vcMPCProblem P h bV rStar) *ᵥ y) r }
          (stackedVar (vcEmbedControl h u) x)) :=
  (isMinOn_vcMPCProblem_iff P h bV rStar x0 u x).trans
    (isMinOn_mpcObj_iff_stacked (vcMPCProblem P h bV rStar) hT hx0)

end AugmentedProblem

end Papers.arxiv_2109_03338
