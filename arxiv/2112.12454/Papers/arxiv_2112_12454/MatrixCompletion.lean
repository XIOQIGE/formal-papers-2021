module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_12454.BilevelDuality
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Reduced Lower-Level SDO Problem and Positive Semidefinite Matrix Completion

Formalization of Section 4.1, Lemma 3, Appendix B, and Lemma 4 of Ken Kobayashi, Yuichi Takano,
and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

## Main declarations

- **Index partition & submatrices (`\eqref{eq:v_partition}`, `\eqref{eq:M_partition}`,
  `\eqref{eq:l2reg}`, `\eqref{eq:Schur2}`)**: `ActiveIdx`, `InactiveIdx`,
  `card_activeIdx_of_mem_binaryCardSet`, `activeIdxOrderIsoFin`, `blockPartitionEquiv`,
  `subvecActive`, `subvecInactive`, `reassembleVec`, `submatActiveActive`, `submatActiveInactive`,
  `submatInactiveActive`, `submatInactiveInactive`,
  `dotProduct_mul_self_eq_subvecActive_dotProduct`, `posDef_submatActiveActive_of_posDef`,
  `quadOverLin_submatActiveInactive_le`, `posDef_schurComplement_inactive`.
- **Reduced dual problem (`\eqref{prob:lower_dual_reduced}`)**: `IsReducedLowerDualFeasible`,
  `reducedLowerDualObj`, `reducedLowerDualVal`, `lowerDualObj_eq_reducedLowerDualObj`.
- **Matrix completion (Lemma 3 / Appendix B & Lemma 4)**: `completedBeta` (`\eqref{def:beta}`),
  `completedBeta_sum_outer_le` (`\eqref{eq:matrix_ineq}`), `exists_completedB`.

## Source correspondence

- `main.tex` Section 4.1 (`\label{sec:matrix_completion}`,
  lines 503–605) and Appendix B (`\label{sec:proof_bar_beta_ineq}`, lines 1167–1259):
  Eqs. `\eqref{eq:l2reg}`, `\eqref{prob:lower_dual_reduced}`, `\eqref{def:beta}`,
  `\eqref{eq:matrix_ineq}`; Lemma 3; and Lemma 4.

## Formalization Notes

None in Section 4.1 or Appendix B.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_12454

/-! ### Active/Inactive Index Partitions, Subvectors, and Submatrices -/

section IndexPartition

/-- Subtype of active asset indices $\mathcal{N}(z) = \{n \in [N] \mid z_n = 1\}$. -/
abbrev ActiveIdx {N : ℕ} (z : Fin N → ℝ) : Type := {n : Fin N // z n = 1}

/-- Subtype of inactive asset indices $\{n \in [N] \mid z_n = 0\}$. -/
abbrev InactiveIdx {N : ℕ} (z : Fin N → ℝ) : Type := {n : Fin N // z n = 0}

/-- For `z ∈ binaryCardSet N k`, the active index subtype `ActiveIdx z` has cardinality `k`. -/
theorem card_activeIdx_of_mem_binaryCardSet {N k : ℕ} {z : Fin N → ℝ}
    (hz : z ∈ binaryCardSet N k) : Fintype.card (ActiveIdx z) = k := by
  classical
  rw [Fintype.card_subtype]
  exact card_filter_eq_one_of_mem_binaryCardSet hz

/-- Order-isomorphism `ActiveIdx z ≃o Fin k` enumerating active indices in increasing order for
`z ∈ binaryCardSet N k`. -/
noncomputable def activeIdxOrderIsoFin {N k : ℕ} {z : Fin N → ℝ}
    (hz : z ∈ binaryCardSet N k) : ActiveIdx z ≃o Fin k := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ z n = 1
  have hs : s.card = k := card_filter_eq_one_of_mem_binaryCardSet hz
  let eSub : ActiveIdx z ≃o s :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩⟩
      invFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact eSub.trans (s.orderIsoOfFin hs).symm

/-- Canonical partition equivalence `ActiveIdx z ⊕ InactiveIdx z ≃ Fin N` for any binary vector
`z` (`Optimization.IsBinaryVec z`). -/
noncomputable def blockPartitionEquiv {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z) :
    ActiveIdx z ⊕ InactiveIdx z ≃ Fin N where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun n := if h1 : z n = 1 then Sum.inl ⟨n, h1⟩ else Sum.inr ⟨n, (hz n).resolve_right h1⟩
  left_inv x := by
    rcases x with ⟨n, hn1⟩ | ⟨n, hn0⟩
    · simp [hn1]
    · have hne : z n ≠ 1 := by linarith
      simp [hne]
  right_inv n := by by_cases h1 : z n = 1 <;> simp [h1]

@[simp, grind =] lemma blockPartitionEquiv_inl {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (i : ActiveIdx z) :
    blockPartitionEquiv hz (Sum.inl i) = i.1 := by rfl

@[simp, grind =] lemma blockPartitionEquiv_inr {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (j : InactiveIdx z) :
    blockPartitionEquiv hz (Sum.inr j) = j.1 := by rfl

@[simp, grind =] lemma blockPartitionEquiv_symm_of_eq_one {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) {n : Fin N} (hn : z n = 1) :
    (blockPartitionEquiv hz).symm n = Sum.inl ⟨n, hn⟩ := by simp [blockPartitionEquiv, hn]

@[simp, grind =] lemma blockPartitionEquiv_symm_of_eq_zero {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) {n : Fin N} (hn : z n = 0) :
    (blockPartitionEquiv hz).symm n = Sum.inr ⟨n, hn⟩ := by
  have hne : z n ≠ 1 := by linarith
  simp [blockPartitionEquiv, hne]

/-- Active subvector $v_z = (v_n)_{z_n = 1}$ (`\eqref{eq:v_partition}`). -/
def subvecActive {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ) : ActiveIdx z → ℝ := fun i ↦ v i.1

lemma subvecActive_def {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ) :
    subvecActive z v = fun i ↦ v i.1 := by rfl

@[simp, grind =] lemma subvecActive_apply {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ)
    (i : ActiveIdx z) : subvecActive z v i = v i.1 := by rfl

/-- Inactive subvector $v_{1-z} = (v_n)_{z_n = 0}$ (`\eqref{eq:v_partition}`). -/
def subvecInactive {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ) : InactiveIdx z → ℝ := fun j ↦ v j.1

lemma subvecInactive_def {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ) :
    subvecInactive z v = fun j ↦ v j.1 := by rfl

@[simp, grind =] lemma subvecInactive_apply {N : ℕ} (z : Fin N → ℝ) (v : Fin N → ℝ)
    (j : InactiveIdx z) : subvecInactive z v j = v j.1 := by rfl

/-- Reassemble a full vector in `Fin N → ℝ` from its active (`ActiveIdx z → ℝ`) and inactive
(`InactiveIdx z → ℝ`) components (`\eqref{eq:v_partition}`). -/
noncomputable def reassembleVec {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (v₁ : ActiveIdx z → ℝ) (v₂ : InactiveIdx z → ℝ) : Fin N → ℝ :=
  fun n ↦ Sum.elim v₁ v₂ ((blockPartitionEquiv hz).symm n)

lemma reassembleVec_def {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (v₁ : ActiveIdx z → ℝ) (v₂ : InactiveIdx z → ℝ) :
    reassembleVec hz v₁ v₂ = fun n ↦ Sum.elim v₁ v₂ ((blockPartitionEquiv hz).symm n) := by rfl

@[simp, grind =] lemma subvecActive_reassembleVec {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (v₁ : ActiveIdx z → ℝ) (v₂ : InactiveIdx z → ℝ) :
    subvecActive z (reassembleVec hz v₁ v₂) = v₁ := by
  ext i; simp [reassembleVec_def, blockPartitionEquiv_symm_of_eq_one hz i.2]

@[simp, grind =] lemma subvecInactive_reassembleVec {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (v₁ : ActiveIdx z → ℝ) (v₂ : InactiveIdx z → ℝ) :
    subvecInactive z (reassembleVec hz v₁ v₂) = v₂ := by
  ext j; simp [reassembleVec_def, blockPartitionEquiv_symm_of_eq_zero hz j.2]

@[simp] lemma reassembleVec_subvecActive_subvecInactive {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (v : Fin N → ℝ) :
    reassembleVec hz (subvecActive z v) (subvecInactive z v) = v := by
  ext n; rcases hz n with h0 | h1
  · simp [reassembleVec_def, blockPartitionEquiv_symm_of_eq_zero, h0]
  · simp [reassembleVec_def, blockPartitionEquiv_symm_of_eq_one, h1]

private lemma dotProduct_reassembleVec {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (u₁ : ActiveIdx z → ℝ) (u₂ : InactiveIdx z → ℝ)
    (v : Fin N → ℝ) :
    reassembleVec hz u₁ u₂ ⬝ᵥ v = u₁ ⬝ᵥ subvecActive z v + u₂ ⬝ᵥ subvecInactive z v := by
  simp only [dotProduct]; rw [← Equiv.sum_comp (blockPartitionEquiv hz)]
  simp [Fintype.sum_sum_type, reassembleVec_def, subvecActive_apply, subvecInactive_apply]

/-- Active-active principal submatrix $M_{z,z}$ (`\eqref{eq:M_partition}`). -/
def submatActiveActive {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (ActiveIdx z) (ActiveIdx z) ℝ := Matrix.of fun i j ↦ M i.1 j.1

lemma submatActiveActive_def {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    submatActiveActive z M = Matrix.of fun i j ↦ M i.1 j.1 := by rfl

@[simp, grind =] lemma submatActiveActive_apply {N : ℕ} (z : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (i j : ActiveIdx z) :
    submatActiveActive z M i j = M i.1 j.1 := by rfl

/-- Active-inactive submatrix $M_{z,1-z}$ (`\eqref{eq:M_partition}`). -/
def submatActiveInactive {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (ActiveIdx z) (InactiveIdx z) ℝ := Matrix.of fun i j ↦ M i.1 j.1

lemma submatActiveInactive_def {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    submatActiveInactive z M = Matrix.of fun i j ↦ M i.1 j.1 := by rfl

@[simp, grind =] lemma submatActiveInactive_apply {N : ℕ} (z : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (i : ActiveIdx z) (j : InactiveIdx z) :
    submatActiveInactive z M i j = M i.1 j.1 := by rfl

/-- Inactive-active submatrix $M_{1-z,z}$ (`\eqref{eq:M_partition}`). -/
def submatInactiveActive {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (InactiveIdx z) (ActiveIdx z) ℝ := Matrix.of fun i j ↦ M i.1 j.1

lemma submatInactiveActive_def {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    submatInactiveActive z M = Matrix.of fun i j ↦ M i.1 j.1 := by rfl

@[simp, grind =] lemma submatInactiveActive_apply {N : ℕ} (z : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (i : InactiveIdx z) (j : ActiveIdx z) :
    submatInactiveActive z M i j = M i.1 j.1 := by rfl

/-- Inactive-inactive principal submatrix $M_{1-z,1-z}$ (`\eqref{eq:M_partition}`). -/
def submatInactiveInactive {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (InactiveIdx z) (InactiveIdx z) ℝ := Matrix.of fun i j ↦ M i.1 j.1

lemma submatInactiveInactive_def {N : ℕ} (z : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    submatInactiveInactive z M = Matrix.of fun i j ↦ M i.1 j.1 := by rfl

@[simp, grind =] lemma submatInactiveInactive_apply {N : ℕ} (z : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (i j : InactiveIdx z) :
    submatInactiveInactive z M i j = M i.1 j.1 := by rfl

lemma submatInactiveActive_transpose_of_isSymm {N : ℕ} (z : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    (submatInactiveActive z M)ᵀ = submatActiveInactive z M := by
  ext i j; simp [Matrix.transpose_apply, hM.apply j.1 i.1]

/-- Block-matrix decomposition `\eqref{eq:M_partition}` under `blockPartitionEquiv hz`. -/
theorem reindex_blockPartitionEquiv_eq_fromBlocks {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm M =
      Matrix.fromBlocks (submatActiveActive z M) (submatActiveInactive z M)
        (submatInactiveActive z M) (submatInactiveInactive z M) := by
  ext (i | i) (j | j) <;> simp

private lemma reindex_vecMulVec_eq_fromBlocks {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (u : Fin N → ℝ) :
    Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
      (Matrix.vecMulVec u u) =
      Matrix.fromBlocks (Matrix.vecMulVec (subvecActive z u) (subvecActive z u))
        (Matrix.vecMulVec (subvecActive z u) (subvecInactive z u))
        (Matrix.vecMulVec (subvecInactive z u) (subvecActive z u))
        (Matrix.vecMulVec (subvecInactive z u) (subvecInactive z u)) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.reindex_apply, Matrix.vecMulVec_apply, subvecActive_apply, subvecInactive_apply]

/-- **Equation `\eqref{eq:l2reg}` (line 519)**: for any binary vector `z`, the active-weighted
quadratic form $z^\top (\omega \circ \omega)$ equals $\omega_z^\top \omega_z$. -/
theorem dotProduct_mul_self_eq_subvecActive_dotProduct {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (ω : Fin N → ℝ) :
    z ⬝ᵥ (ω * ω) = subvecActive z ω ⬝ᵥ subvecActive z ω := by
  simp only [dotProduct, Pi.mul_apply]; rw [← Equiv.sum_comp (blockPartitionEquiv hz)]
  simp only [Fintype.sum_sum_type, blockPartitionEquiv_inl, blockPartitionEquiv_inr,
    subvecActive_apply]
  have h1 : ∑ i : ActiveIdx z, z i.1 * (ω i.1 * ω i.1) = ∑ i : ActiveIdx z, ω i.1 * ω i.1 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [i.2, one_mul]
  have h0 : ∑ j : InactiveIdx z, z j.1 * (ω j.1 * ω j.1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [j.2, zero_mul]
  rw [h1, h0, add_zero]

/-- For a positive definite matrix `sigmaHat`, every principal submatrix
`submatActiveActive z sigmaHat` is positive definite. -/
theorem posDef_submatActiveActive_of_posDef {N : ℕ} (z : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) :
    (submatActiveActive z sigmaHat).PosDef := by
  classical
  have hHerm : (submatActiveActive z sigmaHat).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simpa using (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).apply i.1 j.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let w : Fin N → ℝ := fun n ↦ if h1 : z n = 1 then v ⟨n, h1⟩ else 0
  have hw : w ≠ 0 := fun hw0 ↦ hv <| funext fun i ↦ by
    have hwi := congrFun hw0 i.1; simpa [w, i.2] using hwi
  let p : Fin N → Prop := fun n ↦ z n = 1
  have hw_sum : ∀ f : Fin N → ℝ, (∑ i : ActiveIdx z, v i * f i.1) = ∑ n : Fin N, w n * f n := by
    intro f
    have hsub : ∑ n : Fin N, w n * f n = ∑ n ∈ Finset.univ.filter p, w n * f n := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [w, p]; split_ifs <;> simp
    rw [hsub]
    refine Finset.sum_bij (fun (i : ActiveIdx z) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_filter.mp hn).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [w, i.2])
  have hquad : star v ⬝ᵥ ((submatActiveActive z sigmaHat) *ᵥ v) =
      star w ⬝ᵥ (sigmaHat *ᵥ w) := by
    simp only [star_trivial, dotProduct]
    calc ∑ i : ActiveIdx z, v i * ((submatActiveActive z sigmaHat) *ᵥ v) i
        = ∑ i : ActiveIdx z, v i * (∑ n : Fin N, sigmaHat i.1 n * w n) := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (v i * ·) ?_
          simp only [Matrix.mulVec, dotProduct, submatActiveActive_apply]
          simpa [mul_comm] using hw_sum (fun n ↦ sigmaHat i.1 n)
      _ = ∑ n : Fin N, w n * (sigmaHat *ᵥ w) n := hw_sum (fun n ↦ (sigmaHat *ᵥ w) n)
  rw [hquad]; exact hSigma.dotProduct_mulVec_pos hw

/-- Quadratic-over-linear Loewner bound
`Matrix.quadOverLin (submatActiveInactive z sigmaHat) (submatActiveActive z sigmaHat) ≤
  submatInactiveInactive z sigmaHat` via `Matrix.PosDef.posSemidef_fromBlocks_iff_quadOverLin_le`.
-/
theorem quadOverLin_submatActiveInactive_le {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) :
    Matrix.quadOverLin (submatActiveInactive z sigmaHat) (submatActiveActive z sigmaHat) ≤
      submatInactiveInactive z sigmaHat := by
  have hS₁₁ : (submatActiveActive z sigmaHat).PosDef := posDef_submatActiveActive_of_posDef z hSigma
  rw [← hS₁₁.posSemidef_fromBlocks_iff_quadOverLin_le]
  have hconj : (submatActiveInactive z sigmaHat)ᴴ = submatInactiveActive z sigmaHat := by
    ext i j; simp [Matrix.conjTranspose_apply,
      (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).apply j.1 i.1]
  rw [hconj, ← reindex_blockPartitionEquiv_eq_fromBlocks hz]
  exact (hSigma.submatrix (blockPartitionEquiv hz).injective).posSemidef

/-- **Schur Complement Positive Definiteness `\eqref{eq:Schur2}` (Appendix B, line 1221)**:
when `sigmaHat.PosDef` and `z` is binary,
$\hat{\Sigma}_{22} - \hat{\Sigma}_{21}\hat{\Sigma}_{11}^{-1}\hat{\Sigma}_{21}^\top \succ 0$. -/
theorem posDef_schurComplement_inactive {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) :
    (submatInactiveInactive z sigmaHat -
      submatInactiveActive z sigmaHat * (submatActiveActive z sigmaHat)⁻¹ *
        (submatInactiveActive z sigmaHat)ᵀ).PosDef := by
  let S₁₁ := submatActiveActive z sigmaHat; let S₁₂ := submatActiveInactive z sigmaHat
  let S₂₁ := submatInactiveActive z sigmaHat; let S₂₂ := submatInactiveInactive z sigmaHat
  have hS₁₁ : S₁₁.PosDef := posDef_submatActiveActive_of_posDef z hSigma
  let _ : Invertible S₁₁ := hS₁₁.isUnit.invertible
  have hS₂₁_tr : S₂₁ᵀ = S₁₂ := submatInactiveActive_transpose_of_isSymm z hSigma.isHermitian
  have hS₁₁_inv_symm : (S₁₁⁻¹)ᵀ = S₁₁⁻¹ := Matrix.isHermitian_iff_isSymm.mp hS₁₁.isHermitian.inv
  have hHerm : (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    have h22 : S₂₂ j i = S₂₂ i j := by
      simp [S₂₂, submatInactiveInactive_apply,
        (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).apply j.1 i.1]
    have htr : (S₂₁ * S₁₁⁻¹ * S₂₁ᵀ)ᵀ = S₂₁ * S₁₁⁻¹ * S₂₁ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS₁₁_inv_symm,
        Matrix.mul_assoc]
    have htr_ij := congrFun (congrFun htr j) i
    simp only [Matrix.sub_apply, Matrix.transpose_apply] at htr_ij ⊢; linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun u hu ↦ ?_
  let v₁ : ActiveIdx z → ℝ := -(S₁₁⁻¹ *ᵥ (S₁₂ *ᵥ u))
  let w : ActiveIdx z ⊕ InactiveIdx z → ℝ := Sum.elim v₁ u
  have hw : w ≠ 0 := fun hw0 ↦ hu (funext fun j ↦ congrFun hw0 (Sum.inr j))
  have hblocks_pd : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosDef := by
    rw [← reindex_blockPartitionEquiv_eq_fromBlocks hz]
    exact hSigma.submatrix (blockPartitionEquiv hz).injective
  have hpos : 0 < star w ⬝ᵥ ((Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) *ᵥ w) :=
    hblocks_pd.dotProduct_mulVec_pos hw
  have hS₁₁_v₁ : S₁₁ *ᵥ v₁ = -(S₁₂ *ᵥ u) := by
    dsimp [v₁]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible S₁₁,
      Matrix.one_mulVec]
  have hquad_eq : star w ⬝ᵥ ((Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) *ᵥ w) =
      star u ⬝ᵥ ((S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᵀ) *ᵥ u) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, w,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    have hsum1 : ∑ i : ActiveIdx z,
        v₁ i * ((∑ j : ActiveIdx z, S₁₁ i j * v₁ j) + ∑ j : InactiveIdx z, S₁₂ i j * u j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun hS₁₁_v₁ i; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at hi
      have hz0 : (∑ j : ActiveIdx z, S₁₁ i j * v₁ j) + ∑ j : InactiveIdx z, S₁₂ i j * u j = 0 := by
        linarith
      rw [hz0, mul_zero]
    have hschur_u : u ⬝ᵥ ((S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᵀ) *ᵥ u) =
        u ⬝ᵥ (S₂₂ *ᵥ u) + u ⬝ᵥ (S₂₁ *ᵥ v₁) := by
      have hvec : (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᵀ) *ᵥ u = S₂₂ *ᵥ u + S₂₁ *ᵥ v₁ := by
        ext j; simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply, v₁, hS₂₁_tr,
          Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        rw [Matrix.mul_assoc]; exact sub_eq_add_neg _ _
      rw [hvec]; simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [dotProduct, Matrix.mulVec] at hschur_u
    rw [hsum1, zero_add, hschur_u]; simp only [mul_add, Finset.sum_add_distrib, add_comm]
  rw [← hquad_eq]; exact hpos

end IndexPartition

/-! ### Reduced Lower-Level Dual Problem (`\eqref{prob:lower_dual_reduced}`) -/

section ReducedLowerDual

/-- Feasibility predicate for the reduced lower-level dual SDO problem
`\eqref{prob:lower_dual_reduced}` (lines 526–545). -/
def IsReducedLowerDualFeasible {N L : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ : ℝ) (a : Fin L → ℝ) (z : Fin N → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ) : Prop :=
  (∀ ℓ : Fin L, (B₁₁ ℓ).IsSymm) ∧
    (∀ i : ActiveIdx z, (∑ ℓ : Fin L, a ℓ • β₁ ℓ) i + π ≤ ω₁ i) ∧
    (∑ ℓ : Fin L, B₁₁ ℓ =
      κ₂ • submatActiveActive z sigmaHat -
        Matrix.vecMulVec (subvecActive z μhat) (subvecActive z μhat) +
        Matrix.vecMulVec (subvecActive z μhat) (∑ ℓ : Fin L, β₁ ℓ) +
        Matrix.vecMulVec (∑ ℓ : Fin L, β₁ ℓ) (subvecActive z μhat)) ∧
    (∑ ℓ : Fin L, β₁ ℓ = lam₁ + subvecActive z μhat) ∧ (1 - ∑ ℓ : Fin L, η ℓ = 0) ∧
    (∀ ℓ : Fin L,
      (Matrix.fromBlocks (B₁₁ ℓ) (Matrix.replicateCol Unit (β₁ ℓ))
        (Matrix.replicateRow Unit (β₁ ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) ∧
    (Matrix.fromBlocks (submatActiveActive z sigmaHat) (Matrix.replicateCol Unit lam₁)
      (Matrix.replicateRow Unit lam₁) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef

@[simp, grind =] lemma isReducedLowerDualFeasible_iff {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a : Fin L → ℝ} {z : Fin N → ℝ}
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ} :
    IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π ↔
      (∀ ℓ : Fin L, (B₁₁ ℓ).IsSymm) ∧
        (∀ i : ActiveIdx z, (∑ ℓ : Fin L, a ℓ • β₁ ℓ) i + π ≤ ω₁ i) ∧
        (∑ ℓ : Fin L, B₁₁ ℓ =
          κ₂ • submatActiveActive z sigmaHat -
            Matrix.vecMulVec (subvecActive z μhat) (subvecActive z μhat) +
            Matrix.vecMulVec (subvecActive z μhat) (∑ ℓ : Fin L, β₁ ℓ) +
            Matrix.vecMulVec (∑ ℓ : Fin L, β₁ ℓ) (subvecActive z μhat)) ∧
        (∑ ℓ : Fin L, β₁ ℓ = lam₁ + subvecActive z μhat) ∧ (1 - ∑ ℓ : Fin L, η ℓ = 0) ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks (B₁₁ ℓ) (Matrix.replicateCol Unit (β₁ ℓ))
            (Matrix.replicateRow Unit (β₁ ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) ∧
        (Matrix.fromBlocks (submatActiveActive z sigmaHat) (Matrix.replicateCol Unit lam₁)
          (Matrix.replicateRow Unit lam₁) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef := by
  rfl

/-- Objective function of the reduced lower-level dual problem `\eqref{prob:lower_dual_reduced}`
(line 528). -/
noncomputable def reducedLowerDualObj {N L : ℕ} (γ : ℝ) (b : Fin L → ℝ) (z : Fin N → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ) : ℝ :=
  -((γ / 2) * (ω₁ ⬝ᵥ ω₁)) - (∑ ℓ : Fin L, η ℓ * b ℓ) + π

lemma reducedLowerDualObj_def {N L : ℕ} (γ : ℝ) (b : Fin L → ℝ) (z : Fin N → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ) :
    reducedLowerDualObj γ b z ω₁ η π =
      -((γ / 2) * (ω₁ ⬝ᵥ ω₁)) - (∑ ℓ : Fin L, η ℓ * b ℓ) + π := by rfl

/-- Optimal objective value $f'(z)$ of the reduced lower-level dual SDO problem
`\eqref{prob:lower_dual_reduced}` (line 528). -/
noncomputable def reducedLowerDualVal {N L : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (ω₁ : ActiveIdx z → ℝ)
    (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ),
    IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π ∧
      v = reducedLowerDualObj γ b z ω₁ η π}

lemma reducedLowerDualVal_def {N L : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) :
    reducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z =
      sSup {v : ℝ | ∃ (ω₁ : ActiveIdx z → ℝ)
        (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ)
        (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ),
        IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π ∧
          v = reducedLowerDualObj γ b z ω₁ η π} := by rfl

/-- For any binary `z`, the full lower-level dual objective `lowerDualObj` at `ω` equals the
reduced objective `reducedLowerDualObj` at `subvecActive z ω` (`\eqref{eq:l2reg}`). -/
theorem lowerDualObj_eq_reducedLowerDualObj {N L : ℕ} (γ : ℝ) (b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z) (ω : Fin N → ℝ) (η : Fin L → ℝ) (π : ℝ) :
    lowerDualObj γ b z ω η π = reducedLowerDualObj γ b z (subvecActive z ω) η π := by
  rw [lowerDualObj_def, reducedLowerDualObj_def,
    dotProduct_mul_self_eq_subvecActive_dotProduct hz ω]

end ReducedLowerDual

/-! ### Matrix Completion Lemmas (Lemma 3 / Appendix B and Lemma 4) -/

section MatrixCompletionLemmas

lemma arrow_quad_form {m : Type*} [Fintype m]
    (B : Matrix m m ℝ) (v : m → ℝ) (c : ℝ) (w : m ⊕ Unit → ℝ) :
    star w ⬝ᵥ (Matrix.fromBlocks B (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)) *ᵥ w =
      (fun i ↦ w (Sum.inl i)) ⬝ᵥ (B *ᵥ (fun i ↦ w (Sum.inl i))) +
        2 * w (Sum.inr ()) * (v ⬝ᵥ (fun i ↦ w (Sum.inl i))) + c * w (Sum.inr ()) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.of_apply]
  have h1 : ∑ i : m, w (Sum.inl i) *
      ((∑ j : m, B i j * w (Sum.inl j)) + v i * w (Sum.inr ())) =
      (∑ i : m, w (Sum.inl i) * ∑ j : m, B i j * w (Sum.inl j)) +
        w (Sum.inr ()) * ∑ i : m, v i * w (Sum.inl i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]; ring

lemma nonneg_of_arrow_posSemidef {m : Type*} [Finite m]
    {B : Matrix m m ℝ} {v : m → ℝ} {c : ℝ}
    (hPSD : (Matrix.fromBlocks B (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef) : 0 ≤ c := by
  cases nonempty_fintype m
  have h := hPSD.dotProduct_mulVec_nonneg (Sum.elim 0 fun _ ↦ (1 : ℝ))
  rw [arrow_quad_form] at h; simpa using h

lemma eq_zero_of_arrow_posSemidef_zero {m : Type*} [Finite m]
    {B : Matrix m m ℝ} {v : m → ℝ}
    (hPSD : (Matrix.fromBlocks B (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ (0 : ℝ))).PosSemidef) :
    v = 0 := by
  cases nonempty_fintype m
  classical
  ext i; by_contra hvi
  let t : ℝ := -(B i i + 1) / (2 * v i)
  have h := hPSD.dotProduct_mulVec_nonneg (Sum.elim (Pi.single i (1 : ℝ)) fun _ ↦ t)
  rw [arrow_quad_form] at h
  have hBii : (Pi.single i (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single i (1 : ℝ)) = B i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hvi_dot : v ⬝ᵥ Pi.single i (1 : ℝ) = v i := by simp [dotProduct, Pi.single_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, hBii, hvi_dot, zero_mul, add_zero] at h
  have hcancel : 2 * t * v i = -(B i i + 1) := by
    dsimp [t]; field_simp [hvi]; rw [mul_div_cancel_right₀ _ hvi]
  linarith

private lemma quad_vecMulVec_self {m : Type*} [Fintype m] (v u : m → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec v v *ᵥ u) = (v ⬝ᵥ u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  calc ∑ i : m, u i * ∑ j : m, v i * v j * u j
      = ∑ i : m, ∑ j : m, (v i * u i) * (v j * u j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : m, v i * u i) * (∑ j : m, v j * u j) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (v ⬝ᵥ u) ^ 2 := by rw [sq]; rfl

private lemma vecMulVec_div_le_of_arrow_posSemidef {m : Type*} [Finite m]
    {B : Matrix m m ℝ} {v : m → ℝ} {c : ℝ} (hc : 0 < c)
    (hPSD : (Matrix.fromBlocks B (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef) :
    c⁻¹ • Matrix.vecMulVec v v ≤ B := by
  cases nonempty_fintype m; rw [Matrix.le_iff]
  have hHerm : (B - c⁻¹ • Matrix.vecMulVec v v).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hBsymm : B.IsSymm := by
      ext i j
      simpa using (Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian).apply (Sum.inl i) (Sum.inl j)
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hBsymm.apply i j, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  let t : ℝ := -c⁻¹ * (v ⬝ᵥ u)
  have h := hPSD.dotProduct_mulVec_nonneg (Sum.elim u fun _ ↦ t)
  rw [arrow_quad_form] at h
  have houter : u ⬝ᵥ ((c⁻¹ • Matrix.vecMulVec v v) *ᵥ u) = c⁻¹ * (v ⬝ᵥ u) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_vecMulVec_self]
  have hsub : u ⬝ᵥ ((B - c⁻¹ • Matrix.vecMulVec v v) *ᵥ u) =
      u ⬝ᵥ (B *ᵥ u) - u ⬝ᵥ ((c⁻¹ • Matrix.vecMulVec v v) *ᵥ u) := by
    simp only [Matrix.sub_mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [star_trivial, hsub, houter, Sum.elim_inl, Sum.elim_inr] at h ⊢
  have htid : 2 * t * (v ⬝ᵥ u) + c * t ^ 2 = -(c⁻¹ * (v ⬝ᵥ u) ^ 2) := by
    dsimp [t]; field_simp [hc.ne']; ring
  linarith

private lemma arrow_rankOne_posSemidef {m : Type*} [Finite m]
    (v : m → ℝ) {c : ℝ} (hc : 0 < c) :
    (Matrix.fromBlocks (c⁻¹ • Matrix.vecMulVec v v) (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef := by
  cases nonempty_fintype m
  have hHerm : (Matrix.fromBlocks (c⁻¹ • Matrix.vecMulVec v v) (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
    · simp
    · simp
    · rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [arrow_quad_form]
  let u : m → ℝ := fun i ↦ w (Sum.inl i); let t : ℝ := w (Sum.inr ())
  have houter : u ⬝ᵥ ((c⁻¹ • Matrix.vecMulVec v v) *ᵥ u) = c⁻¹ * (v ⬝ᵥ u) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_vecMulVec_self]
  change 0 ≤ u ⬝ᵥ ((c⁻¹ • Matrix.vecMulVec v v) *ᵥ u) + 2 * t * (v ⬝ᵥ u) + c * t ^ 2
  rw [houter]
  have hid : c⁻¹ * (v ⬝ᵥ u) ^ 2 + 2 * t * (v ⬝ᵥ u) + c * t ^ 2 =
      c⁻¹ * (v ⬝ᵥ u + c * t) ^ 2 := by field_simp [hc.ne']; ring
  rw [hid]; exact mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg _)

private lemma sum_outer_centered_expand {m : Type*} {L : ℕ}
    (sPos : Finset (Fin L)) (u : Fin L → m → ℝ) (μ : m → ℝ) (η : Fin L → ℝ)
    (hpos : ∀ ℓ ∈ sPos, 0 < η ℓ) (hη : ∑ ℓ ∈ sPos, η ℓ = 1)
    (hu : ∑ ℓ ∈ sPos, u ℓ = ∑ ℓ : Fin L, u ℓ) :
    (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (u ℓ - η ℓ • μ) (u ℓ - η ℓ • μ)) =
      (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (u ℓ) (u ℓ)) -
        Matrix.vecMulVec (∑ ℓ : Fin L, u ℓ) μ -
        Matrix.vecMulVec μ (∑ ℓ : Fin L, u ℓ) + Matrix.vecMulVec μ μ := by
  have hterm : ∀ ℓ ∈ sPos,
      (η ℓ)⁻¹ • Matrix.vecMulVec (u ℓ - η ℓ • μ) (u ℓ - η ℓ • μ) =
        (η ℓ)⁻¹ • Matrix.vecMulVec (u ℓ) (u ℓ) -
          Matrix.vecMulVec (u ℓ) μ - Matrix.vecMulVec μ (u ℓ) + η ℓ • Matrix.vecMulVec μ μ := by
    intro ℓ hℓ; have hne : η ℓ ≠ 0 := (hpos ℓ hℓ).ne'; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]; ring
  rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ ℓ ∈ sPos, Matrix.vecMulVec (u ℓ) μ) = Matrix.vecMulVec (∑ ℓ : Fin L, u ℓ) μ := by
    rw [← hu]; ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Finset.sum_mul]
  have hs2 : (∑ ℓ ∈ sPos, Matrix.vecMulVec μ (u ℓ)) = Matrix.vecMulVec μ (∑ ℓ : Fin L, u ℓ) := by
    rw [← hu]; ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Finset.mul_sum]
  have hs3 : (∑ ℓ ∈ sPos, η ℓ • Matrix.vecMulVec μ μ) = Matrix.vecMulVec μ μ := by
    rw [← Finset.sum_smul, hη, one_smul]
  rw [hs1, hs2, hs3]

/-- Completed multiplier vectors $\bar{\beta}^{(\ell)}$ (`\eqref{def:beta}`, lines 557–564)
reconstructed from reduced vectors $\beta_z^{(\ell)}$ and $\eta^{(\ell)}$. -/
noncomputable def completedBeta {N L : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (ℓ : Fin L) : Fin N → ℝ :=
  reassembleVec hz (β₁ ℓ)
    (submatInactiveActive z sigmaHat *ᵥ
      ((submatActiveActive z sigmaHat)⁻¹ *ᵥ (β₁ ℓ - η ℓ • subvecActive z μhat)) +
      η ℓ • subvecInactive z μhat)

lemma completedBeta_def {N L : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (ℓ : Fin L) :
    completedBeta hz μhat sigmaHat β₁ η ℓ =
      reassembleVec hz (β₁ ℓ)
        (submatInactiveActive z sigmaHat *ᵥ
          ((submatActiveActive z sigmaHat)⁻¹ *ᵥ (β₁ ℓ - η ℓ • subvecActive z μhat)) +
          η ℓ • subvecInactive z μhat) := by rfl

@[simp, grind =] lemma subvecActive_completedBeta {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (ℓ : Fin L) :
    subvecActive z (completedBeta hz μhat sigmaHat β₁ η ℓ) = β₁ ℓ := by
  rw [completedBeta_def, subvecActive_reassembleVec]

@[simp, grind =] lemma subvecInactive_completedBeta {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (ℓ : Fin L) :
    subvecInactive z (completedBeta hz μhat sigmaHat β₁ η ℓ) =
      submatInactiveActive z sigmaHat *ᵥ
        ((submatActiveActive z sigmaHat)⁻¹ *ᵥ (β₁ ℓ - η ℓ • subvecActive z μhat)) +
        η ℓ • subvecInactive z μhat := by
  rw [completedBeta_def, subvecInactive_reassembleVec]

lemma completedBeta_eq_zero_of_eq_zero {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {ℓ : Fin L}
    (hβ : β₁ ℓ = 0) (hη : η ℓ = 0) :
    completedBeta hz μhat sigmaHat β₁ η ℓ = 0 := by
  ext n; rcases hz n with h0 | h1
  · have h := congrFun (subvecInactive_completedBeta hz μhat sigmaHat β₁ η ℓ) ⟨n, h0⟩
    simp only [subvecInactive_apply, hβ, hη, sub_zero, zero_smul, Matrix.mulVec_zero,
      add_zero, Pi.zero_apply] at h; exact h
  · have h := congrFun (subvecActive_completedBeta hz μhat sigmaHat β₁ η ℓ) ⟨n, h1⟩
    simp only [subvecActive_apply, hβ, Pi.zero_apply] at h; exact h

/-- **Lemma 3 (`\label{lem:bar_beta_ineq}`, lines 554–569; Appendix B, lines 1167–1259)**:
for any feasible solution to `\eqref{prob:lower_dual_reduced}` at binary `z`, with
`sigmaHat.PosDef` and `0 ≤ κ₂`, the completed vectors $\bar{\beta}^{(\ell)}$ satisfy
$$\kappa_2 \hat{\Sigma} \succeq \sum_{\ell \in [L] : \eta^{(\ell)} > 0}
  \frac{1}{\eta^{(\ell)}} (\bar{\beta}^{(\ell)} - \eta^{(\ell)}\hat{\mu})
  (\bar{\beta}^{(\ell)} - \eta^{(\ell)}\hat{\mu})^\top.$$ -/
theorem completedBeta_sum_outer_le {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {a : Fin L → ℝ}
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π) :
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ 0 < η ℓ),
        (η ℓ)⁻¹ • Matrix.vecMulVec
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) ≤
      κ₂ • sigmaHat := by
  classical
  rcases hfeas with ⟨_, _, hBeq, _, hηeq, hLMI_B, _⟩
  let S₁₁ := submatActiveActive z sigmaHat; let S₁₂ := submatActiveInactive z sigmaHat
  let S₂₁ := submatInactiveActive z sigmaHat; let S₂₂ := submatInactiveInactive z sigmaHat
  have hS₁₁ : S₁₁.PosDef := posDef_submatActiveActive_of_posDef z hSigma
  let _ : Invertible S₁₁ := hS₁₁.isUnit.invertible
  have hS₂₁_tr : S₂₁ᵀ = S₁₂ := submatInactiveActive_transpose_of_isSymm z hSigma.isHermitian
  let sPos : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L ↦ 0 < η ℓ
  have hη_nonneg : ∀ ℓ : Fin L, 0 ≤ η ℓ := fun ℓ ↦ nonneg_of_arrow_posSemidef (hLMI_B ℓ)
  have hβ_zero : ∀ ℓ : Fin L, η ℓ = 0 → β₁ ℓ = 0 := by
    intro ℓ h0; have hL := hLMI_B ℓ; rw [h0] at hL; exact eq_zero_of_arrow_posSemidef_zero hL
  have hη_sum : ∑ ℓ ∈ sPos, η ℓ = 1 := by
    have h1 : ∑ ℓ ∈ sPos, η ℓ = ∑ ℓ : Fin L, η ℓ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs with hpos
      · rfl
      · exact (le_antisymm (not_lt.mp hpos) (hη_nonneg ℓ)).symm
    linarith
  have hβ_sum : ∑ ℓ ∈ sPos, β₁ ℓ = ∑ ℓ : Fin L, β₁ ℓ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hpos
    · rfl
    · exact (hβ_zero ℓ (le_antisymm (not_lt.mp hpos) (hη_nonneg ℓ))).symm
  let μ₁ := subvecActive z μhat
  let φ₁ : Fin L → ActiveIdx z → ℝ := fun ℓ ↦ β₁ ℓ - η ℓ • μ₁
  let Ψ : Matrix (InactiveIdx z) (ActiveIdx z) ℝ := S₂₁ * S₁₁⁻¹
  let Φ : Matrix (ActiveIdx z) (ActiveIdx z) ℝ :=
    ∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)
  have hΦ_le : Φ ≤ κ₂ • S₁₁ := by
    have hΦ_expand := sum_outer_centered_expand sPos β₁ μ₁ η
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2) hη_sum hβ_sum
    have hschur1 : (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (β₁ ℓ) (β₁ ℓ)) ≤
        ∑ ℓ : Fin L, B₁₁ ℓ := by
      have h1 : (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (β₁ ℓ) (β₁ ℓ)) ≤ ∑ ℓ ∈ sPos, B₁₁ ℓ :=
        Finset.sum_le_sum fun ℓ hℓ ↦
          vecMulVec_div_le_of_arrow_posSemidef (Finset.mem_filter.mp hℓ).2 (hLMI_B ℓ)
      have h2 : ∑ ℓ ∈ sPos, B₁₁ ℓ ≤ ∑ ℓ : Fin L, B₁₁ ℓ := by
        rw [Matrix.le_iff]
        have hdiff : (∑ ℓ : Fin L, B₁₁ ℓ) - ∑ ℓ ∈ sPos, B₁₁ ℓ =
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ¬ 0 < η ℓ), B₁₁ ℓ := by
          rw [sub_eq_iff_eq_add, add_comm,
            Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ℓ : Fin L ↦ 0 < η ℓ)]
        rw [hdiff]
        refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
          Matrix.PosSemidef.zero fun ℓ _ ↦ ?_
        have hL := hLMI_B ℓ
        have hHermB : (B₁₁ ℓ).IsHermitian := by
          rw [Matrix.isHermitian_iff_isSymm]; ext i j
          simpa using
            (Matrix.isHermitian_iff_isSymm.mp hL.isHermitian).apply (Sum.inl i) (Sum.inl j)
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermB fun u ↦ ?_
        have hu := hL.dotProduct_mulVec_nonneg (Sum.elim u 0)
        rw [arrow_quad_form] at hu; simpa using hu
      exact h1.trans h2
    dsimp [Φ, φ₁, μ₁, S₁₁]; rw [hΦ_expand]; rw [hBeq] at hschur1; rw [Matrix.le_iff] at hschur1 ⊢
    convert hschur1 using 1; abel
  have hschur2 : Ψ * S₁₁ * Ψᵀ ≤ S₂₂ := by
    have hpd := posDef_schurComplement_inactive hz hSigma
    have hS₁₁_inv_symm : (S₁₁⁻¹)ᵀ = S₁₁⁻¹ := Matrix.isHermitian_iff_isSymm.mp hS₁₁.isHermitian.inv
    rw [Matrix.le_iff]
    have heq : S₂₂ - Ψ * S₁₁ * Ψᵀ = S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᵀ := by
      dsimp [Ψ]; rw [Matrix.transpose_mul, hS₁₁_inv_symm, ← Matrix.mul_assoc,
        Matrix.mul_assoc S₂₁ S₁₁⁻¹ S₁₁, Matrix.inv_mul_of_invertible S₁₁, Matrix.mul_one]
    rw [heq]; exact hpd.posSemidef
  have hreindex_lhs :
      Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
        (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) =
        Matrix.fromBlocks Φ (Φ * Ψᵀ) (Ψ * Φ) (Ψ * Φ * Ψᵀ) := by
    have hterm_reidx : ∀ ℓ : Fin L,
        Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
          ((η ℓ)⁻¹ • Matrix.vecMulVec
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) =
          Matrix.fromBlocks ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ))
            (((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)) * Ψᵀ)
            (Ψ * ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)))
            (Ψ * ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)) * Ψᵀ) := by
      intro ℓ
      have hsmul : Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
          ((η ℓ)⁻¹ • Matrix.vecMulVec
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) =
          (η ℓ)⁻¹ • Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
            (Matrix.vecMulVec (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
              (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) := by ext a b; rfl
      rw [hsmul, reindex_vecMulVec_eq_fromBlocks hz]
      have ha : subvecActive z (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat) = φ₁ ℓ := by
        ext i; simpa [φ₁, μ₁] using congrFun (subvecActive_completedBeta hz μhat sigmaHat β₁ η ℓ) i
      have hb : subvecInactive z (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat) =
          Ψ *ᵥ φ₁ ℓ := by
        ext j; have hj := congrFun (subvecInactive_completedBeta hz μhat sigmaHat β₁ η ℓ) j
        simp only [subvecInactive_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [hj]; dsimp [Ψ, φ₁, μ₁, S₂₁, S₁₁]
        simp only [subvecInactive_apply, add_sub_cancel_right, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [ha, hb]; ext (i | i) (j | j)
      · simp
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hentry : ∀ (a b : ActiveIdx z ⊕ InactiveIdx z),
        Matrix.reindex (blockPartitionEquiv hz).symm (blockPartitionEquiv hz).symm
          (∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) a b =
          ∑ ℓ ∈ sPos, Matrix.fromBlocks ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ))
            (((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)) * Ψᵀ)
            (Ψ * ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)))
            (Ψ * ((η ℓ)⁻¹ • Matrix.vecMulVec (φ₁ ℓ) (φ₁ ℓ)) * Ψᵀ) a b := by
      intro a b
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        have h := congrFun (congrFun (hterm_reidx ℓ) a) b
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply] at h; exact h
    ext (i | i) (j | j)
    · rw [hentry]; simp only [Φ, Matrix.fromBlocks_apply₁₁, Matrix.sum_apply]
    · rw [hentry]; simp only [Φ, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.sum_apply]
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    · rw [hentry]; simp only [Φ, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.sum_apply]
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    · rw [hentry]; simp only [Φ, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.sum_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]; refine congrArg (· * Ψᵀ k j) ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  have hblocks_le :
      Matrix.fromBlocks Φ (Φ * Ψᵀ) (Ψ * Φ) (Ψ * Φ * Ψᵀ) ≤
        κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ := by
    let P : Matrix (ActiveIdx z ⊕ InactiveIdx z) (ActiveIdx z) ℝ := Matrix.fromRows 1 Ψ
    have hP_conj : ∀ M : Matrix (ActiveIdx z) (ActiveIdx z) ℝ,
        P * M * Pᵀ = Matrix.fromBlocks M (M * Ψᵀ) (Ψ * M) (Ψ * M * Ψᵀ) := by
      intro M; ext (i | i) (j | j) <;>
        simp [P, Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.transpose_apply, Matrix.one_apply]
    have hP_Sig : P * (κ₂ • S₁₁) * Pᵀ = κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ (Ψ * S₁₁ * Ψᵀ) := by
      have hS₁₁_inv_symm : (S₁₁⁻¹)ᵀ = S₁₁⁻¹ :=
        Matrix.isHermitian_iff_isSymm.mp hS₁₁.isHermitian.inv
      have h1 : S₁₁ * Ψᵀ = S₁₂ := by
        dsimp [Ψ]; rw [Matrix.transpose_mul, hS₁₁_inv_symm, ← Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible S₁₁, Matrix.one_mul, hS₂₁_tr]
      have h2 : Ψ * S₁₁ = S₂₁ := by
        dsimp [Ψ]; rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible S₁₁, Matrix.mul_one]
      rw [hP_conj (κ₂ • S₁₁), Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
      ext (i | i) (j | j) <;> simp
    have hconj_le : P * Φ * Pᵀ ≤ P * (κ₂ • S₁₁) * Pᵀ := by
      rw [Matrix.le_iff] at hΦ_le ⊢
      have hdiff : P * (κ₂ • S₁₁) * Pᵀ - P * Φ * Pᵀ = P * (κ₂ • S₁₁ - Φ) * Pᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΦ_le.mul_mul_conjTranspose_same P
    rw [← hP_conj Φ]; refine hconj_le.trans ?_; rw [hP_Sig, Matrix.le_iff] at *
    have hdiff2 : κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ -
        κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ (Ψ * S₁₁ * Ψᵀ) =
        κ₂ • Matrix.fromBlocks 0 0 0 (S₂₂ - Ψ * S₁₁ * Ψᵀ) := by
      ext (i | i) (j | j) <;> simp [sub_eq_add_neg, mul_add]
    rw [hdiff2]; refine Matrix.PosSemidef.smul ?_ hκ₂
    let Q : Matrix (InactiveIdx z) (ActiveIdx z ⊕ InactiveIdx z) ℝ := Matrix.fromCols 0 1
    have hQ_eq : Qᵀ * (S₂₂ - Ψ * S₁₁ * Ψᵀ) * Q = Matrix.fromBlocks 0 0 0 (S₂₂ - Ψ * S₁₁ * Ψᵀ) := by
      ext (i | i) (j | j) <;>
        simp [Q, Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.transpose_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hQ_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hschur2.conjTranspose_mul_mul_same Q
  let e := (blockPartitionEquiv hz).symm
  have hreidx_diff :
      Matrix.reindex e e (κ₂ • sigmaHat -
        ∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)) =
        κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ -
          Matrix.fromBlocks Φ (Φ * Ψᵀ) (Ψ * Φ) (Ψ * Φ * Ψᵀ) := by
    rw [← hreindex_lhs, ← reindex_blockPartitionEquiv_eq_fromBlocks hz]
    ext a b; simp [e, Matrix.reindex_apply, Matrix.sub_apply, Matrix.smul_apply]
  have hback :
      (Matrix.reindex e e (κ₂ • sigmaHat -
        ∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
          (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat))).reindex e.symm e.symm =
        κ₂ • sigmaHat -
          ∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat)
            (completedBeta hz μhat sigmaHat β₁ η ℓ - η ℓ • μhat) := by ext n m; simp
  have hpsd_blocks :
      (κ₂ • Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ -
        Matrix.fromBlocks Φ (Φ * Ψᵀ) (Ψ * Φ) (Ψ * Φ * Ψᵀ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hblocks_le)
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, ← hback, hreidx_diff]
  exact hpsd_blocks.submatrix e

/-- **Lemma 4 (`\label{lem:B_completion}`, lines 575–605)**: for any feasible solution to
`\eqref{prob:lower_dual_reduced}` at binary `z`, with `sigmaHat.PosDef` and `0 ≤ κ₂`, there exists
`BBar : Fin L → Matrix (Fin N) (Fin N) ℝ` such that `(BBar, completedBeta ...)` satisfies
`\eqref{dual_const_eq:1}` and `\eqref{dual_const_sd:1}` (including symmetry `(BBar ℓ).IsSymm`). -/
theorem exists_completedB {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {a : Fin L → ℝ}
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π) :
    ∃ BBar : Fin L → Matrix (Fin N) (Fin N) ℝ,
      (∀ ℓ : Fin L, (BBar ℓ).IsSymm) ∧
      (∑ ℓ : Fin L, BBar ℓ =
        κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
          Matrix.vecMulVec μhat (∑ ℓ : Fin L, completedBeta hz μhat sigmaHat β₁ η ℓ) +
          Matrix.vecMulVec (∑ ℓ : Fin L, completedBeta hz μhat sigmaHat β₁ η ℓ) μhat) ∧
      (∀ ℓ : Fin L,
        (Matrix.fromBlocks (BBar ℓ)
          (Matrix.replicateCol Unit (completedBeta hz μhat sigmaHat β₁ η ℓ))
          (Matrix.replicateRow Unit (completedBeta hz μhat sigmaHat β₁ η ℓ))
          (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) := by
  classical
  have hlem3 := completedBeta_sum_outer_le hz μhat hSigma hκ₂ hfeas
  rcases hfeas with ⟨_, _, _, _, hηeq, hLMI_B, _⟩
  let βBar : Fin L → Fin N → ℝ := completedBeta hz μhat sigmaHat β₁ η
  let sPos : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L ↦ 0 < η ℓ
  have hη_nonneg : ∀ ℓ : Fin L, 0 ≤ η ℓ := fun ℓ ↦ nonneg_of_arrow_posSemidef (hLMI_B ℓ)
  have hβ_zero : ∀ ℓ : Fin L, η ℓ = 0 → β₁ ℓ = 0 := by
    intro ℓ h0; have hL := hLMI_B ℓ; rw [h0] at hL; exact eq_zero_of_arrow_posSemidef_zero hL
  have hβBar_zero : ∀ ℓ : Fin L, η ℓ = 0 → βBar ℓ = 0 := fun ℓ h0 ↦
    completedBeta_eq_zero_of_eq_zero hz μhat sigmaHat (hβ_zero ℓ h0) h0
  have hη_sum_all : ∑ ℓ : Fin L, η ℓ = 1 := by linarith
  have hη_sum_pos : ∑ ℓ ∈ sPos, η ℓ = 1 := by
    have h1 : ∑ ℓ ∈ sPos, η ℓ = ∑ ℓ : Fin L, η ℓ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs with hpos
      · rfl
      · exact (le_antisymm (not_lt.mp hpos) (hη_nonneg ℓ)).symm
    linarith
  have hβBar_sum_pos : ∑ ℓ ∈ sPos, βBar ℓ = ∑ ℓ : Fin L, βBar ℓ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hpos
    · rfl
    · exact (hβBar_zero ℓ (le_antisymm (not_lt.mp hpos) (hη_nonneg ℓ))).symm
  let BTilde : Fin L → Matrix (Fin N) (Fin N) ℝ :=
    fun ℓ ↦ if 0 < η ℓ then (η ℓ)⁻¹ • Matrix.vecMulVec (βBar ℓ) (βBar ℓ) else 0
  let Mrhs : Matrix (Fin N) (Fin N) ℝ :=
    κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
      Matrix.vecMulVec μhat (∑ ℓ : Fin L, βBar ℓ) +
      Matrix.vecMulVec (∑ ℓ : Fin L, βBar ℓ) μhat
  let Δ : Matrix (Fin N) (Fin N) ℝ := Mrhs - ∑ ℓ : Fin L, BTilde ℓ
  have hBTilde_sum : ∑ ℓ : Fin L, BTilde ℓ =
      ∑ ℓ ∈ sPos, (η ℓ)⁻¹ • Matrix.vecMulVec (βBar ℓ) (βBar ℓ) := by
    dsimp [BTilde, sPos]; rw [Finset.sum_filter]
  have hΔ_psd : Δ.PosSemidef := by
    have hexp := sum_outer_centered_expand sPos βBar μhat η
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2) hη_sum_pos hβBar_sum_pos
    rw [← hBTilde_sum] at hexp; rw [Matrix.le_iff, hexp] at hlem3
    convert hlem3 using 1; dsimp [Δ, Mrhs]; abel
  refine ⟨fun ℓ ↦ BTilde ℓ + η ℓ • Δ, ?_, ?_, ?_⟩
  · intro ℓ
    have hBT_symm : (BTilde ℓ).IsSymm := by
      dsimp [BTilde]; split_ifs
      · ext i j; simp [Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
      · exact Matrix.isSymm_zero
    have hΔ_symm : Δ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΔ_psd.isHermitian
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply, hBT_symm.apply i j, hΔ_symm.apply i j]
  · simp only [Finset.sum_add_distrib, ← Finset.sum_smul, hη_sum_all, one_smul]
    dsimp [Δ, Mrhs, βBar]; abel
  · intro ℓ
    have harrow_tilde : (Matrix.fromBlocks (BTilde ℓ) (Matrix.replicateCol Unit (βBar ℓ))
        (Matrix.replicateRow Unit (βBar ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef := by
      dsimp [BTilde]; split_ifs with hpos
      · exact arrow_rankOne_posSemidef (βBar ℓ) hpos
      · have h0 : η ℓ = 0 := le_antisymm (not_lt.mp hpos) (hη_nonneg ℓ)
        have hβ0 : βBar ℓ = 0 := hβBar_zero ℓ h0
        have hmat0 : Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ)
            (Matrix.replicateCol Unit (βBar ℓ)) (Matrix.replicateRow Unit (βBar ℓ))
            (Matrix.of fun (_ _ : Unit) ↦ η ℓ) = 0 := by
          ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [h0, hβ0]
        rw [hmat0]; exact Matrix.PosSemidef.zero
    let P : Matrix (Fin N) (Fin N ⊕ Unit) ℝ := Matrix.fromCols 1 0
    have hpad : (Matrix.fromBlocks (η ℓ • Δ) (0 : Matrix (Fin N) Unit ℝ)
        (0 : Matrix Unit (Fin N) ℝ) (0 : Matrix Unit Unit ℝ)).PosSemidef := by
      have hP_eq : Pᵀ * (η ℓ • Δ) * P =
          Matrix.fromBlocks (η ℓ • Δ) (0 : Matrix (Fin N) Unit ℝ)
            (0 : Matrix Unit (Fin N) ℝ) (0 : Matrix Unit Unit ℝ) := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;>
          simp [P, Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
            Matrix.transpose_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hP_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hΔ_psd.smul (hη_nonneg ℓ)).conjTranspose_mul_mul_same P
    have hsum_mat :
        Matrix.fromBlocks (BTilde ℓ + η ℓ • Δ) (Matrix.replicateCol Unit (βBar ℓ))
          (Matrix.replicateRow Unit (βBar ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ) =
        Matrix.fromBlocks (BTilde ℓ) (Matrix.replicateCol Unit (βBar ℓ))
          (Matrix.replicateRow Unit (βBar ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ) +
        Matrix.fromBlocks (η ℓ • Δ) (0 : Matrix (Fin N) Unit ℝ)
          (0 : Matrix Unit (Fin N) ℝ) (0 : Matrix Unit Unit ℝ) := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
    rw [hsum_mat]; exact harrow_tilde.add hpad

end MatrixCompletionLemmas

end Papers.arxiv_2112_12454
