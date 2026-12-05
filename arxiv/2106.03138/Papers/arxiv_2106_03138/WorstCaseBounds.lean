module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03138.DeviationMaximization
public import Papers.arxiv_2106_03138.RankRevealingQR

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# QR Factorization with Deviation Maximization Pivoting and Worst-Case Singular-Value Bounds

For rectangular real matrices `A : Matrix (Fin m) (Fin n) ℝ`, this module formalizes QR
factorization with Deviation Maximization pivoting (`QRDM`), its multi-step termination and exact
rank-revealing guarantees, a `3 × 3` counterexample to diagonal modulus monotonicity, the trailing
panel singular-value bound, the block interlacing upper bound, the inverse-row-norm and
entrywise-maximum-norm derivation of the block upper-triangular singular-value estimate, and the
worst-case smallest singular-value bounds for `QRDM` under standard Lean axioms inside
`namespace Papers.arxiv_2106_03138`.

## Main declarations

- `PartialPivotedQR.qrdmCount`, `PartialPivotedQR.qrdmPivotPerm`,
  `PartialPivotedQR.exists_swap_list_qrdmPivotPerm`,
  `PartialPivotedQR.blockPanel_qrdmPivotPerm_eq_dmSubmatrix`, `PartialPivotedQR.qrdmStep`,
  `PartialPivotedQR.norm_colVec_qrdmStep_R₂₂`, `PartialPivotedQR.add_qrdmCount_le_rows_of_valid`,
  `PartialPivotedQR.qrdmStepOfValid`, `PartialPivotedQR.isUnit_qrdmStepOfValid_R₁₁`,
  `PartialPivotedQR.rank_eq_of_isUnit_R₁₁_of_R₂₂_eq_zero`.
- `dmCanonicalDelta`, `qrdmRunAux`, `qrdmRun`, `isUnit_qrdmRun_R₁₁`, `qrdmRun_stop`,
  `qrdmRun_R₂₂_eq_zero`, `rank_eq_qrdmRun_step`, `exists_qrdm_abs_diag_not_antitone`.
- `PartialPivotedQR.minSingularValue_blockUpperT_ge`,
  `PartialPivotedQR.minSingularValue_qrdmStep_blockUpperT_ge`.
- `minSingularValue_fromBlocks_upper_le_min`,
  `PartialPivotedQR.minSingularValue_extendBlock_R₁₁_le_min`,
  `norm_rowVec_mul_mul_le_card_mul_maxEntryNorm`, `norm_rowVec_mul_mul_le_card_mul_l2_opNorm`,
  `minSingularValue_fromBlocks_upper_ge_via_rowVec_inv`,
  `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_sharp`,
  `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_succ`,
  `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge`, `exists_qrdmStep_theorem2_witness`.

## Source correspondence

- Monica Dessole and Fabio Marcuzzi, *Deviation Maximization for Rank-Revealing QR Factorizations*
  (`arXiv:2106.03138v1`):
  - Section 3.2 (*QR factorization with Deviation Maximization pivoting*, Algorithm 3
    `\label{alg:QRDM}`, block
    partial column norm update, and diagonal modulus non-monotonicity, lines 365–452; swap-chain
    bound from Section 4 line 731): `PartialPivotedQR.qrdmCount`,
    `PartialPivotedQR.one_le_qrdmCount`, `PartialPivotedQR.add_qrdmCount_le_cols`,
    `PartialPivotedQR.qrdmPivotPerm`, `PartialPivotedQR.exists_swap_list_qrdmPivotPerm`,
    `PartialPivotedQR.blockPanel_qrdmPivotPerm_eq_dmSubmatrix`,
    `PartialPivotedQR.qrdmRowDomMargin`, `PartialPivotedQR.qrdmStep`,
    `PartialPivotedQR.norm_colVec_qrdmStep_R₂₂`,
    `PartialPivotedQR.add_qrdmCount_le_rows_of_valid`,
    `PartialPivotedQR.qrdmStepOfValid`, `PartialPivotedQR.isUnit_qrdmStepOfValid_R₁₁`,
    `PartialPivotedQR.rank_eq_of_isUnit_R₁₁_of_R₂₂_eq_zero`, `dmCanonicalDelta`, `qrdmRunAux`,
    `qrdmRun`, `isUnit_qrdmRun_R₁₁`, `qrdmRun_stop`, `qrdmRun_R₂₂_eq_zero`,
    `rank_eq_qrdmRun_step`, `exists_qrdm_abs_diag_not_antitone`.
  - Section 3.3 (*Worst-case bound on the smallest singular value*, Lemma 2
    `\label{lem:bound_sigma_T}`, lines 472–508):
    `PartialPivotedQR.minSingularValue_blockUpperT_ge`,
    `PartialPivotedQR.minSingularValue_qrdmStep_blockUpperT_ge`.
  - Section 3.3 (interlacing upper bound lines 510–519, Theorem 2 and its inverse-row-norm /
    entrywise-max-norm proof lines 521–621): `minSingularValue_fromBlocks_upper_le_min`,
    `PartialPivotedQR.minSingularValue_extendBlock_R₁₁_le_min`,
    `norm_rowVec_mul_mul_le_card_mul_maxEntryNorm`, `norm_rowVec_mul_mul_le_card_mul_l2_opNorm`,
    `minSingularValue_fromBlocks_upper_ge_via_rowVec_inv`,
    `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_sharp`,
    `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge_succ`,
    `PartialPivotedQR.minSingularValue_qrdmStep_R₁₁_ge`, `exists_qrdmStep_theorem2_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. QR Factorization with Deviation Maximization Pivoting (`QRDM`) -/

section QRDMAlgorithm

private lemma transpose_mem_orthogonalGroup_aux {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup m ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' m ℝ).mp hQ

private lemma isUnit_det_of_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : IsUnit Q.det := by
  have h1 : (Qᵀ * Q).det = 1 := by rw [(mem_orthogonalGroup_iff' m ℝ).mp hQ, det_one]
  rw [det_mul, det_transpose] at h1
  exact Ne.isUnit fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1

private lemma isUnit_of_minSingularValue_pos_fin {s : ℕ} {R : Matrix (Fin s) (Fin s) ℝ}
    (h : 0 < R.minSingularValue) : IsUnit R := by
  have hinj_euc : Function.Injective R.toEuclideanLin := (R.minSingularValue_pos_iff.mp h).2
  have hinj_mv : Function.Injective R.mulVec := fun x y hxy ↦
    congrArg WithLp.ofLp (hinj_euc (WithLp.ofLp_injective 2 hxy))
  have hdet2 : IsUnit (Rᴴ * R).det := (Rᴴ * R).isUnit_iff_isUnit_det.mp
    ((isUnit_conjTranspose_mul_self_iff_mulVec_injective R).mpr hinj_mv)
  rw [det_mul, det_conjTranspose, star_trivial] at hdet2
  exact R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr fun hd ↦
    not_isUnit_zero (by rwa [hd, zero_mul] at hdet2))

private lemma transpose_panelUpperT_mul_self {m' k : ℕ} (C : Matrix (Fin m') (Fin k) ℝ)
    (hkm : k ≤ m') : (panelUpperT C hkm)ᵀ * panelUpperT C hkm = Cᵀ * C := by
  set Q := compactWYMatrix (panelHouseholderVecs C)
  set Q₁ := Q.submatrix id (Fin.castLE hkm)
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
    ext i j
    have hQQ := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).mp
      (compactWYMatrix_mem_orthogonalGroup (panelHouseholderVecs C))) (Fin.castLE hkm i))
      (Fin.castLE hkm j)
    simpa only [Q₁, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      (Fin.castLE_injective hkm).eq_iff] using hQQ
  have hC := eq_submatrix_compactWYMatrix_mul_panelUpperT C hkm
  conv_rhs => rw [hC]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁, Matrix.one_mul]

private lemma norm_colVec_panelUpperT {m' k : ℕ} (C : Matrix (Fin m') (Fin k) ℝ)
    (hkm : k ≤ m') (j : Fin k) : ‖colVec (panelUpperT C hkm) j‖ = ‖colVec C j‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_colVec_eq_dotProduct,
      inner_colVec_eq_dotProduct, transpose_panelUpperT_mul_self]

namespace PartialPivotedQR
section SingleStep
variable {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}

/-- Number of columns selected by Deviation Maximization on the trailing block `P.R₂₂`. -/
noncomputable abbrev qrdmCount (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    (τ δ : ℝ) : ℕ := dmCount P.R₂₂ (by omega) τ δ

/-- Definitional formula for `PartialPivotedQR.qrdmCount`. -/
theorem qrdmCount_def (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdmCount hns_lt τ δ = dmCount P.R₂₂ (by omega) τ δ := by rfl

/-- Every `QRDM` step selects at least one column (`1 ≤ P.qrdmCount hns_lt τ δ`). -/
theorem one_le_qrdmCount (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ) :
    1 ≤ P.qrdmCount hns_lt τ δ := dmCount_pos P.R₂₂ (by omega) τ δ

/-- Adding `P.qrdmCount hns_lt τ δ` to `ns` never exceeds the column count `n`. -/
theorem add_qrdmCount_le_cols (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ) :
    ns + P.qrdmCount hns_lt τ δ ≤ n := by
  have hle : P.qrdmCount hns_lt τ δ ≤ n - ns := dmCount_le_cols P.R₂₂ (by omega) τ δ; omega

/-- Trailing column permutation moving the `P.qrdmCount hns_lt τ δ` columns selected by Deviation
Maximization on `P.R₂₂` into leading positions via a transposition swap chain. -/
noncomputable def qrdmPivotPerm (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    (τ δ : ℝ) : Equiv.Perm (Fin (n - ns)) :=
  swapLeadingPerm (dmCount_le_cols P.R₂₂ (by omega) τ δ) (dmSelectionEmb P.R₂₂ (by omega) τ δ)

/-- Definitional formula for `PartialPivotedQR.qrdmPivotPerm`. -/
theorem qrdmPivotPerm_def (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdmPivotPerm hns_lt τ δ =
      swapLeadingPerm (dmCount_le_cols P.R₂₂ (by omega) τ δ)
        (dmSelectionEmb P.R₂₂ (by omega) τ δ) := by rfl

/-- `P.qrdmPivotPerm hns_lt τ δ` factors into at most `P.qrdmCount hns_lt τ δ` transpositions. -/
theorem exists_swap_list_qrdmPivotPerm (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    (τ δ : ℝ) :
    ∃ L : List (Fin (n - ns) × Fin (n - ns)),
      L.length ≤ P.qrdmCount hns_lt τ δ ∧
        P.qrdmPivotPerm hns_lt τ δ = (L.map fun p ↦ Equiv.swap p.1 p.2).prod := by
  rw [qrdmPivotPerm_def]
  exact exists_swap_list_swapLeadingPerm (dmCount_le_cols P.R₂₂ (by omega) τ δ)
    (dmSelectionEmb P.R₂₂ (by omega) τ δ)

/-- Right-multiplying `P.R₂₂` by `colPermMatrix (P.qrdmPivotPerm hns_lt τ δ)` places
`dmSubmatrix P.R₂₂ _ τ δ` in `P.blockPanel`. -/
theorem blockPanel_qrdmPivotPerm_eq_dmSubmatrix (P : PartialPivotedQR A ns hsm hsn)
    (hns_lt : ns < n) (τ δ : ℝ) :
    P.blockPanel (P.add_qrdmCount_le_cols hns_lt τ δ) (P.qrdmPivotPerm hns_lt τ δ) =
      dmSubmatrix P.R₂₂ (by omega) τ δ := by
  ext i p
  change (P.R₂₂ * colPermMatrix (P.qrdmPivotPerm hns_lt τ δ)) i (Fin.castLE _ p) = _
  rw [qrdmPivotPerm_def, mul_colPermMatrix_swapLeadingPerm_castLE, dmSubmatrix_apply]

/-- Minimum row diagonal-dominance margin `γ` of `cosineMatrix` on the `QRDM` trailing panel. -/
noncomputable def qrdmRowDomMargin (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    (τ δ : ℝ) : ℝ :=
  Finset.univ.inf' (@Finset.univ_nonempty _ _ ⟨⟨0, P.one_le_qrdmCount hns_lt τ δ⟩⟩)
    (cosineMatrix (P.blockPanel (P.add_qrdmCount_le_cols hns_lt τ δ)
      (P.qrdmPivotPerm hns_lt τ δ))).rowDomMargin

/-- Definitional formula for `PartialPivotedQR.qrdmRowDomMargin`. -/
theorem qrdmRowDomMargin_def (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdmRowDomMargin hns_lt τ δ =
      Finset.univ.inf' (@Finset.univ_nonempty _ _ ⟨⟨0, P.one_le_qrdmCount hns_lt τ δ⟩⟩)
        (cosineMatrix (P.blockPanel (P.add_qrdmCount_le_cols hns_lt τ δ)
          (P.qrdmPivotPerm hns_lt τ δ))).rowDomMargin := by rfl

/-- **Single step of `QRDM`**: extends `P` by the `P.qrdmCount hns_lt τ δ` columns selected by
Deviation Maximization on `P.R₂₂` given `hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m`. -/
noncomputable def qrdmStep (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ)
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) :
    PartialPivotedQR A (ns + P.qrdmCount hns_lt τ δ) hsm'
      (P.add_qrdmCount_le_cols hns_lt τ δ) :=
  P.extendBlock hsm' (P.add_qrdmCount_le_cols hns_lt τ δ) (P.qrdmPivotPerm hns_lt τ δ)

/-- Definitional formula for `PartialPivotedQR.qrdmStep`. -/
theorem qrdmStep_def (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ)
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) :
    P.qrdmStep hns_lt τ δ hsm' =
      P.extendBlock hsm' (P.add_qrdmCount_le_cols hns_lt τ δ)
        (P.qrdmPivotPerm hns_lt τ δ) := by rfl

/-- Partial column norm update along a single `QRDM` step `P.qrdmStep hns_lt τ δ hsm'`. -/
theorem norm_colVec_qrdmStep_R₂₂ (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n) (τ δ : ℝ)
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) (j : Fin (n - (ns + P.qrdmCount hns_lt τ δ))) :
    ‖colVec (P.qrdmStep hns_lt τ δ hsm').R₂₂ j‖ =
      Real.sqrt (‖colVec P.R₂₂ (P.qrdmPivotPerm hns_lt τ δ
          ⟨P.qrdmCount hns_lt τ δ + j, by omega⟩)‖ ^ 2 -
        ∑ l : Fin (P.qrdmCount hns_lt τ δ),
          (P.blockUpperTrail hsm' (P.add_qrdmCount_le_cols hns_lt τ δ)
            (P.qrdmPivotPerm hns_lt τ δ) l j) ^ 2) := by
  rw [qrdmStep_def]; exact P.norm_colVec_extendBlock_R₂₂ _ _ _ j

/-- When `P.R₂₂ ≠ 0`, `0 < τ ≤ 1`, and `δ` satisfies the candidate-set threshold,
`ns + P.qrdmCount hns_lt τ δ ≤ m`. -/
theorem add_qrdmCount_le_rows_of_valid (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    {τ δ : ℝ} (hR₂₂ : P.R₂₂ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    ns + P.qrdmCount hns_lt τ δ ≤ m := by
  have hle : P.qrdmCount hns_lt τ δ ≤ m - ns :=
    (dmSubmatrix_satisfies_lemma_tau_gamma (by omega) hR₂₂ hτ0 hτ1 hδ).2.1.2
  omega

/-- **Validated `QRDM` step**: advances `P` under valid Deviation Maximization parameters on a
nonzero trailing block `P.R₂₂ ≠ 0` without requiring an external row-bound proof. -/
noncomputable def qrdmStepOfValid (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    {τ δ : ℝ} (hR₂₂ : P.R₂₂ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    PartialPivotedQR A (ns + P.qrdmCount hns_lt τ δ)
      (P.add_qrdmCount_le_rows_of_valid hns_lt hR₂₂ hτ0 hτ1 hδ)
      (P.add_qrdmCount_le_cols hns_lt τ δ) :=
  P.qrdmStep hns_lt τ δ (P.add_qrdmCount_le_rows_of_valid hns_lt hR₂₂ hτ0 hτ1 hδ)

/-- Definitional formula for `PartialPivotedQR.qrdmStepOfValid`. -/
theorem qrdmStepOfValid_def (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    {τ δ : ℝ} (hR₂₂ : P.R₂₂ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    P.qrdmStepOfValid hns_lt hR₂₂ hτ0 hτ1 hδ =
      P.qrdmStep hns_lt τ δ (P.add_qrdmCount_le_rows_of_valid hns_lt hR₂₂ hτ0 hτ1 hδ) := by rfl

/-- Every validated `QRDM` step preserves nonsingularity (`IsUnit`) of the leading block `R₁₁`. -/
theorem isUnit_qrdmStepOfValid_R₁₁ (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    {τ δ : ℝ} (hR₂₂ : P.R₂₂ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) (hR₁₁ : IsUnit P.R₁₁) :
    IsUnit (P.qrdmStepOfValid hns_lt hR₂₂ hτ0 hτ1 hδ).R₁₁ := by
  set hsm' := P.add_qrdmCount_le_rows_of_valid hns_lt hR₂₂ hτ0 hτ1 hδ
  set hsn' := P.add_qrdmCount_le_cols hns_lt τ δ
  set σ := P.qrdmPivotPerm hns_lt τ δ
  obtain ⟨-, -, hpos, hmin, -⟩ :=
    dmSubmatrix_satisfies_lemma_tau_gamma (by omega : 0 < n - ns) hR₂₂ hτ0 hτ1 hδ
  have hT_pos : 0 < (P.blockUpperT hsm' hsn' σ).minSingularValue := by
    rw [P.minSingularValue_blockUpperT hsm' hsn' σ,
      P.blockPanel_qrdmPivotPerm_eq_dmSubmatrix hns_lt τ δ]
    exact hpos.trans_le hmin
  have hU := isUnit_fromBlocks_upper (P.blockTopLead hsn' σ) hR₁₁
    (isUnit_of_minSingularValue_pos_fin hT_pos)
  rw [qrdmStepOfValid_def, qrdmStep_def, extendBlock_R₁₁, isUnit_iff_isUnit_det,
    det_submatrix_equiv_self]
  exact (fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0
    (P.blockUpperT hsm' hsn' σ)).isUnit_iff_isUnit_det.mp hU

/-- Whenever `IsUnit P.R₁₁` and `P.R₂₂ = 0`, the partial pivoted QR factorization reveals the
exact matrix rank `A.rank = ns`. -/
theorem rank_eq_of_isUnit_R₁₁_of_R₂₂_eq_zero (P : PartialPivotedQR A ns hsm hsn)
    (hR₁₁ : IsUnit P.R₁₁) (hR₂₂ : P.R₂₂ = 0) : A.rank = ns := by
  let M := partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂
  have hA_rank : A.rank = M.rank := by
    calc A.rank = (A * colPermMatrix P.perm).rank :=
          (rank_mul_eq_left_of_isUnit_det (colPermMatrix P.perm) A
            (isUnit_det_of_mem_orthogonalGroup (colPermMatrix_mem_orthogonalGroup P.perm))).symm
      _ = ((P.Q : Matrix (Fin m) (Fin m) ℝ) * M).rank := by rw [P.eq_mul]
      _ = M.rank := rank_mul_eq_right_of_isUnit_det _ M (isUnit_det_of_mem_orthogonalGroup P.Q.2)
  rw [hA_rank, Matrix.rank_eq_finrank_range_toEuclideanLin M]
  let proj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin ns) :=
    { toFun y := WithLp.toLp 2 (fun i : Fin ns ↦ y (Fin.castLE hsm i))
      map_add' _ _ := by ext i; simp
      map_smul' _ _ := by ext i; simp }
  let f : LinearMap.range M.toEuclideanLin →ₗ[ℝ] EuclideanSpace ℝ (Fin ns) :=
    proj.comp (LinearMap.range M.toEuclideanLin).subtype
  have hf_inj : Function.Injective f := by
    rintro ⟨_, x₁, rfl⟩ ⟨_, x₂, rfl⟩ hEq; apply Subtype.ext; ext i
    by_cases hi : (i : ℕ) < ns
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin ns) ↦ v ⟨i, hi⟩) hEq
    · replace hi := Nat.le_of_not_lt hi
      have hrow0 : ∀ x : EuclideanSpace ℝ (Fin n), (M.toEuclideanLin x) i = 0 := fun x ↦ by
        simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [M]
        by_cases hj : (j : ℕ) < ns
        · rw [partialQRMatrix_ge_lt hsm hsn _ _ _ hi hj, zero_mul]
        · rw [partialQRMatrix_ge_ge hsm hsn _ _ _ hi (Nat.le_of_not_lt hj), hR₂₂,
            Matrix.zero_apply, zero_mul]
      rw [hrow0 x₁, hrow0 x₂]
  have hf_surj : Function.Surjective f := fun z ↦ by
    let u : EuclideanSpace ℝ (Fin ns) := P.R₁₁⁻¹.toEuclideanLin z
    let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j : Fin n ↦ if hj : (j : ℕ) < ns then u ⟨j, hj⟩ else 0)
    refine ⟨⟨M.toEuclideanLin x, x, rfl⟩, ?_⟩
    have hRR : P.R₁₁ * P.R₁₁⁻¹ = 1 :=
      mul_nonsing_inv P.R₁₁ (P.R₁₁.isUnit_iff_isUnit_det.mp hR₁₁)
    ext i; change (M.toEuclideanLin x) (Fin.castLE hsm i) = z i
    have hsum : (M.toEuclideanLin x) (Fin.castLE hsm i) = (P.R₁₁.toEuclideanLin u) i := by
      simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
      have hsub : ∑ j ∈ Finset.univ.image (Fin.castLE hsn), M (Fin.castLE hsm i) j * x j =
          ∑ p : Fin ns, P.R₁₁ i p * u p := by
        rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hsn hab]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp : ((Fin.castLE hsn p : Fin n) : ℕ) < ns := p.isLt
        have hi_lt : ((Fin.castLE hsm i : Fin m) : ℕ) < ns := i.isLt
        have hx_eq : x (Fin.castLE hsn p) = u p := by simp [x]
        dsimp only [M]
        rw [partialQRMatrix_lt_lt hsm hsn _ _ _ hi_lt hp, hx_eq]; rfl
      rw [← hsub]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hj_ge : ¬ ((j : ℕ) < ns) := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [x, hj_ge]
    rw [hsum, show P.R₁₁.toEuclideanLin u = z from WithLp.ofLp_injective 2 (by
      change P.R₁₁ *ᵥ (P.R₁₁⁻¹ *ᵥ z.ofLp) = z.ofLp; rw [mulVec_mulVec, hRR, one_mulVec])]
  rw [(LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq, finrank_euclideanSpace,
    Fintype.card_fin]
end SingleStep
end PartialPivotedQR

/-- Canonical valid cosine threshold `δ_max` for Deviation Maximization on `M` at `τ`. -/
noncomputable def dmCanonicalDelta {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ) (τ : ℝ) : ℝ :=
  if (dmCandidateFinset M τ).card ≤ 1 then 1
  else τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1)

/-- Definitional formula for `dmCanonicalDelta`. -/
theorem dmCanonicalDelta_def {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ) (τ : ℝ) :
    dmCanonicalDelta M τ =
      if (dmCandidateFinset M τ).card ≤ 1 then 1
      else τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1) := by rfl

/-- `dmCanonicalDelta M τ` unconditionally satisfies the candidate-set threshold condition. -/
theorem dmCanonicalDelta_valid {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ) (τ : ℝ) :
    (dmCandidateFinset M τ).card ≤ 1 ∨
      dmCanonicalDelta M τ ≤ τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1) := by
  rw [dmCanonicalDelta_def]; split_ifs with h
  · exact Or.inl h
  · exact Or.inr le_rfl

/-- Multi-step `QRDM` loop advancing any partial pivoted QR state `P` under a valid threshold
policy `δFn` until `ns' = n` or `R₂₂ = 0`. -/
noncomputable def qrdmRunAux {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (δFn : ∀ {m' n' : ℕ}, Matrix (Fin m') (Fin n') ℝ → ℝ)
    (hδFn : ∀ {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ),
      (dmCandidateFinset M τ).card ≤ 1 ∨
        δFn M ≤ τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1)) :
    Σ' (ns' : ℕ) (hsm' : ns' ≤ m) (hsn' : ns' ≤ n), PartialPivotedQR A ns' hsm' hsn' :=
  if hns_lt : ns < n then
    @dite _ (P.R₂₂ = 0) (Classical.dec _) (fun _ ↦ ⟨ns, hsm, hsn, P⟩)
      (fun hR₂₂ ↦
        have _hpos := P.one_le_qrdmCount hns_lt τ (δFn P.R₂₂)
        qrdmRunAux (P.qrdmStepOfValid hns_lt hR₂₂ hτ0 hτ1 (hδFn P.R₂₂)) hτ0 hτ1 δFn hδFn)
  else ⟨ns, hsm, hsn, P⟩
termination_by n - ns
decreasing_by omega

/-- `qrdmRunAux` terminates with either `ns' = n` or `R₂₂ = 0`. -/
theorem qrdmRunAux_stop {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (δFn : ∀ {m' n' : ℕ}, Matrix (Fin m') (Fin n') ℝ → ℝ)
    (hδFn : ∀ {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ),
      (dmCandidateFinset M τ).card ≤ 1 ∨
        δFn M ≤ τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1)) :
    (qrdmRunAux P hτ0 hτ1 δFn hδFn).1 = n ∨ (qrdmRunAux P hτ0 hτ1 δFn hδFn).2.2.2.R₂₂ = 0 := by
  suffices h : ∀ R, R = qrdmRunAux P hτ0 hτ1 δFn hδFn → R.1 = n ∨ R.2.2.2.R₂₂ = 0 from h _ rfl
  intro R hR; rw [qrdmRunAux] at hR
  by_cases hns_lt : ns < n
  · by_cases hR₂₂ : P.R₂₂ = 0
    · simp only [hns_lt, hR₂₂, ↓reduceDIte] at hR; subst hR; exact Or.inr hR₂₂
    · simp only [hns_lt, hR₂₂, ↓reduceDIte] at hR; subst hR
      have _hpos := P.one_le_qrdmCount hns_lt τ (δFn P.R₂₂)
      exact qrdmRunAux_stop
        (P.qrdmStepOfValid hns_lt hR₂₂ hτ0 hτ1 (hδFn P.R₂₂)) hτ0 hτ1 δFn hδFn
  · simp only [hns_lt, ↓reduceDIte] at hR; subst hR; exact Or.inl (by dsimp only; omega)
termination_by n - ns
decreasing_by omega

/-- `qrdmRunAux` preserves nonsingularity (`IsUnit`) of the leading block `R₁₁`. -/
theorem isUnit_qrdmRunAux_R₁₁ {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (δFn : ∀ {m' n' : ℕ}, Matrix (Fin m') (Fin n') ℝ → ℝ)
    (hδFn : ∀ {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ),
      (dmCandidateFinset M τ).card ≤ 1 ∨
        δFn M ≤ τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1))
    (hR₁₁ : IsUnit P.R₁₁) :
    IsUnit (qrdmRunAux P hτ0 hτ1 δFn hδFn).2.2.2.R₁₁ := by
  suffices h : ∀ R, R = qrdmRunAux P hτ0 hτ1 δFn hδFn → IsUnit R.2.2.2.R₁₁ from h _ rfl
  intro R hR; rw [qrdmRunAux] at hR
  by_cases hns_lt : ns < n
  · by_cases hR₂₂ : P.R₂₂ = 0
    · simp only [hns_lt, hR₂₂, ↓reduceDIte] at hR; subst hR; exact hR₁₁
    · simp only [hns_lt, hR₂₂, ↓reduceDIte] at hR; subst hR
      have _hpos := P.one_le_qrdmCount hns_lt τ (δFn P.R₂₂)
      exact isUnit_qrdmRunAux_R₁₁
        (P.qrdmStepOfValid hns_lt hR₂₂ hτ0 hτ1 (hδFn P.R₂₂)) hτ0 hτ1 δFn hδFn
        (P.isUnit_qrdmStepOfValid_R₁₁ hns_lt hR₂₂ hτ0 hτ1 (hδFn P.R₂₂) hR₁₁)
  · simp only [hns_lt, ↓reduceDIte] at hR; subst hR; exact hR₁₁
termination_by n - ns
decreasing_by omega

/-- Upon termination of `qrdmRunAux`, the trailing block `R₂₂` is identically zero. -/
theorem qrdmRunAux_R₂₂_eq_zero {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (δFn : ∀ {m' n' : ℕ}, Matrix (Fin m') (Fin n') ℝ → ℝ)
    (hδFn : ∀ {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ),
      (dmCandidateFinset M τ).card ≤ 1 ∨
        δFn M ≤ τ ^ 2 / (((dmCandidateFinset M τ).card : ℝ) - 1)) :
    (qrdmRunAux P hτ0 hτ1 δFn hδFn).2.2.2.R₂₂ = 0 := by
  rcases qrdmRunAux_stop P hτ0 hτ1 δFn hδFn with hns_eq | hR₂₂
  · ext i j; exact Fin.elim0 (Fin.cast (by omega) j)
  · exact hR₂₂

/-- Full multi-step `QRDM` factorization starting from `PartialPivotedQR.init A` under the
canonical threshold policy `dmCanonicalDelta · τ`. -/
noncomputable def qrdmRun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    Σ' (ns' : ℕ) (hsm' : ns' ≤ m) (hsn' : ns' ≤ n), PartialPivotedQR A ns' hsm' hsn' :=
  qrdmRunAux (PartialPivotedQR.init A) hτ0 hτ1 (fun M ↦ dmCanonicalDelta M τ)
    (fun M ↦ dmCanonicalDelta_valid M τ)

/-- Definitional formula for `qrdmRun`. -/
theorem qrdmRun_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    qrdmRun A hτ0 hτ1 =
      qrdmRunAux (PartialPivotedQR.init A) hτ0 hτ1 (fun M ↦ dmCanonicalDelta M τ)
        (fun M ↦ dmCanonicalDelta_valid M τ) := by rfl

/-- The final leading upper-triangular factor `R₁₁` computed by `qrdmRun` is nonsingular. -/
theorem isUnit_qrdmRun_R₁₁ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : IsUnit (qrdmRun A hτ0 hτ1).2.2.2.R₁₁ := by
  rw [qrdmRun_def]
  refine isUnit_qrdmRunAux_R₁₁ (PartialPivotedQR.init A) hτ0 hτ1 _ _ ?_
  rw [(PartialPivotedQR.init A).R₁₁.isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one

/-- `qrdmRun` terminates with either `ns_final = n` or `R₂₂_final = 0`. -/
theorem qrdmRun_stop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (qrdmRun A hτ0 hτ1).1 = n ∨ (qrdmRun A hτ0 hτ1).2.2.2.R₂₂ = 0 :=
  qrdmRunAux_stop (PartialPivotedQR.init A) hτ0 hτ1 _ _

/-- The final trailing block `R₂₂` computed by `qrdmRun` is identically zero. -/
theorem qrdmRun_R₂₂_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : (qrdmRun A hτ0 hτ1).2.2.2.R₂₂ = 0 :=
  qrdmRunAux_R₂₂_eq_zero (PartialPivotedQR.init A) hτ0 hτ1 _ _

/-- **Exact rank-revealing theorem for `QRDM`**: for every rectangular matrix `A` and every
`0 < τ ≤ 1`, `qrdmRun A hτ0 hτ1` terminates at `ns_final = A.rank`. -/
theorem rank_eq_qrdmRun_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) : A.rank = (qrdmRun A hτ0 hτ1).1 :=
  (qrdmRun A hτ0 hτ1).2.2.2.rank_eq_of_isUnit_R₁₁_of_R₂₂_eq_zero
    (isUnit_qrdmRun_R₁₁ A hτ0 hτ1) (qrdmRun_R₂₂_eq_zero A hτ0 hτ1)

/-- **Non-monotonicity of diagonal moduli in `QRDM`**: explicit `3 × 3` matrix `A` and valid
parameters `0 < τ ≤ 1`, `δ ≤ τ ^ 2 / (card - 1)` for which `QRDM` advances `0 → 2 → 3` and the
final `3 × 3` upper-triangular factor `P₂.R₁₁` satisfies `|P₂.R₁₁ 1 1| < |P₂.R₁₁ 2 2|`
(so `i ↦ |P₂.R₁₁ i i|` is not antitone). -/
theorem exists_qrdm_abs_diag_not_antitone :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (τ δ : ℝ)
      (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
      (hR₀ : (PartialPivotedQR.init A).R₂₂ ≠ 0)
      (hδ₀ : δ ≤ τ ^ 2 / (((dmCandidateFinset (PartialPivotedQR.init A).R₂₂ τ).card : ℝ) - 1)),
      let P₁ := (PartialPivotedQR.init A).qrdmStepOfValid (Nat.zero_lt_succ 2)
        hR₀ hτ0 hτ1 (Or.inr hδ₀)
      ∃ (hns₁ : 0 + (PartialPivotedQR.init A).qrdmCount (Nat.zero_lt_succ 2) τ δ = 2)
        (hR₁ : P₁.R₂₂ ≠ 0)
        (hδ₁ : (dmCandidateFinset P₁.R₂₂ τ).card ≤ 1 ∨
          δ ≤ τ ^ 2 / (((dmCandidateFinset P₁.R₂₂ τ).card : ℝ) - 1)),
        let hlt₁ : 0 + (PartialPivotedQR.init A).qrdmCount (Nat.zero_lt_succ 2) τ δ < 3 :=
          by omega
        let P₂ := P₁.qrdmStepOfValid hlt₁ hR₁ hτ0 hτ1 hδ₁
        ∃ (hns₂ : (0 + (PartialPivotedQR.init A).qrdmCount (Nat.zero_lt_succ 2) τ δ) +
            P₁.qrdmCount hlt₁ τ δ = 3),
          |P₂.R₁₁ ⟨1, by omega⟩ ⟨1, by omega⟩| < |P₂.R₁₁ ⟨2, by omega⟩ ⟨2, by omega⟩| ∧
            ¬ Antitone (fun i ↦ |P₂.R₁₁ i i|) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), 19 / 25, 0], ![0, 57 / 100, 0], ![0, 0, 4 / 5]]
  let τ : ℝ := 9 / 10
  let δ : ℝ := 81 / 100
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ ≤ 1 := by norm_num [τ]
  let h0 : 0 < 3 := Nat.zero_lt_succ 2
  let P₀ := PartialPivotedQR.init A
  have hR₀_eq : P₀.R₂₂ = A := by ext i j; rw [PartialPivotedQR.init_R₂₂]; rfl
  have hcol_norm : ‖colVec A 0‖ = 1 ∧ ‖colVec A 1‖ = 19 / 20 ∧ ‖colVec A 2‖ = 4 / 5 := by
    have hsq (j : Fin 3) (c : ℝ) (hc : 0 ≤ c) (h : ∑ i : Fin 3, (A i j) ^ 2 = c ^ 2) :
        ‖colVec A j‖ = c :=
      (sq_eq_sq₀ (norm_nonneg _) hc).mp ((norm_colVec_sq A j).trans h)
    refine ⟨hsq 0 1 zero_le_one ?_, hsq 1 (19 / 20) (by norm_num) ?_,
      hsq 2 (4 / 5) (by norm_num) ?_⟩ <;> (rw [Fin.sum_univ_three]; norm_num [A])
  obtain ⟨hc0, hc1, hc2⟩ := hcol_norm
  have hR₀ : P₀.R₂₂ ≠ 0 := by
    rw [hR₀_eq]; intro hz; have h00 : A 0 0 = 0 := by rw [hz]; rfl
    norm_num [A] at h00
  have hmax : maxColNorm A = 1 := le_antisymm
    ((maxColNorm_le_iff zero_le_one).mpr fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hc0, hc1, hc2] <;>
        norm_num)
    (hc0 ▸ norm_colVec_le_maxColNorm A 0)
  have huniq : ∀ j : Fin 3, j ≠ 0 → ‖colVec A j‖ < ‖colVec A 0‖ := by
    intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · exact (hj rfl).elim
    · rw [hc1, hc0]; norm_num
    · rw [hc2, hc0]; norm_num
  have hpiv : dmInitialPivot A h0 = 0 := dmInitialPivot_eq_of_forall_lt huniq
  have hcand : dmCandidateFinset A τ = {0, 1} := by
    ext j; rw [mem_dmCandidateFinset, hmax]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hc0, hc1, hc2, τ] <;>
      norm_num
  have hpunct : dmPuncturedCandidateFinset A h0 τ = {1} := by
    ext j; rw [mem_dmPuncturedCandidateFinset, hpiv, hmax]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hc0, hc1, hc2, τ] <;>
      norm_num
  have hδ₀ : δ ≤ τ ^ 2 / (((dmCandidateFinset P₀.R₂₂ τ).card : ℝ) - 1) := by
    rw [hR₀_eq, hcand]
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [hcard]; push_cast; norm_num [τ, δ]
  have hcos10 : cosineMatrix A 1 0 = 4 / 5 := by
    rw [cosineMatrix_apply, hc1, hc0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num [A]
  have hlist : dmSelectedList A h0 τ δ = [0, 1] := by
    rw [dmSelectedList_def, hpunct, Finset.sort_singleton, hpiv]
    have hlt : ∀ j ∈ ([0] : List (Fin 3)), |cosineMatrix A 1 j| < δ := fun j hj ↦ by
      rw [List.mem_singleton.mp hj, hcos10]; norm_num [δ]
    simp only [List.foldl_cons, List.foldl_nil, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; rfl
  have hk₁ : P₀.qrdmCount h0 τ δ = 2 := by
    rw [P₀.qrdmCount_def, dmCount_def, show dmSelectedList P₀.R₂₂ _ τ δ = [0, 1] by
      simpa only [hR₀_eq] using hlist]; rfl
  have hns₁ : 0 + P₀.qrdmCount h0 τ δ = 2 := by omega
  let P₁ := P₀.qrdmStepOfValid h0 hR₀ hτ0 hτ1 (Or.inr hδ₀)
  have hA_det : A.det = 57 / 125 := by rw [det_fin_three]; norm_num [A]
  have hR₁ : P₁.R₂₂ ≠ 0 := by
    intro hR₁0
    have hU₀ : IsUnit P₀.R₁₁ := by
      rw [P₀.R₁₁.isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one
    have hrank2 := P₁.rank_eq_of_isUnit_R₁₁_of_R₂₂_eq_zero
      (P₀.isUnit_qrdmStepOfValid_R₁₁ h0 hR₀ hτ0 hτ1 (Or.inr hδ₀) hU₀) hR₁0
    have hrank3 : A.rank = 3 := by
      have hmul := rank_mul_eq_right_of_det_ne_zero A (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (by rw [hA_det]; norm_num)
      rwa [Matrix.mul_one, rank_one, Fintype.card_fin] at hmul
    omega
  have hδ₁ : (dmCandidateFinset P₁.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P₁.R₂₂ τ).card : ℝ) - 1) :=
    Or.inl ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega))
  let hlt₁ : 0 + P₀.qrdmCount h0 τ δ < 3 := by omega
  let P₂ := P₁.qrdmStepOfValid hlt₁ hR₁ hτ0 hτ1 hδ₁
  have hk₂_pos := P₁.one_le_qrdmCount hlt₁ τ δ
  have hk₂_le := P₁.add_qrdmCount_le_cols hlt₁ τ δ
  have hns₂ : (0 + P₀.qrdmCount h0 τ δ) + P₁.qrdmCount hlt₁ τ δ = 3 := by omega
  let hsm₁ := P₀.add_qrdmCount_le_rows_of_valid h0 hR₀ hτ0 hτ1 (Or.inr hδ₀)
  let hsn₁ := P₀.add_qrdmCount_le_cols h0 τ δ
  let σ₀ := P₀.qrdmPivotPerm h0 τ δ
  let C₁ := P₀.blockPanel hsn₁ σ₀
  let T₁ := P₀.blockUpperT hsm₁ hsn₁ σ₀
  have hC₁_eq : C₁ = dmSubmatrix P₀.R₂₂ (by omega) τ δ :=
    P₀.blockPanel_qrdmPivotPerm_eq_dmSubmatrix h0 τ δ
  have hT₁_00 : |T₁ ⟨0, by omega⟩ ⟨0, by omega⟩| = 1 := by
    change |panelUpperT C₁ (by omega) ⟨0, by omega⟩ ⟨0, by omega⟩| = 1
    rw [abs_panelUpperT_zero_zero, ← colVec_def C₁ ⟨0, by omega⟩, hC₁_eq,
      norm_colVec_dmSubmatrix_zero, hR₀_eq, hmax]
  let e₁ : Fin 2 ≃ Fin (P₀.qrdmCount h0 τ δ) := finCongr hk₁.symm
  have hemb₁ : ∀ q : Fin 2,
      dmSelectionEmb P₀.R₂₂ (by omega) τ δ (e₁ q) = Fin.castLE (by decide) q := by
    intro q; apply Fin.ext; rw [dmSelectionEmb_apply]
    have hlist₀ : dmSelectedList P₀.R₂₂ (by omega) τ δ = [0, 1] := by
      simpa only [hR₀_eq] using hlist
    fin_cases q <;> dsimp only [e₁, finCongr_apply, Fin.cast_mk, Fin.castLE] <;> simp [hlist₀]
  have hC₁_sub : C₁.submatrix id e₁ = A.submatrix id (Fin.castLE (by decide)) := by
    ext i q; rw [submatrix_apply, id_eq, hC₁_eq, dmSubmatrix_apply, hemb₁ q, hR₀_eq]; rfl
  have hT₁_upper : (T₁.submatrix e₁ e₁).IsUpperTriangular := fun i j hij ↦
    isUpperTriangular_panelUpperT C₁ (by omega) (by simpa [e₁] using hij)
  have hT₁_det_abs : |(T₁.submatrix e₁ e₁).det| = 57 / 100 := by
    have hgram : (T₁.submatrix e₁ e₁)ᵀ * T₁.submatrix e₁ e₁ =
        (C₁.submatrix id e₁)ᵀ * C₁.submatrix id e₁ := by
      calc (T₁.submatrix e₁ e₁)ᵀ * T₁.submatrix e₁ e₁
          = (T₁ᵀ * T₁).submatrix e₁ e₁ := by rw [transpose_submatrix, submatrix_mul_equiv]
        _ = (C₁ᵀ * C₁).submatrix e₁ e₁ := by rw [transpose_panelUpperT_mul_self]
        _ = (C₁.submatrix id e₁)ᵀ * C₁.submatrix id e₁ := by ext p q; simp [Matrix.mul_apply]
    have hd := congrArg Matrix.det hgram
    rw [det_mul, det_transpose, ← sq, hC₁_sub] at hd
    have hsq : (T₁.submatrix e₁ e₁).det ^ 2 = (57 / 100) ^ 2 := by
      rw [hd, det_fin_two]
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Fin.castLE]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [A]
    exact (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs, hsq])
  have hT₁_11 : |T₁ ⟨1, by omega⟩ ⟨1, by omega⟩| = 57 / 100 := by
    have hdet2 : (T₁.submatrix e₁ e₁).det =
        T₁ ⟨0, by omega⟩ ⟨0, by omega⟩ * T₁ ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      rw [det_fin_two, hT₁_upper (show (0 : Fin 2) < 1 by decide), mul_zero, sub_zero]; rfl
    rw [hdet2, abs_mul, hT₁_00, one_mul] at hT₁_det_abs; exact hT₁_det_abs
  have hP₁_diag : ∀ p : Fin (P₀.qrdmCount h0 τ δ),
      P₁.R₁₁ ⟨p, by omega⟩ ⟨p, by omega⟩ = T₁ p p := fun p ↦ by
    dsimp only [P₁]; rw [P₀.qrdmStepOfValid_def, P₀.qrdmStep_def, P₀.extendBlock_R₁₁]
    have hsymm : finSumFinEquiv.symm (⟨p, by omega⟩ : Fin (0 + P₀.qrdmCount h0 τ δ)) =
        Sum.inr p := finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; ext; simp)
    simp [hsymm, T₁]; rfl
  have hP₂_prefix : ∀ i : Fin (0 + P₀.qrdmCount h0 τ δ),
      P₂.R₁₁ ⟨i, by omega⟩ ⟨i, by omega⟩ = P₁.R₁₁ i i := fun i ↦ by
    dsimp only [P₂]; rw [P₁.qrdmStepOfValid_def, P₁.qrdmStep_def, P₁.extendBlock_R₁₁]
    have hsymm : finSumFinEquiv.symm (⟨i, by omega⟩ :
        Fin ((0 + P₀.qrdmCount h0 τ δ) + P₁.qrdmCount hlt₁ τ δ)) = Sum.inl i :=
      finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; ext; simp)
    simp [hsymm]
  have hP₂_00 : |P₂.R₁₁ ⟨0, by omega⟩ ⟨0, by omega⟩| = 1 := by
    rw [hP₂_prefix ⟨0, by omega⟩, hP₁_diag ⟨0, by omega⟩, hT₁_00]
  have hP₂_11 : |P₂.R₁₁ ⟨1, by omega⟩ ⟨1, by omega⟩| = 57 / 100 := by
    rw [hP₂_prefix ⟨1, by omega⟩, hP₁_diag ⟨1, by omega⟩, hT₁_11]
  let e₂ : Fin 3 ≃ Fin ((0 + P₀.qrdmCount h0 τ δ) + P₁.qrdmCount hlt₁ τ δ) := finCongr hns₂.symm
  have hM₂_eq : partialQRMatrix
      (P₁.add_qrdmCount_le_rows_of_valid hlt₁ hR₁ hτ0 hτ1 hδ₁)
      (P₁.add_qrdmCount_le_cols hlt₁ τ δ) P₂.R₁₁ P₂.R₁₂ P₂.R₂₂ = P₂.R₁₁.submatrix e₂ e₂ := by
    ext i j; rw [partialQRMatrix_lt_lt _ _ _ _ _ (by omega) (by omega)]; rfl
  have horth_abs : ∀ {U : Matrix (Fin 3) (Fin 3) ℝ},
      U ∈ Matrix.orthogonalGroup (Fin 3) ℝ → |U.det| = 1 := fun {U} hU ↦ by
    have h1 : (Uᵀ * U).det = 1 := by rw [(mem_orthogonalGroup_iff' _ _).mp hU, det_one]
    rw [det_mul, det_transpose, ← sq] at h1
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, h1, one_pow])
  have hP₂_det_abs : |(P₂.R₁₁.submatrix e₂ e₂).det| = 57 / 125 := by
    have hmul := congrArg (fun M ↦ |M.det|) P₂.eq_mul
    rw [det_mul, det_mul, abs_mul, abs_mul,
      horth_abs (colPermMatrix_mem_orthogonalGroup P₂.perm),
      horth_abs P₂.Q.2, mul_one, one_mul, hM₂_eq, hA_det] at hmul
    norm_num at hmul ⊢; exact hmul.symm
  have hR₂_upper : (P₂.R₁₁.submatrix e₂ e₂).IsUpperTriangular := fun i j hij ↦
    P₂.isUpperTriangular_R₁₁ (by simpa [e₂] using hij)
  have he₂_0 : e₂ 0 = ⟨0, by omega⟩ := by ext; simp [e₂]
  have he₂_1 : e₂ 1 = ⟨1, by omega⟩ := by ext; simp [e₂]
  have he₂_2 : e₂ 2 = ⟨2, by omega⟩ := by ext; simp [e₂]
  have hR₂_det_prod : (P₂.R₁₁.submatrix e₂ e₂).det =
      P₂.R₁₁ ⟨0, by omega⟩ ⟨0, by omega⟩ * P₂.R₁₁ ⟨1, by omega⟩ ⟨1, by omega⟩ *
        P₂.R₁₁ ⟨2, by omega⟩ ⟨2, by omega⟩ := by
    rw [det_fin_three, hR₂_upper (by decide : (0 : Fin 3) < 1),
      hR₂_upper (by decide : (0 : Fin 3) < 2), hR₂_upper (by decide : (1 : Fin 3) < 2)]
    simp only [submatrix_apply, he₂_0, he₂_1, he₂_2]; ring
  have hP₂_22 : |P₂.R₁₁ ⟨2, by omega⟩ ⟨2, by omega⟩| = 4 / 5 := by
    rw [hR₂_det_prod, abs_mul, abs_mul, hP₂_00, hP₂_11] at hP₂_det_abs; linarith
  have hstrict : |P₂.R₁₁ ⟨1, by omega⟩ ⟨1, by omega⟩| < |P₂.R₁₁ ⟨2, by omega⟩ ⟨2, by omega⟩| := by
    rw [hP₂_11, hP₂_22]; norm_num
  exact ⟨A, τ, δ, hτ0, hτ1, hR₀, hδ₀, hns₁, hR₁, hδ₁, hns₂, hstrict, fun hanti ↦
    hstrict.not_ge (hanti (show (⟨1, by omega⟩ : Fin _) ≤ ⟨2, by omega⟩ by
      simp [Fin.le_iff_val_le_val]))⟩

end QRDMAlgorithm

/-! ### 2. Trailing Panel Minimum Singular-Value Bound -/

section BoundSigmaT
open scoped Matrix.Norms.L2Operator

namespace PartialPivotedQR

/-- **Block panel minimum singular-value lower bound**: if `1 ≤ k`, `C = P.blockPanel hsn' σ`
attains `maxColNorm C = maxColNorm P.R₂₂`, every column of `C` has norm at least
`τ * maxColNorm C` (`0 < τ`), and `cosineMatrix C` is strictly row diagonally dominant with
minimum row margin `γ > 1 - τ ^ 2`, then
`√(γ + τ ^ 2 - 1) / √(n - (ns + k) + 1) * σ_{ns + k}(A) ≤
  (P.blockUpperT hsm' hsn' σ).minSingularValue`. -/
theorem minSingularValue_blockUpperT_ge {m n ns k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hk : 1 ≤ k) (hsm' : ns + k ≤ m) (hsn' : ns + k ≤ n) (σ : Equiv.Perm (Fin (n - ns)))
    {τ : ℝ} (hmax : maxColNorm (P.blockPanel hsn' σ) = maxColNorm P.R₂₂) (hτ : 0 < τ)
    (hcol : ∀ j : Fin k,
      τ * maxColNorm (P.blockPanel hsn' σ) ≤ ‖colVec (P.blockPanel hsn' σ) j‖)
    (hSDD : (cosineMatrix (P.blockPanel hsn' σ)).IsStrictlyRowDiagDominant)
    (hγ : 1 - τ ^ 2 < Finset.univ.inf' (@Finset.univ_nonempty _ _ ⟨⟨0, hk⟩⟩)
      (cosineMatrix (P.blockPanel hsn' σ)).rowDomMargin) :
    let hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let γ := Finset.univ.inf' (@Finset.univ_nonempty _ _ hne)
      (cosineMatrix (P.blockPanel hsn' σ)).rowDomMargin
    Real.sqrt (γ + τ ^ 2 - 1) / Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) *
        A.toEuclideanLin.singularValues (ns + k - 1) ≤
      (P.blockUpperT hsm' hsn' σ).minSingularValue := by
  intro hne γ
  let C := P.blockPanel hsn' σ
  let P' := P.extendBlock hsm' hsn' σ
  let M' := partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂
  let T := P.blockUpperT hsm' hsn' σ
  let Tbar := P.blockUpperTrail hsm' hsn' σ
  let klast : Fin k := ⟨k - 1, by omega⟩
  let W : Matrix (Fin 1 ⊕ Fin (m - (ns + k))) (Fin 1 ⊕ Fin (n - (ns + k))) ℝ :=
    fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ T klast klast)
      (Matrix.of fun (_ : Fin 1) j ↦ Tbar klast j) 0 P'.R₂₂
  let f : Fin 1 ⊕ Fin (m - (ns + k)) ↪ Fin m :=
    { toFun := Sum.elim (fun _ ↦ ⟨ns + k - 1, by omega⟩) (fun i ↦ ⟨ns + k + i, by omega⟩)
      inj' := fun a b hab ↦ by
        rcases a with a | a <;> rcases b with b | b <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hab
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega)) }
  have hf_inl : ∀ r : Fin 1, f (Sum.inl r) = ⟨ns + k - 1, by omega⟩ := fun _ ↦ rfl
  have hf_inr : ∀ i : Fin (m - (ns + k)), f (Sum.inr i) = ⟨ns + k + i, by omega⟩ := fun _ ↦ rfl
  let ecol : Fin (ns + k - 1) ⊕ (Fin 1 ⊕ Fin (n - (ns + k))) ≃ Fin n :=
    (Equiv.sumAssoc (Fin (ns + k - 1)) (Fin 1) (Fin (n - (ns + k)))).symm.trans
      ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans
        (finSumFinEquiv.trans (finCongr (by omega))))
  have hecol_inl : ∀ c : Fin (ns + k - 1), ecol (Sum.inl c) = ⟨c, by omega⟩ := fun c ↦ by
    ext; simp [ecol]
  have hecol_inr_inl : ∀ c : Fin 1, ecol (Sum.inr (Sum.inl c)) = ⟨ns + k - 1, by omega⟩ :=
    fun c ↦ by fin_cases c; ext; simp [ecol]
  have hecol_inr_inr : ∀ j : Fin (n - (ns + k)),
      ecol (Sum.inr (Sum.inr j)) = ⟨ns + k + j, by omega⟩ := fun j ↦ by ext; simp [ecol]; omega
  have hsymm_klast : finSumFinEquiv.symm (⟨ns + k - 1, by omega⟩ : Fin (ns + k)) =
      Sum.inr klast :=
    finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; ext; simp [klast]; omega)
  have hsub_eq : M'.submatrix f ecol =
      fromCols (0 : Matrix (Fin 1 ⊕ Fin (m - (ns + k))) (Fin (ns + k - 1)) ℝ) W := by
    ext r c; rcases c with c | (c | j) <;> rcases r with r | i
    · rw [submatrix_apply, hf_inl, hecol_inl, fromCols_apply_inl, Matrix.zero_apply]
      change partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂ _ _ = 0
      rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ (by simp; omega) (by simp; omega)]
      exact P'.isUpperTriangular_R₁₁ (by simp [Fin.lt_def])
    · rw [submatrix_apply, hf_inr, hecol_inl, fromCols_apply_inl, Matrix.zero_apply]
      exact partialQRMatrix_ge_lt hsm' hsn' _ _ _ (by simp) (by simp; omega)
    · rw [submatrix_apply, hf_inl, hecol_inr_inl, fromCols_apply_inr]
      change partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂ _ _ = T klast klast
      rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ (by simp; omega) (by simp; omega)]
      change (P.extendBlock hsm' hsn' σ).R₁₁ ⟨ns + k - 1, by omega⟩ ⟨ns + k - 1, by omega⟩ = _
      rw [extendBlock_R₁₁, submatrix_apply, hsymm_klast]; rfl
    · rw [submatrix_apply, hf_inr, hecol_inr_inl, fromCols_apply_inr]
      exact partialQRMatrix_ge_lt hsm' hsn' _ _ _ (by simp) (by simp; omega)
    · rw [submatrix_apply, hf_inl, hecol_inr_inr, fromCols_apply_inr]
      change partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂ _ _ = Tbar klast j
      rw [partialQRMatrix_lt_ge hsm' hsn' _ _ _ (by simp; omega) (by simp)]
      change (P.extendBlock hsm' hsn' σ).R₁₂ ⟨ns + k - 1, by omega⟩
        ⟨ns + k + j - (ns + k), by omega⟩ = _
      rw [extendBlock_R₁₂, submatrix_apply, hsymm_klast, id_eq, fromRows_apply_inr]
      congr 1; ext; simp
    · rw [submatrix_apply, hf_inr, hecol_inr_inr, fromCols_apply_inr]
      change partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂ _ _ = P'.R₂₂ i j
      rw [partialQRMatrix_ge_ge hsm' hsn' _ _ _ (by simp) (by simp)]
      congr 1 <;> (ext; simp)
  have hsv_W : (M'.submatrix f id).toEuclideanLin.singularValues =
      W.toEuclideanLin.singularValues := by
    rw [← singularValues_toEuclideanLin_submatrix_equiv (M'.submatrix f id) (Equiv.refl _) ecol]
    change (M'.submatrix f ecol).toEuclideanLin.singularValues = _
    rw [hsub_eq, singularValues_toEuclideanLin_zero_fromCols]
  have hA_le_W : A.toEuclideanLin.singularValues (ns + k - 1) ≤ ‖W‖ := by
    have hth :=
      singularValues_le_singularValues_submatrix M' f (Function.Embedding.refl (Fin n)) 0
    have hidx : 0 + (Fintype.card (Fin m) - Fintype.card (Fin 1 ⊕ Fin (m - (ns + k)))) +
        (Fintype.card (Fin n) - Fintype.card (Fin n)) = ns + k - 1 := by
      simp only [Fintype.card_fin, Fintype.card_sum]; omega
    rw [hidx] at hth
    calc A.toEuclideanLin.singularValues (ns + k - 1)
        = M'.toEuclideanLin.singularValues (ns + k - 1) :=
          (DFunLike.congr_fun P'.singularValues_partialQRMatrix_eq (ns + k - 1)).symm
      _ ≤ (M'.submatrix f id).toEuclideanLin.singularValues 0 := hth
      _ = ‖W‖ := by rw [hsv_W, W.l2_opNorm_eq_singularValues_zero]
  have hW_col : maxColNorm W ≤ maxColNorm C := by
    refine (maxColNorm_le_iff (maxColNorm_nonneg C)).mpr fun col ↦ ?_
    rcases col with c | j
    · fin_cases c
      have hsq_le : ‖colVec W (Sum.inl 0)‖ ^ 2 ≤ ‖colVec T klast‖ ^ 2 := by
        rw [norm_colVec_sq, Fintype.sum_sum_type, Fin.sum_univ_one, norm_colVec_sq]
        simp only [W, fromBlocks_apply₁₁, fromBlocks_apply₂₁, of_apply, Matrix.zero_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (T i klast)) (Finset.mem_univ klast)
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le).trans
        ((norm_colVec_panelUpperT C (by omega) klast).trans_le
          (norm_colVec_le_maxColNorm C klast))
    · have hpyth : (∑ l : Fin k, (Tbar l j) ^ 2) + ‖colVec P'.R₂₂ j‖ ^ 2 =
          ‖colVec P.R₂₂ (σ ⟨k + j, by omega⟩)‖ ^ 2 := by
        have horth := norm_sq_eq_prefix_add_suffix_of_mem_orthogonalGroup
          (transpose_mem_orthogonalGroup_aux (compactWYMatrix_mem_orthogonalGroup
            (panelHouseholderVecs C))) (by omega : k ≤ m - ns) (colVec (P.blockTrail hsn' σ) j)
        have hcol_trail : ‖colVec (P.blockTrail hsn' σ) j‖ =
            ‖colVec P.R₂₂ (σ ⟨k + j, by omega⟩)‖ := by congr 1; ext r; simp
        have hpre : ‖WithLp.toLp 2 (fun l : Fin k ↦
            ((P.blockReflector hsn' σ)ᵀ *ᵥ (colVec (P.blockTrail hsn' σ) j).ofLp)
              (Fin.castLE (by omega) l))‖ ^ 2 = ∑ l : Fin k, (Tbar l j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp [Tbar, Matrix.mul_apply, mulVec, dotProduct, Real.norm_eq_abs]
        have hsuf : ‖WithLp.toLp 2 (fun r : Fin ((m - ns) - k) ↦
            ((P.blockReflector hsn' σ)ᵀ *ᵥ (colVec (P.blockTrail hsn' σ) j).ofLp)
              ⟨k + r, by omega⟩)‖ ^ 2 = ‖colVec P'.R₂₂ j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, norm_colVec_sq]
          exact Fintype.sum_equiv (finCongr (by omega : (m - ns) - k = m - (ns + k))) _ _
            fun r ↦ by
              simp [P', extendBlock_R₂₂, Matrix.mul_apply, mulVec, dotProduct, Real.norm_eq_abs]
        rw [hcol_trail, hpre, hsuf] at horth; exact horth.symm
      have hsq_le : ‖colVec W (Sum.inr j)‖ ^ 2 ≤ (maxColNorm C) ^ 2 := by
        rw [norm_colVec_sq, Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [W, fromBlocks_apply₁₂, fromBlocks_apply₂₂, of_apply, ← norm_colVec_sq P'.R₂₂ j]
        have h1 := Finset.single_le_sum (fun l _ ↦ sq_nonneg (Tbar l j)) (Finset.mem_univ klast)
        have h2 : ‖colVec P.R₂₂ (σ ⟨k + j, by omega⟩)‖ ^ 2 ≤ (maxColNorm C) ^ 2 := by
          rw [hmax]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_colVec_le_maxColNorm P.R₂₂ _) 2
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (maxColNorm_nonneg C)).mp hsq_le
  have hW_norm : ‖W‖ ≤ Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) * maxColNorm C := by
    calc ‖W‖ ≤ Real.sqrt (Fintype.card (Fin 1 ⊕ Fin (n - (ns + k)))) * maxColNorm W :=
          l2_opNorm_le_sqrt_card_mul_maxColNorm W
      _ = Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) * maxColNorm W := by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm 1]
      _ ≤ Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) * maxColNorm C :=
          mul_le_mul_of_nonneg_left hW_col (Real.sqrt_nonneg _)
  obtain ⟨j₀, hj₀⟩ := @exists_norm_colVec_eq_maxColNorm _ _ _ _ hne C
  have hC_min : Real.sqrt (γ + τ ^ 2 - 1) * maxColNorm C ≤ C.minSingularValue := by
    rw [← hj₀]
    exact @minSingularValue_ge_of_cosineMatrix_sdd _ _ _ _ _ hne C j₀ τ hj₀ hτ
      (fun j ↦ hj₀.symm ▸ hcol j) hSDD hγ
  have hden_pos : 0 < Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdiv_le : A.toEuclideanLin.singularValues (ns + k - 1) /
      Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) ≤ maxColNorm C :=
    (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hA_le_W.trans hW_norm)
  calc Real.sqrt (γ + τ ^ 2 - 1) / Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) *
        A.toEuclideanLin.singularValues (ns + k - 1)
      = Real.sqrt (γ + τ ^ 2 - 1) *
          (A.toEuclideanLin.singularValues (ns + k - 1) /
            Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.sqrt (γ + τ ^ 2 - 1) * maxColNorm C :=
        mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg _)
    _ ≤ C.minSingularValue := hC_min
    _ = T.minSingularValue := (P.minSingularValue_blockUpperT hsm' hsn' σ).symm

private lemma singularValues_eq_zero_of_R₂₂_eq_zero {m n ns k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hk : 1 ≤ k) (hR₂₂ : P.R₂₂ = 0) : A.toEuclideanLin.singularValues (ns + k - 1) = 0 :=
  le_antisymm ((A.toEuclideanLin.singularValues_antitone (by omega : ns ≤ ns + k - 1)).trans
    (P.singularValues_le_l2_opNorm_R₂₂.trans_eq (by rw [hR₂₂, norm_zero])))
    (A.toEuclideanLin.singularValues_nonneg _)

/-- **`QRDM` panel minimum singular-value lower bound**: specialization of
`minSingularValue_blockUpperT_ge` to a single `QRDM` step `P.qrdmStep hns_lt τ δ hsm'`. -/
theorem minSingularValue_qrdmStep_blockUpperT_ge {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hns_lt : ns < n) {τ δ : ℝ} (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    let k := P.qrdmCount hns_lt τ δ
    Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
        Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) *
        A.toEuclideanLin.singularValues (ns + k - 1) ≤
      (P.blockUpperT hsm' (P.add_qrdmCount_le_cols hns_lt τ δ)
        (P.qrdmPivotPerm hns_lt τ δ)).minSingularValue := by
  intro k
  have hk : 1 ≤ k := P.one_le_qrdmCount hns_lt τ δ
  by_cases hR₂₂ : P.R₂₂ = 0
  · rw [P.singularValues_eq_zero_of_R₂₂_eq_zero hk hR₂₂, mul_zero]
    exact (P.blockUpperT hsm' _ _).minSingularValue_nonneg
  · have hpan := P.blockPanel_qrdmPivotPerm_eq_dmSubmatrix hns_lt τ δ
    obtain ⟨⟨hSDD, hγ_gt⟩, -⟩ :=
      dmSubmatrix_satisfies_lemma_tau_gamma (by omega : 0 < n - ns) hR₂₂ hτ0 hτ1 hδ
    rw [P.qrdmRowDomMargin_def]
    refine P.minSingularValue_blockUpperT_ge hk hsm' _ _ ?_ hτ0 ?_ ?_ ?_
    · rw [hpan, maxColNorm_dmSubmatrix]
    · intro j; rw [hpan, maxColNorm_dmSubmatrix]
      exact norm_colVec_dmSubmatrix_ge (by omega) hτ1 δ j
    · rwa [hpan]
    · rwa [hpan]

end PartialPivotedQR
end BoundSigmaT

/-! ### 3. Interlacing Upper Bound, Inverse-Row-Norm Chain, and Worst-Case `QRDM` Bounds -/

section WorstCaseBounds
open scoped Matrix.Norms.L2Operator

/-- **Interlacing upper bound for a `2 × 2` block upper-triangular matrix**:
`(fromBlocks R B 0 T).minSingularValue ≤
  min R.minSingularValue (fromRows B T).minSingularValue`. -/
theorem minSingularValue_fromBlocks_upper_le_min {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (R : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : Matrix κ κ ℝ) :
    (fromBlocks R B 0 T).minSingularValue ≤
      min R.minSingularValue (fromRows B T).minSingularValue := by
  let U := fromBlocks R B (0 : Matrix κ ι ℝ) T
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos
  refine le_min ?_ ?_
  · have hsub₁ : U.submatrix (Function.Embedding.refl (ι ⊕ κ)) Function.Embedding.inl =
        fromRows R (0 : Matrix κ ι ℝ) := by ext x j; rcases x with i | i <;> rfl
    have hth₁ := singularValues_le_singularValues_submatrix U
      (Function.Embedding.refl (ι ⊕ κ)) (Function.Embedding.inl : ι ↪ ι ⊕ κ)
      (Fintype.card ι - 1)
    have hidx₁ : (Fintype.card ι - 1) + (Fintype.card (ι ⊕ κ) - Fintype.card (ι ⊕ κ)) +
        (Fintype.card (ι ⊕ κ) - Fintype.card ι) = Fintype.card (ι ⊕ κ) - 1 := by
      rw [Fintype.card_sum]; omega
    rw [hidx₁, hsub₁, singularValues_toEuclideanLin_fromRows_zero] at hth₁
    simpa only [minSingularValue_def] using hth₁
  · have hsub₂ : U.submatrix (Function.Embedding.refl (ι ⊕ κ)) Function.Embedding.inr =
        fromRows B T := by ext x j; rcases x with i | i <;> rfl
    have hth₂ := singularValues_le_singularValues_submatrix U
      (Function.Embedding.refl (ι ⊕ κ)) (Function.Embedding.inr : κ ↪ ι ⊕ κ)
      (Fintype.card κ - 1)
    have hidx₂ : (Fintype.card κ - 1) + (Fintype.card (ι ⊕ κ) - Fintype.card (ι ⊕ κ)) +
        (Fintype.card (ι ⊕ κ) - Fintype.card κ) = Fintype.card (ι ⊕ κ) - 1 := by
      rw [Fintype.card_sum]; omega
    rw [hidx₂, hsub₂] at hth₂
    simpa only [minSingularValue_def] using hth₂

/-- **Interlacing upper bound along `PartialPivotedQR.extendBlock`**: for `1 ≤ ns` and `1 ≤ k`,
`(P.extendBlock hsm' hsn' σ).R₁₁.minSingularValue ≤
  min P.R₁₁.minSingularValue
    (fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)).minSingularValue`. -/
theorem PartialPivotedQR.minSingularValue_extendBlock_R₁₁_le_min {m n ns k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}
    (P : PartialPivotedQR A ns hsm hsn) (hns : 1 ≤ ns) (hk : 1 ≤ k)
    (hsm' : ns + k ≤ m) (hsn' : ns + k ≤ n) (σ : Equiv.Perm (Fin (n - ns))) :
    (P.extendBlock hsm' hsn' σ).R₁₁.minSingularValue ≤
      min P.R₁₁.minSingularValue
        (fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)).minSingularValue := by
  have : Nonempty (Fin ns) := ⟨⟨0, hns⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [P.minSingularValue_extendBlock_R₁₁]; exact minSingularValue_fromBlocks_upper_le_min _ _ _

/-- Euclidean row-norm bound for a triple matrix product `G * B * H` in terms of `maxEntryNorm`:
`‖rowVec (G * B * H) h‖ ≤ k ^ 2 * ns * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H`. -/
theorem norm_rowVec_mul_mul_le_card_mul_maxEntryNorm {ns k : ℕ}
    (G : Matrix (Fin ns) (Fin ns) ℝ) (B : Matrix (Fin ns) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (h : Fin ns) :
    ‖rowVec (G * B * H) h‖ ≤
      (k : ℝ) ^ 2 * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H := by
  let F := G * B * H
  have hℓ2_le_ℓ1 : ‖rowVec F h‖ ≤ ∑ l : Fin k, |F h l| := by
    refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun l _ ↦ abs_nonneg _)).mp ?_
    rw [norm_rowVec_sq, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← sq_abs, sq]
    exact Finset.single_le_sum (f := fun m : Fin k ↦ |F h l| * |F h m|)
      (fun m _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
  have hentry_le : ∀ l : Fin k,
      |F h l| ≤ (k : ℝ) * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H :=
    fun l ↦ by
    have hexp : F h l = ∑ i : Fin k, ∑ j : Fin ns, G h j * B j i * H i l := by
      simp only [F, Matrix.mul_apply, Finset.sum_mul]
    rw [hexp]
    calc |∑ i : Fin k, ∑ j : Fin ns, G h j * B j i * H i l|
        ≤ ∑ i : Fin k, |∑ j : Fin ns, G h j * B j i * H i l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin ns, |G h j * B j i * H i l| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin ns,
            maxEntryNorm G * maxEntryNorm B * maxEntryNorm H := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (abs_apply_le_maxEntryNorm G h j) (abs_apply_le_maxEntryNorm B j i)
              (abs_nonneg _) (maxEntryNorm_nonneg G))
            (abs_apply_le_maxEntryNorm H i l) (abs_nonneg _)
            (mul_nonneg (maxEntryNorm_nonneg G) (maxEntryNorm_nonneg B))
      _ = (k : ℝ) * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ‖rowVec F h‖ ≤ ∑ l : Fin k, |F h l| := hℓ2_le_ℓ1
    _ ≤ ∑ _l : Fin k,
          ((k : ℝ) * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H) :=
        Finset.sum_le_sum fun l _ ↦ hentry_le l
    _ = (k : ℝ) ^ 2 * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Euclidean row-norm bound for a triple matrix product `G * B * H` in terms of spectral norms:
`‖rowVec (G * B * H) h‖ ≤ k ^ 2 * ns * ‖G‖ * ‖B‖ * ‖H‖`. -/
theorem norm_rowVec_mul_mul_le_card_mul_l2_opNorm {ns k : ℕ}
    (G : Matrix (Fin ns) (Fin ns) ℝ) (B : Matrix (Fin ns) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (h : Fin ns) :
    ‖rowVec (G * B * H) h‖ ≤ (k : ℝ) ^ 2 * (ns : ℝ) * ‖G‖ * ‖B‖ * ‖H‖ := by
  have h1 : maxEntryNorm G * maxEntryNorm B * maxEntryNorm H ≤ ‖G‖ * ‖B‖ * ‖H‖ :=
    mul_le_mul
      (mul_le_mul (maxEntryNorm_le_l2_opNorm G) (maxEntryNorm_le_l2_opNorm B)
        (maxEntryNorm_nonneg B) (norm_nonneg G))
      (maxEntryNorm_le_l2_opNorm H) (maxEntryNorm_nonneg H)
      (mul_nonneg (norm_nonneg G) (norm_nonneg B))
  refine (norm_rowVec_mul_mul_le_card_mul_maxEntryNorm G B H h).trans ?_
  calc (k : ℝ) ^ 2 * (ns : ℝ) * maxEntryNorm G * maxEntryNorm B * maxEntryNorm H
      = (k : ℝ) ^ 2 * (ns : ℝ) * (maxEntryNorm G * maxEntryNorm B * maxEntryNorm H) := by ring
    _ ≤ (k : ℝ) ^ 2 * (ns : ℝ) * (‖G‖ * ‖B‖ * ‖H‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (k : ℝ) ^ 2 * (ns : ℝ) * ‖G‖ * ‖B‖ * ‖H‖ := by ring

/-- **Inverse-row-norm block upper-triangular minimum singular-value bound**: proved via
`fromBlocks_upper_inv`, `minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card`, and
`norm_rowVec_mul_mul_le_card_mul_maxEntryNorm`. -/
theorem minSingularValue_fromBlocks_upper_ge_via_rowVec_inv {ns k : ℕ}
    {R : Matrix (Fin ns) (Fin ns) ℝ} {B : Matrix (Fin ns) (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin k) ℝ} {M : ℝ}
    (hns : 1 ≤ ns) (hk : 1 ≤ k) (hR : IsUnit R) (hT : IsUnit T)
    (hBT : ‖fromRows B T‖ ≤ M) (hRM : R.minSingularValue ≤ M) :
    R.minSingularValue * T.minSingularValue /
        (Real.sqrt (2 * ((ns + k : ℕ) : ℝ)) * (k : ℝ) ^ 2 * (ns : ℝ) * M) ≤
      (fromBlocks R B 0 T).minSingularValue := by
  have : Nonempty (Fin ns) := ⟨⟨0, hns⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin ns ⊕ Fin k) := ⟨Sum.inl ⟨0, hns⟩⟩
  let U : Matrix (Fin ns ⊕ Fin k) (Fin ns ⊕ Fin k) ℝ := fromBlocks R B 0 T
  have hU : IsUnit U := isUnit_fromBlocks_upper B hR hT
  have hσR : 0 < R.minSingularValue := minSingularValue_pos_of_isUnit hR
  have hσT : 0 < T.minSingularValue := minSingularValue_pos_of_isUnit hT
  have hM_pos : 0 < M := hσR.trans_le hRM
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hns1 : (1 : ℝ) ≤ (ns : ℝ) := by exact_mod_cast hns
  have hkns1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (ns : ℝ) := by nlinarith
  have hB_le_M : ‖B‖ ≤ M := by
    have hsub : B = (fromRows B T).submatrix Function.Embedding.inl (Function.Embedding.refl _) :=
      by ext i j; rfl
    rw [hsub]; exact (l2_opNorm_submatrix_le (fromRows B T) _ _).trans hBT
  have hσT_le_M : T.minSingularValue ≤ M := by
    have hsub : T = (fromRows B T).submatrix Function.Embedding.inr (Function.Embedding.refl _) :=
      by ext i j; rfl
    have hT_le_M : ‖T‖ ≤ M := by
      rw [hsub]; exact (l2_opNorm_submatrix_le (fromRows B T) _ _).trans hBT
    have hσT_le_T : T.minSingularValue ≤ ‖T‖ := by
      rw [minSingularValue_def, T.l2_opNorm_eq_singularValues_zero]
      exact T.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
    exact hσT_le_T.trans hT_le_M
  let c : ℝ := R.minSingularValue * T.minSingularValue /
    (Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M)
  have hc_pos : 0 < c := by positivity
  have hrow_bound : ∀ p : Fin ns ⊕ Fin k, c ≤ ‖rowVec U⁻¹ p‖⁻¹ := fun p ↦ by
    refine (le_inv_comm₀ hc_pos (norm_pos_iff.mpr (rowVec_inv_ne_zero hU p))).mpr ?_
    have hcinv : c⁻¹ = Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M /
        (R.minSingularValue * T.minSingularValue) := by simp only [c, inv_div]
    rw [hcinv, show U⁻¹ = fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹ from fromBlocks_upper_inv B hR hT]
    rcases p with h | l
    · let F := R⁻¹ * B * T⁻¹
      have hsplit : ‖rowVec (fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹) (Sum.inl h)‖ ^ 2 =
          ‖rowVec R⁻¹ h‖ ^ 2 + ‖rowVec F h‖ ^ 2 := by
        rw [norm_rowVec_sq, Fintype.sum_sum_type, norm_rowVec_sq, norm_rowVec_sq]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [F, Matrix.neg_mul]
      have hg : ‖rowVec R⁻¹ h‖ ≤ (R.minSingularValue)⁻¹ :=
        (le_inv_comm₀ hσR (norm_pos_iff.mpr (rowVec_inv_ne_zero hR h))).mp
          ((minSingularValue_le_inf'_inv_norm_rowVec_inv hR).trans
            (Finset.inf'_le (fun i ↦ ‖rowVec R⁻¹ i‖⁻¹) (Finset.mem_univ h)))
      have hf : ‖rowVec F h‖ ≤ (k : ℝ) ^ 2 * (ns : ℝ) * (R.minSingularValue)⁻¹ * M *
          (T.minSingularValue)⁻¹ := by
        calc ‖rowVec F h‖
            ≤ (k : ℝ) ^ 2 * (ns : ℝ) * ‖R⁻¹‖ * ‖B‖ * ‖T⁻¹‖ :=
              norm_rowVec_mul_mul_le_card_mul_l2_opNorm R⁻¹ B T⁻¹ h
          _ = (k : ℝ) ^ 2 * (ns : ℝ) * (R.minSingularValue)⁻¹ * ‖B‖ * (T.minSingularValue)⁻¹ := by
              rw [l2_opNorm_inv_eq_inv_minSingularValue hR,
                l2_opNorm_inv_eq_inv_minSingularValue hT]
          _ ≤ (k : ℝ) ^ 2 * (ns : ℝ) * (R.minSingularValue)⁻¹ * M * (T.minSingularValue)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB_le_M (by positivity)) (inv_nonneg.mpr hσT.le)
      have hmul_sq : (R.minSingularValue * T.minSingularValue) ^ 2 *
          ‖rowVec (fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹) (Sum.inl h)‖ ^ 2 ≤
          (Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M) ^ 2 := by
        have hg_mul : R.minSingularValue * T.minSingularValue * ‖rowVec R⁻¹ h‖ ≤
            (k : ℝ) ^ 2 * (ns : ℝ) * M := by
          have h1 : R.minSingularValue * ‖rowVec R⁻¹ h‖ ≤ 1 :=
            (mul_le_mul_of_nonneg_left hg hσR.le).trans_eq (mul_inv_cancel₀ hσR.ne')
          calc R.minSingularValue * T.minSingularValue * ‖rowVec R⁻¹ h‖
              = (R.minSingularValue * ‖rowVec R⁻¹ h‖) * T.minSingularValue := by ring
            _ ≤ 1 * M := mul_le_mul h1 hσT_le_M hσT.le zero_le_one
            _ ≤ (k : ℝ) ^ 2 * (ns : ℝ) * M := by nlinarith
        have hf_mul : R.minSingularValue * T.minSingularValue * ‖rowVec F h‖ ≤
            (k : ℝ) ^ 2 * (ns : ℝ) * M := by
          have h2 := mul_le_mul_of_nonneg_left hf (mul_pos hσR hσT).le
          have hsimp : R.minSingularValue * T.minSingularValue *
              ((k : ℝ) ^ 2 * (ns : ℝ) * (R.minSingularValue)⁻¹ * M * (T.minSingularValue)⁻¹) =
              (k : ℝ) ^ 2 * (ns : ℝ) * M := by
            have hR0 := hσR.ne'; have hT0 := hσT.ne'; field_simp
          rwa [hsimp] at h2
        have hsq1 := pow_le_pow_left₀ (by positivity) hg_mul 2
        have hsq2 := pow_le_pow_left₀ (by positivity) hf_mul 2
        rw [hsplit, mul_add, ← mul_pow, ← mul_pow]
        have hrhs : (Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M) ^ 2 =
            2 * ((k : ℝ) ^ 2 * (ns : ℝ) * M) ^ 2 := by
          rw [show Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M =
            Real.sqrt 2 * ((k : ℝ) ^ 2 * (ns : ℝ) * M) by ring, mul_pow, Real.sq_sqrt two_pos.le]
        rw [hrhs]; linarith
      have hdiv_sq : ‖rowVec (fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹) (Sum.inl h)‖ ^ 2 ≤
          (Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M /
            (R.minSingularValue * T.minSingularValue)) ^ 2 := by
        rw [div_pow]
        exact (le_div_iff₀ (sq_pos_of_pos (mul_pos hσR hσT))).mpr (by linarith)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiv_sq
    · have hsplit : ‖rowVec (fromBlocks R⁻¹ (-R⁻¹ * B * T⁻¹) 0 T⁻¹) (Sum.inr l)‖ =
          ‖rowVec T⁻¹ l‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [norm_rowVec_sq, Fintype.sum_sum_type, norm_rowVec_sq]; simp
      rw [hsplit]
      have hh : ‖rowVec T⁻¹ l‖ ≤ (T.minSingularValue)⁻¹ :=
        (le_inv_comm₀ hσT (norm_pos_iff.mpr (rowVec_inv_ne_zero hT l))).mp
          ((minSingularValue_le_inf'_inv_norm_rowVec_inv hT).trans
            (Finset.inf'_le (fun i ↦ ‖rowVec T⁻¹ i‖⁻¹) (Finset.mem_univ l)))
      have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hnum_ge : R.minSingularValue ≤ Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M := by
        have h1 := one_le_mul_of_one_le_of_one_le hsqrt2_ge1 hkns1
        calc R.minSingularValue ≤ 1 * M := by linarith
          _ ≤ Real.sqrt 2 * ((k : ℝ) ^ 2 * (ns : ℝ)) * M :=
              mul_le_mul_of_nonneg_right h1 hM_pos.le
          _ = Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M := by ring
      calc ‖rowVec T⁻¹ l‖ ≤ 1 / T.minSingularValue := by simpa [one_div] using hh
        _ = R.minSingularValue / (R.minSingularValue * T.minSingularValue) := by
            have hR0 := hσR.ne'; field_simp
        _ ≤ Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M /
              (R.minSingularValue * T.minSingularValue) :=
            div_le_div_of_nonneg_right hnum_ge (mul_pos hσR hσT).le
  have hinf_ge : c ≤ Finset.univ.inf' Finset.univ_nonempty (fun p ↦ ‖rowVec U⁻¹ p‖⁻¹) :=
    Finset.le_inf' _ _ fun p _ ↦ hrow_bound p
  have hinf_le := (minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card hU).2
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hinf_le
  have hsqrt_pos : 0 < Real.sqrt ((ns + k : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc_div : c / Real.sqrt ((ns + k : ℕ) : ℝ) ≤ U.minSingularValue :=
    (div_le_iff₀ hsqrt_pos).mpr (by rw [mul_comm]; exact hinf_ge.trans hinf_le)
  have hceq : c / Real.sqrt ((ns + k : ℕ) : ℝ) =
      R.minSingularValue * T.minSingularValue /
        (Real.sqrt (2 * ((ns + k : ℕ) : ℝ)) * (k : ℝ) ^ 2 * (ns : ℝ) * M) := by
    simp only [c, div_div]
    rw [show Real.sqrt 2 * (k : ℝ) ^ 2 * (ns : ℝ) * M * Real.sqrt ((ns + k : ℕ) : ℝ) =
      (Real.sqrt 2 * Real.sqrt ((ns + k : ℕ) : ℝ)) * (k : ℝ) ^ 2 * (ns : ℝ) * M by ring,
      ← Real.sqrt_mul two_pos.le]
  rwa [← hceq]

private lemma minSingularValue_R₁₁_le_l2_opNorm_aux {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : s ≤ m} {hsn : s ≤ n} (P : PartialPivotedQR A s hsm hsn) :
    P.R₁₁.minSingularValue ≤ ‖A‖ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    rw [P.R₁₁.minSingularValue_of_isEmpty]; exact norm_nonneg A
  · exact (P.minSingularValue_R₁₁_le_singularValues hs).trans
      ((A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)).trans_eq
        A.l2_opNorm_eq_singularValues_zero.symm)

namespace PartialPivotedQR

private lemma minSingularValue_qrdmStep_blockUpperT_pos {m n ns : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}
    (P : PartialPivotedQR A ns hsm hsn) (hns_lt : ns < n)
    {τ δ : ℝ} (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) (hR₂₂ : P.R₂₂ ≠ 0)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    0 < (P.blockUpperT hsm' (P.add_qrdmCount_le_cols hns_lt τ δ)
      (P.qrdmPivotPerm hns_lt τ δ)).minSingularValue := by
  obtain ⟨-, -, hpos, hmin, -⟩ :=
    dmSubmatrix_satisfies_lemma_tau_gamma (by omega : 0 < n - ns) hR₂₂ hτ0 hτ1 hδ
  rw [P.minSingularValue_blockUpperT, P.blockPanel_qrdmPivotPerm_eq_dmSubmatrix hns_lt τ δ]
  exact hpos.trans_le hmin

/-- **Sharper spectral `QRDM` minimum singular-value bound**: valid for all
`ns + P.qrdmCount hns_lt τ δ ≤ n` (`1 ≤ ns`, `A ≠ 0`). -/
theorem minSingularValue_qrdmStep_R₁₁_ge_sharp {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hns : 1 ≤ ns) (hns_lt : ns < n) {τ δ : ℝ}
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    let k := P.qrdmCount hns_lt τ δ
    A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
        (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
          Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ))) ≤
      (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := by
  intro k
  have hk : 1 ≤ k := P.one_le_qrdmCount hns_lt τ δ
  rcases eq_or_lt_of_le P.R₁₁.minSingularValue_nonneg with hσ0 | hσ_pos
  · rw [← hσ0, zero_div, mul_zero, zero_mul]
    exact (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue_nonneg
  by_cases hR₂₂ : P.R₂₂ = 0
  · rw [P.singularValues_eq_zero_of_R₂₂_eq_zero hk hR₂₂, zero_mul, zero_mul]
    exact (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue_nonneg
  · have : Nonempty (Fin ns) := ⟨⟨0, hns⟩⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hT_pos := P.minSingularValue_qrdmStep_blockUpperT_pos hns_lt hsm' hR₂₂ hτ0 hτ1 hδ
    let hsn' := P.add_qrdmCount_le_cols hns_lt τ δ
    let σ := P.qrdmPivotPerm hns_lt τ δ
    have hfb := minSingularValue_fromBlocks_upper_ge
      (isUnit_of_minSingularValue_pos_fin hσ_pos) (isUnit_of_minSingularValue_pos_fin hT_pos)
      (P.l2_opNorm_fromRows_blockTopLead_blockUpperT_le hsm' hsn' σ)
      (minSingularValue_R₁₁_le_l2_opNorm_aux P)
    rw [← P.minSingularValue_extendBlock_R₁₁ hsm' hsn' σ, ← P.qrdmStep_def hns_lt τ δ hsm'] at hfb
    have hlem2 := P.minSingularValue_qrdmStep_blockUpperT_ge hns_lt hsm' hτ0 hτ1 hδ
    calc A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
            Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ)))
        = P.R₁₁.minSingularValue *
            (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
              Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) *
              A.toEuclideanLin.singularValues (ns + k - 1)) /
            (Real.sqrt 2 * ‖A‖) := by rw [Real.sqrt_mul two_pos.le]; ring
      _ ≤ P.R₁₁.minSingularValue * (P.blockUpperT hsm' hsn' σ).minSingularValue /
            (Real.sqrt 2 * ‖A‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlem2 hσ_pos.le) (by positivity)
      _ ≤ (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := hfb

/-- **Inverse-row-norm `QRDM` minimum singular-value bound (all `ns + k ≤ n`)**: proved directly
from `minSingularValue_fromBlocks_upper_ge_via_rowVec_inv` and
`minSingularValue_qrdmStep_blockUpperT_ge`. -/
theorem minSingularValue_qrdmStep_R₁₁_ge_succ {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hns : 1 ≤ ns) (hns_lt : ns < n) {τ δ : ℝ}
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    let k := P.qrdmCount hns_lt τ δ
    A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
        (1 / Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ))) *
        (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
          ((k : ℝ) ^ 2 * (ns : ℝ))) ≤
      (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := by
  intro k
  have hk : 1 ≤ k := P.one_le_qrdmCount hns_lt τ δ
  rcases eq_or_lt_of_le P.R₁₁.minSingularValue_nonneg with hσ0 | hσ_pos
  · rw [← hσ0, zero_div, mul_zero, zero_mul, zero_mul]
    exact (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue_nonneg
  by_cases hR₂₂ : P.R₂₂ = 0
  · rw [P.singularValues_eq_zero_of_R₂₂_eq_zero hk hR₂₂, zero_mul, zero_mul, zero_mul]
    exact (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue_nonneg
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hT_pos := P.minSingularValue_qrdmStep_blockUpperT_pos hns_lt hsm' hR₂₂ hτ0 hτ1 hδ
    let hsn' := P.add_qrdmCount_le_cols hns_lt τ δ
    let σ := P.qrdmPivotPerm hns_lt τ δ
    have hfb := minSingularValue_fromBlocks_upper_ge_via_rowVec_inv hns hk
      (isUnit_of_minSingularValue_pos_fin hσ_pos) (isUnit_of_minSingularValue_pos_fin hT_pos)
      (P.l2_opNorm_fromRows_blockTopLead_blockUpperT_le hsm' hsn' σ)
      (minSingularValue_R₁₁_le_l2_opNorm_aux P)
    rw [← P.minSingularValue_extendBlock_R₁₁ hsm' hsn' σ, ← P.qrdmStep_def hns_lt τ δ hsm'] at hfb
    have hlem2 := P.minSingularValue_qrdmStep_blockUpperT_ge hns_lt hsm' hτ0 hτ1 hδ
    have hsqrt_eq : Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ)) =
        Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((ns + k : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1; ring
    calc A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          (1 / Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ))) *
          (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) / ((k : ℝ) ^ 2 * (ns : ℝ)))
        = P.R₁₁.minSingularValue *
            (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
              Real.sqrt ((n - (ns + k) + 1 : ℕ) : ℝ) *
              A.toEuclideanLin.singularValues (ns + k - 1)) /
            (Real.sqrt (2 * ((ns + k : ℕ) : ℝ)) * (k : ℝ) ^ 2 * (ns : ℝ) * ‖A‖) := by
          rw [hsqrt_eq]; ring
      _ ≤ P.R₁₁.minSingularValue * (P.blockUpperT hsm' hsn' σ).minSingularValue /
            (Real.sqrt (2 * ((ns + k : ℕ) : ℝ)) * (k : ℝ) ^ 2 * (ns : ℝ) * ‖A‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlem2 hσ_pos.le) (by positivity)
      _ ≤ (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := hfb

/-- **Worst-case `QRDM` minimum singular-value bound**: for `1 ≤ ns`,
`ns + P.qrdmCount hns_lt τ δ < n`, `A ≠ 0`, `0 < τ ≤ 1`, and valid candidate-set threshold `δ`,
`σ_{ns+k}(A) * (σ_min(P.R₁₁) / ‖A‖) * (1 / √(2 * (n - (ns + k)) * (ns + k))) *
  (√(γ + τ ^ 2 - 1) / (k ^ 2 * ns)) ≤ σ_min((P.qrdmStep hns_lt τ δ hsm').R₁₁)`. -/
theorem minSingularValue_qrdmStep_R₁₁_ge {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    (hns : 1 ≤ ns) (hns_lt : ns < n) {τ δ : ℝ}
    (hsm' : ns + P.qrdmCount hns_lt τ δ ≤ m) (hsn_lt : ns + P.qrdmCount hns_lt τ δ < n)
    (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)) :
    let k := P.qrdmCount hns_lt τ δ
    A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
        (1 / Real.sqrt (2 * ((n - (ns + k) : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ))) *
        (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
          ((k : ℝ) ^ 2 * (ns : ℝ))) ≤
      (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := by
  intro k
  have hk : 1 ≤ k := P.one_le_qrdmCount hns_lt τ δ
  have hsharp := P.minSingularValue_qrdmStep_R₁₁_ge_sharp hns hns_lt hsm' hA hτ0 hτ1 hδ
  have hd_le : 2 * ((n - (ns + k) + 1 : ℕ) : ℝ) ≤
      2 * ((n - (ns + k) : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((ns + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ ns + k by omega)
    have hd1 : (1 : ℝ) ≤ ((n - (ns + k) : ℕ) : ℝ) :=
      by exact_mod_cast (show 1 ≤ n - (ns + k) by omega)
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hsqrt_le : Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ)) ≤
      Real.sqrt (2 * ((n - (ns + k) : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ)) *
        ((k : ℝ) ^ 2 * (ns : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hns1 : (1 : ℝ) ≤ (ns : ℝ) := by exact_mod_cast hns
    exact (Real.sqrt_le_sqrt hd_le).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by nlinarith))
  have hinv_le := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  have hnonneg : 0 ≤ A.toEuclideanLin.singularValues (ns + k - 1) *
      (P.R₁₁.minSingularValue / ‖A‖) *
        Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (A.toEuclideanLin.singularValues_nonneg _)
      (div_nonneg P.R₁₁.minSingularValue_nonneg (norm_nonneg A))) (Real.sqrt_nonneg _)
  calc A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
        (1 / Real.sqrt (2 * ((n - (ns + k) : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ))) *
        (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) / ((k : ℝ) ^ 2 * (ns : ℝ)))
      = (A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1)) *
          (1 / (Real.sqrt (2 * ((n - (ns + k) : ℕ) : ℝ) * ((ns + k : ℕ) : ℝ)) *
            ((k : ℝ) ^ 2 * (ns : ℝ)))) := by ring
    _ ≤ (A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1)) *
          (1 / Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_le hnonneg
    _ = A.toEuclideanLin.singularValues (ns + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          (Real.sqrt (P.qrdmRowDomMargin hns_lt τ δ + τ ^ 2 - 1) /
            Real.sqrt (2 * ((n - (ns + k) + 1 : ℕ) : ℝ))) := by ring
    _ ≤ (P.qrdmStep hns_lt τ δ hsm').R₁₁.minSingularValue := hsharp

end PartialPivotedQR

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness for `minSingularValue_qrdmStep_R₁₁_ge`**: explicit
`4 × 4` rank-`3` matrix `A` and step-`1` partial pivoted QR factorization `P` selecting `k = 2`
columns (`ns + k = 3 < 4 = n`) with strictly positive worst-case `QRDM` singular-value lower
bound. -/
theorem exists_qrdmStep_theorem2_witness :
    let h14 : 1 ≤ 4 := by decide
    let hlt : 1 < 4 := by decide
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ)
      (P : PartialPivotedQR A 1 h14 h14) (τ δ : ℝ)
      (hsm' : 1 + P.qrdmCount hlt τ δ ≤ 4) (hsn_lt : 1 + P.qrdmCount hlt τ δ < 4)
      (hA : A ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
      (hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
        δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1)),
      let k := P.qrdmCount hlt τ δ
      2 ≤ k ∧
        0 < A.toEuclideanLin.singularValues (1 + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          (1 / Real.sqrt (2 * ((4 - (1 + k) : ℕ) : ℝ) * ((1 + k : ℕ) : ℝ))) *
          (Real.sqrt (P.qrdmRowDomMargin hlt τ δ + τ ^ 2 - 1) / ((k : ℝ) ^ 2 * (1 : ℝ))) ∧
        A.toEuclideanLin.singularValues (1 + k - 1) * (P.R₁₁.minSingularValue / ‖A‖) *
          (1 / Real.sqrt (2 * ((4 - (1 + k) : ℕ) : ℝ) * ((1 + k : ℕ) : ℝ))) *
          (Real.sqrt (P.qrdmRowDomMargin hlt τ δ + τ ^ 2 - 1) / ((k : ℝ) ^ 2 * (1 : ℝ))) ≤
          (P.qrdmStep hlt τ δ hsm').R₁₁.minSingularValue := by
  intro h14 hlt
  let d : Fin 4 → ℝ := ![(2 : ℝ), 1, 1, 0]
  let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal d
  let d₂ : Fin 3 → ℝ := ![(1 : ℝ), 1, 0]
  let P : PartialPivotedQR A 1 h14 h14 :=
    { perm := 1, Q := 1, R₁₁ := Matrix.of ![![(2 : ℝ)]], R₁₂ := 0, R₂₂ := diagonal d₂
      isUpperTriangular_R₁₁ := fun i j hij ↦ by fin_cases i; fin_cases j; omega
      eq_mul := by
        ext i j; simp only [colPermMatrix_one, Matrix.mul_one, Submonoid.coe_one, Matrix.one_mul]
        fin_cases i <;> fin_cases j <;> simp [A, d, d₂] }
  let τ : ℝ := 4 / 5
  let δ : ℝ := 16 / 25
  have hτ0 : 0 < τ := by norm_num [τ]
  have hτ1 : τ ≤ 1 := by norm_num [τ]
  have hA : A ≠ 0 := fun h0 ↦ by
    have h00 : A 0 0 = 0 := by rw [h0]; rfl
    norm_num [A, d] at h00
  have hd_anti : Antitone (fun i : Fin 4 ↦ ‖d i‖) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hdiag_sv : ∀ j : Fin 4, A.toEuclideanLin.singularValues j = ‖d j‖ := fun j ↦ by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin 4) ℝ) d (Equiv.refl (Fin 4)) hd_anti j
  have hA_norm : ‖A‖ = 2 := by
    rw [A.l2_opNorm_eq_singularValues_zero]; simpa [d] using hdiag_sv 0
  have hA_sv2 : A.toEuclideanLin.singularValues 2 = 1 := by simpa [d] using hdiag_sv 2
  have hcol_R₂₂ : ‖colVec P.R₂₂ 0‖ = 1 ∧ ‖colVec P.R₂₂ 1‖ = 1 ∧ ‖colVec P.R₂₂ 2‖ = 0 := by
    have hsq (j : Fin 3) (c : ℝ) (hc : 0 ≤ c) (h : ∑ i : Fin 3, (P.R₂₂ i j) ^ 2 = c ^ 2) :
        ‖colVec P.R₂₂ j‖ = c :=
      (sq_eq_sq₀ (norm_nonneg _) hc).mp ((norm_colVec_sq P.R₂₂ j).trans h)
    refine ⟨hsq 0 1 zero_le_one ?_, hsq 1 1 zero_le_one ?_, hsq 2 0 le_rfl ?_⟩ <;>
      (rw [Fin.sum_univ_three]; norm_num [P, d₂])
  obtain ⟨hr0, hr1, hr2⟩ := hcol_R₂₂
  have hmax_R₂₂ : maxColNorm P.R₂₂ = 1 := le_antisymm
    ((maxColNorm_le_iff zero_le_one).mpr fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2] <;>
        norm_num)
    (hr0 ▸ norm_colVec_le_maxColNorm P.R₂₂ 0)
  have hpiv : dmInitialPivot P.R₂₂ (by decide) = 0 :=
    Fin.le_zero_iff.mp (dmInitialPivot_le (hr0.trans hmax_R₂₂.symm))
  have hcand : dmCandidateFinset P.R₂₂ τ = {0, 1} := by
    ext j; rw [mem_dmCandidateFinset, hmax_R₂₂]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, τ] <;>
      norm_num
  have hpunct : dmPuncturedCandidateFinset P.R₂₂ (by decide) τ = {1} := by
    ext j; rw [mem_dmPuncturedCandidateFinset, hpiv, hmax_R₂₂]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr2, τ] <;>
      norm_num
  have hδ : (dmCandidateFinset P.R₂₂ τ).card ≤ 1 ∨
      δ ≤ τ ^ 2 / (((dmCandidateFinset P.R₂₂ τ).card : ℝ) - 1) := by
    right; rw [hcand]
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [hcard]; push_cast; norm_num [τ, δ]
  have hcos10 : cosineMatrix P.R₂₂ 1 0 = 0 := by
    rw [cosineMatrix_apply, hr1, hr0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num [P, d₂]
  have hlist : dmSelectedList P.R₂₂ (by decide) τ δ = [0, 1] := by
    rw [dmSelectedList_def, hpunct, Finset.sort_singleton, hpiv]
    have hlt' : ∀ j ∈ ([0] : List (Fin 3)), |cosineMatrix P.R₂₂ 1 j| < δ := fun j hj ↦ by
      rw [List.mem_singleton.mp hj, hcos10]; norm_num [δ]
    simp only [List.foldl_cons, List.foldl_nil, ite_eq_left_iff.mpr fun h ↦ (h hlt').elim]; rfl
  have hk_eq : P.qrdmCount hlt τ δ = 2 := by
    rw [P.qrdmCount_def, dmCount_def, hlist]; rfl
  have hsm' : 1 + P.qrdmCount hlt τ δ ≤ 4 := by omega
  have hsn_lt : 1 + P.qrdmCount hlt τ δ < 4 := by omega
  have hR₁₁_unit : IsUnit P.R₁₁ := P.R₁₁.isUnit_iff_isUnit_det.mpr
    (det_fin_one P.R₁₁ ▸ isUnit_iff_ne_zero.mpr (by norm_num [P]))
  have hσR₁₁_pos : 0 < P.R₁₁.minSingularValue := minSingularValue_pos_of_isUnit hR₁₁_unit
  have hR₂₂_ne : P.R₂₂ ≠ 0 := fun h0 ↦ by
    have h00 : P.R₂₂ 0 0 = 0 := by rw [h0]; rfl
    norm_num [P, d₂] at h00
  obtain ⟨⟨-, hγ_dm⟩, -⟩ :=
    dmSubmatrix_satisfies_lemma_tau_gamma (by decide : 0 < 4 - 1) hR₂₂_ne hτ0 hτ1 hδ
  have hbound := P.minSingularValue_qrdmStep_R₁₁_ge le_rfl hlt hsm' hsn_lt hA hτ0 hτ1 hδ
  have hpos_lhs : 0 < A.toEuclideanLin.singularValues (1 + P.qrdmCount hlt τ δ - 1) *
      (P.R₁₁.minSingularValue / ‖A‖) *
      (1 / Real.sqrt (2 * ((4 - (1 + P.qrdmCount hlt τ δ) : ℕ) : ℝ) *
        ((1 + P.qrdmCount hlt τ δ : ℕ) : ℝ))) *
      (Real.sqrt (P.qrdmRowDomMargin hlt τ δ + τ ^ 2 - 1) /
        (((P.qrdmCount hlt τ δ : ℕ) : ℝ) ^ 2 * (1 : ℝ))) := by
    have hpan := P.blockPanel_qrdmPivotPerm_eq_dmSubmatrix hlt τ δ
    have hgap_pos : 0 < P.qrdmRowDomMargin hlt τ δ + τ ^ 2 - 1 := by
      rw [P.qrdmRowDomMargin_def, hpan]; linarith
    have hsv_pos : 0 < A.toEuclideanLin.singularValues (1 + P.qrdmCount hlt τ δ - 1) := by
      rw [show 1 + P.qrdmCount hlt τ δ - 1 = 2 by omega, hA_sv2]; exact zero_lt_one
    have hrad_pos : 0 < 2 * ((4 - (1 + P.qrdmCount hlt τ δ) : ℕ) : ℝ) *
        ((1 + P.qrdmCount hlt τ δ : ℕ) : ℝ) := by rw [hk_eq]; norm_num
    have hden_pos : 0 < ((P.qrdmCount hlt τ δ : ℝ) ^ 2 * (1 : ℝ)) := by rw [hk_eq]; norm_num
    have hsqrt_gap := Real.sqrt_pos.mpr hgap_pos
    have hsqrt_rad := Real.sqrt_pos.mpr hrad_pos
    have hA_pos : 0 < ‖A‖ := by rw [hA_norm]; norm_num
    positivity
  exact ⟨A, P, τ, δ, hsm', hsn_lt, hA, hτ0, hτ1, hδ, by omega, hpos_lhs,
    by simpa only [Nat.cast_one] using hbound⟩

end WorstCaseBounds

end Papers.arxiv_2106_03138
