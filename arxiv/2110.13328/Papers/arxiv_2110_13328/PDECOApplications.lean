module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13328.PreconditionedBounds
public import Papers.arxiv_2110_13328.InexactPreconditionedBounds

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# PDE-Constrained Optimization Applications and Joint Non-Vacuity

Applications of the unpreconditioned, exact-preconditioned, and inexact-preconditioned double
saddle-point eigenvalue bounds to distributed and boundary Poisson control problems
(`arXiv:2110.13328`, Section 5), together with non-trivial joint non-vacuity witnesses and
Section 2.2 proof-step counterexamples.

## Main declarations

- **Distributed Poisson control** (`bg22_tech_report.tex:1031-1184`): `pdecoDistK`,
  `pdecoDistKFlip`, `pdecoDistPrecondM`, `pearsonWathenS2tilde`, `pdecoDistApproxPrecondM`,
  `pdecoDistK_charpoly_eq_flip`, `pdecoDistK_spectrum_eq_flip`, `pdecoDistKFlip_schur1_eq`,
  `pdecoDistKFlip_schur2_eq`, `pdecoDist_etaE_mat_eq`, `pdecoDist_etaE_mat_counterexample`,
  `pdecoDist_unprec_bounds`, `pdecoDist_exactPrecond_bounds`, `pearsonWathen_loewner_bounds`,
  `pearsonWathen_spectralEquiv`, `pdecoDist_inexactPrecond_bounds`.
- **Boundary Poisson control** (`bg22_tech_report.tex:1061-1225`): `pdecoBndK`,
  `pdecoBndPrecondM`, `pdecoBndApproxPrecondM`, `pdecoBnd_schur1_eq`, `pdecoBnd_schur2_eq`,
  `pdecoBnd_unprec_bounds`, `pdecoBnd_exactPrecond_bounds`.
- **Joint non-vacuity and Section 2.2 counterexamples**: `exists_doubleSaddle_joint_witness`,
  `pdecoDist_fin2_witness`, `saddleKE0_inertia_counterexample`,
  `unprec_pos_lower_ker_C_counterexample`.

## Source correspondence

Corresponds to `bg22_tech_report.tex` (`arXiv:2110.13328`):
- Section 5 (`\label{eqn:pdeco_dist_discrete}`, `\label{eqn:kflip}`): `pdecoDistK`,
  `pdecoDistKFlip`, `pdecoDistK_charpoly_eq_flip`, `pdecoDistK_spectrum_eq_flip`,
  `pdecoDist_unprec_bounds`.
- Section 5.2 (`\label{eqn:dist_ideal}`, `\label{eqn:dist_approx}`): `pdecoDistPrecondM`,
  `pearsonWathenS2tilde`, `pdecoDistApproxPrecondM`, `pdecoDist_exactPrecond_bounds`,
  `pearsonWathen_loewner_bounds`, `pearsonWathen_spectralEquiv`,
  `pdecoDist_inexactPrecond_bounds`.
- Section 5 (`\label{eqn:pdeco_bnd_discrete}`, `\label{eqn:bnd_ideal}`, `\label{eqn:bnd_approx}`):
  `pdecoBndK`, `pdecoBndPrecondM`, `pdecoBndApproxPrecondM`, `pdecoBnd_unprec_bounds`,
  `pdecoBnd_exactPrecond_bounds`.

## Formalization notes

In Section 2.2 (`bg22_tech_report.tex:432, 473`), `saddleKE0` need not share the inertia of
`saddleK` when `C` is rank-deficient (`saddleKE0_inertia_counterexample`), and `y ⬝ᵥ (Cᵀ * C) *ᵥ y`
need not satisfy `≥ (minSing C) ^ 2 * (y ⬝ᵥ y)` when `p < m`
(`unprec_pos_lower_ker_C_counterexample`).
In Section 5.2 (`bg22_tech_report.tex:1179`), for `pdecoDistKFlip` (`A = β M`, `B = -M`, `C = K`,
`D = 0`, `E = M`) one has `S₁ = β⁻¹ M` and `C S₁⁻¹ Cᵀ = β K M⁻¹ K`, so
`(C S₁⁻¹ Cᵀ)⁻¹ E = β⁻¹ (K M⁻¹ K)⁻¹ M` (`pdecoDist_etaE_mat_eq`), rather than `β (K M⁻¹ K)⁻¹ M`
as printed; the literal `β` factor fails whenever `β ≠ ±1` (`pdecoDist_etaE_mat_counterexample`).
-/

public section

open Matrix Polynomial
open scoped MatrixOrder

namespace Papers.arxiv_2110_13328

/-! ### 1. Private Block, Rank, Spectral, and Loewner Helpers -/

private lemma posDef_hasFullRowRank {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.HasFullRowRank := by
  classical
  exact hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨A⁻¹ *ᵥ y, by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]⟩

private lemma neg_hasFullRowRank {ι₁ ι₂ : Type*} [Fintype ι₁]
    {B : Matrix ι₂ ι₁ ℝ} (hB : B.HasFullRowRank) : (-B).HasFullRowRank :=
  hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    let ⟨x, hx⟩ := hB.surjective_mulVec y
    ⟨-x, by rw [neg_mulVec, mulVec_neg, neg_neg, hx]⟩

private lemma smul_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)]

private lemma singularValue_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) : (-A).singularValue k = A.singularValue k := by
  rw [singularValue_def, singularValue_def, ← neg_one_smul ℝ A, map_smul,
    LinearMap.singularValues_smul]
  simp

private lemma maxSing_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : maxSing (-A) = maxSing A := by
  rw [maxSing_def, maxSing_def, singularValue_neg]

private lemma minSing_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : minSing (-A) = minSing A := by
  rw [minSing_def, minSing_def, singularValue_neg]

private lemma spectrum_one_subset {ι : Type*} [Fintype ι] [DecidableEq ι] :
    spectrum ℝ (1 : Matrix ι ι ℝ) ⊆ Set.Icc (1 : ℝ) 1 := fun μ hμ ↦ by
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [one_mulVec] at hv
  exact (smul_left_injective ℝ hv0 (by simpa only [one_smul] using hv.symm) : μ = 1) ▸
    ⟨le_rfl, le_rfl⟩

private lemma loewner_conj_invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P Q : Matrix ι ι ℝ} (hM : M.PosDef) (hPQ : P ≤ Q) :
    hM.invSqrt * P * hM.invSqrt ≤ hM.invSqrt * Q * hM.invSqrt := by
  rw [Matrix.le_iff] at hPQ ⊢
  simpa only [conjTranspose_eq_transpose_of_trivial, hM.isSymm_invSqrt.eq,
    Matrix.mul_sub, Matrix.sub_mul] using hPQ.conjTranspose_mul_mul_same hM.invSqrt

private lemma mem_range_of_mem_spectrum_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (diagonal d)) : μ ∈ Set.range d := by
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hvi := congrFun hv i
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hvi
  exact ⟨i, mul_right_cancel₀ hi hvi⟩

private lemma rank_neg_eq {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).rank = A.rank := by
  have := Fintype.ofFinite m; classical
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_eq_finrank_range_toEuclideanLin, map_neg, LinearMap.range_neg]

private lemma nullity_neg_eq {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).nullity = A.nullity := by
  rw [Matrix.nullity_eq_sub_rank, Matrix.nullity_eq_sub_rank, rank_neg_eq]

/-! ### 2. Distributed Poisson Control (Section 5, `bg22_tech_report.tex:1031-1184`) -/

section DistributedControl

/-- Distributed Poisson control double saddle-point matrix
`K = [[M, K_Lᵀ, 0], [K_L, 0, -Mᵀ], [0, -M, β • M]]` (`\eqref{eqn:pdeco_dist_discrete}`). -/
def pdecoDistK {ι R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι ι R) (β : R) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) R :=
  saddleK M K (-M) 0 (β • M)

/-- Definitional unfolding of `pdecoDistK`. -/
theorem pdecoDistK_def {ι R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι ι R) (β : R) : pdecoDistK M K β = saddleK M K (-M) 0 (β • M) := by rfl

/-- Reordered distributed Poisson control matrix `K_flip` (`\eqref{eqn:kflip}`). -/
def pdecoDistKFlip {ι R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι ι R) (β : R) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) R :=
  saddleK (β • M) (-M) K 0 M

/-- Definitional unfolding of `pdecoDistKFlip`. -/
theorem pdecoDistKFlip_def {ι R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι ι R) (β : R) : pdecoDistKFlip M K β = saddleK (β • M) (-M) K 0 M := by rfl

/-- Exact Schur-complement block-diagonal preconditioner `M` for `pdecoDistKFlip`
(`\eqref{eqn:dist_ideal}`). -/
noncomputable def pdecoDistPrecondM {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M K : Matrix ι ι R) (β : R) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) R :=
  precondM (β • M) (-M) K 0 M

/-- Definitional unfolding of `pdecoDistPrecondM`. -/
theorem pdecoDistPrecondM_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M K : Matrix ι ι R) (β : R) : pdecoDistPrecondM M K β = precondM (β • M) (-M) K 0 M := by rfl

/-- Pearson–Wathen approximate second Schur complement
`S̃₂ = (M + √β K) * M⁻¹ * (M + √β K)` (`\eqref{eqn:dist_approx}`). -/
noncomputable def pearsonWathenS2tilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  (M + Real.sqrt β • K) * M⁻¹ * (M + Real.sqrt β • K)

/-- Definitional unfolding of `pearsonWathenS2tilde`. -/
theorem pearsonWathenS2tilde_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β : ℝ) :
    pearsonWathenS2tilde M K β = (M + Real.sqrt β • K) * M⁻¹ * (M + Real.sqrt β • K) := by rfl

/-- Approximate block-diagonal preconditioner `M̃` for `pdecoDistKFlip` using
`pearsonWathenS2tilde` (`\eqref{eqn:dist_approx}`). -/
noncomputable def pdecoDistApproxPrecondM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β : ℝ) : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ :=
  approxPrecondM (β • M) (β⁻¹ • M) (pearsonWathenS2tilde M K β)

/-- Definitional unfolding of `pdecoDistApproxPrecondM`. -/
theorem pdecoDistApproxPrecondM_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β : ℝ) :
    pdecoDistApproxPrecondM M K β =
      approxPrecondM (β • M) (β⁻¹ • M) (pearsonWathenS2tilde M K β) := by rfl

private def flipBlockEquiv (ι : Type*) : (ι ⊕ ι) ⊕ ι ≃ (ι ⊕ ι) ⊕ ι where
  toFun | Sum.inl (Sum.inl i) => Sum.inr i | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
        | Sum.inr k => Sum.inl (Sum.inl k)
  invFun | Sum.inl (Sum.inl i) => Sum.inr i | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
         | Sum.inr k => Sum.inl (Sum.inl k)
  left_inv x := by rcases x with (i | j) | k <;> rfl
  right_inv x := by rcases x with (i | j) | k <;> rfl

/-- Under `M.IsSymm` and `K.IsSymm`, `pdecoDistK` and `pdecoDistKFlip` are symmetrically
permutation-reindexed and share the exact same characteristic polynomial. -/
theorem pdecoDistK_charpoly_eq_flip {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M K : Matrix ι ι R} (hM : M.IsSymm) (hK : K.IsSymm) (β : R) :
    (pdecoDistK M K β).charpoly = (pdecoDistKFlip M K β).charpoly := by
  have hMt : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hM.eq i) j
  have hKt : ∀ i j, K j i = K i j := fun i j ↦ congrFun (congrFun hK.eq i) j
  have hre : Matrix.reindex (flipBlockEquiv ι) (flipBlockEquiv ι) (pdecoDistK M K β) =
      pdecoDistKFlip M K β := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [pdecoDistK_def, pdecoDistKFlip_def, flipBlockEquiv, hMt, hKt]
  rw [← hre, Matrix.charpoly_reindex]

/-- Under `M.IsSymm` and `K.IsSymm`, `pdecoDistK` and `pdecoDistKFlip` share the exact same
real spectrum. -/
theorem pdecoDistK_spectrum_eq_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (β : ℝ) :
    spectrum ℝ (pdecoDistK M K β) = spectrum ℝ (pdecoDistKFlip M K β) := by
  ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, pdecoDistK_charpoly_eq_flip hM hK β]

/-- First Schur complement of `pdecoDistKFlip`: `schur1 (β • M) (-M) 0 = β⁻¹ • M`. -/
theorem pdecoDistKFlip_schur1_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {β : ℝ} (hβ : β ≠ 0) :
    schur1 (β • M) (-M) 0 = β⁻¹ • M := by
  have hMs : Mᵀ = M := (isHermitian_iff_isSymm.mp hM.isHermitian).eq
  rw [schur1_def, zero_add, smul_inv_eq hM.isUnit hβ, transpose_neg, hMs]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_neg,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mul]

/-- Second Schur complement of `pdecoDistKFlip`:
`schur2 (β • M) (-M) K 0 M = M + β • (K * M⁻¹ * K)`. -/
theorem pdecoDistKFlip_schur2_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.IsSymm) {β : ℝ} (hβ : β ≠ 0) :
    schur2 (β • M) (-M) K 0 M = M + β • (K * M⁻¹ * K) := by
  rw [schur2_def, pdecoDistKFlip_schur1_eq hM hβ, smul_inv_eq hM.isUnit (inv_ne_zero hβ),
    inv_inv, hK.eq, Matrix.mul_smul, Matrix.smul_mul]

/-- Repaired matrix identity for `η_E` (`bg22_tech_report.tex:1179`):
`(K * (β⁻¹ • M)⁻¹ * Kᵀ)⁻¹ * M = β⁻¹ • (K * M⁻¹ * K)⁻¹ * M` (the factor is `β⁻¹`, not `β`). -/
theorem pdecoDist_etaE_mat_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : β ≠ 0) :
    (K * (β⁻¹ • M)⁻¹ * Kᵀ)⁻¹ * M = β⁻¹ • (K * M⁻¹ * K)⁻¹ * M := by
  have hKs : Kᵀ = K := (isHermitian_iff_isSymm.mp hK.isHermitian).eq
  have hKMK : (K * M⁻¹ * K).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hKs] using
      (posDef_hasFullRowRank hK).posDef_mul_inv_mul_transpose hM
  rw [smul_inv_eq hM.isUnit (inv_ne_zero hβ), inv_inv, hKs,
    Matrix.mul_smul, Matrix.smul_mul, smul_inv_eq hKMK.isUnit hβ]

/-- Counterexample refuting the literal factor `β` printed in `bg22_tech_report.tex:1179`:
on `Fin 1` with `M = 1`, `K = 1`, `β = 1 / 4`, `(K * (β⁻¹ • M)⁻¹ * Kᵀ)⁻¹ * M = 4 • 1`,
whereas `β • (K * M⁻¹ * K)⁻¹ * M = (1 / 4) • 1`. -/
theorem pdecoDist_etaE_mat_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 1 / 4
    M.PosDef ∧ K.PosDef ∧ 0 < β ∧
      (K * (β⁻¹ • M)⁻¹ * Kᵀ)⁻¹ * M ≠ β • (K * M⁻¹ * K)⁻¹ * M := by
  refine ⟨PosDef.one, PosDef.one, by norm_num, fun heq ↦ ?_⟩
  rw [pdecoDist_etaE_mat_eq PosDef.one PosDef.one (by norm_num)] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp only [inv_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- Theorem 1 (`thm_bounds_unprec`) applied to both `pdecoDistK` and `pdecoDistKFlip` under
`M.PosDef`, `K.PosDef`, and `0 < β`. -/
theorem pdecoDist_unprec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : 0 < β) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    let hβMs := isHermitian_iff_isSymm.mp (hM.smul hβ).isHermitian
    let rMinus := cubicNegRoot (minEig hMs) (maxSing K) (maxSing M) 0 (minEig hβMs)
    let pPlusMin := cubicMidRoot (minEig hMs) (maxSing K) (minSing M) 0 0
    let qPlusMax := cubicMaxRoot (maxEig hMs) (maxSing K) (maxSing M) 0 (maxEig hβMs)
    let rMinusFlip := cubicNegRoot (minEig hβMs) (maxSing M) (maxSing K) 0 (minEig hMs)
    let pPlusMinFlip := cubicMidRoot (minEig hβMs) (maxSing M) (minSing K) 0 0
    let qPlusMaxFlip := cubicMaxRoot (maxEig hβMs) (maxSing M) (maxSing K) 0 (maxEig hMs)
    (∀ μ ∈ spectrum ℝ (pdecoDistK M K β),
      μ ∈ Set.Icc rMinus
          ((maxEig hMs - Real.sqrt (maxEig hMs ^ 2 + 4 * minSing K ^ 2)) / 2) ∨
        μ ∈ Set.Icc pPlusMin qPlusMax) ∧
    (∀ μ ∈ spectrum ℝ (pdecoDistKFlip M K β),
      μ ∈ Set.Icc rMinusFlip
          ((maxEig hβMs - Real.sqrt (maxEig hβMs ^ 2 + 4 * minSing M ^ 2)) / 2) ∨
        μ ∈ Set.Icc pPlusMinFlip qPlusMaxFlip) ∧
    (cubicPoly (minEig hMs) (maxSing K) (maxSing M) 0 (minEig hβMs)).IsRoot rMinus ∧
    (cubicPoly (minEig hMs) (maxSing K) (minSing M) 0 0).IsRoot pPlusMin ∧
    (cubicPoly (maxEig hMs) (maxSing K) (maxSing M) 0 (maxEig hβMs)).IsRoot qPlusMax ∧
    (cubicPoly (minEig hβMs) (maxSing M) (maxSing K) 0 (minEig hMs)).IsRoot rMinusFlip ∧
    (cubicPoly (minEig hβMs) (maxSing M) (minSing K) 0 0).IsRoot pPlusMinFlip ∧
    (cubicPoly (maxEig hβMs) (maxSing M) (maxSing K) 0 (maxEig hMs)).IsRoot qPlusMaxFlip ∧
    rMinus < 0 ∧ 0 ≤ pPlusMin ∧ 0 < qPlusMax ∧
    rMinusFlip < 0 ∧ 0 ≤ pPlusMinFlip ∧ 0 < qPlusMaxFlip := by
  intro hMs hβMs rMinus pPlusMin qPlusMax rMinusFlip pPlusMinFlip qPlusMaxFlip
  have hS₁ : (schur1 M K 0).PosDef :=
    posDef_schur1_of_hasFullRowRank hM PosSemidef.zero (posDef_hasFullRowRank hK)
  have hS₂ : (schur2 M K (-M) 0 (β • M)).PosDef := posDef_schur2_of_hasFullRowRank hS₁
    (hM.smul hβ).posSemidef (neg_hasFullRowRank (posDef_hasFullRowRank hM))
  have h1 := thm_bounds_unprec hM PosSemidef.zero (hM.smul hβ).posSemidef hS₁ hS₂
  have hS₁F : (schur1 (β • M) (-M) 0).PosDef := posDef_schur1_of_hasFullRowRank (hM.smul hβ)
    PosSemidef.zero (neg_hasFullRowRank (posDef_hasFullRowRank hM))
  have hS₂F : (schur2 (β • M) (-M) K 0 M).PosDef :=
    posDef_schur2_of_hasFullRowRank hS₁F hM.posSemidef (posDef_hasFullRowRank hK)
  have h2 := thm_bounds_unprec (hM.smul hβ) PosSemidef.zero hM.posSemidef hS₁F hS₂F
  simp only [minEig_zero, maxEig_zero, maxSing_neg, minSing_neg, unprecPolyR_def,
    unprecPolyP_def, unprecPolyQ_def, ← pdecoDistK_def, ← pdecoDistKFlip_def] at h1 h2
  exact ⟨h1.1, h2.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
    h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩

/-- Theorem 3 (`thm_bounds_prec_d0`) applied to
`(pdecoDistPrecondM M K β)⁻¹ * pdecoDistKFlip M K β` under `M.PosDef`, `K.PosDef`, and `0 < β`,
with zero-multiplicity exponents simplified to `0`. -/
theorem pdecoDist_exactPrecond_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : 0 < β) :
    let hS₁ : (schur1 (β • M) (-M) 0).PosDef := by
      rw [pdecoDistKFlip_schur1_eq hM hβ.ne']; exact hM.smul (inv_pos.mpr hβ)
    let hS₂ : (schur2 (β • M) (-M) K 0 M).PosDef := by
      rw [pdecoDistKFlip_schur2_eq hM (isHermitian_iff_isSymm.mp hK.isHermitian) hβ.ne']
      have hKM : (K * M⁻¹ * K).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial,
          (isHermitian_iff_isSymm.mp hK.isHermitian).eq] using
          hM.inv.posSemidef.mul_mul_conjTranspose_same K
      exact hM.add_posSemidef (hKM.smul hβ.le)
    let p := ((pdecoDistPrecondM M K β)⁻¹ * pdecoDistKFlip M K β).charpoly
    let Ctilde := hS₂.invSqrt * K * hS₁.invSqrt
    let hCCt : (Ctilde * Ctildeᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_conjTranspose_self Ctilde
    let δ := hCCt.eigenvalues
    Fintype.card ι - Fintype.card ι + Kᵀ.nullity = 0 ∧
      Fintype.card ι - K.rank = 0 ∧ p.Splits ∧ (∀ j : ι, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
      p = ∏ j ∈ Finset.univ.filter (fun j : ι ↦ 0 < δ j), precCubicPoly (δ j) ∧
      p.rootMultiplicity 1 = 0 ∧
      p.rootMultiplicity ((1 + Real.sqrt 5) / 2) = 0 ∧
      p.rootMultiplicity ((1 - Real.sqrt 5) / 2) = 0 ∧
      p.roots.countP (fun μ ↦ zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) = Fintype.card ι ∧
      p.roots.countP (fun μ ↦ zetaPlusMin ≤ μ ∧ μ < 1) = Fintype.card ι ∧
      p.roots.countP (fun μ ↦ (1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) = Fintype.card ι ∧
      ∀ μ ∈ spectrum ℝ ((pdecoDistPrecondM M K β)⁻¹ * pdecoDistKFlip M K β),
        (zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) ∨
        (zetaPlusMin ≤ μ ∧ μ < 1) ∨
        ((1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) := by
  intro hS₁ hS₂ p Ctilde hCCt δ
  have hK_rk : K.rank = Fintype.card ι :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp (posDef_hasFullRowRank hK).surjective_mulVec
  have hKT_null : Kᵀ.nullity = 0 := by
    rw [Matrix.nullity_eq_sub_rank, Matrix.rank_transpose, hK_rk, Nat.sub_self]
  have h3 := thm_bounds_prec_d0 (hM.smul hβ) hM.posSemidef hS₁ hS₂
  rw [← pdecoDistPrecondM_def, ← pdecoDistKFlip_def] at h3
  rcases h3 with ⟨_, _, _, hsp, hδ, hfac, hm1, hmp, hmm, _, hc1, hc2, hc3, hspec⟩
  have ha0 : Fintype.card ι - Fintype.card ι + Kᵀ.nullity = 0 := by rw [hKT_null]; simp
  have hb0 : Fintype.card ι - K.rank = 0 := by rw [hK_rk, Nat.sub_self]
  have hcn : Fintype.card ι - Kᵀ.nullity = Fintype.card ι := by rw [hKT_null, Nat.sub_zero]
  rw [ha0, hb0, pow_zero, pow_zero, one_mul, one_mul] at hfac
  rw [ha0] at hm1; rw [hb0] at hmp hmm; rw [hcn] at hc1 hc2 hc3
  refine ⟨ha0, hb0, hsp, hδ, hfac, hm1, hmp, hmm, hc1, hc2, hc3, fun μ hμ ↦ ?_⟩
  have hmp_pos : 0 < p.rootMultiplicity μ :=
    (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mpr
      (mem_spectrum_iff_isRoot_charpoly.mp hμ)
  rcases hspec μ hμ with rfl | rfl | rfl | hrest <;>
    first | exact hrest | exact absurd hmp_pos (by simp only [p] at hm1 hmm hmp ⊢; omega)

/-- Unconditional Pearson–Wathen Loewner equivalence (`bg22_tech_report.tex:1157`):
for `M.PosDef`, `K.PosDef`, `0 < β`, `(1 / 2 : ℝ) • pearsonWathenS2tilde M K β ≤`
`schur2 (β • M) (-M) K 0 M ≤ pearsonWathenS2tilde M K β`. -/
theorem pearsonWathen_loewner_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : 0 < β) :
    (1 / 2 : ℝ) • pearsonWathenS2tilde M K β ≤ schur2 (β • M) (-M) K 0 M ∧
      schur2 (β • M) (-M) K 0 M ≤ pearsonWathenS2tilde M K β := by
  have hK_sym : K.IsSymm := (isHermitian_iff_isSymm.mp hK.isHermitian).eq
  have hM_sym : M.IsSymm := (isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMM : M⁻¹ * M = 1 := nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hMM' : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hsqrt : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have hS₂ := pdecoDistKFlip_schur2_eq hM hK_sym hβ.ne'
  have hS₂t_eq : pearsonWathenS2tilde M K β =
      M + (2 * Real.sqrt β) • K + β • (K * M⁻¹ * K) := by
    rw [pearsonWathenS2tilde_def, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hMM, hMM', Matrix.one_mul,
      Matrix.mul_one, smul_smul, hsqrt]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdiff_hi : pearsonWathenS2tilde M K β - schur2 (β • M) (-M) K 0 M =
      (2 * Real.sqrt β) • K := by
    rw [hS₂t_eq, hS₂]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdiff_lo : (2 : ℝ) • schur2 (β • M) (-M) K 0 M - pearsonWathenS2tilde M K β =
      (M - Real.sqrt β • K) * M⁻¹ * (M - Real.sqrt β • K) := by
    have hexp : (M - Real.sqrt β • K) * M⁻¹ * (M - Real.sqrt β • K) =
        M - (2 * Real.sqrt β) • K + β • (K * M⁻¹ * K) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hMM, hMM', Matrix.one_mul,
        Matrix.mul_one, smul_smul, hsqrt]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hS₂, hS₂t_eq]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h_hi : schur2 (β • M) (-M) K 0 M ≤ pearsonWathenS2tilde M K β := by
    rw [Matrix.le_iff, hdiff_hi]; exact hK.posSemidef.smul (by positivity)
  have h_two : pearsonWathenS2tilde M K β ≤ (2 : ℝ) • schur2 (β • M) (-M) K 0 M := by
    rw [Matrix.le_iff, hdiff_lo]
    have hconj : (M - Real.sqrt β • K)ᴴ = M - Real.sqrt β • K := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        hM_sym.eq, hK_sym.eq]
    simpa only [hconj] using hM.inv.posSemidef.mul_mul_conjTranspose_same (M - Real.sqrt β • K)
  exact ⟨by simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using
    smul_le_smul_of_nonneg_left h_two (by norm_num : (0 : ℝ) ≤ 1 / 2), h_hi⟩

/-- Pearson–Wathen spectral equivalence (`bg22_tech_report.tex:1157`): for `M.PosDef`,
`K.PosDef`, `0 < β`, `pdecoDistApproxPrecondM` satisfies `HasSpectralEquiv` with
`α₀ = β₀ = α₁ = β₁ = 1`, `α₂ = 1 / 2`, `β₂ = 1`. -/
theorem pearsonWathen_spectralEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : 0 < β) :
    HasSpectralEquiv (β • M) (-M) K 0 M (β • M) (β⁻¹ • M)
      (pearsonWathenS2tilde M K β) 1 1 1 1 (1 / 2) 1 := by
  have hA : (β • M).PosDef := hM.smul hβ
  have hS₁ : (β⁻¹ • M).PosDef := hM.smul (inv_pos.mpr hβ)
  have hS₁_eq := pdecoDistKFlip_schur1_eq hM hβ.ne'
  have hS₂_pd : (schur2 (β • M) (-M) K 0 M).PosDef :=
    posDef_schur2_of_hasFullRowRank (hS₁_eq ▸ hS₁) hM.posSemidef (posDef_hasFullRowRank hK)
  obtain ⟨hlo, hhi⟩ := pearsonWathen_loewner_bounds hM hK hβ
  have hS₂t_pd : (pearsonWathenS2tilde M K β).PosDef := by
    simpa only [add_sub_cancel] using hS₂_pd.add_posSemidef (Matrix.le_iff.mp hhi)
  have hspec0 : spectrum ℝ ((β • M)⁻¹ * (β • M)) ⊆ Set.Icc (1 : ℝ) 1 := by
    rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.isUnit)]; exact spectrum_one_subset
  have hspec1 : spectrum ℝ ((β⁻¹ • M)⁻¹ * schur1 (β • M) (-M) 0) ⊆ Set.Icc (1 : ℝ) 1 := by
    rw [hS₁_eq, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS₁.isUnit)]
    exact spectrum_one_subset
  have hspec2 : spectrum ℝ ((pearsonWathenS2tilde M K β)⁻¹ * schur2 (β • M) (-M) K 0 M) ⊆
      Set.Icc (1 / 2 : ℝ) 1 := by
    rw [spectrum_inv_mul_eq_invSqrt hS₂t_pd]
    intro μ hμ; obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne
      (by simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (fun h0 ↦ hv0 (dotProduct_star_self_eq_zero.mp
        (by simpa only [star_trivial] using h0.symm)))
    have hconj_lo := loewner_conj_invSqrt hS₂t_pd hlo
    have hconj_hi := loewner_conj_invSqrt hS₂t_pd hhi
    rw [Matrix.mul_smul, Matrix.smul_mul, hS₂t_pd.invSqrt_mul_self_mul_invSqrt] at hconj_lo
    rw [hS₂t_pd.invSqrt_mul_self_mul_invSqrt] at hconj_hi
    have hq_lo := (Matrix.le_iff.mp hconj_lo).dotProduct_mulVec_nonneg v
    have hq_hi := (Matrix.le_iff.mp hconj_hi).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv] at hq_lo hq_hi
    exact ⟨by nlinarith, by nlinarith⟩
  exact (hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨one_pos, le_rfl, le_rfl, one_pos, le_rfl, le_rfl, by norm_num, by norm_num, le_rfl,
      hA, hS₁, hS₂t_pd, hspec0, hspec1, hspec2⟩

private lemma inexact_vPlusMax_eq_two : cubicMaxRoot 1 1 1 0 1 = 2 := by
  set r := cubicMaxRoot 1 1 1 0 1
  have hr_root := cubicPoly_eval_cubicMaxRoot 1 1 1 0 1
  rw [cubicPoly_eval] at hr_root
  have hfac : (r + 1) * (r - 1) * (r - 2) = 0 := by linarith
  have h2_spec : (2 : ℝ) ∈ spectrum ℝ (tripleMat 1 1 1 0 1) := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_tripleMat, IsRoot, cubicPoly_eval]; norm_num
  have hH := isHermitian_iff_isSymm.mpr (tripleMat_isSymm 1 1 1 0 1)
  obtain ⟨i, hi⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ h2_spec
  have h2_le : 2 ≤ r := by
    rw [← hi]
    refine (hH.eigenvalues_le_maxEigenvalue i).trans_eq ?_
    dsimp only [r]; rw [hH.maxEigenvalue_eq_eigenvaluesInc_last, cubicMaxRoot_def]
    exact congrArg hH.eigenvaluesInc (Fin.ext (by simp))
  rcases mul_eq_zero.mp hfac with h01 | h2
  · rcases mul_eq_zero.mp h01 with hm1 | hp1 <;> linarith
  · linarith

/-- Corollary 3 (`cor_inexact_precon_bounds_d0`) applied to `pdecoDistApproxPrecondM` and
`pdecoDistKFlip` via `pearsonWathen_spectralEquiv`, yielding the `[ζ⁻, (1 - √5)/2] ∪ [ū⁺_min, 2]`
spectral interval bounds (`bg22_tech_report.tex:1157-1184`). -/
theorem pdecoDist_inexactPrecond_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosDef) {β : ℝ} (hβ : 0 < β) :
    let hS₁ : (schur1 (β • M) (-M) 0).PosDef := by
      rw [pdecoDistKFlip_schur1_eq hM hβ.ne']; exact hM.smul (inv_pos.mpr hβ)
    let hC : K.HasFullRowRank := by
      classical
      exact hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨K⁻¹ *ᵥ y, by
        rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hK.isUnit),
          one_mulVec]⟩
    let ηE := etaE hS₁ hC hM.posSemidef
    let uBarPlusMin := cubicMidRoot 1 1 (Real.sqrt ((1 / 2) / (1 + ηE))) 0 0
    let I := Set.Icc zetaMinus ((1 - Real.sqrt 5) / 2) ∪ Set.Icc uBarPlusMin 2
    let hEq := pearsonWathen_spectralEquiv hM hK hβ
    0 ≤ ηE ∧
    (∀ μ ∈ spectrum ℝ (approxSplitPrecondK (β • M) (-M) K 0 M
      (hasSpectralEquiv_posDef_atilde hEq) (hasSpectralEquiv_posDef_s1tilde hEq)
      (hasSpectralEquiv_posDef_s2tilde hEq)), μ ∈ I) ∧
    (∀ μ ∈ spectrum ℝ ((pdecoDistApproxPrecondM M K β)⁻¹ * pdecoDistKFlip M K β), μ ∈ I) ∧
    (inexactPolyWbar 1 1 1 1).IsRoot zetaMinus ∧
    (inexactPolyUbar 1 1 1 1 (1 / 2) ηE).IsRoot uBarPlusMin ∧
    (inexactPolyV 1 1 1).IsRoot 2 ∧ zetaMinus < 0 ∧ 0 < uBarPlusMin := by
  intro hS₁ hC ηE uBarPlusMin I hEq
  have hcor := cor_inexact_precon_bounds_d0 (hM.smul hβ) hM.posSemidef
    (neg_hasFullRowRank (posDef_hasFullRowRank hM)) hC hEq
  simp only [mul_one, one_mul, one_pow, show (1 : ℝ) + 4 = 5 by norm_num, Real.sqrt_one,
    ← zetaMinus_def, inexact_vPlusMax_eq_two, ← pdecoDistApproxPrecondM_def,
    ← pdecoDistKFlip_def] at hcor
  exact ⟨etaE_nonneg hS₁ hC hM.posSemidef, hcor.1, hcor.2.1, hcor.2.2.1, hcor.2.2.2.1,
    hcor.2.2.2.2.1, hcor.2.2.2.2.2.1, hcor.2.2.2.2.2.2.1⟩

end DistributedControl

/-! ### 3. Boundary Poisson Control (Section 5, `bg22_tech_report.tex:1061-1225`) -/

section BoundaryControl

/-- Boundary Poisson control double saddle-point matrix
`K_∂ = [[M, Kᵀ, 0], [K, 0, -E], [0, -Eᵀ, β • Mb]]` (`\eqref{eqn:pdeco_bnd_discrete}`). -/
def pdecoBndK {ι₁ ι₂ R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι₁ ι₁ R) (E : Matrix ι₁ ι₂ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    Matrix ((ι₁ ⊕ ι₁) ⊕ ι₂) ((ι₁ ⊕ ι₁) ⊕ ι₂) R :=
  saddleK M K (-Eᵀ) 0 (β • Mb)

/-- Definitional unfolding of `pdecoBndK`. -/
theorem pdecoBndK_def {ι₁ ι₂ R : Type*} [Zero R] [Neg R] [SMul R R]
    (M K : Matrix ι₁ ι₁ R) (E : Matrix ι₁ ι₂ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    pdecoBndK M K E Mb β = saddleK M K (-Eᵀ) 0 (β • Mb) := by rfl

/-- Ideal Schur-complement preconditioner `M_∂` for `pdecoBndK` (`\eqref{eqn:bnd_ideal}`). -/
noncomputable def pdecoBndPrecondM {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [CommRing R] (M K : Matrix ι₁ ι₁ R) (E : Matrix ι₁ ι₂ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    Matrix ((ι₁ ⊕ ι₁) ⊕ ι₂) ((ι₁ ⊕ ι₁) ⊕ ι₂) R :=
  precondM M K (-Eᵀ) 0 (β • Mb)

/-- Definitional unfolding of `pdecoBndPrecondM`. -/
theorem pdecoBndPrecondM_def {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [CommRing R] (M K : Matrix ι₁ ι₁ R) (E : Matrix ι₁ ι₂ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    pdecoBndPrecondM M K E Mb β = precondM M K (-Eᵀ) 0 (β • Mb) := by rfl

/-- Approximate block-diagonal preconditioner `M̃_∂ = diag(M, K M⁻¹ K, β • Mb)` for
`pdecoBndK` (`\eqref{eqn:bnd_approx}`). -/
noncomputable def pdecoBndApproxPrecondM {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [CommRing R] (M K : Matrix ι₁ ι₁ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    Matrix ((ι₁ ⊕ ι₁) ⊕ ι₂) ((ι₁ ⊕ ι₁) ⊕ ι₂) R :=
  approxPrecondM M (K * M⁻¹ * K) (β • Mb)

/-- Definitional unfolding of `pdecoBndApproxPrecondM`. -/
theorem pdecoBndApproxPrecondM_def {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [CommRing R] (M K : Matrix ι₁ ι₁ R) (Mb : Matrix ι₂ ι₂ R) (β : R) :
    pdecoBndApproxPrecondM M K Mb β = approxPrecondM M (K * M⁻¹ * K) (β • Mb) := by rfl

/-- First Schur complement of `pdecoBndK`: `schur1 M K 0 = K * M⁻¹ * K` when `K.IsSymm`. -/
theorem pdecoBnd_schur1_eq {ι₁ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (M : Matrix ι₁ ι₁ R) {K : Matrix ι₁ ι₁ R} (hK : K.IsSymm) :
    schur1 M K 0 = K * M⁻¹ * K := by rw [schur1_def, zero_add, hK.eq]

/-- Second Schur complement of `pdecoBndK`:
`schur2 M K (-Eᵀ) 0 (β • Mb) = β • Mb + Eᵀ * (K * M⁻¹ * K)⁻¹ * E` when `K.IsSymm`. -/
theorem pdecoBnd_schur2_eq {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (M : Matrix ι₁ ι₁ R) {K : Matrix ι₁ ι₁ R} (hK : K.IsSymm) (E : Matrix ι₁ ι₂ R)
    (Mb : Matrix ι₂ ι₂ R) (β : R) :
    schur2 M K (-Eᵀ) 0 (β • Mb) = β • Mb + Eᵀ * (K * M⁻¹ * K)⁻¹ * E := by
  rw [schur2_def, pdecoBnd_schur1_eq M hK, transpose_neg, transpose_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Theorem 1 (`thm_bounds_unprec`) applied to `pdecoBndK` under `M.PosDef`, `K.PosDef`,
`Mb.PosDef`, and `0 < β` without any rank assumption on `E`. -/
theorem pdecoBnd_unprec_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] {M K : Matrix ι₁ ι₁ ℝ} (E : Matrix ι₁ ι₂ ℝ)
    {Mb : Matrix ι₂ ι₂ ℝ} (hM : M.PosDef) (hK : K.PosDef) (hMb : Mb.PosDef) {β : ℝ} (hβ : 0 < β) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    let hβMbs := isHermitian_iff_isSymm.mp (hMb.smul hβ).isHermitian
    let rMinus := cubicNegRoot (minEig hMs) (maxSing K) (maxSing E) 0 (minEig hβMbs)
    let pPlusMin := cubicMidRoot (minEig hMs) (maxSing K) (minSing (-Eᵀ)) 0 0
    let qPlusMax := cubicMaxRoot (maxEig hMs) (maxSing K) (maxSing E) 0 (maxEig hβMbs)
    (∀ μ ∈ spectrum ℝ (pdecoBndK M K E Mb β),
      μ ∈ Set.Icc rMinus
          ((maxEig hMs - Real.sqrt (maxEig hMs ^ 2 + 4 * minSing K ^ 2)) / 2) ∨
        μ ∈ Set.Icc pPlusMin qPlusMax) ∧
    (cubicPoly (minEig hMs) (maxSing K) (maxSing E) 0 (minEig hβMbs)).IsRoot rMinus ∧
    (cubicPoly (minEig hMs) (maxSing K) (minSing (-Eᵀ)) 0 0).IsRoot pPlusMin ∧
    (cubicPoly (maxEig hMs) (maxSing K) (maxSing E) 0 (maxEig hβMbs)).IsRoot qPlusMax ∧
    rMinus < 0 ∧ 0 ≤ pPlusMin ∧ 0 < qPlusMax := by
  intro hMs hβMbs rMinus pPlusMin qPlusMax
  have hS₁ : (schur1 M K 0).PosDef :=
    posDef_schur1_of_hasFullRowRank hM PosSemidef.zero (posDef_hasFullRowRank hK)
  have hS₂ : (schur2 M K (-Eᵀ) 0 (β • Mb)).PosDef := by
    rw [schur2_def]; refine (hMb.smul hβ).add_posSemidef ?_
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hS₁.inv.posSemidef.mul_mul_conjTranspose_same (-Eᵀ)
  have h1 := thm_bounds_unprec hM PosSemidef.zero (hMb.smul hβ).posSemidef hS₁ hS₂
  have hmaxE : maxSing (-Eᵀ) = maxSing E := by
    rw [maxSing_neg, maxSing_def, singularValue_transpose, ← maxSing_def]
  simpa only [minEig_zero, maxEig_zero, hmaxE, unprecPolyR_def, unprecPolyP_def,
    unprecPolyQ_def, ← pdecoBndK_def] using h1

/-- Theorem 3 (`thm_bounds_prec_d0`) applied to
`(pdecoBndPrecondM M K E Mb β)⁻¹ * pdecoBndK M K E Mb β` under `M.PosDef`, `K.PosDef`,
`Mb.PosDef`, and `0 < β` without any rank assumption on `E`. -/
theorem pdecoBnd_exactPrecond_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M K : Matrix ι₁ ι₁ ℝ} (E : Matrix ι₁ ι₂ ℝ)
    {Mb : Matrix ι₂ ι₂ ℝ} (hM : M.PosDef) (hK : K.PosDef) (hMb : Mb.PosDef) {β : ℝ} (hβ : 0 < β) :
    let hS₁ : (schur1 M K 0).PosDef := by
      have hK_rk : K.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨K⁻¹ *ᵥ y,
        by rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hK.isUnit),
          one_mulVec]⟩
      exact posDef_schur1_of_hasFullRowRank hM PosSemidef.zero hK_rk
    let hS₂ : (schur2 M K (-Eᵀ) 0 (β • Mb)).PosDef := by
      rw [schur2_def]; refine (hMb.smul hβ).add_posSemidef ?_
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hS₁.inv.posSemidef.mul_mul_conjTranspose_same (-Eᵀ)
    let p := ((pdecoBndPrecondM M K E Mb β)⁻¹ * pdecoBndK M K E Mb β).charpoly
    let Ctilde := hS₂.invSqrt * (-Eᵀ) * hS₁.invSqrt
    let hCCt : (Ctilde * Ctildeᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_conjTranspose_self Ctilde
    let δ := hCCt.eigenvalues
    E.rank ≤ Fintype.card ι₁ ∧ E.rank + E.nullity = Fintype.card ι₂ ∧ p.Splits ∧
      (∀ j : ι₂, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
      p = (X - 1) ^ E.nullity * (X ^ 2 - X - 1) ^ (Fintype.card ι₁ - E.rank) *
          ∏ j ∈ Finset.univ.filter (fun j : ι₂ ↦ 0 < δ j), precCubicPoly (δ j) ∧
      p.rootMultiplicity 1 = E.nullity ∧
      p.rootMultiplicity ((1 + Real.sqrt 5) / 2) = Fintype.card ι₁ - E.rank ∧
      p.rootMultiplicity ((1 - Real.sqrt 5) / 2) = Fintype.card ι₁ - E.rank ∧
      (Fintype.card ι₂ ≤ Fintype.card ι₁ →
        Fintype.card ι₁ - E.rank = Fintype.card ι₁ - Fintype.card ι₂ + E.nullity) ∧
      p.roots.countP (fun μ ↦ zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) =
        Fintype.card ι₂ - E.nullity ∧
      p.roots.countP (fun μ ↦ zetaPlusMin ≤ μ ∧ μ < 1) = Fintype.card ι₂ - E.nullity ∧
      p.roots.countP (fun μ ↦ (1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) =
        Fintype.card ι₂ - E.nullity ∧
      ∀ μ ∈ spectrum ℝ ((pdecoBndPrecondM M K E Mb β)⁻¹ * pdecoBndK M K E Mb β),
        μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
          (zetaMinus ≤ μ ∧ μ < (1 - Real.sqrt 5) / 2) ∨
          (zetaPlusMin ≤ μ ∧ μ < 1) ∨ ((1 + Real.sqrt 5) / 2 < μ ∧ μ ≤ zetaPlusMax) := by
  intro hS₁ hS₂ p Ctilde hCCt δ
  have h3 := thm_bounds_prec_d0 hM (hMb.smul hβ).posSemidef hS₁ hS₂
  have hrk : (-Eᵀ).rank = E.rank := by rw [rank_neg_eq, Matrix.rank_transpose]
  have hnull : (-Eᵀ)ᵀ.nullity = E.nullity := by
    rw [transpose_neg, transpose_transpose, nullity_neg_eq]
  rw [← pdecoBndPrecondM_def, ← pdecoBndK_def, hrk, hnull, Nat.sub_self, zero_add] at h3
  exact h3.2

end BoundaryControl

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

section JointWitnesses

private lemma fin2_posDef {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  have hq : a * (star x ⬝ᵥ (!![a, b; b, c] *ᵥ x)) =
      (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rcases eq_or_ne (x 1) 0 with h1 | h1
  · have h0 := hx01.resolve_right (not_not.mpr h1)
    have : a * (star x ⬝ᵥ (!![a, b; b, c] *ᵥ x)) = (a * x 0) ^ 2 := by rw [hq, h1]; ring
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)]
  · nlinarith [mul_pos hdet (sq_pos_of_ne_zero h1), sq_nonneg (a * x 0 + b * x 1)]

/-- Concrete `(Fin 3, Fin 2, Fin 1)` joint non-vacuity witness (`n = 3 > m = 2 > p = 1`) with
nonzero PSD `D, E`, full-row-rank `B, C`, SPD `A, S₁, S₂`, and non-exact preconditioner blocks
`Atilde ≠ A`, `S1tilde ≠ S₁`, `S2tilde ≠ S₂` satisfying `HasSpectralEquiv` with
`α₀ = α₁ = α₂ = 1 / 2` and `β₀ = β₁ = β₂ = 2`, so Theorems 1, 2, 4, and 6 are jointly
inhabited on a single non-trivial system. -/
theorem exists_doubleSaddle_joint_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (E : Matrix (Fin 1) (Fin 1) ℝ) (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
      (S1tilde : Matrix (Fin 2) (Fin 2) ℝ) (S2tilde : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosDef ∧ D.PosSemidef ∧ E.PosSemidef ∧
      B.HasFullRowRank ∧ C.HasFullRowRank ∧ D ≠ 0 ∧ E ≠ 0 ∧
      (schur1 A B D).PosDef ∧ (schur2 A B C D E).PosDef ∧
      Atilde ≠ A ∧ S1tilde ≠ schur1 A B D ∧ S2tilde ≠ schur2 A B C D E ∧
      HasSpectralEquiv A B C D E Atilde S1tilde S2tilde (1 / 2) 2 (1 / 2) 2 (1 / 2) 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let E : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Atilde : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let S1tilde : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S2tilde : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hB : B.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨![y 0, y 1, 0], by ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hC : C.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨![y 0, 0], by ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hD_ne : D ≠ 0 := fun h ↦ by simpa [D] using congrFun (congrFun h 0) 0
  have hS1_eq : schur1 A B D = diagonal ![2, 1] := by
    rw [schur1_def]
    simp only [A, inv_one, Matrix.mul_one]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [D, B]
    norm_num
  have hS1_inv : (schur1 A B D)⁻¹ = diagonal ![1 / 2, 1] := by
    rw [hS1_eq]; apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS2_eq : schur2 A B C D E = (3 / 2 : ℝ) • 1 := by
    rw [schur2_def, hS1_inv]
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    simp [E, C]
    norm_num
  have hAtilde_ne : Atilde ≠ A := fun h ↦ by simpa [Atilde, A] using congrFun (congrFun h 0) 0
  have hS1tilde_ne : S1tilde ≠ schur1 A B D := fun h ↦ by
    rw [hS1_eq] at h; simpa [S1tilde] using congrFun (congrFun h 0) 0
  have hS2tilde_ne : S2tilde ≠ schur2 A B C D E := fun h ↦ by
    rw [hS2_eq] at h; have h0 := congrFun (congrFun h 0) 0; simp [S2tilde] at h0; norm_num at h0
  have hspec0 : spectrum ℝ (Atilde⁻¹ * A) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
    rw [show Atilde⁻¹ * A = diagonal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) by
      rw [smul_inv_eq isUnit_one (by norm_num : (2 : ℝ) ≠ 0), inv_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]]
    intro μ hμ; obtain ⟨i, rfl⟩ := mem_range_of_mem_spectrum_diagonal _ hμ; norm_num
  have hspec1 : spectrum ℝ (S1tilde⁻¹ * schur1 A B D) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
    rw [show S1tilde⁻¹ * schur1 A B D = diagonal ![2, 1] by
      rw [show S1tilde = 1 from rfl, inv_one, Matrix.one_mul, hS1_eq]]
    intro μ hμ; obtain ⟨i, rfl⟩ := mem_range_of_mem_spectrum_diagonal _ hμ
    fin_cases i <;> norm_num
  have hspec2 : spectrum ℝ (S2tilde⁻¹ * schur2 A B C D E) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
    rw [show S2tilde⁻¹ * schur2 A B C D E = diagonal (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) by
      rw [show S2tilde = 1 from rfl, inv_one, Matrix.one_mul, hS2_eq]
      ext i j; fin_cases i; fin_cases j; simp]
    intro μ hμ; obtain ⟨i, rfl⟩ := mem_range_of_mem_spectrum_diagonal _ hμ; norm_num
  refine ⟨A, B, C, D, E, Atilde, S1tilde, S2tilde, PosDef.one,
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, PosSemidef.one, hB, hC,
    hD_ne, one_ne_zero, by rw [hS1_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    by rw [hS2_eq]; exact PosDef.one.smul (by norm_num), hAtilde_ne, hS1tilde_ne, hS2tilde_ne, ?_⟩
  exact (hasSpectralEquiv_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, PosDef.one.smul (by norm_num), PosDef.one,
      PosDef.one, hspec0, hspec1, hspec2⟩

/-- Concrete non-diagonal `2 × 2` witness (`M = !![2, 1; 1, 4]`, `K = !![2, -1; -1, 2]`,
`β = 1 / 4`) verifying `M.PosDef`, `K.PosDef`, `0 < β`, `pearsonWathen_spectralEquiv`, and
`pdecoDist_inexactPrecond_bounds` on a non-commuting SPD mass/Laplacian pair. -/
theorem pdecoDist_fin2_witness :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (hM : M.PosDef) (hK : K.PosDef) (hβ : 0 < β),
      M 0 1 ≠ 0 ∧ K 0 1 ≠ 0 ∧
      HasSpectralEquiv (β • M) (-M) K 0 M (β • M) (β⁻¹ • M)
        (pearsonWathenS2tilde M K β) 1 1 1 1 (1 / 2) 1 ∧
      ∀ μ ∈ spectrum ℝ ((pdecoDistApproxPrecondM M K β)⁻¹ * pdecoDistKFlip M K β),
        let hS₁ : (schur1 (β • M) (-M) 0).PosDef := by
          rw [pdecoDistKFlip_schur1_eq hM hβ.ne']; exact hM.smul (inv_pos.mpr hβ)
        let hC : K.HasFullRowRank := by
          classical
          exact hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨K⁻¹ *ᵥ y, by
            rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).mp hK.isUnit),
              one_mulVec]⟩
        let ηE := etaE hS₁ hC hM.posSemidef
        μ ∈ Set.Icc zetaMinus ((1 - Real.sqrt 5) / 2) ∪
          Set.Icc (cubicMidRoot 1 1 (Real.sqrt ((1 / 2) / (1 + ηE))) 0 0) 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 4]
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]
  have hM : M.PosDef := fin2_posDef (by norm_num) (by norm_num)
  have hK : K.PosDef := fin2_posDef (by norm_num) (by norm_num)
  exact ⟨M, K, 1 / 4, hM, hK, by norm_num, by simp [M], by simp [K],
    pearsonWathen_spectralEquiv hM hK (by norm_num),
    (pdecoDist_inexactPrecond_bounds hM hK (by norm_num)).2.2.1⟩

/-- Counterexample showing that `saddleKE0` need not share the inertia of `saddleK` when `C` is
rank-deficient (`bg22_tech_report.tex:432`): for `A = B = E = 1`, `C = D = 0` on `Fin 1`, all
standing invertibility assumptions (`A, S₁, S₂` SPD, `D, E` PSD) hold (`(saddleK ...).nullity = 0`),
yet `saddleKE0` is singular (`nullity ≠ 0`, `posInertia ≠ 2`). -/
theorem saddleKE0_inertia_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let E : Matrix (Fin 1) (Fin 1) ℝ := 1
    A.PosDef ∧ D.PosSemidef ∧ E.PosSemidef ∧
      (schur1 A B D).PosDef ∧ (schur2 A B C D E).PosDef ∧
      (saddleK A B C D E).nullity = 0 ∧ (saddleKE0 A B C D).nullity ≠ 0 := by
  intro A B C D E
  have hS₁ : (schur1 A B D).PosDef := by
    rw [schur1_def, zero_add]
    simpa [A, B] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have hS₂ : (schur2 A B C D E).PosDef := by
    rw [schur2_def]
    simpa [C, E] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  refine ⟨PosDef.one, PosSemidef.zero, PosSemidef.one, hS₁, hS₂,
    lem1_nullity_saddleK PosDef.one hS₁ hS₂, fun h0 ↦ ?_⟩
  have hUnit : IsUnit (saddleKE0 A B C D) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.nullity_eq_zero_iff_det_ne_zero _).mp h0).isUnit
  have hker := prop1_necessary_iii (saddleKE0_def A B C D ▸ hUnit)
  have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      LinearMap.ker Cᵀ.mulVecLin ⊓ LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin := by
    simp [C]
  rw [hker] at hmem
  have hzero : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := hmem
  exact one_ne_zero (congrFun hzero 0)

/-- Counterexample refuting the inequality `yᵀ Cᵀ C y ≥ (σ_min^C)² yᵀ y` in the Section 2.2
proof (`bg22_tech_report.tex:473`) when `p < m`: for `C = !![1, 0] : Matrix (Fin 1) (Fin 2) ℝ`
(`C.HasFullRowRank`, `0 < minSing C`) and `y = ![0, 1] ≠ 0`,
`y ⬝ᵥ (Cᵀ * C) *ᵥ y = 0 < minSing C ^ 2 * (y ⬝ᵥ y)`. -/
theorem unprec_pos_lower_ker_C_counterexample :
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    C.HasFullRowRank ∧ 0 < minSing C ∧ y ≠ 0 ∧
      y ⬝ᵥ (Cᵀ * C) *ᵥ y < minSing C ^ 2 * (y ⬝ᵥ y) := by
  intro C y
  have hC : C.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun z ↦
    ⟨![z 0, 0], by ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hmin : 0 < minSing C := minSing_pos_of_hasFullRowRank hC
  have hy0 : y ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [y] at h1
  have hyy : y ⬝ᵥ y = 1 := by simp [y, dotProduct, Fin.sum_univ_two]
  have hquad : y ⬝ᵥ (Cᵀ * C) *ᵥ y = 0 := by
    have hCy : C *ᵥ y = 0 := by
      ext i; fin_cases i
      simp [C, y, mulVec, dotProduct, Fin.sum_univ_two]
    rw [← mulVec_mulVec, hCy, mulVec_zero, dotProduct_zero]
  refine ⟨hC, hmin, hy0, ?_⟩
  rw [hquad, hyy, mul_one]
  exact sq_pos_of_pos hmin

end JointWitnesses

end Papers.arxiv_2110_13328
