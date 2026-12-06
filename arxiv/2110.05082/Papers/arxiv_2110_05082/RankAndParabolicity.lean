module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Papers.arxiv_2110_05082.DispersionMatrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Parabolicity and Rank Formula for General Asymptotic Dispersion Matrices

Formalizes Section 1 (line 122) and Section 2 (lines 128–151, Theorem 1 and Hypothesis 2)
of Krasikov and Nesterov (`arXiv:2110.05082v1`,
`210111_CMMF_LLNCS_eng_preprint.tex`) for general equation count
$n \ge 2$ and spatial dimension $K \ge 2$:

1. **Weighted-dissipative reaction systems (including non-reversible and Metzler systems)**:
   whenever $A$ admits a biorthogonal null pair $(h_1, h_1^*)$, a hyperplane pseudo-inverse $G$,
   and positive weights $p_r > 0$ such that the symmetric part $S = -(P A + A^{\mathsf{T}} P)$
   (with $P = \mathrm{diag}(p)$) is positive semidefinite and $P D_i = D_i^{\mathsf{T}} P$
   (automatic for diagonal transport matrices $D_i$), the dispersion quadratic form satisfies
   $\vartheta(\zeta) = \zeta \cdot (M \zeta) = -(2 \alpha)^{-1} (G y(\zeta)) \cdot (S G y(\zeta))$
   where $y(\zeta) = \sum_i \zeta_i \Psi_i h_1$ and $\alpha = h_1 \cdot (P h_1) > 0$.
   Unlike `IsDetailedBalanceSystem` (where $-(P A)$ itself is symmetric PSD, forcing real
   eigenvalues), `IsWeightedDissipativeSystem` admits general non-reversible mass-transfer matrices
   with complex eigenvalues. Every Metzler system (`A.IsMetzler`) with positive nullvectors
   $h_1, h_1^* > 0$ and a hyperplane pseudo-inverse automatically satisfies both weighted
   dissipativity and strict kernel non-degeneracy $\ker(P A + A^{\mathsf{T}} P) \le \ker(A)$ for
   canonical weights $p_r = h_1^*(r) / h_1(r)$.
2. **Parabolicity (line 122) and exact rank theorem (Theorem 1, Hypothesis 2, `[b2]`)**:
   proves $(-M).\mathrm{PosSemidef}$ ($\vartheta(\zeta) \le 0$ for all $\zeta$), establishes the
   factorization $M = (2 \alpha)^{-1} U^{\mathsf{T}} (P G + G^{\mathsf{T}} P) U$ and
   universal upper bound $\mathrm{rank}(M) \le \min(n - 1, K)$, identifies
   $\mathrm{rank}(M) = \mathrm{rank}(U)$ under strict dissipativity on $\mathrm{range}(A)$, and
   proves exact equality $\mathrm{rank}(M) = \min(n - 1, K)$ (equivalently $n - 1$ if
   $n \le K$ and $K$ otherwise) under full rank of $U$, specializing to $K = 2$ (`[b2]`) and
   $n, K \in \{2, 3, 4, 5\}$ (Theorem 1).

## Main declarations

* `Papers.arxiv_2110_05082.IsWeightedDissipativeSystem`,
  `Papers.arxiv_2110_05082.IsDetailedBalanceSystem`,
  `Papers.arxiv_2110_05082.isWeightedDissipativeSystem_of_isMetzler`,
  `Papers.arxiv_2110_05082.ker_symmPart_le_ker_of_isMetzler`,
  `Papers.arxiv_2110_05082.IsWeightedDissipativeSystem.dispersionForm_eq_neg_symmPart`,
  `Papers.arxiv_2110_05082.shiftedVelocityMatrix`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix_of_isMetzler`.
* `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_le_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_piecewise`,
  `Papers.arxiv_2110_05082.theorem_one_th_main`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_fin_two_spatial`,
  and their `*_of_isMetzler` specializations.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex` (`arXiv:2110.05082v1`):
* Section 1, line 122 (fixed negative sign of $\vartheta(\bar\zeta)$ / parabolicity of eq. `(5)`):
  `Papers.arxiv_2110_05082.IsWeightedDissipativeSystem.dispersionForm_eq_neg_symmPart`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix_of_isMetzler`.
* Section 2, lines 128–130 (`[b2]` rank for $K = 2$):
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_fin_two_spatial`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_fin_two_spatial_of_isMetzler`.
* Section 2, Theorem 1 (lines 138–146) and Hypothesis 2 (lines 150–151):
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_le_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_piecewise`,
  `Papers.arxiv_2110_05082.theorem_one_th_main`,
  and their `*_of_isMetzler` counterparts.

## Formalization Notes

1. Line 91 cites `[b1]` for the standing conditions on `A` and `D_i` (noting in particular that
   `0` is a simple eigenvalue while the remaining eigenvalues have negative real parts). In general,
   having `0` simple and remaining eigenvalues with negative real parts is not sufficient for
   parabolicity without a dissipative / Metzler structure, so the general results here formalize
   `[b1]` explicitly via weighted dissipativity (`IsWeightedDissipativeSystem` with strict
   dissipativity on `range(A)` and `P D_i = D_i^T P`) and prove these hypotheses automatically for
   every Metzler mass-transfer matrix with positive nullvectors
   (`isWeightedDissipativeSystem_of_isMetzler`).
2. Theorem 1 (lines 138–146) and Hypothesis 2 (lines 150–151) state that
   $\mathrm{rank}(M) = \min(n - 1, K)$ for all $n, K$ without explicitly requiring non-degeneracy of
   the shifted transport velocities $\{\Psi_i h_1\}_{i=1}^K$ (see `RankRealizations.lean` and
   `README.md#formalization-notes` for `errata_general_equalTransport_rank_zero`).
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix

/-! ### 1. Weighted-dissipative and detailed-balance reaction systems -/

section WeightedDissipative

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- A weighted-dissipative reaction system `(A, p, h₁, h₁s)`: `(h₁, h₁s)` is a biorthogonal null
pair of `A`, `p` has strictly positive weights `p r > 0`, and the symmetric part
`-(diagonal p * A + Aᵀ * diagonal p)` is positive semidefinite. Unlike `IsDetailedBalanceSystem`,
`diagonal p * A` need not be symmetric, so `A` may be non-reversible with complex eigenvalues. -/
@[expose, nolint defsWithUnderscore]
def IsWeightedDissipativeSystem (A : Matrix ν ν ℝ) (p : ν → ℝ)
    (h₁ h₁s : ν → ℝ) : Prop :=
  IsBiorthogonalNullPair A h₁ h₁s ∧ (∀ r : ν, 0 < p r) ∧
    (-(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)).PosSemidef

theorem isWeightedDissipativeSystem_def (A : Matrix ν ν ℝ) (p : ν → ℝ) (h₁ h₁s : ν → ℝ) :
    IsWeightedDissipativeSystem A p h₁ h₁s ↔
      IsBiorthogonalNullPair A h₁ h₁s ∧ (∀ r : ν, 0 < p r) ∧
        (-(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)).PosSemidef := Iff.rfl

theorem isWeightedDissipativeSystem_iff {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ} :
    IsWeightedDissipativeSystem A p h₁ h₁s ↔
      IsBiorthogonalNullPair A h₁ h₁s ∧ (∀ r : ν, 0 < p r) ∧
        (-(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)).PosSemidef := Iff.rfl

theorem IsWeightedDissipativeSystem.toBiorthogonalNullPair {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s) :
    IsBiorthogonalNullPair A h₁ h₁s := h.1

theorem IsWeightedDissipativeSystem.weight_pos {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s) (r : ν) :
    0 < p r := h.2.1 r

theorem IsWeightedDissipativeSystem.posSemidef_neg_symmPart {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s) :
    (-(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)).PosSemidef := h.2.2

/-- Positivity of the weighted right-nullvector norm `α = h₁ ⬝ᵥ (diagonal p *ᵥ h₁) > 0`. -/
theorem IsWeightedDissipativeSystem.weightNorm_pos {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s) :
    0 < h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁) := by
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp h.toBiorthogonalNullPair.right_ne_zero
  have hsum : h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁) = ∑ r : ν, p r * (h₁ r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum]
  exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (h.weight_pos r).le (sq_nonneg (h₁ r)))
    ⟨r₀, Finset.mem_univ r₀, mul_pos (h.weight_pos r₀) (sq_pos_of_ne_zero hr₀)⟩

/-- Under weighted dissipativity and existence of a hyperplane pseudo-inverse, the weighted right
nullvector `diagonal p *ᵥ h₁` is a positive scalar multiple of `h₁s`. -/
theorem IsWeightedDissipativeSystem.diagonal_mulVec_rightNullvec_eq {A G : Matrix ν ν ℝ}
    {p : ν → ℝ} {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) :
    Matrix.diagonal p *ᵥ h₁ = (h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)) • h₁s := by
  set P := Matrix.diagonal p
  set S := -(P * A + Aᵀ * P)
  have hS_dot : h₁ ⬝ᵥ (S *ᵥ h₁) = 0 := by
    have h1 : (P * A) *ᵥ h₁ = 0 := by
      rw [← Matrix.mulVec_mulVec, h.toBiorthogonalNullPair.mulVec_right, Matrix.mulVec_zero]
    have h2 : h₁ ⬝ᵥ ((Aᵀ * P) *ᵥ h₁) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        h.toBiorthogonalNullPair.mulVec_right, zero_dotProduct]
    simp only [S, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, h1,
      dotProduct_zero, h2, add_zero, neg_zero]
  have hSh₁ : S *ᵥ h₁ = 0 := by
    rw [← h.posSemidef_neg_symmPart.dotProduct_mulVec_zero_iff, star_trivial]
    exact hS_dot
  have hAT : Aᵀ *ᵥ (P *ᵥ h₁) = 0 := by
    have h1 : (P * A) *ᵥ h₁ = 0 := by
      rw [← Matrix.mulVec_mulVec, h.toBiorthogonalNullPair.mulVec_right, Matrix.mulVec_zero]
    have hsum : (P * A) *ᵥ h₁ + (Aᵀ * P) *ᵥ h₁ = 0 := by
      have hneg : -(S *ᵥ h₁) = 0 := by rw [hSh₁, neg_zero]
      simpa only [S, Matrix.neg_mulVec, neg_neg, Matrix.add_mulVec] using hneg
    rw [h1, zero_add, ← Matrix.mulVec_mulVec] at hsum
    exact hsum
  set α := h₁ ⬝ᵥ (P *ᵥ h₁)
  set diff := P *ᵥ h₁ - α • h₁s
  have hdiff_orth : diff ⬝ᵥ h₁ = 0 := by
    simp only [diff, α, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm h₁s h₁, h.toBiorthogonalNullPair.dotProduct_eq_one, mul_one,
      dotProduct_comm (P *ᵥ h₁) h₁, sub_self]
  have hdiff_orth_all : ∀ x : ν → ℝ, diff ⬝ᵥ x = 0 := by
    intro x
    let c := x ⬝ᵥ h₁s
    let y := x - c • h₁
    have hy : y ⬝ᵥ h₁s = 0 := by
      simp only [y, c, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        h.toBiorthogonalNullPair.dotProduct_eq_one, mul_one, sub_self]
    have hx_decomp : x = A *ᵥ (G *ᵥ y) + c • h₁ := by
      rw [hG.mulVec_eq hy]
      simp [y]
    have hdiff_range : diff ⬝ᵥ (A *ᵥ (G *ᵥ y)) = 0 := by
      simp only [diff, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have h1 : (P *ᵥ h₁) ⬝ᵥ (A *ᵥ (G *ᵥ y)) = 0 := by
        have hPA : (P *ᵥ h₁) ᵥ* A = Aᵀ *ᵥ (P *ᵥ h₁) :=
          (Matrix.mulVec_transpose A (P *ᵥ h₁)).symm
        rw [Matrix.dotProduct_mulVec, hPA, hAT, zero_dotProduct]
      have h2 : h₁s ⬝ᵥ (A *ᵥ (G *ᵥ y)) = 0 := by
        rw [dotProduct_comm]
        exact h.toBiorthogonalNullPair.dotProduct_mulVec_eq_zero (G *ᵥ y)
      rw [h1, h2, mul_zero, sub_zero]
    rw [hx_decomp, dotProduct_add, dotProduct_smul, smul_eq_mul, hdiff_range, hdiff_orth,
      mul_zero, add_zero]
  have hdiff_zero : diff = 0 := by
    ext r
    have hr := hdiff_orth_all (Pi.single r 1)
    simpa [dotProduct, Pi.single_apply] using hr
  exact sub_eq_zero.mp hdiff_zero

private lemma transpose_shiftedTransportMatrix_mulVec_leftNullvec_of_scaling
    {κ : Type*} {p : ν → ℝ} {h₁ h₁s : ν → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hPh₁ : Matrix.diagonal p *ᵥ h₁ = α • h₁s)
    {D : κ → Matrix ν ν ℝ}
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (i : κ) :
    (shiftedTransportMatrix D h₁ h₁s i)ᵀ *ᵥ h₁s =
      α⁻¹ • (Matrix.diagonal p *ᵥ (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)) := by
  set P := Matrix.diagonal p
  have hh₁s : h₁s = α⁻¹ • (P *ᵥ h₁) := by
    rw [hPh₁, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have h1 : (D i)ᵀ *ᵥ (P *ᵥ h₁) = P *ᵥ (D i *ᵥ h₁) := by
    rw [Matrix.mulVec_mulVec, ← hcomm i, ← Matrix.mulVec_mulVec]
  have h2 : P *ᵥ (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁) =
      P *ᵥ (D i *ᵥ h₁) - driftVelocity D h₁ h₁s i • (P *ᵥ h₁) := by
    rw [shiftedTransportMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [h2, hh₁s, shiftedTransportMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, h1, smul_sub, smul_comm]

/-- Symmetry relation `(Ψ_i)^T h₁* = α⁻¹ P (Ψ_i h₁)` when `P D_i = D_i^T P` (automatic for
diagonal transport matrices `D_i`). -/
theorem IsWeightedDissipativeSystem.transpose_shiftedTransportMatrix_mulVec_leftNullvec
    {κ : Type*} {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {D : κ → Matrix ν ν ℝ}
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (i : κ) :
    let α := h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)
    (shiftedTransportMatrix D h₁ h₁s i)ᵀ *ᵥ h₁s =
      α⁻¹ • (Matrix.diagonal p *ᵥ (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)) :=
  transpose_shiftedTransportMatrix_mulVec_leftNullvec_of_scaling h.weightNorm_pos.ne'
    (h.diagonal_mulVec_rightNullvec_eq hG) hcomm i

/-- **Exact symmetric-part quadratic-form representation (line 122 of `arXiv:2110.05082v1`)**:
for any weighted-dissipative system with `P D_i = D_i^T P`, setting `y(ζ) = ∑ i, ζ_i (Ψ_i h₁)` and
`S = -(P A + Aᵀ P)`, the dispersion quadratic form `ϑ(ζ) = ζ · (M ζ)` equals
`-(2 * α)⁻¹ * ((G *ᵥ y(ζ)) ⬝ᵥ (S *ᵥ (G *ᵥ y(ζ))))`. -/
theorem IsWeightedDissipativeSystem.dispersionForm_eq_neg_symmPart
    {κ : Type*} [Fintype κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (ζ : κ → ℝ) :
    let P := Matrix.diagonal p
    let S := -(P * A + Aᵀ * P)
    let α := h₁ ⬝ᵥ (P *ᵥ h₁)
    let y := ∑ i : κ, ζ i • (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)
    dispersionForm (dispersionMatrix D G h₁ h₁s) ζ =
      -(2 * α)⁻¹ * ((G *ᵥ y) ⬝ᵥ (S *ᵥ (G *ᵥ y))) := by
  intro P S α y
  rw [dispersionForm_dispersionMatrix_eq]
  let Ψ := shiftedTransportMatrix D h₁ h₁s
  have hΨy : (∑ j : κ, ζ j • Ψ j) *ᵥ h₁ = y := by
    simp only [y, Ψ, Matrix.sum_mulVec, Matrix.smul_mulVec]
  have hΨT_y : (∑ i : κ, ζ i • Ψ i)ᵀ *ᵥ h₁s = α⁻¹ • (P *ᵥ y) := by
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
      h.transpose_shiftedTransportMatrix_mulVec_leftNullvec hG hcomm, α, P, Ψ, y,
      Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_comm (ζ _) α⁻¹]
  have hy_orth : y ⬝ᵥ h₁s = 0 := by
    simp only [y, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [shiftedTransportMatrix_mulVec_dotProduct D h.toBiorthogonalNullPair.dotProduct_eq_one i,
      mul_zero]
  let x := G *ᵥ y
  have hAx : A *ᵥ x = y := hG.mulVec_eq hy_orth
  have hSymm : x ⬝ᵥ (S *ᵥ x) = -2 * (x ⬝ᵥ (P *ᵥ y)) := by
    have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
    have h1 : x ⬝ᵥ ((P * A) *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, hAx]
    have h2 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAx,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_sym, dotProduct_comm]
    simp only [S, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, h1, h2]
    ring
  calc (((∑ i : κ, ζ i • Ψ i) * G * (∑ j : κ, ζ j • Ψ j)) *ᵥ h₁) ⬝ᵥ h₁s
      = ((∑ i : κ, ζ i • Ψ i) *ᵥ (G *ᵥ ((∑ j : κ, ζ j • Ψ j) *ᵥ h₁))) ⬝ᵥ h₁s := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (G *ᵥ y) ⬝ᵥ ((∑ i : κ, ζ i • Ψ i)ᵀ *ᵥ h₁s) := by
          rw [hΨy, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = α⁻¹ * (x ⬝ᵥ (P *ᵥ y)) := by
          rw [hΨT_y, dotProduct_smul, smul_eq_mul]
    _ = -(2 * α)⁻¹ * (x ⬝ᵥ (S *ᵥ x)) := by
          rw [hSymm]
          have hα : α ≠ 0 := h.weightNorm_pos.ne'
          field_simp [hα]

end WeightedDissipative

section DetailedBalance

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- A detailed-balance reaction system `(A, p, h₁, h₁s)`: `(h₁, h₁s)` is a biorthogonal null pair
of `A`, `p` has strictly positive weights `p r > 0`, and `-(diagonal p * A)` is positive
semidefinite. This is the symmetric special case of `IsWeightedDissipativeSystem`. -/
@[expose, nolint defsWithUnderscore]
def IsDetailedBalanceSystem (A : Matrix ν ν ℝ) (p : ν → ℝ) (h₁ h₁s : ν → ℝ) : Prop :=
  IsBiorthogonalNullPair A h₁ h₁s ∧ (∀ r : ν, 0 < p r) ∧ (-(Matrix.diagonal p * A)).PosSemidef

theorem isDetailedBalanceSystem_def (A : Matrix ν ν ℝ) (p : ν → ℝ) (h₁ h₁s : ν → ℝ) :
    IsDetailedBalanceSystem A p h₁ h₁s ↔
      IsBiorthogonalNullPair A h₁ h₁s ∧ (∀ r : ν, 0 < p r) ∧
        (-(Matrix.diagonal p * A)).PosSemidef := Iff.rfl

theorem IsDetailedBalanceSystem.toBiorthogonalNullPair {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s) :
    IsBiorthogonalNullPair A h₁ h₁s := h.1

theorem IsDetailedBalanceSystem.weight_pos {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (r : ν) :
    0 < p r := h.2.1 r

theorem IsDetailedBalanceSystem.posSemidef_neg_diagonal_mul {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s) :
    (-(Matrix.diagonal p * A)).PosSemidef := h.2.2

/-- Every detailed-balance system is in particular weighted-dissipative. -/
theorem IsDetailedBalanceSystem.toIsWeightedDissipativeSystem {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s) :
    IsWeightedDissipativeSystem A p h₁ h₁s := by
  refine ⟨h.1, h.2.1, ?_⟩
  set P := Matrix.diagonal p
  set L := -(P * A)
  have hLsym : Lᵀ = L := h.posSemidef_neg_diagonal_mul.isHermitian.isSymm
  have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
  have hEq : -(P * A + Aᵀ * P) = (2 : ℝ) • L := by
    have hAT : Aᵀ * P = (P * A)ᵀ := by rw [Matrix.transpose_mul, hP_sym]
    have hPAT : (P * A)ᵀ = -L := by
      rw [show P * A = -L by simp [L], Matrix.transpose_neg, hLsym]
    rw [hAT, hPAT, show P * A = -L by simp [L], two_smul]
    abel
  rw [hEq]
  exact h.posSemidef_neg_diagonal_mul.smul (by norm_num)

/-- Every detailed-balance system satisfies the kernel strictness condition
`ker(P * A + Aᵀ * P) ≤ ker(A)`. -/
theorem IsDetailedBalanceSystem.ker_symmPart_le_ker {A : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s) :
    ∀ x : ν → ℝ, (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0 := by
  intro x hx
  set P := Matrix.diagonal p
  set L := -(P * A)
  have hLsym : Lᵀ = L := h.posSemidef_neg_diagonal_mul.isHermitian.isSymm
  have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
  have hEq : -(P * A + Aᵀ * P) = (2 : ℝ) • L := by
    have hAT : Aᵀ * P = (P * A)ᵀ := by rw [Matrix.transpose_mul, hP_sym]
    have hPAT : (P * A)ᵀ = -L := by
      rw [show P * A = -L by simp [L], Matrix.transpose_neg, hLsym]
    rw [hAT, hPAT, show P * A = -L by simp [L], two_smul]
    abel
  have h2Lx : ((2 : ℝ) • L) *ᵥ x = 0 := by
    rw [← hEq, Matrix.neg_mulVec, hx, neg_zero]
  have hLx : L *ᵥ x = 0 := by
    rw [Matrix.smul_mulVec] at h2Lx
    exact (smul_eq_zero.mp h2Lx).resolve_left two_ne_zero
  have hPAx : P *ᵥ (A *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec]
    dsimp only [L] at hLx
    rwa [Matrix.neg_mulVec, neg_eq_zero] at hLx
  ext r
  have hr : p r * (A *ᵥ x) r = 0 := by
    simpa only [P, Matrix.mulVec_diagonal, Pi.zero_apply] using congrFun hPAx r
  exact (mul_eq_zero.mp hr).resolve_left (h.weight_pos r).ne'

/-- Positivity of the weighted right-nullvector norm `α = h₁ ⬝ᵥ (diagonal p *ᵥ h₁) > 0`. -/
theorem IsDetailedBalanceSystem.weightNorm_pos {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) :
    0 < h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁) :=
  h.toIsWeightedDissipativeSystem.weightNorm_pos

private lemma diagonal_inv_mul_diagonal_eq_one {p : ν → ℝ} (hp : ∀ r : ν, p r ≠ 0) :
    Matrix.diagonal (fun r ↦ (p r)⁻¹) * Matrix.diagonal p = (1 : Matrix ν ν ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hp i]
  · simp [hij]

/-- Under detailed balance and existence of a hyperplane pseudo-inverse, the weighted right
nullvector `diagonal p *ᵥ h₁` is a positive scalar multiple of `h₁s`. -/
theorem IsDetailedBalanceSystem.diagonal_mulVec_rightNullvec_eq {A G : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) :
    Matrix.diagonal p *ᵥ h₁ = (h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)) • h₁s :=
  h.toIsWeightedDissipativeSystem.diagonal_mulVec_rightNullvec_eq hG

/-- Symmetry relation `(Ψ_i)^T h₁* = α⁻¹ P (Ψ_i h₁)` when `P D_i = D_i^T P` (automatic for
diagonal transport matrices `D_i`). -/
theorem IsDetailedBalanceSystem.transpose_shiftedTransportMatrix_mulVec_leftNullvec
    {κ : Type*} {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {D : κ → Matrix ν ν ℝ}
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (i : κ) :
    let α := h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)
    (shiftedTransportMatrix D h₁ h₁s i)ᵀ *ᵥ h₁s =
      α⁻¹ • (Matrix.diagonal p *ᵥ (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)) :=
  h.toIsWeightedDissipativeSystem.transpose_shiftedTransportMatrix_mulVec_leftNullvec hG hcomm i

/-- **Drazin inverse hyperplane-solver bridge**: for a detailed-balance system,
`G_L = -(drazinInverse (-(diagonal p * A)) * diagonal p)` satisfies `IsHyperplaneInverse A h₁s`. -/
theorem IsDetailedBalanceSystem.isHyperplaneInverse_neg_drazinInverse_mul_diagonal
    {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G) :
    IsHyperplaneInverse A h₁s
      (-(drazinInverse (-(Matrix.diagonal p * A)) * Matrix.diagonal p)) := by
  set P := Matrix.diagonal p
  set Pinv := Matrix.diagonal (fun r ↦ (p r)⁻¹)
  set L := -(P * A)
  have hp_ne : ∀ r : ν, p r ≠ 0 := fun r ↦ (h.weight_pos r).ne'
  have hL : L.PosSemidef := h.posSemidef_neg_diagonal_mul
  intro y hy
  have hPy_range : P *ᵥ y = L *ᵥ (-(G *ᵥ y)) := by
    have hyA : A *ᵥ (G *ᵥ y) = y := hG.mulVec_eq hy
    calc P *ᵥ y = P *ᵥ (A *ᵥ (G *ᵥ y)) := by rw [hyA]
      _ = (P * A) *ᵥ (G *ᵥ y) := Matrix.mulVec_mulVec (G *ᵥ y) P A
      _ = L *ᵥ (-(G *ᵥ y)) := by
          simp only [L, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  have hL_abs : L *ᵥ (drazinInverse L *ᵥ (P *ᵥ y)) = P *ᵥ y :=
    hL.mulVec_drazinInverse_mulVec_of_mulVec_eq hPy_range
  have hA_eq : A = -(Pinv * L) := by
    calc A = (1 : Matrix ν ν ℝ) * A := (Matrix.one_mul A).symm
      _ = (Pinv * P) * A := by rw [diagonal_inv_mul_diagonal_eq_one hp_ne]
      _ = Pinv * (P * A) := Matrix.mul_assoc Pinv P A
      _ = -(Pinv * L) := by
          simp only [L, Matrix.mul_neg, neg_neg]
  have hG0y : (-(drazinInverse L * P)) *ᵥ y = -(drazinInverse L *ᵥ (P *ᵥ y)) := by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  calc A *ᵥ ((-(drazinInverse L * P)) *ᵥ y)
      = (-(Pinv * L)) *ᵥ (-(drazinInverse L *ᵥ (P *ᵥ y))) := by rw [hA_eq, hG0y]
    _ = Pinv *ᵥ (L *ᵥ (drazinInverse L *ᵥ (P *ᵥ y))) := by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, ← Matrix.mulVec_mulVec]
    _ = Pinv *ᵥ (P *ᵥ y) := by rw [hL_abs]
    _ = (Pinv * P) *ᵥ y := Matrix.mulVec_mulVec y Pinv P
    _ = y := by rw [diagonal_inv_mul_diagonal_eq_one hp_ne, Matrix.one_mulVec]

/-- **Exact quadratic-form representation (line 122 of `arXiv:2110.05082v1`)**: for any
detailed-balance system with `P D_i = D_i^T P`, setting `y(ζ) = ∑ i, ζ_i (Ψ_i h₁)`, the
dispersion quadratic form `ϑ(ζ) = ζ · (M ζ)` equals
`-α⁻¹ * ((P y(ζ)) · (drazinInverse L (P y(ζ))))`. -/
theorem IsDetailedBalanceSystem.dispersionForm_eq_neg_drazinInverse
    {κ : Type*} [Fintype κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (ζ : κ → ℝ) :
    let P := Matrix.diagonal p
    let L := -(P * A)
    let α := h₁ ⬝ᵥ (P *ᵥ h₁)
    let y := ∑ i : κ, ζ i • (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)
    dispersionForm (dispersionMatrix D G h₁ h₁s) ζ =
      -α⁻¹ * ((P *ᵥ y) ⬝ᵥ (drazinInverse L *ᵥ (P *ᵥ y))) := by
  intro P L α y
  let G₀ := -(drazinInverse L * P)
  have hG₀ : IsHyperplaneInverse A h₁s G₀ :=
    h.isHyperplaneInverse_neg_drazinInverse_mul_diagonal hG
  have hMeq : dispersionMatrix D G h₁ h₁s = dispersionMatrix D G₀ h₁ h₁s :=
    dispersionMatrix_eq_of_isHyperplaneInverse h.toBiorthogonalNullPair hG hG₀ D
  rw [hMeq, dispersionForm_dispersionMatrix_eq]
  let Ψ := shiftedTransportMatrix D h₁ h₁s
  have hΨy : (∑ j : κ, ζ j • Ψ j) *ᵥ h₁ = y := by
    simp only [y, Ψ, Matrix.sum_mulVec, Matrix.smul_mulVec]
  have hΨT_y : (∑ i : κ, ζ i • Ψ i)ᵀ *ᵥ h₁s = α⁻¹ • (P *ᵥ y) := by
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
      h.transpose_shiftedTransportMatrix_mulVec_leftNullvec hG hcomm, α, P, Ψ, y,
      Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_comm (ζ _) α⁻¹]
  calc (((∑ i : κ, ζ i • Ψ i) * G₀ * (∑ j : κ, ζ j • Ψ j)) *ᵥ h₁) ⬝ᵥ h₁s
      = ((∑ i : κ, ζ i • Ψ i) *ᵥ (G₀ *ᵥ ((∑ j : κ, ζ j • Ψ j) *ᵥ h₁))) ⬝ᵥ h₁s := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (G₀ *ᵥ y) ⬝ᵥ ((∑ i : κ, ζ i • Ψ i)ᵀ *ᵥ h₁s) := by
          rw [hΨy, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = (-(drazinInverse L *ᵥ (P *ᵥ y))) ⬝ᵥ (α⁻¹ • (P *ᵥ y)) := by
          rw [hΨT_y]
          simp [G₀, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    _ = -α⁻¹ * ((P *ᵥ y) ⬝ᵥ (drazinInverse L *ᵥ (P *ᵥ y))) := by
          rw [neg_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm]
          ring

end DetailedBalance

/-! ### 2. Metzler mass-transfer bridge -/

section MetzlerBridge

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

private lemma dotProduct_neg_symmPart_of_null {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hh₁ : ∀ r : ν, h₁ r ≠ 0) (x : ν → ℝ) :
    let p : ν → ℝ := fun r ↦ h₁s r / h₁ r
    let S : Matrix ν ν ℝ := -(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)
    let z : ν → ℝ := fun r ↦ x r / h₁ r
    x ⬝ᵥ (S *ᵥ x) = ∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z i - z j) ^ 2 := by
  intro p S z
  let P := Matrix.diagonal p
  have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
  have hS_lhs : x ⬝ᵥ (S *ᵥ x) = -2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) := by
    have h1 : x ⬝ᵥ ((P * A) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec]
    have h2 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_sym, dotProduct_comm]
    simp only [S, P, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, h1, h2]
    ring
  have hP_sum : x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = ∑ i : ν, ∑ j : ν, h₁s i * A i j * h₁ j * (z i * z j) := by
    have hPx : ∀ i : ν, (P *ᵥ (A *ᵥ x)) i = (h₁s i / h₁ i) * ∑ j : ν, A i j * x j := by
      intro i
      rw [show P = Matrix.diagonal p from rfl, Matrix.mulVec_diagonal]
      rfl
    simp only [dotProduct, hPx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : h₁ i ≠ 0 := hh₁ i
    have hj : h₁ j ≠ 0 := hh₁ j
    dsimp only [z]
    field_simp [hi, hj]
  have hRow : ∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hAi : ∑ j : ν, A i j * h₁ j = 0 := congrFun hpair.mulVec_right i
    calc ∑ j : ν, (h₁s i * A i j * h₁ j) * (z i) ^ 2
        = (h₁s i * (z i) ^ 2) * ∑ j : ν, A i j * h₁ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hAi, mul_zero]
  have hCol : ∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z j) ^ 2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hATj : ∑ i : ν, A i j * h₁s i = 0 := congrFun hpair.transpose_mulVec_left j
    calc ∑ i : ν, (h₁s i * A i j * h₁ j) * (z j) ^ 2
        = (h₁ j * (z j) ^ 2) * ∑ i : ν, A i j * h₁s i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hATj, mul_zero]
  have hExpand : ∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z i - z j) ^ 2 =
      (∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z i) ^ 2) +
      (∑ i : ν, ∑ j : ν, (h₁s i * A i j * h₁ j) * (z j) ^ 2) -
      2 * (∑ i : ν, ∑ j : ν, h₁s i * A i j * h₁ j * (z i * z j)) := by
    have hpt : ∀ i j : ν, (h₁s i * A i j * h₁ j) * (z i - z j) ^ 2 =
        ((h₁s i * A i j * h₁ j) * (z i) ^ 2 + (h₁s i * A i j * h₁ j) * (z j) ^ 2) -
          2 * (h₁s i * A i j * h₁ j * (z i * z j)) := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hExpand, hRow, hCol, zero_add, zero_sub, ← hP_sum, ← neg_mul, ← hS_lhs]

/-- **Metzler mass-transfer bridge**: every Metzler matrix `A` with a positive biorthogonal null
pair `(h₁, h₁s)` (`0 < h₁ r`, `0 < h₁s r`) is automatically weighted-dissipative with canonical
weights `p r = h₁s r / h₁ r`, without requiring `diagonal p * A` to be symmetric. -/
theorem isWeightedDissipativeSystem_of_isMetzler {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r) :
    IsWeightedDissipativeSystem A (fun r ↦ h₁s r / h₁ r) h₁ h₁s := by
  let p : ν → ℝ := fun r ↦ h₁s r / h₁ r
  let P := Matrix.diagonal p
  let S := -(P * A + Aᵀ * P)
  refine ⟨hpair, fun r ↦ div_pos (hh₁s r) (hh₁ r), ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, add_comm]
  · simp only [star_trivial]
    rw [dotProduct_neg_symmPart_of_null hpair (fun r ↦ (hh₁ r).ne') x]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (hh₁s i).le (hM.offDiag hij)) (hh₁ j).le)
        (sq_nonneg _)

/-- **Metzler strict dissipativity**: if `A` is Metzler with positive nullvectors `h₁, h₁s > 0`
and admits a hyperplane pseudo-inverse `G`, then `ker(diagonal (h₁s / h₁) * A + Aᵀ * diagonal
(h₁s / h₁)) ≤ ker(A)`. -/
theorem ker_symmPart_le_ker_of_isMetzler {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) :
    ∀ x : ν → ℝ,
      (Matrix.diagonal (fun r ↦ h₁s r / h₁ r) * A +
        Aᵀ * Matrix.diagonal (fun r ↦ h₁s r / h₁ r)) *ᵥ x = 0 →
      A *ᵥ x = 0 := by
  intro x hx
  by_cases hne : Nonempty ν
  · obtain ⟨r₀⟩ := hne
    let p : ν → ℝ := fun r ↦ h₁s r / h₁ r
    let S : Matrix ν ν ℝ := -(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p)
    let z : ν → ℝ := fun r ↦ x r / h₁ r
    have hS_dot : x ⬝ᵥ (S *ᵥ x) = 0 := by
      dsimp only [S, p]
      rw [Matrix.neg_mulVec, hx, neg_zero, dotProduct_zero]
    rw [dotProduct_neg_symmPart_of_null hpair (fun r ↦ (hh₁ r).ne') x] at hS_dot
    have hterm_nn : ∀ i j : ν, 0 ≤ (h₁s i * A i j * h₁ j) * (z i - z j) ^ 2 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg
          (mul_nonneg (mul_nonneg (hh₁s i).le (hM.offDiag hij)) (hh₁ j).le)
          (sq_nonneg _)
    have hzero_pair : ∀ i j : ν, (h₁s i * A i j * h₁ j) * (z i - z j) ^ 2 = 0 := by
      intro i j
      have hi_sum : ∑ j' : ν, (h₁s i * A i j' * h₁ j') * (z i - z j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ hterm_nn k l).mp hS_dot i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn i l).mp hi_sum j
        (Finset.mem_univ j)
    have hA_zero_of_ne : ∀ i j : ν, z i ≠ z j → A i j = 0 := by
      intro i j hne_z
      have hij : i ≠ j := fun h ↦ hne_z (congrArg z h)
      have hz_sq : (z i - z j) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne_z)
      have hprod0 : h₁s i * A i j * h₁ j = 0 :=
        (mul_eq_zero.mp (hzero_pair i j)).resolve_right hz_sq
      have h1 : h₁s i * A i j = 0 := (mul_eq_zero.mp hprod0).resolve_right (hh₁ j).ne'
      exact (mul_eq_zero.mp h1).resolve_left (hh₁s i).ne'
    let c : ℝ := z r₀
    let v : ν → ℝ := fun r ↦ if z r = c then h₁ r else 0
    have hv_ker : v ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : z i = c
      · have hmatch : ∑ j : ν, A i j * v j = ∑ j : ν, A i j * h₁ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : z j = c
          · simp [v, hj]
          · have hA0 : A i j = 0 := hA_zero_of_ne i j (by rw [hi]; exact fun h ↦ hj h.symm)
            simp [v, hj, hA0]
        rw [hmatch]
        exact congrFun hpair.mulVec_right i
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : z j = c
        · have hA0 : A i j = 0 := hA_zero_of_ne i j (by rw [hj]; exact hi)
          simp [hA0]
        · simp [v, hj]
    rw [ker_mulVecLin_eq_span hpair hG, Submodule.mem_span_singleton] at hv_ker
    rcases hv_ker with ⟨k, hk⟩
    have hvr₀ : v r₀ = h₁ r₀ := by simp [v, c]
    have hkr₀ : k * h₁ r₀ = h₁ r₀ := by
      have := congrFun hk r₀
      simpa [hvr₀, Pi.smul_apply, smul_eq_mul] using this
    have hk1 : k = 1 := mul_right_cancel₀ (hh₁ r₀).ne' (by simpa [one_mul] using hkr₀)
    have hv_eq : v = h₁ := by
      simpa [hk1] using hk.symm
    have hz_const : ∀ r : ν, z r = c := by
      intro r
      by_contra hne_r
      have hvr : v r = 0 := by simp [v, hne_r]
      have hh1r : h₁ r = 0 := by simpa [hv_eq] using hvr
      exact (hh₁ r).ne' hh1r
    have hx_eq : x = c • h₁ := by
      ext r
      have hr : x r / h₁ r = c := hz_const r
      have hmul : x r = c * h₁ r := (div_eq_iff (hh₁ r).ne').mp hr
      simpa [Pi.smul_apply, smul_eq_mul] using hmul
    rw [hx_eq, Matrix.mulVec_smul, hpair.mulVec_right, smul_zero]
  · rw [not_nonempty_iff] at hne
    ext i
    exact hne.elim i

/-- Any diagonal transport matrix `D` commutes with `diagonal p` up to transposition:
`diagonal p * D = Dᵀ * diagonal p`. -/
theorem diagonal_mul_eq_transpose_mul_diagonal_of_isDiag {D : Matrix ν ν ℝ} (hD : D.IsDiag)
    (p : ν → ℝ) :
    Matrix.diagonal p * D = Dᵀ * Matrix.diagonal p := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, hD hrs, hD (Ne.symm hrs)]

end MetzlerBridge

/-! ### 3. Parabolicity and exact rank formula (Theorem 1, Hypothesis 2, `[b2]`) -/

section ShiftedVelocityDef

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν]

/-- Matrix `U : Matrix ν κ ℝ` whose columns are the shifted transport velocity vectors
`Ψ_j h₁` (`j : κ`). -/
@[expose, nolint defsWithUnderscore]
def shiftedVelocityMatrix (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) : Matrix ν κ ℝ :=
  Matrix.of fun r j ↦ (shiftedTransportMatrix D h₁ h₁s j *ᵥ h₁) r

theorem shiftedVelocityMatrix_def (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) :
    shiftedVelocityMatrix D h₁ h₁s =
      Matrix.of fun r j ↦ (shiftedTransportMatrix D h₁ h₁s j *ᵥ h₁) r := rfl

end ShiftedVelocityDef

section ParabolicityAndRank

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν]

theorem shiftedVelocityMatrix_mulVec [Fintype κ] (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ)
    (ζ : κ → ℝ) :
    shiftedVelocityMatrix D h₁ h₁s *ᵥ ζ =
      ∑ j : κ, ζ j • (shiftedTransportMatrix D h₁ h₁s j *ᵥ h₁) := by
  ext r
  simp only [shiftedVelocityMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Parabolicity (line 122 of `arXiv:2110.05082v1`)**: for every weighted-dissipative system
with `P D_i = D_i^T P` (in particular, non-reversible systems with complex eigenvalues), the
dispersion quadratic form `ϑ(ζ) = ζ · (M ζ)` is nonpositive for all `ζ`, and
`(-M).PosSemidef`. -/
theorem posSemidef_neg_dispersionMatrix [Finite κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (-dispersionMatrix D G h₁ h₁s).PosSemidef := by
  let _ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ζ ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_dispersionMatrix]
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    have hform := h.dispersionForm_eq_neg_symmPart hG D hcomm ζ
    dsimp only at hform
    rw [← dispersionForm_def, hform, neg_mul, neg_neg]
    have hα_pos : 0 < 2 * (h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)) := by
      linarith [h.weightNorm_pos]
    have hnonneg :
        0 ≤ (G *ᵥ ∑ i, ζ i • shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁) ⬝ᵥ
          (-(Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ
            (G *ᵥ ∑ i, ζ i • shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)) := by
      have hpsd := h.posSemidef_neg_symmPart.dotProduct_mulVec_nonneg
        (G *ᵥ ∑ i, ζ i • shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)
      rwa [star_trivial] at hpsd
    exact mul_nonneg (inv_nonneg.mpr hα_pos.le) hnonneg

/-- Nonpositivity `dispersionForm (dispersionMatrix D G h₁ h₁s) ζ ≤ 0` (line 122). -/
theorem dispersionForm_dispersionMatrix_nonpos [Fintype κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (ζ : κ → ℝ) :
    dispersionForm (dispersionMatrix D G h₁ h₁s) ζ ≤ 0 := by
  have hpsd := posSemidef_neg_dispersionMatrix h hG D hcomm
  have hnonneg : 0 ≤ ζ ⬝ᵥ ((-dispersionMatrix D G h₁ h₁s) *ᵥ ζ) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg ζ
  simpa [dispersionForm_def, Matrix.neg_mulVec, dotProduct_neg] using hnonneg

/-- **Factorization of `M` through `U`**: whenever `P *ᵥ h₁ = α • h₁s` (`α ≠ 0`) and
`P D_i = D_i^T P`, `dispersionMatrix D G h₁ h₁s = (2 * α)⁻¹ • (Uᵀ * (P * G + Gᵀ * P) * U)`. -/
theorem dispersionMatrix_eq_smul_transpose_shiftedVelocity_mul
    {p : ν → ℝ} {h₁ h₁s : ν → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hPh₁ : Matrix.diagonal p *ᵥ h₁ = α • h₁s)
    (G : Matrix ν ν ℝ) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    let P := Matrix.diagonal p
    let U := shiftedVelocityMatrix D h₁ h₁s
    dispersionMatrix D G h₁ h₁s = (2 * α)⁻¹ • (Uᵀ * (P * G + Gᵀ * P) * U) := by
  intro P U
  let Ψ := shiftedTransportMatrix D h₁ h₁s
  have hbil : ∀ i j : κ,
      ((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s =
        α⁻¹ * ((Ψ i *ᵥ h₁) ⬝ᵥ (P *ᵥ (G *ᵥ (Ψ j *ᵥ h₁)))) := fun i j ↦ by
    calc ((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s
        = (Ψ i *ᵥ (G *ᵥ (Ψ j *ᵥ h₁))) ⬝ᵥ h₁s := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (G *ᵥ (Ψ j *ᵥ h₁)) ⬝ᵥ ((Ψ i)ᵀ *ᵥ h₁s) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = (G *ᵥ (Ψ j *ᵥ h₁)) ⬝ᵥ (α⁻¹ • (P *ᵥ (Ψ i *ᵥ h₁))) := by
            rw [transpose_shiftedTransportMatrix_mulVec_leftNullvec_of_scaling hα hPh₁ hcomm i]
      _ = α⁻¹ * ((Ψ i *ᵥ h₁) ⬝ᵥ (P *ᵥ (G *ᵥ (Ψ j *ᵥ h₁)))) := by
            have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
            rw [dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              hP_sym, dotProduct_comm]
  ext i j
  rw [dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct, hbil i j, hbil j i]
  have hRHS : ((Uᵀ * (P * G + Gᵀ * P) * U) i j) =
      (Ψ i *ᵥ h₁) ⬝ᵥ (P *ᵥ (G *ᵥ (Ψ j *ᵥ h₁))) +
        (Ψ j *ᵥ h₁) ⬝ᵥ (P *ᵥ (G *ᵥ (Ψ i *ᵥ h₁))) := by
    have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
    have hUi : (fun r ↦ U r i) = Ψ i *ᵥ h₁ := by
      ext r; rfl
    have hUj : (fun r ↦ U r j) = Ψ j *ᵥ h₁ := by
      ext r; rfl
    have hmul : (Uᵀ * (P * G + Gᵀ * P) * U) i j =
        (fun r ↦ U r i) ⬝ᵥ ((P * G + Gᵀ * P) *ᵥ (fun r ↦ U r j)) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hUi, hUj, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hP_sym, dotProduct_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, hRHS]
  field_simp [hα]

variable [Fintype κ]

/-- Kernel identification `ker(M) = ker(U)`: for a weighted-dissipative system satisfying strict
dissipativity `ker(P * A + Aᵀ * P) ≤ ker(A)` and `P D_i = D_i^T P`, a direction `ζ` lies in
`ker(M)` if and only if the combined shifted velocity `∑ i, ζ_i (Ψ_i h₁)` vanishes. -/
theorem ker_mulVecLin_dispersionMatrix_eq {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : ν → ℝ, (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    LinearMap.ker (dispersionMatrix D G h₁ h₁s).mulVecLin =
      LinearMap.ker (shiftedVelocityMatrix D h₁ h₁s).mulVecLin := by
  set M := dispersionMatrix D G h₁ h₁s
  set U := shiftedVelocityMatrix D h₁ h₁s
  set P := Matrix.diagonal p
  set S := -(P * A + Aᵀ * P)
  have hpsd : (-M).PosSemidef := posSemidef_neg_dispersionMatrix h hG D hcomm
  ext ζ
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  constructor
  · intro hMζ
    have hMζ' : M *ᵥ ζ = 0 := hMζ
    have hform0 : dispersionForm M ζ = 0 := by
      simp [dispersionForm_def, hMζ']
    have hq := h.dispersionForm_eq_neg_symmPart hG D hcomm ζ
    dsimp only at hq
    rw [hform0, ← shiftedVelocityMatrix_mulVec] at hq
    have h2α_ne : -(2 * (h₁ ⬝ᵥ (P *ᵥ h₁)))⁻¹ ≠ 0 := by
      have h2α : 2 * (h₁ ⬝ᵥ (P *ᵥ h₁)) ≠ 0 := by linarith [h.weightNorm_pos]
      exact neg_ne_zero.mpr (inv_ne_zero h2α)
    have hdot0 : (G *ᵥ (U *ᵥ ζ)) ⬝ᵥ (S *ᵥ (G *ᵥ (U *ᵥ ζ))) = 0 :=
      (mul_eq_zero.mp hq.symm).resolve_left h2α_ne
    have hSG : S *ᵥ (G *ᵥ (U *ᵥ ζ)) = 0 := by
      rw [← h.posSemidef_neg_symmPart.dotProduct_mulVec_zero_iff, star_trivial]
      exact hdot0
    have hAG : A *ᵥ (G *ᵥ (U *ᵥ ζ)) = 0 := by
      apply hstrict
      dsimp only [S, P] at hSG
      rwa [Matrix.neg_mulVec, neg_eq_zero] at hSG
    have horth : (U *ᵥ ζ) ⬝ᵥ h₁s = 0 := by
      rw [shiftedVelocityMatrix_mulVec, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul,
        shiftedTransportMatrix_mulVec_dotProduct D h.toBiorthogonalNullPair.dotProduct_eq_one i,
        mul_zero]
    rw [hG.mulVec_eq horth] at hAG
    exact hAG
  · intro hUζ
    have hy0 : ∑ i : κ, ζ i • (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁) = 0 := by
      rwa [← shiftedVelocityMatrix_mulVec]
    have hform0 : dispersionForm M ζ = 0 := by
      have hq := h.dispersionForm_eq_neg_symmPart hG D hcomm ζ
      dsimp only at hq
      rw [hq, hy0, Matrix.mulVec_zero, zero_dotProduct, mul_zero]
    have hnegM : (-M) *ᵥ ζ = 0 := by
      rw [← hpsd.dotProduct_mulVec_zero_iff]
      simpa [star_trivial, dispersionForm_def, Matrix.neg_mulVec, dotProduct_neg] using hform0
    simpa [Matrix.neg_mulVec] using hnegM

/-- **Exact rank identification**: `rank(M) = rank(U)` for every strictly weighted-dissipative
system with `P D_i = D_i^T P`. -/
theorem rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix
    {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : ν → ℝ, (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (dispersionMatrix D G h₁ h₁s).rank = (shiftedVelocityMatrix D h₁ h₁s).rank := by
  let M := dispersionMatrix D G h₁ h₁s
  let U := shiftedVelocityMatrix D h₁ h₁s
  have hM_rn := M.mulVecLin.finrank_range_add_finrank_ker
  have hU_rn := U.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi ℝ] at hM_rn hU_rn
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker U.mulVecLin :=
    ker_mulVecLin_dispersionMatrix_eq h hstrict hG D hcomm
  rw [hker] at hM_rn
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) =
    Module.finrank ℝ (LinearMap.range U.mulVecLin)
  omega

/-- **Universal upper bound on `rank(U)`**: because every column `Ψ_j h₁` lies in `(h₁*)⊥`,
`rank(U) ≤ min(n - 1, K)` for every `n` and `K`. -/
theorem rank_shiftedVelocityMatrix_le_min {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (D : κ → Matrix ν ν ℝ) :
    (shiftedVelocityMatrix D h₁ h₁s).rank ≤ min (Fintype.card ν - 1) (Fintype.card κ) := by
  let U := shiftedVelocityMatrix D h₁ h₁s
  refine le_min ?_ ?_
  · let dotLin : (ν → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y ⬝ᵥ h₁s
        map_add' := fun x y ↦ add_dotProduct x y h₁s
        map_smul' := fun c x ↦ smul_dotProduct c x h₁s }
    have hrange_le : LinearMap.range U.mulVecLin ≤ LinearMap.ker dotLin := by
      rintro y ⟨ζ, rfl⟩
      rw [LinearMap.mem_ker]
      change (U *ᵥ ζ) ⬝ᵥ h₁s = 0
      rw [shiftedVelocityMatrix_mulVec, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul,
        shiftedTransportMatrix_mulVec_dotProduct D hpair.dotProduct_eq_one j, mul_zero]
    have hsurj : LinearMap.range dotLin = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • h₁, ?_⟩
      change (r • h₁) ⬝ᵥ h₁s = r
      simp [smul_dotProduct, smul_eq_mul, hpair.dotProduct_eq_one]
    have hdot_rn := dotLin.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi ℝ] at hdot_rn
    have hmono := Submodule.finrank_mono hrange_le
    change Module.finrank ℝ (LinearMap.range U.mulVecLin) ≤ Fintype.card ν - 1
    omega
  · simpa [Matrix.rank, Module.finrank_pi ℝ] using U.mulVecLin.finrank_range_le

/-- **Universal upper bound on `rank(M)` via scaling**: whenever `(h₁, h₁s)` is a biorthogonal null
pair, `diagonal p *ᵥ h₁ = α • h₁s` with `α ≠ 0`, and `P D_i = D_i^T P`, `rank(M) ≤ min(n - 1, K)`.
-/
theorem rank_dispersionMatrix_le_min_of_scaling {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    {α : ℝ} (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hα : α ≠ 0)
    (hPh₁ : Matrix.diagonal p *ᵥ h₁ = α • h₁s) (G : Matrix ν ν ℝ) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (dispersionMatrix D G h₁ h₁s).rank ≤ min (Fintype.card ν - 1) (Fintype.card κ) := by
  set P := Matrix.diagonal p
  set U := shiftedVelocityMatrix D h₁ h₁s
  rw [dispersionMatrix_eq_smul_transpose_shiftedVelocity_mul hα hPh₁ G D hcomm]
  have hrk_smul : ((2 * α)⁻¹ • (Uᵀ * (P * G + Gᵀ * P) * U)).rank ≤
      (Uᵀ * (P * G + Gᵀ * P) * U).rank := by
    refine Submodule.finrank_mono ?_
    rintro y ⟨ζ, rfl⟩
    refine ⟨(2 * α)⁻¹ • ζ, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  have hrk_U : (Uᵀ * (P * G + Gᵀ * P) * U).rank ≤ U.rank :=
    Matrix.rank_mul_le_right _ _
  exact hrk_smul.trans (hrk_U.trans (rank_shiftedVelocityMatrix_le_min hpair D))

/-- **Universal upper bound on `rank(M)`**: for every weighted-dissipative system with
`P D_i = D_i^T P`, `rank(M) ≤ min(n - 1, K)`. -/
theorem rank_dispersionMatrix_le_min {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (dispersionMatrix D G h₁ h₁s).rank ≤ min (Fintype.card ν - 1) (Fintype.card κ) :=
  rank_dispersionMatrix_le_min_of_scaling h.toBiorthogonalNullPair h.weightNorm_pos.ne'
    (h.diagonal_mulVec_rightNullvec_eq hG) G D hcomm

/-- **Exact rank equality (`Hypothesis 2` for arbitrary `n, K`)**: for any weighted-dissipative
system satisfying strict dissipativity `ker(P * A + Aᵀ * P) ≤ ker(A)` and `P D_i = D_i^T P`,
whenever the shifted transport velocities `{Ψ_i h₁}` achieve full rank `min(n - 1, K)`,
`rank(M) = min(n - 1, K)`. -/
theorem rank_dispersionMatrix_eq_min {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : ν → ℝ, (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    (dispersionMatrix D G h₁ h₁s).rank = min (Fintype.card ν - 1) (Fintype.card κ) := by
  rw [rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix h hstrict hG D hcomm, hfull]

/-- **Piecewise rank formula (Theorem 1 and Hypothesis 2, lines 143 and 151 of
`arXiv:2110.05082v1`)**: for any `n = Fintype.card ν ≥ 2` and `K = Fintype.card κ ≥ 2` under
weighted dissipativity, strict dissipativity on `range(A)`, `P D_i = D_i^T P`, and non-degeneracy
of `{Ψ_i h₁}`, `rank(M) = n - 1` if `n ≤ K` and `rank(M) = K` otherwise. -/
theorem rank_dispersionMatrix_piecewise {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : ν → ℝ, (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    let n := Fintype.card ν
    let K := Fintype.card κ
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K := by
  intro n K
  rw [rank_dispersionMatrix_eq_min h hstrict hG D hcomm hfull]
  change min (n - 1) K = if n ≤ K then n - 1 else K
  split_ifs with hle <;> omega

/-- **Theorem 1 (lines 138–146 of `arXiv:2110.05082v1`)**: specialization of the piecewise rank
formula to `n ∈ {2, 3, 4, 5}` and `K ∈ {2, 3, 4, 5}` for arbitrary weighted-dissipative systems
(including non-reversible mass-transfer matrices with complex eigenvalues). -/
theorem theorem_one_th_main {n K : ℕ}
    (_hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) (_hK : K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5)
    {A G : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {h₁ h₁s : Fin n → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : Fin n → ℝ,
      (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i : Fin K, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) K) :
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K := by
  have hfull' : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card (Fin n) - 1) (Fintype.card (Fin K)) := by
    simpa [Fintype.card_fin] using hfull
  simpa [Fintype.card_fin] using rank_dispersionMatrix_piecewise h hstrict hG D hcomm hfull'

/-- **`[b2]` rank dichotomy for `K = 2` spatial variables (lines 128–130 of
`arXiv:2110.05082v1`)**: for `K = 2`, `rank(M) = 1` when `n = 2` and `rank(M) = 2` when
`n ≥ 3`. -/
theorem rank_dispersionMatrix_fin_two_spatial {n : ℕ}
    {A G : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {h₁ h₁s : Fin n → ℝ}
    (h : IsWeightedDissipativeSystem A p h₁ h₁s)
    (hstrict : ∀ x : Fin n → ℝ,
      (Matrix.diagonal p * A + Aᵀ * Matrix.diagonal p) *ᵥ x = 0 → A *ᵥ x = 0)
    (hG : IsHyperplaneInverse A h₁s G) (D : Fin 2 → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i : Fin 2, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) 2) :
    (n = 2 → (dispersionMatrix D G h₁ h₁s).rank = 1) ∧
      (3 ≤ n → (dispersionMatrix D G h₁ h₁s).rank = 2) := by
  have hfull' : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card (Fin n) - 1) (Fintype.card (Fin 2)) := by
    simpa [Fintype.card_fin] using hfull
  have hrk := rank_dispersionMatrix_eq_min h hstrict hG D hcomm hfull'
  simp only [Fintype.card_fin] at hrk
  refine ⟨fun hn2 ↦ ?_, fun hn3 ↦ ?_⟩ <;> omega

end ParabolicityAndRank

section MetzlerSpecializations

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν]

/-- **Metzler parabolicity (line 122 of `arXiv:2110.05082v1`)**: for any Metzler reaction matrix
`A` with positive biorthogonal null pair `(h₁, h₁s)`, hyperplane pseudo-inverse `G`, and diagonal
transport matrices `D_i`, `(-dispersionMatrix D G h₁ h₁s).PosSemidef`. -/
theorem posSemidef_neg_dispersionMatrix_of_isMetzler [Finite κ] {A G : Matrix ν ν ℝ}
    {h₁ h₁s : ν → ℝ} (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ) (hD : ∀ i : κ, (D i).IsDiag) :
    (-dispersionMatrix D G h₁ h₁s).PosSemidef :=
  posSemidef_neg_dispersionMatrix
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s) hG D
    fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _

variable [Fintype κ]

/-- **Metzler universal rank upper bound**: for any Metzler matrix `A` with positive biorthogonal
null pair `(h₁, h₁s)`, hyperplane pseudo-inverse `G`, and diagonal transport matrices `D_i`,
`rank(M) ≤ min(n - 1, K)`. -/
theorem rank_dispersionMatrix_le_min_of_isMetzler {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ) (hD : ∀ i : κ, (D i).IsDiag) :
    (dispersionMatrix D G h₁ h₁s).rank ≤ min (Fintype.card ν - 1) (Fintype.card κ) :=
  rank_dispersionMatrix_le_min
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s) hG D
    fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _

/-- **Metzler exact rank equality (`Hypothesis 2`)**: for any Metzler matrix `A` with positive
biorthogonal null pair `(h₁, h₁s)`, hyperplane pseudo-inverse `G`, and diagonal transport
matrices `D_i` of full shifted-velocity rank, `rank(M) = min(n - 1, K)`. -/
theorem rank_dispersionMatrix_eq_min_of_isMetzler {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ) (hD : ∀ i : κ, (D i).IsDiag)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    (dispersionMatrix D G h₁ h₁s).rank = min (Fintype.card ν - 1) (Fintype.card κ) :=
  rank_dispersionMatrix_eq_min
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s)
    (ker_symmPart_le_ker_of_isMetzler hM hpair hh₁ hh₁s hG) hG D
    (fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _) hfull

/-- **Metzler piecewise rank formula (Theorem 1 and Hypothesis 2)**. -/
theorem rank_dispersionMatrix_piecewise_of_isMetzler {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : ν, 0 < h₁ r) (hh₁s : ∀ r : ν, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ) (hD : ∀ i : κ, (D i).IsDiag)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    let n := Fintype.card ν
    let K := Fintype.card κ
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K :=
  rank_dispersionMatrix_piecewise
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s)
    (ker_symmPart_le_ker_of_isMetzler hM hpair hh₁ hh₁s hG) hG D
    (fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _) hfull

/-- **Metzler Theorem 1 (lines 138–146 of `arXiv:2110.05082v1`)** for `n, K ∈ {2, 3, 4, 5}`. -/
theorem theorem_one_th_main_of_isMetzler {n K : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) (hK : K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5)
    {A G : Matrix (Fin n) (Fin n) ℝ} {h₁ h₁s : Fin n → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : Fin n, 0 < h₁ r) (hh₁s : ∀ r : Fin n, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i : Fin K, (D i).IsDiag)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) K) :
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K :=
  theorem_one_th_main hn hK
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s)
    (ker_symmPart_le_ker_of_isMetzler hM hpair hh₁ hh₁s hG) hG D
    (fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _) hfull

/-- **Metzler `[b2]` rank dichotomy for `K = 2` (lines 128–130 of `arXiv:2110.05082v1`)**. -/
theorem rank_dispersionMatrix_fin_two_spatial_of_isMetzler {n : ℕ}
    {A G : Matrix (Fin n) (Fin n) ℝ} {h₁ h₁s : Fin n → ℝ}
    (hM : A.IsMetzler) (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hh₁ : ∀ r : Fin n, 0 < h₁ r) (hh₁s : ∀ r : Fin n, 0 < h₁s r)
    (hG : IsHyperplaneInverse A h₁s G) (D : Fin 2 → Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i : Fin 2, (D i).IsDiag)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) 2) :
    (n = 2 → (dispersionMatrix D G h₁ h₁s).rank = 1) ∧
      (3 ≤ n → (dispersionMatrix D G h₁ h₁s).rank = 2) :=
  rank_dispersionMatrix_fin_two_spatial
    (isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s)
    (ker_symmPart_le_ker_of_isMetzler hM hpair hh₁ hh₁s hG) hG D
    (fun i ↦ diagonal_mul_eq_transpose_mul_diagonal_of_isDiag (hD i) _) hfull

end MetzlerSpecializations

end Papers.arxiv_2110_05082
