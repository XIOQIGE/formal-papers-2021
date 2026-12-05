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

public import Papers.arxiv_2110_05082.DispersionMatrix

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Parabolicity and Rank Formula for General Asymptotic Dispersion Matrices

Formalizes Section 1 (line 122) and Section 2 (lines 128–151, `` and Hypothesis 2)
of Krasikov and Nesterov (`arXiv:2110.05082v1`,
`210111_CMMF_LLNCS_eng_preprint.tex`) for general equation count
$n \ge 2$ and spatial dimension $K \ge 2$:

1. **Detailed-balance reaction systems and quadratic-form identity**: whenever $A$ admits a
   biorthogonal null pair $(h_1, h_1^*)$, a hyperplane pseudo-inverse $G$, and positive diagonal
   detailed-balance weights $p_r > 0$ such that $L = -\mathrm{diag}(p) A$ is positive
   semidefinite and $\mathrm{diag}(p) D_i = D_i^{\mathsf{T}} \mathrm{diag}(p)$ (automatic for
   diagonal transport matrices $D_i$), the dispersion quadratic form satisfies
   $\vartheta(\zeta) = \zeta \cdot (M \zeta) = -\alpha^{-1} (P y(\zeta)) \cdot (L^{\#} P y(\zeta))$
   where $y(\zeta) = \sum_i \zeta_i \Psi_i h_1$ and $\alpha = h_1 \cdot (P h_1) > 0$.
2. **Parabolicity (`line 122`) and exact rank theorem (``, `Hypothesis 2`, `[b2]`)**:
   proves $(-M).\mathrm{PosSemidef}$ ($\vartheta(\zeta) \le 0$ for all $\zeta$), identifies
   $\mathrm{rank}(M) = \mathrm{rank}(U)$ where $U$ has columns $\Psi_j h_1 \in (h_1^*)^\perp$,
   establishes the universal upper bound $\mathrm{rank}(M) \le \min(n - 1, K)$, and proves exact
   equality $\mathrm{rank}(M) = \min(n - 1, K)$ (equivalently $n - 1$ if $n \le K$ and $K$
   otherwise) under full rank of $U$, specializing to $K = 2$ (`[b2]`) and to
   $n, K \in \{2, 3, 4, 5\}$ (`Theorem 1`, ``).

## Main declarations

* `Papers.arxiv_2110_05082.IsDetailedBalanceSystem`,
  `Papers.arxiv_2110_05082.shiftedVelocityMatrix`,
  `Papers.arxiv_2110_05082.IsDetailedBalanceSystem.dispersionForm_eq_neg_drazinInverse`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix`.
* `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_le_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_piecewise`,
  `Papers.arxiv_2110_05082.theorem_one_th_main`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_fin_two_spatial`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex`
(`arXiv:2110.05082v1`):
* Section 1, line 122 (fixed negative sign of $\vartheta(\bar\zeta)$ / parabolicity of
  ``):
  `Papers.arxiv_2110_05082.IsDetailedBalanceSystem.dispersionForm_eq_neg_drazinInverse`,
  `Papers.arxiv_2110_05082.posSemidef_neg_dispersionMatrix`.
* Section 2, lines 128–130 (`[b2]` rank for $K = 2$):
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_fin_two_spatial`.
* Section 2, Theorem 1 `` (lines 138–146) and Hypothesis 2 (lines 150–151):
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_le_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_eq_min`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_piecewise`,
  `Papers.arxiv_2110_05082.theorem_one_th_main`.

## Formalization Notes

Theorem 1 (``, lines 138–146) and Hypothesis 2 (lines 150–151) state that
$\mathrm{rank}(M) = \min(n - 1, K)$ for all $n, K$ without explicitly requiring non-degeneracy of
the shifted transport velocities $\{\Psi_i h_1\}_{i=1}^K$ (see `RankRealizations.lean` and
`README.md#formalization-notes` for `errata_general_equalTransport_rank_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2110_05082

open Matrix

/-! ### 1. Detailed-balance reaction systems and quadratic-form identity -/

section DetailedBalance

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- A detailed-balance reaction system `(A, p, h₁, h₁s)`: `(h₁, h₁s)` is a biorthogonal null pair
of `A`, `p` has strictly positive weights `p r > 0`, and `-(diagonal p * A)` is positive
semidefinite. -/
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

/-- Positivity of the weighted right-nullvector norm `α = h₁ ⬝ᵥ (diagonal p *ᵥ h₁) > 0`. -/
theorem IsDetailedBalanceSystem.weightNorm_pos {A : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) :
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
    Matrix.diagonal p *ᵥ h₁ = (h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)) • h₁s := by
  set P := Matrix.diagonal p
  set L := -(P * A)
  have hLh₁ : L *ᵥ h₁ = 0 := by
    simp only [L, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      h.toBiorthogonalNullPair.mulVec_right, Matrix.mulVec_zero, neg_zero]
  have hAT : Aᵀ *ᵥ (P *ᵥ h₁) = 0 := by
    have hLsym : Lᵀ = L := h.posSemidef_neg_diagonal_mul.isHermitian.isSymm
    have hPA_T : (P * A)ᵀ = -L := by
      have hPA : P * A = -L := by simp only [L, neg_neg]
      rw [hPA, Matrix.transpose_neg, hLsym]
    have hP_sym : Pᵀ = P := Matrix.diagonal_transpose p
    calc Aᵀ *ᵥ (P *ᵥ h₁) = Aᵀ *ᵥ (Pᵀ *ᵥ h₁) := by rw [hP_sym]
      _ = (P * A)ᵀ *ᵥ h₁ := by rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
      _ = (-L) *ᵥ h₁ := by rw [hPA_T]
      _ = 0 := by simp only [Matrix.neg_mulVec, hLh₁, neg_zero]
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

/-- Symmetry relation `(Ψ_i)^T h₁* = α⁻¹ P (Ψ_i h₁)` when `P D_i = D_i^T P` (automatic for
diagonal transport matrices `D_i`). -/
theorem IsDetailedBalanceSystem.transpose_shiftedTransportMatrix_mulVec_leftNullvec
    {κ : Type*} {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {D : κ → Matrix ν ν ℝ}
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (i : κ) :
    let α := h₁ ⬝ᵥ (Matrix.diagonal p *ᵥ h₁)
    (shiftedTransportMatrix D h₁ h₁s i)ᵀ *ᵥ h₁s =
      α⁻¹ • (Matrix.diagonal p *ᵥ (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁)) := by
  intro α
  set P := Matrix.diagonal p
  have hα : α ≠ 0 := h.weightNorm_pos.ne'
  have hPh₁ : P *ᵥ h₁ = α • h₁s := h.diagonal_mulVec_rightNullvec_eq hG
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

/-- **Exact quadratic-form representation (`line 122` of `arXiv:2110.05082v1`)**: for any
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

/-! ### 2. Parabolicity and exact rank formula (``, Hypothesis 2, `[b2]`) -/

section ShiftedVelocityDef

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν]

/-- Matrix `U : Matrix ν κ ℝ` whose columns are the shifted transport velocity vectors
`Ψ_j h₁` (`j : κ`). -/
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

/-- **Parabolicity (`line 122` of `arXiv:2110.05082v1`)**: for every detailed-balance system with
`P D_i = D_i^T P`, the dispersion quadratic form `ϑ(ζ) = ζ · (M ζ)` is nonpositive for all `ζ`,
and `(-M).PosSemidef`. -/
theorem posSemidef_neg_dispersionMatrix [Finite κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (-dispersionMatrix D G h₁ h₁s).PosSemidef := by
  let _ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ζ ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_dispersionMatrix]
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    have hform := h.dispersionForm_eq_neg_drazinInverse hG D hcomm ζ
    dsimp only at hform
    rw [← dispersionForm_def, hform, neg_mul, neg_neg]
    exact mul_nonneg (inv_nonneg.mpr h.weightNorm_pos.le)
      (h.posSemidef_neg_diagonal_mul.dotProduct_drazinInverse_mulVec_nonneg _)

/-- Nonpositivity `dispersionForm (dispersionMatrix D G h₁ h₁s) ζ ≤ 0` (`line 122`). -/
theorem dispersionForm_dispersionMatrix_nonpos [Fintype κ] {A G : Matrix ν ν ℝ} {p : ν → ℝ}
    {h₁ h₁s : ν → ℝ} (h : IsDetailedBalanceSystem A p h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) (ζ : κ → ℝ) :
    dispersionForm (dispersionMatrix D G h₁ h₁s) ζ ≤ 0 := by
  have hpsd := posSemidef_neg_dispersionMatrix h hG D hcomm
  have hnonneg : 0 ≤ ζ ⬝ᵥ ((-dispersionMatrix D G h₁ h₁s) *ᵥ ζ) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg ζ
  simpa [dispersionForm_def, Matrix.neg_mulVec, dotProduct_neg] using hnonneg

variable [Fintype κ]

/-- Kernel identification `ker(M) = ker(U)`: a direction `ζ` lies in `ker(M)` if and only if the
combined shifted velocity `∑ i, ζ_i (Ψ_i h₁)` vanishes. -/
theorem ker_mulVecLin_dispersionMatrix_eq {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    LinearMap.ker (dispersionMatrix D G h₁ h₁s).mulVecLin =
      LinearMap.ker (shiftedVelocityMatrix D h₁ h₁s).mulVecLin := by
  set M := dispersionMatrix D G h₁ h₁s
  set U := shiftedVelocityMatrix D h₁ h₁s
  set P := Matrix.diagonal p
  set L := -(P * A)
  have hpsd : (-M).PosSemidef := posSemidef_neg_dispersionMatrix h hG D hcomm
  ext ζ
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  constructor
  · intro hMζ
    have hMζ' : M *ᵥ ζ = 0 := hMζ
    have hform0 : dispersionForm M ζ = 0 := by
      simp [dispersionForm_def, hMζ']
    have hq := h.dispersionForm_eq_neg_drazinInverse hG D hcomm ζ
    dsimp only at hq
    rw [hform0, ← shiftedVelocityMatrix_mulVec] at hq
    have hα_ne : -(h₁ ⬝ᵥ (P *ᵥ h₁))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero h.weightNorm_pos.ne')
    have hdot0 : (P *ᵥ (U *ᵥ ζ)) ⬝ᵥ (drazinInverse L *ᵥ (P *ᵥ (U *ᵥ ζ))) = 0 :=
      (mul_eq_zero.mp hq.symm).resolve_left hα_ne
    have horth : (U *ᵥ ζ) ⬝ᵥ h₁s = 0 := by
      rw [shiftedVelocityMatrix_mulVec, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul,
        shiftedTransportMatrix_mulVec_dotProduct D h.toBiorthogonalNullPair.dotProduct_eq_one i,
        mul_zero]
    have hmem_range : P *ᵥ (U *ᵥ ζ) ∈ Set.range L.mulVec := by
      refine ⟨-(G *ᵥ (U *ᵥ ζ)), ?_⟩
      simp only [L, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, ← Matrix.mulVec_mulVec,
        hG.mulVec_eq horth]
    have hPy0 : P *ᵥ (U *ᵥ ζ) = 0 := by
      by_contra hPy_ne
      have hpos := h.posSemidef_neg_diagonal_mul.dotProduct_drazinInverse_mulVec_pos_of_mem_range
        hmem_range hPy_ne
      exact hpos.ne' hdot0
    ext r
    have hr_apply : (P *ᵥ (U *ᵥ ζ)) r = 0 := congrFun hPy0 r
    have hr : p r * (U *ᵥ ζ) r = 0 := by
      simpa only [P, Matrix.mulVec, Matrix.diagonal_apply, dotProduct, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hr_apply
    exact (mul_eq_zero.mp hr).resolve_left (h.weight_pos r).ne'
  · intro hUζ
    have hy0 : ∑ i : κ, ζ i • (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁) = 0 := by
      rwa [← shiftedVelocityMatrix_mulVec]
    have hform0 : dispersionForm M ζ = 0 := by
      have hq := h.dispersionForm_eq_neg_drazinInverse hG D hcomm ζ
      dsimp only at hq
      rw [hq, hy0, Matrix.mulVec_zero, zero_dotProduct, mul_zero]
    have hnegM : (-M) *ᵥ ζ = 0 := by
      rw [← hpsd.dotProduct_mulVec_zero_iff]
      simpa [star_trivial, dispersionForm_def, Matrix.neg_mulVec, dotProduct_neg] using hform0
    simpa [Matrix.neg_mulVec] using hnegM

/-- **Exact rank identification**: `rank(M) = rank(U)` for every detailed-balance system with
`P D_i = D_i^T P`. -/
theorem rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix
    {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (dispersionMatrix D G h₁ h₁s).rank = (shiftedVelocityMatrix D h₁ h₁s).rank := by
  let M := dispersionMatrix D G h₁ h₁s
  let U := shiftedVelocityMatrix D h₁ h₁s
  have hM_rn := M.mulVecLin.finrank_range_add_finrank_ker
  have hU_rn := U.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi ℝ] at hM_rn hU_rn
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker U.mulVecLin :=
    ker_mulVecLin_dispersionMatrix_eq h hG D hcomm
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

/-- **Universal upper bound on `rank(M)`**: for every detailed-balance system with
`P D_i = D_i^T P`, `rank(M) ≤ min(n - 1, K)`. -/
theorem rank_dispersionMatrix_le_min {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p) :
    (dispersionMatrix D G h₁ h₁s).rank ≤ min (Fintype.card ν - 1) (Fintype.card κ) := by
  rw [rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix h hG D hcomm]
  exact rank_shiftedVelocityMatrix_le_min h.toBiorthogonalNullPair D

/-- **Exact rank equality (`Hypothesis 2` for arbitrary `n, K`)**: whenever the shifted transport
velocities `{Ψ_i h₁}` achieve full rank `min(n - 1, K)`, `rank(M) = min(n - 1, K)`. -/
theorem rank_dispersionMatrix_eq_min {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    (dispersionMatrix D G h₁ h₁s).rank = min (Fintype.card ν - 1) (Fintype.card κ) := by
  rw [rank_dispersionMatrix_eq_rank_shiftedVelocityMatrix h hG D hcomm, hfull]

/-- **Piecewise rank formula (`` and `Hypothesis 2`, lines 143 and 151 of
`arXiv:2110.05082v1`)**: for any `n = Fintype.card ν ≥ 2` and `K = Fintype.card κ ≥ 2` under
non-degeneracy of `{Ψ_i h₁}`, `rank(M) = n - 1` if `n ≤ K` and `rank(M) = K` otherwise. -/
theorem rank_dispersionMatrix_piecewise {A G : Matrix ν ν ℝ} {p : ν → ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ)
    (hcomm : ∀ i : κ, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card ν - 1) (Fintype.card κ)) :
    let n := Fintype.card ν
    let K := Fintype.card κ
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K := by
  intro n K
  rw [rank_dispersionMatrix_eq_min h hG D hcomm hfull]
  change min (n - 1) K = if n ≤ K then n - 1 else K
  split_ifs with hle <;> omega

/-- **Theorem 1 (``, lines 138–146 of `arXiv:2110.05082v1`)**: specialization of
the piecewise rank formula to `n ∈ {2, 3, 4, 5}` and `K ∈ {2, 3, 4, 5}`. -/
theorem theorem_one_th_main {n K : ℕ}
    (_hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) (_hK : K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5)
    {A G : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {h₁ h₁s : Fin n → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i : Fin K, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) K) :
    (dispersionMatrix D G h₁ h₁s).rank = if n ≤ K then n - 1 else K := by
  have hfull' : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card (Fin n) - 1) (Fintype.card (Fin K)) := by
    simpa [Fintype.card_fin] using hfull
  simpa [Fintype.card_fin] using rank_dispersionMatrix_piecewise h hG D hcomm hfull'

/-- **`[b2]` rank dichotomy for `K = 2` spatial variables (`lines 128–130` of
`arXiv:2110.05082v1`)**: for `K = 2`, `rank(M) = 1` when `n = 2` and `rank(M) = 2` when
`n ≥ 3`. -/
theorem rank_dispersionMatrix_fin_two_spatial {n : ℕ}
    {A G : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ} {h₁ h₁s : Fin n → ℝ}
    (h : IsDetailedBalanceSystem A p h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : Fin 2 → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i : Fin 2, Matrix.diagonal p * D i = (D i)ᵀ * Matrix.diagonal p)
    (hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (n - 1) 2) :
    (n = 2 → (dispersionMatrix D G h₁ h₁s).rank = 1) ∧
      (3 ≤ n → (dispersionMatrix D G h₁ h₁s).rank = 2) := by
  have hfull' : (shiftedVelocityMatrix D h₁ h₁s).rank =
      min (Fintype.card (Fin n) - 1) (Fintype.card (Fin 2)) := by
    simpa [Fintype.card_fin] using hfull
  have hrk := rank_dispersionMatrix_eq_min h hG D hcomm hfull'
  simp only [Fintype.card_fin] at hrk
  refine ⟨fun hn2 ↦ ?_, fun hn3 ↦ ?_⟩ <;> omega

end ParabolicityAndRank

end Papers.arxiv_2110_05082
