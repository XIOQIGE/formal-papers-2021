module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Accelerated

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Numerical Examples for Accelerated Fixed-Point Iteration (`arXiv:2110.11706v1`, Section 4.2)

Formalizes Section 4.2 (`Example 1`, lines 1137–1180, and `Example 2`, lines 1185–1207) of
`CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706v1`,
2021-10-22) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Direct-sum utilities (`twoBlockDiag`)**: Algebra, `PosSemidef`/`PosDef`, `dareOp`,
   `closedLoop`, `dareIter`, `minimalDareSol`, `spectrum`, and `spectralRadius` decompositions.
2. **Example 1 (`lines 1137–1180`)**: Block-1 properties (`ex1_block1_properties`,
   `ex1_block1_minimalDareSol`), `5 × 5` direct-sum convergence (`ex1_directSum_convergence`),
   unitary PD blocks (`ex1_unitary_blocks_posDef`), and concrete witness (`ex1_concrete_witness`)
   for `g = 2, a = 4, c = 1, b = 1`, `ε ∈ {1/2, 1, 3/2}`, `r ∈ {2, 3}`.
3. **Example 2 (`lines 1185–1207`)**: `7 × 7` matrices `ex2A`, `ex2G`, `ex2H` with
   `ex2G.PosSemidef`, `(-ex2H).PosDef`, `¬ ex2H.PosSemidef` (`ex2_coeff_properties`), and
   `spectralRadius ℂ ex2A = 1` (`ex2A_spectrum`).

## Main declarations

* `Papers.arxiv_2110_11706.twoBlockDiag` (`twoBlockDiag_def`, `twoBlockDiag_apply`)
* `Papers.arxiv_2110_11706.dareOp_twoBlockDiag`,
  `Papers.arxiv_2110_11706.closedLoop_twoBlockDiag`,
  `Papers.arxiv_2110_11706.dareIter_twoBlockDiag`,
  `Papers.arxiv_2110_11706.minimalDareSol_twoBlockDiag`,
  `Papers.arxiv_2110_11706.spectralRadius_twoBlockDiag`
* `Papers.arxiv_2110_11706.ex1A₁` (`ex1A₁_def`), `Papers.arxiv_2110_11706.ex1G₁`
  (`ex1G₁_def`), `Papers.arxiv_2110_11706.ex1H₁` (`ex1H₁_def`)
* `Papers.arxiv_2110_11706.ex1_block1_properties`,
  `Papers.arxiv_2110_11706.ex1_directSum_convergence`,
  `Papers.arxiv_2110_11706.ex1_unitary_blocks_posDef`,
  `Papers.arxiv_2110_11706.ex1_concrete_witness`
* `Papers.arxiv_2110_11706.ex2A` (`ex2A_def`), `Papers.arxiv_2110_11706.ex2G`
  (`ex2G_def`), `Papers.arxiv_2110_11706.ex2H` (`ex2H_def`),
  `Papers.arxiv_2110_11706.ex2_coeff_properties`, `Papers.arxiv_2110_11706.ex2A_spectrum`
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Direct-Sum Block Utilities (`twoBlockDiag`) -/

section TwoBlockDiag

/-- Block-diagonal direct sum `M₁ ⊕ M₂` on `Fin (m + k)` formed by reindexing
`Matrix.fromBlocks M₁ 0 0 M₂` along `finSumFinEquiv`. -/
def twoBlockDiag {m k : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℂ) (M₂ : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)

/-- Definitional formula for `twoBlockDiag`. -/
theorem twoBlockDiag_def {m k : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℂ)
    (M₂ : Matrix (Fin k) (Fin k) ℂ) :
    twoBlockDiag M₁ M₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂) := by rfl

/-- Entrywise evaluation of `twoBlockDiag`. -/
@[simp, grind =]
lemma twoBlockDiag_apply {m k : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℂ)
    (M₂ : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (m + k)) :
    twoBlockDiag M₁ M₂ i j =
      Matrix.fromBlocks M₁ 0 0 M₂ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

/-- Zero block diagonal equals `0`. -/
@[simp]
theorem twoBlockDiag_zero (m k : ℕ) :
    twoBlockDiag (0 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  ext i j; simp [twoBlockDiag_apply, Matrix.fromBlocks_zero]

/-- Identity block diagonal equals `1`. -/
@[simp]
theorem twoBlockDiag_one (m k : ℕ) :
    twoBlockDiag (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext i j; simp [twoBlockDiag_apply, Matrix.fromBlocks_one, Matrix.one_apply]

/-- Addition distributes over `twoBlockDiag`. -/
theorem twoBlockDiag_add {m k : ℕ} (A₁ B₁ : Matrix (Fin m) (Fin m) ℂ)
    (A₂ B₂ : Matrix (Fin k) (Fin k) ℂ) :
    twoBlockDiag A₁ A₂ + twoBlockDiag B₁ B₂ = twoBlockDiag (A₁ + B₁) (A₂ + B₂) := by
  ext i j
  rw [Matrix.add_apply, twoBlockDiag_apply, twoBlockDiag_apply, twoBlockDiag_apply,
    ← Matrix.add_apply, Matrix.fromBlocks_add, add_zero, add_zero]

/-- Matrix multiplication distributes over `twoBlockDiag`. -/
theorem twoBlockDiag_mul {m k : ℕ} (A₁ B₁ : Matrix (Fin m) (Fin m) ℂ)
    (A₂ B₂ : Matrix (Fin k) (Fin k) ℂ) :
    twoBlockDiag A₁ A₂ * twoBlockDiag B₁ B₂ = twoBlockDiag (A₁ * B₁) (A₂ * B₂) := by
  rw [twoBlockDiag_def, twoBlockDiag_def, twoBlockDiag_def,
    ← reindex_mul_eq finSumFinEquiv, Matrix.fromBlocks_multiply]
  simp

/-- Conjugate transpose distributes over `twoBlockDiag`. -/
theorem twoBlockDiag_conjTranspose {m k : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℂ)
    (M₂ : Matrix (Fin k) (Fin k) ℂ) :
    (twoBlockDiag M₁ M₂)ᴴ = twoBlockDiag M₁ᴴ M₂ᴴ := by
  rw [twoBlockDiag_def, twoBlockDiag_def, Matrix.conjTranspose_reindex,
    Matrix.fromBlocks_conjTranspose]
  simp only [conjTranspose_zero]

/-- Inverse of an invertible block-diagonal matrix `twoBlockDiag M₁ M₂`. -/
theorem twoBlockDiag_inv_of_isUnit {m k : ℕ} {M₁ : Matrix (Fin m) (Fin m) ℂ}
    {M₂ : Matrix (Fin k) (Fin k) ℂ} (h₁ : IsUnit M₁) (h₂ : IsUnit M₂) :
    (twoBlockDiag M₁ M₂)⁻¹ = twoBlockDiag M₁⁻¹ M₂⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [twoBlockDiag_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₁),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₂), twoBlockDiag_one]

/-- `twoBlockDiag M₁ M₂` is Hermitian iff both `M₁` and `M₂` are Hermitian. -/
theorem isHermitian_twoBlockDiag_iff {m k : ℕ} (M₁ : Matrix (Fin m) (Fin m) ℂ)
    (M₂ : Matrix (Fin k) (Fin k) ℂ) :
    (twoBlockDiag M₁ M₂).IsHermitian ↔ M₁.IsHermitian ∧ M₂.IsHermitian := by
  refine ⟨fun h ↦ ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, Matrix.IsHermitian.ext fun i j ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [Matrix.IsHermitian, twoBlockDiag_conjTranspose, h₁.eq, h₂.eq]⟩
  · simpa [conjTranspose_apply] using
      congrFun₂ h.eq (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  · simpa [conjTranspose_apply] using
      congrFun₂ h.eq (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))

private lemma dotProduct_twoBlockDiag_mulVec {m k : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) ℂ) (M₂ : Matrix (Fin k) (Fin k) ℂ) (v : Fin (m + k) → ℂ) :
    star v ⬝ᵥ (twoBlockDiag M₁ M₂ *ᵥ v) =
      star (fun i ↦ v (finSumFinEquiv (Sum.inl i))) ⬝ᵥ
          (M₁ *ᵥ fun i ↦ v (finSumFinEquiv (Sum.inl i))) +
        star (fun j ↦ v (finSumFinEquiv (Sum.inr j))) ⬝ᵥ
          (M₂ *ᵥ fun j ↦ v (finSumFinEquiv (Sum.inr j))) := by
  rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [twoBlockDiag_apply]

private lemma dotProduct_twoBlockDiag_elim {m k : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) ℂ) (M₂ : Matrix (Fin k) (Fin k) ℂ)
    (u : Fin m → ℂ) (v : Fin k → ℂ) :
    star (Sum.elim u v ∘ finSumFinEquiv.symm) ⬝ᵥ
        (twoBlockDiag M₁ M₂ *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm)) =
      star u ⬝ᵥ (M₁ *ᵥ u) + star v ⬝ᵥ (M₂ *ᵥ v) := by
  rw [dotProduct_twoBlockDiag_mulVec]; simp

/-- `twoBlockDiag M₁ M₂` is positive semidefinite iff both `M₁` and `M₂` are positive
semidefinite. -/
theorem posSemidef_twoBlockDiag_iff {m k : ℕ} {M₁ : Matrix (Fin m) (Fin m) ℂ}
    {M₂ : Matrix (Fin k) (Fin k) ℂ} :
    (twoBlockDiag M₁ M₂).PosSemidef ↔ M₁.PosSemidef ∧ M₂.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_twoBlockDiag_iff,
    Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hq⟩ ↦ ⟨⟨h₁, fun v₁ ↦ ?_⟩, ⟨h₂, fun v₂ ↦ ?_⟩⟩,
    fun ⟨⟨h₁, hq₁⟩, ⟨h₂, hq₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, fun v ↦ ?_⟩⟩
  · simpa [dotProduct_twoBlockDiag_elim] using hq (Sum.elim v₁ 0 ∘ finSumFinEquiv.symm)
  · simpa [dotProduct_twoBlockDiag_elim] using hq (Sum.elim 0 v₂ ∘ finSumFinEquiv.symm)
  · rw [dotProduct_twoBlockDiag_mulVec]; exact add_nonneg (hq₁ _) (hq₂ _)

/-- `twoBlockDiag M₁ M₂` is positive definite iff both `M₁` and `M₂` are positive definite. -/
theorem posDef_twoBlockDiag_iff {m k : ℕ} {M₁ : Matrix (Fin m) (Fin m) ℂ}
    {M₂ : Matrix (Fin k) (Fin k) ℂ} :
    (twoBlockDiag M₁ M₂).PosDef ↔ M₁.PosDef ∧ M₂.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_twoBlockDiag_iff,
    Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hq⟩ ↦ ⟨⟨h₁, fun v₁ hv₁ ↦ ?_⟩, ⟨h₂, fun v₂ hv₂ ↦ ?_⟩⟩,
    fun ⟨⟨h₁, hq₁⟩, ⟨h₂, hq₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, fun v hv ↦ ?_⟩⟩
  · simpa [dotProduct_twoBlockDiag_elim] using
      hq (x := Sum.elim v₁ 0 ∘ finSumFinEquiv.symm) fun h ↦ hv₁ <| funext fun i ↦ by
        simpa using congrFun h (finSumFinEquiv (Sum.inl i))
  · simpa [dotProduct_twoBlockDiag_elim] using
      hq (x := Sum.elim 0 v₂ ∘ finSumFinEquiv.symm) fun h ↦ hv₂ <| funext fun j ↦ by
        simpa using congrFun h (finSumFinEquiv (Sum.inr j))
  · by_cases hv₁ : (fun i ↦ v (finSumFinEquiv (Sum.inl i))) = 0
    · rw [dotProduct_twoBlockDiag_mulVec, hv₁, star_zero, zero_dotProduct, zero_add]
      exact hq₂ fun hv₂ ↦ hv <| funext fun a ↦ by
        rcases finSumFinEquiv.surjective a with ⟨i | j, rfl⟩
        exacts [congrFun hv₁ i, congrFun hv₂ j]
    · rw [dotProduct_twoBlockDiag_mulVec]
      by_cases hv₂ : (fun j ↦ v (finSumFinEquiv (Sum.inr j))) = 0
      · rw [hv₂, mulVec_zero, dotProduct_zero, add_zero]; exact hq₁ hv₁
      · exact add_pos (hq₁ hv₁) (hq₂ hv₂)

/-- `dareOp` distributes over `twoBlockDiag` when both block denominators are invertible. -/
theorem dareOp_twoBlockDiag {m k : ℕ}
    {A₁ G₁ H₁ X₁ : Matrix (Fin m) (Fin m) ℂ} {A₂ G₂ H₂ X₂ : Matrix (Fin k) (Fin k) ℂ}
    (hU₁ : IsUnit (1 + G₁ * X₁)) (hU₂ : IsUnit (1 + G₂ * X₂)) :
    dareOp (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂) (twoBlockDiag H₁ H₂)
        (twoBlockDiag X₁ X₂) =
      twoBlockDiag (dareOp A₁ G₁ H₁ X₁) (dareOp A₂ G₂ H₂ X₂) := by
  rw [dareOp_def, dareOp_def, dareOp_def, ← twoBlockDiag_one m k]
  simp only [twoBlockDiag_conjTranspose, twoBlockDiag_mul, twoBlockDiag_add,
    twoBlockDiag_inv_of_isUnit hU₁ hU₂]

/-- `closedLoop` distributes over `twoBlockDiag` when both block denominators are invertible. -/
theorem closedLoop_twoBlockDiag {m k : ℕ}
    {A₁ G₁ X₁ : Matrix (Fin m) (Fin m) ℂ} {A₂ G₂ X₂ : Matrix (Fin k) (Fin k) ℂ}
    (hU₁ : IsUnit (1 + G₁ * X₁)) (hU₂ : IsUnit (1 + G₂ * X₂)) :
    closedLoop (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂) (twoBlockDiag X₁ X₂) =
      twoBlockDiag (closedLoop A₁ G₁ X₁) (closedLoop A₂ G₂ X₂) := by
  rw [closedLoop_def, closedLoop_def, closedLoop_def, ← twoBlockDiag_one m k]
  simp only [twoBlockDiag_mul, twoBlockDiag_add, twoBlockDiag_inv_of_isUnit hU₁ hU₂]

private lemma dareOp_iterate_twoBlockDiag {m k : ℕ}
    {A₁ G₁ H₁ X₁ : Matrix (Fin m) (Fin m) ℂ} {A₂ G₂ H₂ X₂ : Matrix (Fin k) (Fin k) ℂ}
    (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef) (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) (t : ℕ) :
    ((dareOp (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂) (twoBlockDiag H₁ H₂))^[t]
        (twoBlockDiag X₁ X₂) =
      twoBlockDiag ((dareOp A₁ G₁ H₁)^[t] X₁) ((dareOp A₂ G₂ H₂)^[t] X₂)) ∧
      ((dareOp A₁ G₁ H₁)^[t] X₁).PosSemidef ∧ ((dareOp A₂ G₂ H₂)^[t] X₂).PosSemidef := by
  induction t with
  | zero => exact ⟨rfl, hX₁, hX₂⟩
  | succ t ih =>
    rcases ih with ⟨heq, h1, h2⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', heq,
      dareOp_twoBlockDiag (one_add_mul_posSemidef_isUnit hG₁ h1)
        (one_add_mul_posSemidef_isUnit hG₂ h2)]
    exact ⟨rfl, posSemidef_dareOp hG₁ hH₁ h1, posSemidef_dareOp hG₂ hH₂ h2⟩

/-- `dareIter` distributes over `twoBlockDiag` under positive semidefiniteness. -/
theorem dareIter_twoBlockDiag {m k : ℕ}
    {A₁ G₁ H₁ X₁ : Matrix (Fin m) (Fin m) ℂ} {A₂ G₂ H₂ X₂ : Matrix (Fin k) (Fin k) ℂ}
    (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef) (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) (j : ℕ) :
    dareIter (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂) (twoBlockDiag H₁ H₂)
        (twoBlockDiag X₁ X₂) j =
      twoBlockDiag (dareIter A₁ G₁ H₁ X₁ j) (dareIter A₂ G₂ H₂ X₂ j) := by
  rw [dareIter_def, dareIter_def, dareIter_def]
  exact (dareOp_iterate_twoBlockDiag hG₁ hG₂ hH₁ hH₂ hX₁ hX₂ (j - 1)).1

/-- `minimalDareSol` distributes over `twoBlockDiag` when both block supersolution sets are
nonempty. -/
theorem minimalDareSol_twoBlockDiag {m k : ℕ}
    {A₁ G₁ H₁ : Matrix (Fin m) (Fin m) ℂ} {A₂ G₂ H₂ : Matrix (Fin k) (Fin k) ℂ}
    (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef) (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hne₁ : (dareSuperSet A₁ G₁ H₁).Nonempty) (hne₂ : (dareSuperSet A₂ G₂ H₂).Nonempty) :
    minimalDareSol (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂) (twoBlockDiag H₁ H₂) =
      twoBlockDiag (minimalDareSol A₁ G₁ H₁) (minimalDareSol A₂ G₂ H₂) := by
  have h1' := (dareIter_converges_minimalSol hG₁ hH₁ hne₁ hH₁ le_rfl).2.1.congr'
    ((eventually_ge_atTop 1).mono fun _ ht ↦ dareIter_eq_iterate_zero A₁ G₁ H₁ ht)
  have h2' := (dareIter_converges_minimalSol hG₂ hH₂ hne₂ hH₂ le_rfl).2.1.congr'
    ((eventually_ge_atTop 1).mono fun _ ht ↦ dareIter_eq_iterate_zero A₂ G₂ H₂ ht)
  have hlim : Tendsto (fun t ↦ twoBlockDiag ((dareOp A₁ G₁ H₁)^[t] 0) ((dareOp A₂ G₂ H₂)^[t] 0))
      atTop (𝓝 (twoBlockDiag (minimalDareSol A₁ G₁ H₁) (minimalDareSol A₂ G₂ H₂))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [twoBlockDiag_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
    exacts [tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1' a) b, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h2' a) b]
  rw [minimalDareSol_def, show (fun t ↦ (dareOp (twoBlockDiag A₁ A₂) (twoBlockDiag G₁ G₂)
      (twoBlockDiag H₁ H₂))^[t] 0) =
      fun t ↦ twoBlockDiag ((dareOp A₁ G₁ H₁)^[t] 0) ((dareOp A₂ G₂ H₂)^[t] 0) from
    funext fun t ↦ by rw [← twoBlockDiag_zero m k, (dareOp_iterate_twoBlockDiag hG₁ hG₂ hH₁ hH₂
      PosSemidef.zero PosSemidef.zero t).1]]
  exact loewnerLim_eq_of_tendsto hlim

/-- Spectrum of `twoBlockDiag B₁ B₂` is the union of the block spectra. -/
theorem spectrum_twoBlockDiag {m k : ℕ}
    (B₁ : Matrix (Fin m) (Fin m) ℂ) (B₂ : Matrix (Fin k) (Fin k) ℂ) :
    spectrum ℂ (twoBlockDiag B₁ B₂) = spectrum ℂ B₁ ∪ spectrum ℂ B₂ := by
  ext ν
  have hmem : ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ),
      ν ∈ spectrum ℂ M ↔ M.charpoly.IsRoot ν := fun M ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Polynomial.IsRoot, Matrix.eval_charpoly]; rfl
  rw [Set.mem_union, hmem, hmem, hmem, twoBlockDiag_def, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def, Polynomial.eval_mul,
    mul_eq_zero, ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def]

/-- Spectral radius of `twoBlockDiag B₁ B₂` equals the maximum of the block spectral radii. -/
theorem spectralRadius_twoBlockDiag {m k : ℕ}
    (B₁ : Matrix (Fin m) (Fin m) ℂ) (B₂ : Matrix (Fin k) (Fin k) ℂ) :
    spectralRadius ℂ (twoBlockDiag B₁ B₂) =
      max (spectralRadius ℂ B₁) (spectralRadius ℂ B₂) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_twoBlockDiag, iSup_union]

end TwoBlockDiag

/-! ### 2. Example 1 (`arXiv:2110.11706v1`, Lines 1137–1180) -/

section Example1

/-- First block state matrix `A₁` of Example 1 (`arXiv:2110.11706v1`, line 1140). -/
def ex1A₁ (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![(ε : ℂ), 1, 0; 0, 0, 0; 0, 0, 0]

/-- Definitional formula for `ex1A₁`. -/
theorem ex1A₁_def (ε : ℝ) : ex1A₁ ε = !![(ε : ℂ), 1, 0; 0, 0, 0; 0, 0, 0] := by rfl

/-- First block `G₁` of Example 1 (`arXiv:2110.11706v1`, line 1147). -/
def ex1G₁ (g : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![(g : ℂ), 0, 0; 0, 0, 0; 0, 0, 0]

/-- Definitional formula for `ex1G₁`. -/
theorem ex1G₁_def (g : ℝ) : ex1G₁ g = !![(g : ℂ), 0, 0; 0, 0, 0; 0, 0, 0] := by rfl

/-- First block `H₁` of Example 1 (`arXiv:2110.11706v1`, line 1154). -/
def ex1H₁ (a c : ℝ) (b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, (a : ℂ), b; 0, star b, (c : ℂ)]

/-- Definitional formula for `ex1H₁`. -/
theorem ex1H₁_def (a c : ℝ) (b : ℂ) :
    ex1H₁ a c b = !![0, 0, 0; 0, (a : ℂ), b; 0, star b, (c : ℂ)] := by rfl

private lemma spectrum_of_isUpperTriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsUpperTriangular) :
    spectrum ℂ M = Set.range (fun a : Fin n ↦ M a a) := by
  have htri : M.charmatrix.IsUpperTriangular := fun a b hba ↦ by
    rw [Matrix.charmatrix_apply_ne _ a b (ne_of_gt hba), hM hba, map_zero, neg_zero]
  have hchar : M.charpoly = ∏ a : Fin n, (Polynomial.X - Polynomial.C (M a a)) := by
    change M.charmatrix.det = _
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_congr rfl fun a _ ↦ Matrix.charmatrix_apply_eq _ a
  ext ν
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    show (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν - M).det = M.charpoly.eval ν from by
      rw [Matrix.eval_charpoly]; rfl,
    hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact block-1 verification for Example 1 (`arXiv:2110.11706v1`, lines 1138–1171). -/
theorem ex1_block1_properties {a c g ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hε : 0 < ε) {b : ℂ} (hb : ‖b‖ ^ 2 ≤ a * c) :
    (ex1G₁ g).PosSemidef ∧
      (ex1H₁ a c b).PosSemidef ∧
      ex1H₁ a c b ≠ 0 ∧
      ex1G₁ g * ex1H₁ a c b = 0 ∧
      dareOp (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) (ex1H₁ a c b) = ex1H₁ a c b ∧
      isMinimalPosSemidefSol (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) (ex1H₁ a c b) ∧
      closedLoop (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) = ex1A₁ ε ∧
      spectralRadius ℂ (closedLoop (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b)) = ENNReal.ofReal ε := by
  have hG_psd : (ex1G₁ g).PosSemidef := by
    rw [show ex1G₁ g = Matrix.diagonal ![(g : ℂ), 0, 0] from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ex1G₁_def], Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hg.le]
  have hH_psd : (ex1H₁ a c b).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1H₁_def],
    fun x ↦ by
      let w : ℂ := (a : ℂ) * x 1 + b * x 2
      have hquad : (a : ℂ) * (star x ⬝ᵥ (ex1H₁ a c b *ᵥ x)) =
          star w * w + ((a * c - ‖b‖ ^ 2 : ℝ) : ℂ) * (star (x 2) * x 2) := by
        have hb_sq : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          simpa [RCLike.star_def] using star_mul_self_eq_norm_sq b
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ex1H₁_def, Pi.star_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          w, star_add, star_mul', RCLike.star_def, Complex.conj_ofReal]
        rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hb_sq]; ring
      have hid : star x ⬝ᵥ (ex1H₁ a c b *ᵥ x) =
          (((‖w‖ ^ 2 + (a * c - ‖b‖ ^ 2) * ‖x 2‖ ^ 2) / a : ℝ) : ℂ) := by
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
        rw [hquad, star_mul_self_eq_norm_sq w, star_mul_self_eq_norm_sq (x 2)]
        push_cast; field_simp
      rw [hid, Complex.zero_le_real]; have := sub_nonneg.mpr hb; positivity⟩
  have hH_ne : ex1H₁ a c b ≠ 0 := fun h0 ↦ by
    have h22 := congrFun₂ h0 2 2; simp [ex1H₁_def, hc.ne'] at h22
  have hGH : ex1G₁ g * ex1H₁ a c b = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex1G₁_def, ex1H₁_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hcl : closedLoop (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) = ex1A₁ ε := by
    rw [closedLoop_def, hGH, add_zero, inv_one, Matrix.one_mul]
  have hAH : (ex1A₁ ε)ᴴ * ex1H₁ a c b = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex1A₁_def, ex1H₁_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hdare : dareOp (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) (ex1H₁ a c b) = ex1H₁ a c b := by
    rw [dareOp_def, hAH, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hmin : isMinimalPosSemidefSol (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) (ex1H₁ a c b) := by
    refine isMinimalPosSemidefSol_iff.mpr ⟨hH_psd, hdare, fun S hS hsol ↦ ?_⟩
    rw [Matrix.le_iff, ← hsol, dareOp_def, add_sub_cancel_left,
      Matrix.mul_assoc (ex1A₁ ε)ᴴ S _]
    exact (posSemidef_mul_one_add_mul_inv hG_psd hS).conjTranspose_mul_mul_same (ex1A₁ ε)
  have hspec : spectrum ℂ (ex1A₁ ε) = {(ε : ℂ), 0} := by
    rw [spectrum_of_isUpperTriangular fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [ex1A₁_def]]
    ext z; simp [ex1A₁_def, Fin.exists_fin_succ, eq_comm]
  have hrad : spectralRadius ℂ (closedLoop (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b)) =
      ENNReal.ofReal ε := by
    rw [hcl, spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton, nnNorm_zero,
      ENNReal.coe_zero, ENNReal.ofReal_eq_coe_nnreal hε.le]
    simp [Real.nnNorm_of_nonneg hε.le]
  exact ⟨hG_psd, hH_psd, hH_ne, hGH, hdare, hmin, hcl, hrad⟩

/-- For the block-1 coefficients of Example 1, `minimalDareSol` equals `ex1H₁ a c b`. -/
theorem ex1_block1_minimalDareSol {a c g ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hε : 0 < ε) {b : ℂ} (hb : ‖b‖ ^ 2 ≤ a * c) :
    minimalDareSol (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b) = ex1H₁ a c b := by
  have h1 := ex1_block1_properties ha hc hg hε hb
  have hne : (dareSuperSet (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b)).Nonempty :=
    ⟨ex1H₁ a c b, mem_dareSuperSet_iff.mpr ⟨h1.2.1, h1.2.2.2.2.1.le⟩⟩
  exact isMinimalPosSemidefSol_unique
    (dareIter_converges_minimalSol h1.1 h1.2.1 hne h1.2.1 le_rfl).2.2.1 h1.2.2.2.2.2.1

/-- Direct-sum Example 1 convergence (`arXiv:2110.11706v1`, lines 1137–1180) for any `2 × 2`
second block `(A₂, G₂, H₂)` with `G₂.PosDef` and `H₂.PosDef`. -/
theorem ex1_directSum_convergence {a c g ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hε : 0 < ε) {b : ℂ} (hb : ‖b‖ ^ 2 ≤ a * c)
    {A₂ G₂ H₂ : Matrix (Fin 2) (Fin 2) ℂ} (hG₂ : G₂.PosDef) (hH₂ : H₂.PosDef) :
    let A : Matrix (Fin 5) (Fin 5) ℂ := twoBlockDiag (ex1A₁ ε) A₂
    let G : Matrix (Fin 5) (Fin 5) ℂ := twoBlockDiag (ex1G₁ g) G₂
    let H : Matrix (Fin 5) (Fin 5) ℂ := twoBlockDiag (ex1H₁ a c b) H₂
    let X₂ := minimalDareSol A₂ G₂ H₂
    let Xm : Matrix (Fin 5) (Fin 5) ℂ := twoBlockDiag (ex1H₁ a c b) X₂
    G.PosSemidef ∧ H.PosSemidef ∧ H ≠ 0 ∧ (dareSuperSet A G H).Nonempty ∧
      Xm = minimalDareSol A G H ∧ isMinimalPosSemidefSol A G H Xm ∧
      X₂.PosDef ∧ isStabilizing A₂ G₂ H₂ X₂ ∧ spectralRadius ℂ (closedLoop A₂ G₂ X₂) < 1 ∧
      spectralRadius ℂ (closedLoop A G Xm) =
        max (ENNReal.ofReal ε) (spectralRadius ℂ (closedLoop A₂ G₂ X₂)) ∧
      (ε < 1 → spectralRadius ℂ (closedLoop A G Xm) < 1) ∧
      (1 ≤ ε → spectralRadius ℂ (closedLoop A G Xm) = ENNReal.ofReal ε ∧
        1 ≤ spectralRadius ℂ (closedLoop A G Xm)) ∧
      ∀ {r : ℕ}, 1 < r →
        Tendsto (afpiSeq A G H r) atTop (𝓝 Xm) ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin 5 → ℂ) ≃ₗ[ℂ] V),
          IsRSuperlinearConvergent e r (afpiSeq A G H r) Xm ∧
          Filter.limsup (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xm)) ^
            (((r : ℝ) ^ (k - 1))⁻¹)) Filter.atTop ≤ stableSpecMaxSq (closedLoop A G Xm) ∧
          stableSpecMaxSq (closedLoop A G Xm) < 1 := by
  intro A G H X₂ Xm
  have hb1 := ex1_block1_properties ha hc hg hε hb
  have hne₁ : (dareSuperSet (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b)).Nonempty :=
    ⟨ex1H₁ a c b, mem_dareSuperSet_iff.mpr ⟨hb1.2.1, hb1.2.2.2.2.1.le⟩⟩
  have hne₂ : (dareSuperSet A₂ G₂ H₂).Nonempty :=
    (exists_posSemidef_dareSol_of_posDef_or_norm_lt_one hG₂.posSemidef hH₂.posSemidef
      (Or.inl hG₂)).2
  have hmin₂ := isMinimalPosSemidefSol_iff.mp
    (dareIter_converges_minimalSol hG₂.posSemidef hH₂.posSemidef hne₂ hH₂.posSemidef le_rfl).2.2.1
  have hX₂_pd : X₂.PosDef := by
    rw [show X₂ = dareOp A₂ G₂ H₂ X₂ from hmin₂.2.1.symm, dareOp_def, Matrix.mul_assoc A₂ᴴ X₂ _]
    exact hH₂.add_posSemidef
      ((posSemidef_mul_one_add_mul_inv hG₂.posSemidef hmin₂.1).conjTranspose_mul_mul_same A₂)
  obtain ⟨hasymp₂, hstab₂⟩ :=
    posDef_dareSol_isDiscreteAsympStable_of_posDef hG₂.posSemidef hH₂ hX₂_pd hmin₂.2.1
  have hrad₂_lt : spectralRadius ℂ (closedLoop A₂ G₂ X₂) < 1 :=
    isDiscreteAsympStable_iff.mp hasymp₂
  have hG_psd : G.PosSemidef := posSemidef_twoBlockDiag_iff.mpr ⟨hb1.1, hG₂.posSemidef⟩
  have hH_psd : H.PosSemidef := posSemidef_twoBlockDiag_iff.mpr ⟨hb1.2.1, hH₂.posSemidef⟩
  have hH_ne : H ≠ 0 := fun h0 ↦ hb1.2.2.1 <| by
    ext i j; simpa [twoBlockDiag_apply] using
      congrFun₂ (show twoBlockDiag (ex1H₁ a c b) H₂ = 0 from h0)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  have hXm_eq : Xm = minimalDareSol A G H := by
    rw [minimalDareSol_twoBlockDiag hb1.1 hG₂.posSemidef hb1.2.1 hH₂.posSemidef hne₁ hne₂,
      ex1_block1_minimalDareSol ha hc hg hε hb]
  have hXm_psd : Xm.PosSemidef := posSemidef_twoBlockDiag_iff.mpr ⟨hb1.2.1, hmin₂.1⟩
  have hXm_sol : dareOp A G H Xm = Xm := by
    rw [dareOp_twoBlockDiag (one_add_mul_posSemidef_isUnit hb1.1 hb1.2.1)
        (one_add_mul_posSemidef_isUnit hG₂.posSemidef hmin₂.1), hb1.2.2.2.2.1, hmin₂.2.1]
  have hne : (dareSuperSet A G H).Nonempty := ⟨Xm, mem_dareSuperSet_iff.mpr ⟨hXm_psd, hXm_sol.le⟩⟩
  have hXm_min : isMinimalPosSemidefSol A G H Xm :=
    hXm_eq ▸ (dareIter_converges_minimalSol hG_psd hH_psd hne hH_psd le_rfl).2.2.1
  have hrad_eq : spectralRadius ℂ (closedLoop A G Xm) =
      max (ENNReal.ofReal ε) (spectralRadius ℂ (closedLoop A₂ G₂ X₂)) := by
    rw [show closedLoop A G Xm = twoBlockDiag (closedLoop (ex1A₁ ε) (ex1G₁ g) (ex1H₁ a c b))
        (closedLoop A₂ G₂ X₂) from closedLoop_twoBlockDiag
      (one_add_mul_posSemidef_isUnit hb1.1 hb1.2.1)
      (one_add_mul_posSemidef_isUnit hG₂.posSemidef hmin₂.1),
      spectralRadius_twoBlockDiag, hb1.2.2.2.2.2.2.2]
  refine ⟨hG_psd, hH_psd, hH_ne, hne, hXm_eq, hXm_min, hX₂_pd, hstab₂, hrad₂_lt, hrad_eq,
    fun hlt ↦ by rw [hrad_eq, max_lt_iff]; exact
      ⟨ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt, hrad₂_lt⟩,
    fun hge ↦ ?_, fun {r} hr ↦ ?_⟩
  · have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hge
    rw [hrad_eq, max_eq_left (hrad₂_lt.le.trans h1le)]; exact ⟨rfl, h1le⟩
  · have hafpi := afpiSeq_converges_minimalSol_rSuperlinear hG_psd hH_psd hne hH_ne hr
    refine ⟨hXm_eq ▸ hafpi.1, fun e ↦ ?_⟩
    have he := hafpi.2 e; rw [← hXm_eq] at he
    exact ⟨he.2.2.2.2.2.2, he.2.1, by
      by_contra! hge
      linarith [Real.one_le_rpow hge (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹), he.2.2.2.2.2.1]⟩

/-- Verifies positive definiteness of the unitary congruence blocks `Uᴴ * diag(2, 1) * U` and
`Vᴴ * diag(d₁, d₂) * V` in Example 1 (`arXiv:2110.11706v1`, lines 1167–1168). -/
theorem ex1_unitary_blocks_posDef {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (Uᴴ * Matrix.diagonal ![(2 : ℂ), 1] * U).PosDef ∧
      (Vᴴ * Matrix.diagonal ![(d₁ : ℂ), (d₂ : ℂ)] * V).PosDef := by
  have hunit : ∀ {W : Matrix (Fin 2) (Fin 2) ℂ},
      W ∈ Matrix.unitaryGroup (Fin 2) ℂ → IsUnit W := fun hW ↦
    isUnit_iff_exists.mpr ⟨star _, Matrix.mem_unitaryGroup_iff.mp hW,
      Matrix.mem_unitaryGroup_iff'.mp hW⟩
  exact ⟨(Matrix.IsUnit.posDef_star_left_conjugate_iff (hunit hU)).mpr
      (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (hunit hV)).mpr
      (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [hd₁, hd₂])⟩

/-- Concrete witness for Example 1 (`arXiv:2110.11706v1`, lines 1167–1180) at `g = 2`, `a = 4`,
`c = 1`, `b = 1`, `ε ∈ {1/2, 1, 3/2}`, and `r ∈ {2, 3}`. -/
theorem ex1_concrete_witness :
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), (1 / 3 : ℂ)]
    let G₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal ![(2 : ℂ), 1] * 1
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Matrix.diagonal ![(1 : ℂ), 2] * 1
    ∀ ε ∈ ({(1 / 2 : ℝ), 1, (3 / 2 : ℝ)} : Set ℝ),
      let A := twoBlockDiag (ex1A₁ ε) A₂
      let G := twoBlockDiag (ex1G₁ 2) G₂
      let H := twoBlockDiag (ex1H₁ 4 1 1) H₂
      let Xm := twoBlockDiag (ex1H₁ 4 1 1) (minimalDareSol A₂ G₂ H₂)
      isMinimalPosSemidefSol A G H Xm ∧
        (ε = 1 / 2 → spectralRadius ℂ (closedLoop A G Xm) < 1) ∧
        (ε = 1 → spectralRadius ℂ (closedLoop A G Xm) = 1) ∧
        (ε = 3 / 2 → spectralRadius ℂ (closedLoop A G Xm) = ENNReal.ofReal (3 / 2) ∧
          1 < spectralRadius ℂ (closedLoop A G Xm)) ∧
        ∀ r ∈ ({2, 3} : Set ℕ), Tendsto (afpiSeq A G H r) atTop (𝓝 Xm) ∧
          IsRSuperlinearConvergent (LinearEquiv.refl ℂ (Fin 5 → ℂ)) r (afpiSeq A G H r) Xm := by
  intro A₂ G₂ H₂ ε hε_mem
  have h1mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.one_mem _
  obtain ⟨hG₂, hH₂⟩ := ex1_unitary_blocks_posDef h1mem h1mem zero_lt_one zero_lt_two
  have hH₂' : H₂.PosDef := by simpa only [H₂, Complex.ofReal_one, Complex.ofReal_ofNat] using hH₂
  have hε_pos : 0 < ε := by rcases hε_mem with rfl | rfl | rfl <;> norm_num
  rcases ex1_directSum_convergence (a := 4) (c := 1) (g := 2) (ε := ε) (b := (1 : ℂ))
    (A₂ := A₂) (G₂ := G₂) (H₂ := H₂) (by norm_num) (by norm_num) (by norm_num) hε_pos
    (by norm_num) hG₂ hH₂' with ⟨_, _, _, _, _, hmin, _, _, _, _, hlt1, hge1, hafpi⟩
  refine ⟨hmin, fun h12 ↦ hlt1 (by linarith), fun h1 ↦ ?_, fun h32 ↦ ?_, fun r hr_mem ↦ ?_⟩
  · subst h1; simpa using (hge1 le_rfl).1
  · subst h32; exact ⟨(hge1 (by norm_num)).1, (hge1 (by norm_num)).1 ▸ ENNReal.ofReal_one ▸
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩
  · have hr := hafpi (r := r) (by rcases hr_mem with rfl | rfl <;> norm_num)
    exact ⟨hr.1, (hr.2 (LinearEquiv.refl ℂ (Fin 5 → ℂ))).1⟩

end Example1

/-! ### 3. Example 2 (`arXiv:2110.11706v1`, Lines 1185–1207) -/

section Example2

/-- Coefficient matrix `A` of Example 2 (`arXiv:2110.11706v1`, lines 1187–1194). -/
noncomputable def ex2A : Matrix (Fin 7) (Fin 7) ℂ :=
  twoBlockDiag (twoBlockDiag !![-1, -(1 / 2 : ℂ); 0, -1]
    !![-1, -(1 / 2 : ℂ), -(1 / 8 : ℂ); 0, -1, -(1 / 2 : ℂ); 0, 0, -1])
    (-(2 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional formula for `ex2A`. -/
theorem ex2A_def :
    ex2A = twoBlockDiag (twoBlockDiag !![-1, -(1 / 2 : ℂ); 0, -1]
      !![-1, -(1 / 2 : ℂ), -(1 / 8 : ℂ); 0, -1, -(1 / 2 : ℂ); 0, 0, -1])
      (-(2 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Coefficient matrix `G` of Example 2 (`arXiv:2110.11706v1`, lines 1196–1203). -/
noncomputable def ex2G : Matrix (Fin 7) (Fin 7) ℂ :=
  twoBlockDiag (twoBlockDiag !![(1 / 32 : ℂ), (1 / 8 : ℂ); (1 / 8 : ℂ), (1 / 2 : ℂ)]
    !![(1 / 512 : ℂ), (1 / 128 : ℂ), (1 / 32 : ℂ); (1 / 128 : ℂ), (1 / 32 : ℂ), (1 / 8 : ℂ);
       (1 / 32 : ℂ), (1 / 8 : ℂ), (1 / 2 : ℂ)])
    ((2 / 9 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional formula for `ex2G`. -/
theorem ex2G_def :
    ex2G = twoBlockDiag (twoBlockDiag !![(1 / 32 : ℂ), (1 / 8 : ℂ); (1 / 8 : ℂ), (1 / 2 : ℂ)]
      !![(1 / 512 : ℂ), (1 / 128 : ℂ), (1 / 32 : ℂ); (1 / 128 : ℂ), (1 / 32 : ℂ), (1 / 8 : ℂ);
         (1 / 32 : ℂ), (1 / 8 : ℂ), (1 / 2 : ℂ)])
      ((2 / 9 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Coefficient matrix `H = -3.5 * I_7` of Example 2 (`arXiv:2110.11706v1`, line 1204). -/
noncomputable def ex2H : Matrix (Fin 7) (Fin 7) ℂ := (-(7 / 2 : ℂ)) • 1

/-- Definitional formula for `ex2H`. -/
theorem ex2H_def : ex2H = (-(7 / 2 : ℂ)) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by rfl

private lemma rankOne_half_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hH : M.IsHermitian) (v : (Fin n → ℂ) → ℂ)
    (hq : ∀ x, star x ⬝ᵥ (M *ᵥ x) = ((1 / 2 : ℝ) : ℂ) * (star (v x) * v x)) :
    M.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ by
    rw [hq x, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.zero_le_real]
    positivity⟩

private lemma spectrum_upper_const {n : ℕ} [NeZero n] {c : ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsUpperTriangular) (hd : ∀ i, M i i = c) : spectrum ℂ M = {c} := by
  rw [spectrum_of_isUpperTriangular hM]; ext z; simp [hd, eq_comm]

/-- Coefficient properties for Example 2 (`arXiv:2110.11706v1`, lines 1185–1207):
`ex2G.PosSemidef`, `(-ex2H).PosDef`, and `¬ ex2H.PosSemidef`. -/
theorem ex2_coeff_properties :
    ex2G.PosSemidef ∧ (-ex2H).PosDef ∧ ¬ ex2H.PosSemidef := by
  have hG₂ : (!![(1 / 32 : ℂ), (1 / 8 : ℂ); (1 / 8 : ℂ), (1 / 2 : ℂ)]).PosSemidef :=
    rankOne_half_posSemidef (Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp) (fun x ↦ (1 / 4 : ℂ) * x 0 + x 1) fun x ↦ by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_add, star_mul', RCLike.star_def,
          map_div₀, map_one, map_ofNat]
        push_cast; ring
  have hG₃ : (!![(1 / 512 : ℂ), (1 / 128 : ℂ), (1 / 32 : ℂ);
      (1 / 128 : ℂ), (1 / 32 : ℂ), (1 / 8 : ℂ);
      (1 / 32 : ℂ), (1 / 8 : ℂ), (1 / 2 : ℂ)]).PosSemidef :=
    rankOne_half_posSemidef (Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp) (fun x ↦ (1 / 16 : ℂ) * x 0 + (1 / 4 : ℂ) * x 1 + x 2)
      fun x ↦ by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_add, star_mul',
          RCLike.star_def, map_div₀, map_one, map_ofNat]
        push_cast; ring
  refine ⟨?_, ?_, fun h ↦ by
    have hdiag := h.diag_nonneg (i := 0)
    simp only [ex2H_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    have hle := Complex.le_def.mp hdiag; norm_num at hle⟩
  · rw [ex2G_def, posSemidef_twoBlockDiag_iff, posSemidef_twoBlockDiag_iff]
    refine ⟨⟨hG₂, hG₃⟩, ?_⟩
    rw [show (2 / 9 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 / 9 : ℝ) • 1 from by
      ext i j; simp [Complex.real_smul]]
    exact (PosDef.one.smul (by norm_num : (0 : ℝ) < 2 / 9)).posSemidef
  · rw [show -ex2H = (7 / 2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) by
      ext i j; simp [ex2H_def, Complex.real_smul]]
    exact PosDef.one.smul (by norm_num : (0 : ℝ) < 7 / 2)

/-- Spectrum and spectral radius of `ex2A` (`{-1, -2/3}` and `1`). -/
theorem ex2A_spectrum :
    spectrum ℂ ex2A = {(-1 : ℂ), -(2 / 3 : ℂ)} ∧ spectralRadius ℂ ex2A = 1 := by
  have hA₂ : spectrum ℂ !![-1, -(1 / 2 : ℂ); 0, -1] = {(-1 : ℂ)} :=
    spectrum_upper_const (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      fun i ↦ by fin_cases i <;> rfl
  have hA₃ : spectrum ℂ !![-1, -(1 / 2 : ℂ), -(1 / 8 : ℂ); 0, -1, -(1 / 2 : ℂ); 0, 0, -1] =
      {(-1 : ℂ)} :=
    spectrum_upper_const (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      fun i ↦ by fin_cases i <;> rfl
  have hA_tail : spectrum ℂ (-(2 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {-(2 / 3 : ℂ)} :=
    spectrum_upper_const (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      fun i ↦ by simp
  have hspec : spectrum ℂ ex2A = {(-1 : ℂ), -(2 / 3 : ℂ)} := by
    rw [ex2A_def, spectrum_twoBlockDiag, spectrum_twoBlockDiag, hA₂, hA₃, hA_tail, Set.union_self]
    ext z; simp [or_comm]
  refine ⟨hspec, ?_⟩
  rw [spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton,
    show (‖(-1 : ℂ)‖₊ : ℝ≥0∞) = 1 from by simp, sup_eq_left.mpr ?_]
  exact ENNReal.coe_le_one_iff.mpr <| by
    change ‖-(2 / 3 : ℂ)‖ ≤ 1; rw [norm_neg, norm_div]; norm_num

end Example2

end Papers.arxiv_2110_11706
