module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.ReactivityStability

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Source-Sink Dynamics, Next-Generation Matrices, and Transient Reactivity

This module formalizes Section 5 ("Connecting the source-sink dynamics to the transient dynamics",
Subsections 5.1, 5.2, and Example 3) of Peter D. Harrington, Mark A. Lewis, and P. van den
Driessche, *A Framework for Studying Transients in Marine Metapopulations* (`arXiv:2103.09747v1`),
verified under standard Lean axioms:

1. **Weighted-sum representations of $\mathcal{R}_0$ and $\lambda_0$ (Section 5.1, Lemma 5.1)**:
   nonnegativity of `patchReprodNumber` and `basicReprodNumber`, the
   general `CommSemiring` eigenvector column-sum identity (covering real and complex eigenvectors),
   Lemma 5.1 expressing $\mathcal{R}_0 = \sum_j R_j v_j$ along a normalized Perron right
   eigenvector of $K = F V^{-1}$ (with Perron–Frobenius existence of a nonnegative normalized
   eigenvector), and the dominant-eigenvalue analogue $\lambda_0 = \sum_j \lambda_j u_j$.
2. **Connecting patch reproduction numbers $R_j$ to initial growth rates $\lambda_j$ (Section 5.2,
   Lemma 5.2 & Corollaries 5.3–5.5)**: exact identity $\lambda_j = (R_j - 1) d_j$ and source/sink
   equivalences ($\lambda_j > 0 \iff R_j > 1$, $\lambda_j < 0 \iff R_j < 1$) in both `κ₁ ⊕ κ₂`
   block form and `Fin n` index-range (`k < n`) form (Lemma 5.2), diagonal transfer
   specialization $V = \mathrm{diag}(d)$ (Corollary 5.3), sufficient conditions for $\ell_1$
   reactivity and attenuation from partial-block extrema (Corollary 5.4), and exact diagonal
   equivalences $\bar{\sigma}_1 > 0 \iff \max_j R_j > 1$ and
   $\underline{\sigma}_1 < 0 \iff \min_j R_j < 1$ (Corollary 5.5).
3. **Two-patch birth-jump metapopulation (Example 3, Eq. (12))**:
   explicit next-generation matrix $K = F V^{-1}$, patch reproduction numbers $R_1, R_2$, initial
   patch growth rates $\lambda_1, \lambda_2$, source/sink/reactivity/attenuation equivalences, and
   a Hurwitz-stable source-sink witness exhibiting simultaneous $\ell_1$ reactivity and attenuation.

## Formalization Notes

- In Corollary 5.5 (`l1Attenuation_sub_diagonal_lt_zero_iff_inf_patchReprodNumber_lt_one`), the
  attenuation equivalence restores the `< 1` threshold omitted in `TransientArxiv.tex:663`.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Matrix
open scoped Matrix

/-! ### 1. Section 5.1: Expressing $\mathcal{R}_0$ and $\lambda_0$ as weighted sums (Lemma 5.1) -/

section WeightedSums

/-- Summing `K *ᵥ v` over any `CommSemiring` yields $\sum_j (\sum_i K_{ij}) v_j$. -/
theorem sum_mulVec_eq_sum_colSum_mul {ι R : Type*} [Fintype ι] [CommSemiring R]
    (K : Matrix ι ι R) (v : ι → R) :
    ∑ i : ι, (K *ᵥ v) i = ∑ j : ι, (∑ i : ι, K i j) * v j := by
  calc ∑ i : ι, (K *ᵥ v) i
    _ = ∑ j : ι, ∑ i : ι, K i j * v j := Finset.sum_comm
    _ = ∑ j : ι, (∑ i : ι, K i j) * v j :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- **General eigenvector weighted-sum formula (Section 5.1, line 566)**: over any `CommSemiring`
(including `ℝ` and `ℂ`), if `K *ᵥ v = r • v` and $\sum_i v_i = 1$, then
$r = \sum_j (\sum_i K_{ij}) v_j$. -/
theorem eigenvalue_eq_sum_colSum_mul {ι R : Type*} [Fintype ι] [CommSemiring R]
    {K : Matrix ι ι R} {r : R} {v : ι → R} (hv : ∑ i : ι, v i = 1) (hKv : K *ᵥ v = r • v) :
    r = ∑ j : ι, (∑ i : ι, K i j) * v j := by
  have hsum : ∑ i : ι, (K *ᵥ v) i = ∑ i : ι, (r • v) i :=
    congrArg (fun u : ι → R ↦ ∑ i, u i) hKv
  rw [sum_mulVec_eq_sum_colSum_mul] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv, mul_one] at hsum
  exact hsum.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the basic reproduction number $\mathcal{R}_0 = \rho(F V^{-1})$. -/
theorem basicReprodNumber_nonneg (F V : Matrix ι ι ℝ) : 0 ≤ basicReprodNumber F V :=
  Matrix.perronRoot_nonneg (nextGenMatrix F V)

/-- When `F ≥ 0` and `V` is a nonsingular M-matrix, every patch reproduction number $R_j$ is
nonnegative. -/
theorem patchReprodNumber_nonneg {F V : Matrix ι ι ℝ} (hF : F.IsEntrywiseNonneg)
    (hV : V.IsNonsingularMMatrix) (j : ι) : 0 ≤ patchReprodNumber F V j :=
  Finset.sum_nonneg fun i _ ↦ isEntrywiseNonneg_nextGenMatrix hF hV i j

/-- Total offspring $\sum_i (K v)_i$ across patches equals $\sum_j R_j v_j$. -/
theorem sum_nextGenMatrix_mulVec (F V : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ i : ι, (nextGenMatrix F V *ᵥ v) i = ∑ j : ι, patchReprodNumber F V j * v j :=
  sum_mulVec_eq_sum_colSum_mul (nextGenMatrix F V) v

/-- **Lemma 5.1 (lines 568–586)**: if `v` is a right eigenvector of
`nextGenMatrix F V` for `basicReprodNumber F V` with $\sum_i v_i = 1$, then
$\mathcal{R}_0 = \sum_j R_j v_j$. -/
theorem basicReprodNumber_eq_weighted_sum_patchReprodNumber {F V : Matrix ι ι ℝ} {v : ι → ℝ}
    (hv : ∑ i : ι, v i = 1) (hKv : nextGenMatrix F V *ᵥ v = basicReprodNumber F V • v) :
    basicReprodNumber F V = ∑ j : ι, patchReprodNumber F V j * v j :=
  eigenvalue_eq_sum_colSum_mul hv hKv

/-- Complex-eigenvector form of **Lemma 5.1** (line 566): if `v : ι → ℂ` satisfies $\sum_i v_i = 1$
and $K v = \mathcal{R}_0 v$, then $(\mathcal{R}_0 : \mathbb{C}) = \sum_j R_j v_j$. -/
theorem basicReprodNumber_coe_complex_eq_weighted_sum_patchReprodNumber {F V : Matrix ι ι ℝ}
    {v : ι → ℂ} (hv : ∑ i : ι, v i = 1)
    (hKv : (nextGenMatrix F V).map Complex.ofReal *ᵥ v = (basicReprodNumber F V : ℂ) • v) :
    (basicReprodNumber F V : ℂ) = ∑ j : ι, (patchReprodNumber F V j : ℂ) * v j := by
  simpa [patchReprodNumber_def] using eigenvalue_eq_sum_colSum_mul hv hKv

/-- **Lemma 5.1 with Perron–Frobenius eigenvector existence**: on a nonempty
patch set with `F ≥ 0` and `V` a nonsingular M-matrix, `nextGenMatrix F V` admits a nonnegative
normalized right eigenvector `v` for $\mathcal{R}_0$ with $\mathcal{R}_0 = \sum_j R_j v_j$. -/
theorem exists_nonneg_normalized_eigenvector_basicReprodNumber [Nonempty ι] {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      nextGenMatrix F V *ᵥ v = basicReprodNumber F V • v ∧
      basicReprodNumber F V = ∑ j, patchReprodNumber F V j * v j := by
  have hK := isEntrywiseNonneg_nextGenMatrix hF hV
  obtain ⟨r, hr0, hspec, w, hw0, hwne, hKw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (A := nextGenMatrix F V) fun i j ↦ hK i j
  have hr_eq : basicReprodNumber F V = r := by
    rw [basicReprodNumber_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hsum_pos : 0 < ∑ i : ι, w i := (l1Norm_of_nonneg hw0) ▸ l1Norm_pos_iff.mpr hwne
  let v : ι → ℝ := (∑ i : ι, w i)⁻¹ • w
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw0 i)
  have hv1 : ∑ i : ι, v i = 1 := by simp [v, ← Finset.mul_sum, hsum_pos.ne']
  have hKv : nextGenMatrix F V *ᵥ v = basicReprodNumber F V • v := by
    dsimp [v]; rw [Matrix.mulVec_smul, hKw, hr_eq, smul_comm]
  exact ⟨v, hv0, hv1, hKv, basicReprodNumber_eq_weighted_sum_patchReprodNumber hv1 hKv⟩

/-- **Dominant eigenvalue $\lambda_0$ weighted-sum formula (Section 5.1, lines 590–598)**: along any
normalized right eigenvector `u` ($\sum_i u_i = 1$) for $A.\text{spectralAbscissa}$,
$\lambda_0 = \sum_j \lambda_j u_j$. -/
theorem spectralAbscissa_eq_weighted_sum_patchInitialGrowthRate {A : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∑ i : ι, u i = 1) (hAu : A *ᵥ u = A.spectralAbscissa • u) :
    A.spectralAbscissa = ∑ j : ι, patchInitialGrowthRate A j * u j :=
  eigenvalue_eq_sum_patchInitialGrowthRate_mul hu hAu

/-- **Dominant eigenvalue $\lambda_0$ Perron–Frobenius representation (lines 590–598)**: any Metzler
matrix `A` on a nonempty patch set admits a nonnegative normalized right eigenvector `u` for
$A.\text{spectralAbscissa}$ satisfying $A.\text{spectralAbscissa} = \sum_j \lambda_j u_j$. -/
theorem exists_nonneg_normalized_eigenvector_spectralAbscissa_weighted_sum [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ A *ᵥ u = A.spectralAbscissa • u ∧
      A.spectralAbscissa = ∑ j, patchInitialGrowthRate A j * u j := by
  obtain ⟨u, hu0, hu1, hAu⟩ := exists_nonneg_normalized_eigenvector_spectralAbscissa hA
  exact ⟨u, hu0, hu1, hAu, eigenvalue_eq_sum_patchInitialGrowthRate_mul hu1 hAu⟩

/-- Dominant-eigenvalue weighted-sum representation specialized to $A = F - V$ (`F ≥ 0`, `V` a
nonsingular M-matrix). -/
theorem exists_nonneg_normalized_eigenvector_sub_spectralAbscissa [Nonempty ι]
    {F V : Matrix ι ι ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧
      (F - V) *ᵥ u = (F - V).spectralAbscissa • u ∧
      (F - V).spectralAbscissa = ∑ j, patchInitialGrowthRate (F - V) j * u j :=
  exists_nonneg_normalized_eigenvector_spectralAbscissa_weighted_sum
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV)

end WeightedSums

/-! ### 2. Section 5.2: Connecting $R_j$ to $\lambda_j$ (Lemma 5.2 & Corollaries 5.3–5.5) -/

section SourceSinkConnection

private lemma isZMatrix_fromBlocks_zero₁₂_iff {κ₁ κ₂ : Type*} {V₁₁ : Matrix κ₁ κ₁ ℝ}
    {V₂₁ : Matrix κ₂ κ₁ ℝ} {V₂₂ : Matrix κ₂ κ₂ ℝ} :
    (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂).IsZMatrix ↔
      V₁₁.IsZMatrix ∧ V₂₂.IsZMatrix ∧ (-V₂₁).IsEntrywiseNonneg := by
  refine ⟨fun h ↦ ⟨Matrix.isZMatrix_iff.mpr fun {i j} hij ↦
      h.offDiag_nonpos fun heq : Sum.inl i = Sum.inl j ↦ hij (Sum.inl.inj heq),
    Matrix.isZMatrix_iff.mpr fun {i j} hij ↦
      h.offDiag_nonpos fun heq : Sum.inr i = Sum.inr j ↦ hij (Sum.inr.inj heq),
    fun i j ↦ by simpa using h.offDiag_nonpos (Sum.inr_ne_inl : (Sum.inr i : κ₁ ⊕ κ₂) ≠ Sum.inl j)⟩,
    fun ⟨h₁₁, h₂₂, h₂₁⟩ ↦ Matrix.isZMatrix_iff.mpr ?_⟩
  rintro (i | i) (j | j) hij
  · exact h₁₁.offDiag_nonpos fun heq ↦ hij (congrArg Sum.inl heq)
  · simp
  · have hle := h₂₁ i j; simp only [Matrix.neg_apply] at hle; simpa using neg_nonneg.mp hle
  · exact h₂₂.offDiag_nonpos fun heq ↦ hij (congrArg Sum.inr heq)

private lemma fromBlocks_diagonal_col_offDiag_eq_zero {κ₁ κ₂ : Type*} [DecidableEq κ₂]
    (V₁₁ : Matrix κ₁ κ₁ ℝ) (V₂₁ : Matrix κ₂ κ₁ ℝ) (d : κ₂ → ℝ) (j : κ₂) :
    ∀ i : κ₁ ⊕ κ₂, i ≠ Sum.inr j →
      Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d) i (Sum.inr j) = 0 := by
  rintro (i | i) hij
  · rfl
  · exact Matrix.diagonal_apply_ne d fun heq ↦ hij (congrArg Sum.inr heq)

private lemma fin_block_col_offDiag_eq_zero {n k : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0) {j : Fin n} (hj : k ≤ j.1) :
    ∀ i : Fin n, i ≠ j → V i j = 0 := fun i hij ↦
  if hik : i.1 < k then hV₁₂ i j hik hj else hV₂₂ i j (Nat.le_of_not_lt hik) hj hij

/-- Nonemptiness of the upper index range `{j : Fin n | k ≤ j.1}` when `k < n`. -/
theorem filter_le_val_nonempty {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1).Nonempty := ⟨⟨k, hk⟩, by simp⟩

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Matrix.diagonal d` is a nonsingular M-matrix iff `0 < d j` for all `j`. -/
theorem isNonsingularMMatrix_diagonal_iff {d : ι → ℝ} :
    (Matrix.diagonal d).IsNonsingularMMatrix ↔ ∀ j : ι, 0 < d j := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, Matrix.isPMatrix_diagonal_iff]
  exact ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨Matrix.isZMatrix_diagonal d, hd⟩⟩

private lemma inv_apply_col_of_offDiag_eq_zero {V : Matrix ι ι ℝ} (hdet : IsUnit V.det) {j : ι}
    (hdj : V j j ≠ 0) (hcol : ∀ i : ι, i ≠ j → V i j = 0) (i : ι) :
    V⁻¹ i j = if i = j then (V j j)⁻¹ else 0 := by
  have hmul : (V⁻¹ * V) i j = (1 : Matrix ι ι ℝ) i j := by rw [Matrix.nonsing_inv_mul V hdet]
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun m _ hmj ↦ by rw [hcol m hmj, mul_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hmul
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq] at hmul; simp [eq_inv_of_mul_eq_one_left hmul]
  · rw [Matrix.one_apply_ne hij] at hmul; simp [hij, (mul_eq_zero.mp hmul).resolve_right hdj]

/-- When column `j` of `V` vanishes off-diagonal, `(F V⁻¹) i j = F i j / V j j`. -/
theorem nextGenMatrix_apply_of_col_offDiag_eq_zero (F : Matrix ι ι ℝ) {V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) {j : ι} (hcol : ∀ i : ι, i ≠ j → V i j = 0) (i : ι) :
    nextGenMatrix F V i j = F i j / V j j := by
  have hinv := inv_apply_col_of_offDiag_eq_zero hV.det_ne_zero.isUnit (hV.diag_pos j).ne' hcol
  rw [nextGenMatrix_def, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [hinv j, div_eq_mul_inv]
  · intro l _ hlj; simp [hinv l, hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- If column `j` of `V` vanishes off-diagonal, $R_j = (\sum_i F_{ij}) / V_{jj}$. -/
theorem patchReprodNumber_eq_colSum_div_of_col_offDiag_eq_zero (F : Matrix ι ι ℝ) {V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) {j : ι} (hcol : ∀ i : ι, i ≠ j → V i j = 0) :
    patchReprodNumber F V j = (∑ i : ι, F i j) / V j j := by
  rw [patchReprodNumber_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ nextGenMatrix_apply_of_col_offDiag_eq_zero F hV hcol i

/-- Single-column mechanism for Lemma 5.2: if column `j` of a nonsingular M-matrix `V` vanishes
off-diagonal, then $\lambda_j = (R_j - 1) V_{jj}$. -/
theorem patchInitialGrowthRate_sub_eq_of_col_offDiag_eq_zero (F : Matrix ι ι ℝ) {V : Matrix ι ι ℝ}
    (hV : V.IsNonsingularMMatrix) {j : ι} (hcol : ∀ i : ι, i ≠ j → V i j = 0) :
    patchInitialGrowthRate (F - V) j = (patchReprodNumber F V j - 1) * V j j := by
  have hVsum : ∑ i : ι, V i j = V j j :=
    Finset.sum_eq_single j (fun i _ hij ↦ hcol i hij) (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [patchInitialGrowthRate_eq_colSum,
    patchReprodNumber_eq_colSum_div_of_col_offDiag_eq_zero F hV hcol]
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hVsum]
  rw [sub_mul, div_mul_cancel₀ _ (hV.diag_pos j).ne', one_mul]

/-- For a nonsingular diagonal M-matrix `Matrix.diagonal d`, $R_j = (\sum_i F_{ij}) / d_j$. -/
theorem patchReprodNumber_diagonal (F : Matrix ι ι ℝ) {d : ι → ℝ}
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) (j : ι) :
    patchReprodNumber F (Matrix.diagonal d) j = (∑ i : ι, F i j) / d j := by
  simpa using patchReprodNumber_eq_colSum_div_of_col_offDiag_eq_zero F hV
    fun i hij ↦ Matrix.diagonal_apply_ne d hij

/-- Exact identity $\lambda_j = (R_j - 1) d_j$ for `V = Matrix.diagonal d` nonsingular M-matrix. -/
theorem patchInitialGrowthRate_sub_diagonal_eq (F : Matrix ι ι ℝ) {d : ι → ℝ}
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) (j : ι) :
    patchInitialGrowthRate (F - Matrix.diagonal d) j =
      (patchReprodNumber F (Matrix.diagonal d) j - 1) * d j := by
  simpa using patchInitialGrowthRate_sub_eq_of_col_offDiag_eq_zero F hV
    fun i hij ↦ Matrix.diagonal_apply_ne d hij

/-- **Corollary 5.3 (source equivalence, lines 646–649)**: when
`V = Matrix.diagonal d` is a nonsingular M-matrix, $\lambda_j > 0 \iff R_j > 1$ for every `j`. -/
theorem patchInitialGrowthRate_sub_diagonal_pos_iff_isSourcePatch (F : Matrix ι ι ℝ) {d : ι → ℝ}
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) (j : ι) :
    0 < patchInitialGrowthRate (F - Matrix.diagonal d) j ↔
      IsSourcePatch F (Matrix.diagonal d) j := by
  rw [patchInitialGrowthRate_sub_diagonal_eq F hV j, isSourcePatch_iff,
    mul_pos_iff_of_pos_right (isNonsingularMMatrix_diagonal_iff.mp hV j), sub_pos]

/-- **Corollary 5.3 (sink equivalence)**: when `V = Matrix.diagonal d` is a
nonsingular M-matrix, $\lambda_j < 0 \iff R_j < 1$ for every `j`. -/
theorem patchInitialGrowthRate_sub_diagonal_lt_zero_iff_isSinkPatch (F : Matrix ι ι ℝ) {d : ι → ℝ}
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) (j : ι) :
    patchInitialGrowthRate (F - Matrix.diagonal d) j < 0 ↔
      IsSinkPatch F (Matrix.diagonal d) j := by
  have hdj := isNonsingularMMatrix_diagonal_iff.mp hV j
  rw [patchInitialGrowthRate_sub_diagonal_eq F hV j, isSinkPatch_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Corollary 5.5 (reactivity equivalence, lines 661–667)**: on a nonempty
patch set with `F ≥ 0` and `Matrix.diagonal d` a nonsingular M-matrix,
`0 < l1Reactivity (F - Matrix.diagonal d) ↔ 1 < sup' patchReprodNumber`. -/
theorem l1Reactivity_sub_diagonal_pos_iff_one_lt_sup_patchReprodNumber [Nonempty ι]
    {F : Matrix ι ι ℝ} {d : ι → ℝ} (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) :
    0 < l1Reactivity (F - Matrix.diagonal d) ↔
      1 < Finset.univ.sup' Finset.univ_nonempty (patchReprodNumber F (Matrix.diagonal d)) := by
  rw [l1Reactivity_eq_sup_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV),
    Finset.lt_sup'_iff, Finset.lt_sup'_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, isSourcePatch_iff.mp
      ((patchInitialGrowthRate_sub_diagonal_pos_iff_isSourcePatch F hV j).mp h)⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (patchInitialGrowthRate_sub_diagonal_pos_iff_isSourcePatch F hV j).mpr
      (isSourcePatch_iff.mpr h)⟩⟩

/-- Existential source form of **Corollary 5.5**: `IsL1Reactive (F - Matrix.diagonal d)` iff some
patch is a source. -/
theorem isL1Reactive_sub_diagonal_iff_exists_isSourcePatch [Nonempty ι] {F : Matrix ι ι ℝ}
    {d : ι → ℝ} (hF : F.IsEntrywiseNonneg) (hV : (Matrix.diagonal d).IsNonsingularMMatrix) :
    IsL1Reactive (F - Matrix.diagonal d) ↔ ∃ j : ι, IsSourcePatch F (Matrix.diagonal d) j := by
  rw [isL1Reactive_iff, l1Reactivity_sub_diagonal_pos_iff_one_lt_sup_patchReprodNumber hF hV,
    Finset.lt_sup'_iff]
  simp [isSourcePatch_iff]

/-- **Corollary 5.5 (attenuation equivalence, lines 661–667)**: on a nonempty
patch set with `F ≥ 0` and `Matrix.diagonal d` a nonsingular M-matrix,
`l1Attenuation (F - Matrix.diagonal d) < 0 ↔ inf' patchReprodNumber < 1`. -/
theorem l1Attenuation_sub_diagonal_lt_zero_iff_inf_patchReprodNumber_lt_one [Nonempty ι]
    {F : Matrix ι ι ℝ} {d : ι → ℝ} (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.diagonal d).IsNonsingularMMatrix) :
    l1Attenuation (F - Matrix.diagonal d) < 0 ↔
      Finset.univ.inf' Finset.univ_nonempty (patchReprodNumber F (Matrix.diagonal d)) < 1 := by
  rw [l1Attenuation_eq_inf_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV),
    Finset.inf'_lt_iff, Finset.inf'_lt_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, isSinkPatch_iff.mp
      ((patchInitialGrowthRate_sub_diagonal_lt_zero_iff_isSinkPatch F hV j).mp h)⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨j, hj,
      (patchInitialGrowthRate_sub_diagonal_lt_zero_iff_isSinkPatch F hV j).mpr
        (isSinkPatch_iff.mpr h)⟩⟩

/-- Existential sink form of **Corollary 5.5**: `AttenuatesL1 (F - Matrix.diagonal d)` iff some
patch is a sink. -/
theorem attenuatesL1_sub_diagonal_iff_exists_isSinkPatch [Nonempty ι] {F : Matrix ι ι ℝ}
    {d : ι → ℝ} (hF : F.IsEntrywiseNonneg) (hV : (Matrix.diagonal d).IsNonsingularMMatrix) :
    AttenuatesL1 (F - Matrix.diagonal d) ↔ ∃ j : ι, IsSinkPatch F (Matrix.diagonal d) j := by
  rw [attenuatesL1_iff, l1Attenuation_sub_diagonal_lt_zero_iff_inf_patchReprodNumber_lt_one hF hV,
    Finset.inf'_lt_iff]
  simp [isSinkPatch_iff]

end GeneralIndex

section BlockSum

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- `Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂` is a nonsingular M-matrix iff `V₁₁` and `V₂₂` are nonsingular
M-matrices and `-V₂₁` is entrywise nonnegative. -/
theorem isNonsingularMMatrix_fromBlocks_zero₁₂_iff {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ}
    {V₂₂ : Matrix κ₂ κ₂ ℝ} :
    (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂).IsNonsingularMMatrix ↔
      V₁₁.IsNonsingularMMatrix ∧ V₂₂.IsNonsingularMMatrix ∧ (-V₂₁).IsEntrywiseNonneg := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isZMatrix_fromBlocks_zero₁₂_iff]
  refine ⟨fun ⟨⟨hZ₁₁, hZ₂₂, h₂₁⟩, hP⟩ ↦ ?_, fun ⟨⟨hZ₁₁, hP₁₁⟩, ⟨hZ₂₂, hP₂₂⟩, h₂₁⟩ ↦ ?_⟩
  · have hsub₁ : (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂).submatrix Sum.inl Sum.inl = V₁₁ := by ext; rfl
    have hsub₂ : (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂).submatrix Sum.inr Sum.inr = V₂₂ := by ext; rfl
    exact ⟨⟨hZ₁₁, hsub₁ ▸ hP.submatrix_injective Sum.inl_injective⟩,
      ⟨hZ₂₂, hsub₂ ▸ hP.submatrix_injective Sum.inr_injective⟩, h₂₁⟩
  · refine ⟨⟨hZ₁₁, hZ₂₂, h₂₁⟩, Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_⟩
    let x₁ : κ₁ → ℝ := fun i ↦ x (Sum.inl i)
    let x₂ : κ₂ → ℝ := fun i ↦ x (Sum.inr i)
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun hx₂ ↦ hx <| by ext (i | i); exacts [congrFun hx₁ i, congrFun hx₂ i]
      obtain ⟨i, hi⟩ := hP₂₂.exists_mul_mulVec_pos hx₂
      have hx₁_val : ∀ k, x (Sum.inl k) = 0 := congrFun hx₁
      have hmul : (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂ *ᵥ x) (Sum.inr i) = (V₂₂ *ᵥ x₂) i := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx₁_val, x₂]
      exact ⟨Sum.inr i, hmul ▸ hi⟩
    · obtain ⟨i, hi⟩ := hP₁₁.exists_mul_mulVec_pos hx₁
      have hmul : (Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂ *ᵥ x) (Sum.inl i) = (V₁₁ *ᵥ x₁) i := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁]
      exact ⟨Sum.inl i, hmul ▸ hi⟩

/-- Nonsingular M-matrix characterization for `Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)`. -/
theorem isNonsingularMMatrix_fromBlocks_diagonal_iff {V₁₁ : Matrix κ₁ κ₁ ℝ}
    {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ} :
    (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix ↔
      V₁₁.IsNonsingularMMatrix ∧ (-V₂₁).IsEntrywiseNonneg ∧ ∀ j : κ₂, 0 < d j := by
  rw [isNonsingularMMatrix_fromBlocks_zero₁₂_iff, isNonsingularMMatrix_diagonal_iff]; tauto

/-- **Lemma 5.2 (block-sum exact identity, line 641)**: for
$V = \mathrm{fromBlocks}\; V_{11}\; 0\; V_{21}\; (\mathrm{diagonal}\; d)$ a nonsingular M-matrix,
$\lambda_{\mathrm{inr}(j)} = (R_{\mathrm{inr}(j)} - 1) d_j$. -/
theorem patchInitialGrowthRate_sub_fromBlocks_diagonal_eq (F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ)
    {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix) (j : κ₂) :
    patchInitialGrowthRate (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j) =
      (patchReprodNumber F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j) - 1) *
        d j := by
  simpa using patchInitialGrowthRate_sub_eq_of_col_offDiag_eq_zero F hV
    (fromBlocks_diagonal_col_offDiag_eq_zero V₁₁ V₂₁ d j)

/-- **Lemma 5.2 (block-sum source equivalence)**:
`0 < patchInitialGrowthRate (F - V) (Sum.inr j) ↔ IsSourcePatch F V (Sum.inr j)`. -/
theorem patchInitialGrowthRate_sub_fromBlocks_diagonal_pos_iff_isSourcePatch
    (F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ) {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix) (j : κ₂) :
    0 < patchInitialGrowthRate (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d))
        (Sum.inr j) ↔
      IsSourcePatch F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j) := by
  have hdj : 0 < d j := by simpa using hV.diag_pos (Sum.inr j)
  rw [patchInitialGrowthRate_sub_fromBlocks_diagonal_eq F hV j, isSourcePatch_iff,
    mul_pos_iff_of_pos_right hdj, sub_pos]

/-- **Lemma 5.2 (block-sum sink equivalence, line 722)**:
`patchInitialGrowthRate (F - V) (Sum.inr j) < 0 ↔ IsSinkPatch F V (Sum.inr j)`. -/
theorem patchInitialGrowthRate_sub_fromBlocks_diagonal_lt_zero_iff_isSinkPatch
    (F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ) {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix) (j : κ₂) :
    patchInitialGrowthRate (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j) <
        0 ↔
      IsSinkPatch F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j) := by
  have hdj : 0 < d j := by simpa using hV.diag_pos (Sum.inr j)
  rw [patchInitialGrowthRate_sub_fromBlocks_diagonal_eq F hV j, isSinkPatch_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Corollary 5.4 (block existential reactivity form)**: if `F ≥ 0`, `V` is
a nonsingular block M-matrix, and some second-block patch is a source, `IsL1Reactive (F - V)`. -/
theorem isL1Reactive_sub_fromBlocks_diagonal_of_exists_isSourcePatch
    {F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix)
    (hsrc : ∃ j : κ₂,
      IsSourcePatch F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j)) :
    IsL1Reactive (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) := by
  obtain ⟨j, hj⟩ := hsrc; have : Nonempty (κ₁ ⊕ κ₂) := ⟨Sum.inr j⟩
  rw [isL1Reactive_iff_exists_pos_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV)]
  exact ⟨Sum.inr j,
    (patchInitialGrowthRate_sub_fromBlocks_diagonal_pos_iff_isSourcePatch F hV j).mpr hj⟩

/-- **Corollary 5.4 (block `sup'` reactivity form)**: if `[Nonempty κ₂]` and
$\max_{j \in \kappa_2} R_{\mathrm{inr}(j)} > 1$, then `0 < l1Reactivity (F - V)`. -/
theorem l1Reactivity_sub_fromBlocks_diagonal_pos_of_one_lt_sup_patchReprodNumber [Nonempty κ₂]
    {F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix)
    (hsup : 1 < Finset.univ.sup' Finset.univ_nonempty (fun j : κ₂ ↦
      patchReprodNumber F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr j))) :
    0 < l1Reactivity (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) := by
  rw [Finset.lt_sup'_iff] at hsup; obtain ⟨j, -, hj⟩ := hsup
  exact isL1Reactive_iff.mp (isL1Reactive_sub_fromBlocks_diagonal_of_exists_isSourcePatch hF hV
    ⟨j, isSourcePatch_iff.mpr hj⟩)

/-- **Corollary 5.4 (block existential attenuation form)**: if `F ≥ 0`, `V` is
a nonsingular block M-matrix, and some second-block patch is a sink, `AttenuatesL1 (F - V)`. -/
theorem attenuatesL1_sub_fromBlocks_diagonal_of_exists_isSinkPatch
    {F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix)
    (hsnk : ∃ i : κ₂,
      IsSinkPatch F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr i)) :
    AttenuatesL1 (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) := by
  obtain ⟨i, hi⟩ := hsnk; have : Nonempty (κ₁ ⊕ κ₂) := ⟨Sum.inr i⟩
  rw [attenuatesL1_iff_exists_neg_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV)]
  exact ⟨Sum.inr i,
    (patchInitialGrowthRate_sub_fromBlocks_diagonal_lt_zero_iff_isSinkPatch F hV i).mpr hi⟩

/-- **Corollary 5.4 (block `inf'` attenuation form)**: if `[Nonempty κ₂]` and
$\min_{i \in \kappa_2} R_{\mathrm{inr}(i)} < 1$, then `l1Attenuation (F - V) < 0`. -/
theorem l1Attenuation_sub_fromBlocks_diagonal_lt_zero_of_inf_patchReprodNumber_lt_one [Nonempty κ₂]
    {F : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} {V₁₁ : Matrix κ₁ κ₁ ℝ} {V₂₁ : Matrix κ₂ κ₁ ℝ} {d : κ₂ → ℝ}
    (hF : F.IsEntrywiseNonneg)
    (hV : (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)).IsNonsingularMMatrix)
    (hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : κ₂ ↦
      patchReprodNumber F (Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) (Sum.inr i)) < 1) :
    l1Attenuation (F - Matrix.fromBlocks V₁₁ 0 V₂₁ (Matrix.diagonal d)) < 0 := by
  rw [Finset.inf'_lt_iff] at hinf; obtain ⟨i, -, hi⟩ := hinf
  exact attenuatesL1_iff.mp (attenuatesL1_sub_fromBlocks_diagonal_of_exists_isSinkPatch hF hV
    ⟨i, isSinkPatch_iff.mpr hi⟩)

end BlockSum

/-- **Lemma 5.2 (`Fin n` exact identity, lines 614–641)**: if `V` is a
nonsingular M-matrix on `Fin n` with vanishing `(1, 2)` block and diagonal `(2, 2)` block, then
$\lambda_j = (R_j - 1) V_{jj}$ for `k ≤ j.1`. -/
theorem patchInitialGrowthRate_sub_eq_fin {n k : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0) {j : Fin n} (hj : k ≤ j.1) :
    patchInitialGrowthRate (F - V) j = (patchReprodNumber F V j - 1) * V j j :=
  patchInitialGrowthRate_sub_eq_of_col_offDiag_eq_zero F hV
    (fin_block_col_offDiag_eq_zero hV₁₂ hV₂₂ hj)

/-- **Lemma 5.2 (`Fin n` source equivalence)**: $\lambda_j > 0 \iff R_j > 1$
for `k ≤ j.1`. -/
theorem patchInitialGrowthRate_sub_pos_iff_isSourcePatch_fin {n k : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ) {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0) {j : Fin n} (hj : k ≤ j.1) :
    0 < patchInitialGrowthRate (F - V) j ↔ IsSourcePatch F V j := by
  rw [patchInitialGrowthRate_sub_eq_fin F hV hV₁₂ hV₂₂ hj, isSourcePatch_iff,
    mul_pos_iff_of_pos_right (hV.diag_pos j), sub_pos]

/-- **Lemma 5.2 (`Fin n` sink equivalence)**: $\lambda_j < 0 \iff R_j < 1$
for `k ≤ j.1`. -/
theorem patchInitialGrowthRate_sub_lt_zero_iff_isSinkPatch_fin {n k : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ) {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0) {j : Fin n} (hj : k ≤ j.1) :
    patchInitialGrowthRate (F - V) j < 0 ↔ IsSinkPatch F V j := by
  have hdj := hV.diag_pos j
  rw [patchInitialGrowthRate_sub_eq_fin F hV hV₁₂ hV₂₂ hj, isSinkPatch_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Corollary 5.4 (`Fin n` existential reactivity)**: under Lemma 5.2 with
`F ≥ 0`, if some `j` (`k ≤ j.1`) is a source, then `IsL1Reactive (F - V)`. -/
theorem isL1Reactive_sub_of_exists_isSourcePatch_fin {n k : ℕ}
    {F V : Matrix (Fin n) (Fin n) ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0)
    (hsrc : ∃ j : Fin n, k ≤ j.1 ∧ IsSourcePatch F V j) :
    IsL1Reactive (F - V) := by
  obtain ⟨j, hj, hRj⟩ := hsrc; have : Nonempty (Fin n) := ⟨j⟩
  rw [isL1Reactive_iff_exists_pos_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV)]
  exact ⟨j, (patchInitialGrowthRate_sub_pos_iff_isSourcePatch_fin F hV hV₁₂ hV₂₂ hj).mpr hRj⟩

/-- **Corollary 5.4 (`Fin n` `sup'` reactivity, lines 652–659)**: under Lemma
5.2 (`k < n`, `F ≥ 0`), $\max_{k \le j < n} R_j > 1$ implies `0 < l1Reactivity (F - V)`. -/
theorem l1Reactivity_sub_pos_of_one_lt_sup_patchReprodNumber_fin {n k : ℕ} (hk : k < n)
    {F V : Matrix (Fin n) (Fin n) ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0)
    (hsup : 1 < (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1).sup' (filter_le_val_nonempty hk)
      (patchReprodNumber F V)) :
    0 < l1Reactivity (F - V) := by
  rw [Finset.lt_sup'_iff] at hsup; obtain ⟨j, hj_mem, hj⟩ := hsup
  exact isL1Reactive_iff.mp (isL1Reactive_sub_of_exists_isSourcePatch_fin hF hV hV₁₂ hV₂₂
    ⟨j, (Finset.mem_filter.mp hj_mem).2, isSourcePatch_iff.mpr hj⟩)

/-- **Corollary 5.4 (`Fin n` existential attenuation)**: under Lemma 5.2 with
`F ≥ 0`, if some `i` (`k ≤ i.1`) is a sink, then `AttenuatesL1 (F - V)`. -/
theorem attenuatesL1_sub_of_exists_isSinkPatch_fin {n k : ℕ}
    {F V : Matrix (Fin n) (Fin n) ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0)
    (hsnk : ∃ i : Fin n, k ≤ i.1 ∧ IsSinkPatch F V i) :
    AttenuatesL1 (F - V) := by
  obtain ⟨i, hi, hRi⟩ := hsnk; have : Nonempty (Fin n) := ⟨i⟩
  rw [attenuatesL1_iff_exists_neg_patchInitialGrowthRate
    (isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix hF hV)]
  exact ⟨i, (patchInitialGrowthRate_sub_lt_zero_iff_isSinkPatch_fin F hV hV₁₂ hV₂₂ hi).mpr hRi⟩

/-- **Corollary 5.4 (`Fin n` `inf'` attenuation, lines 652–659)**: under Lemma
5.2 (`k < n`, `F ≥ 0`), $\min_{k \le i < n} R_i < 1$ implies `l1Attenuation (F - V) < 0`. -/
theorem l1Attenuation_sub_lt_zero_of_inf_patchReprodNumber_lt_one_fin {n k : ℕ} (hk : k < n)
    {F V : Matrix (Fin n) (Fin n) ℝ} (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix)
    (hV₁₂ : ∀ i j : Fin n, i.1 < k → k ≤ j.1 → V i j = 0)
    (hV₂₂ : ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i ≠ j → V i j = 0)
    (hinf : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).inf' (filter_le_val_nonempty hk)
      (patchReprodNumber F V) < 1) :
    l1Attenuation (F - V) < 0 := by
  rw [Finset.inf'_lt_iff] at hinf; obtain ⟨i, hi_mem, hi⟩ := hinf
  exact attenuatesL1_iff.mp (attenuatesL1_sub_of_exists_isSinkPatch_fin hF hV hV₁₂ hV₂₂
    ⟨i, (Finset.mem_filter.mp hi_mem).2, isSinkPatch_iff.mpr hi⟩)

end SourceSinkConnection

/-! ### 3. Example 3: Two-patch birth-jump system (Eq. (12)) -/

section Example3

private lemma sup_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

private lemma inf_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

/-- Two-patch birth-and-larval-dispersal matrix $F = \begin{bmatrix} b_{11} & b_{12} \\ b_{21} &
b_{22} \end{bmatrix}$ (Eq. (12)). -/
def example3BirthMatrix (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]]

/-- Definitional expansion of `example3BirthMatrix`. -/
theorem example3BirthMatrix_def (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ = Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]] := rfl

/-- Diagonal two-patch mortality matrix $V = \mathrm{diag}(d_1, d_2)$ (Eq. (12)). -/
def example3DeathMatrix (d₁ d₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₁, d₂]

/-- Definitional expansion of `example3DeathMatrix`. -/
theorem example3DeathMatrix_def (d₁ d₂ : ℝ) :
    example3DeathMatrix d₁ d₂ = Matrix.diagonal ![d₁, d₂] := rfl

/-- Explicit `2 × 2` generator $F - V$ of the two-patch birth-jump system (Eq. (12)). -/
theorem example3BirthMatrix_sub_example3DeathMatrix (b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ) :
    example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂ =
      Matrix.of ![![b₁₁ - d₁, b₁₂], ![b₂₁, b₂₂ - d₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example3BirthMatrix, example3DeathMatrix]

/-- Entrywise nonnegativity of `example3BirthMatrix` for nonnegative birth/settlement rates. -/
theorem isEntrywiseNonneg_example3BirthMatrix {b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂) :
    (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂).IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [example3BirthMatrix, hb₁₁, hb₁₂, hb₂₁, hb₂₂]

/-- `example3DeathMatrix d₁ d₂` is a nonsingular M-matrix iff `0 < d₁` and `0 < d₂`. -/
theorem isNonsingularMMatrix_example3DeathMatrix_iff {d₁ d₂ : ℝ} :
    (example3DeathMatrix d₁ d₂).IsNonsingularMMatrix ↔ 0 < d₁ ∧ 0 < d₂ := by
  rw [example3DeathMatrix_def, isNonsingularMMatrix_diagonal_iff, Fin.forall_fin_two]; rfl

/-- `example3DeathMatrix d₁ d₂` is a nonsingular M-matrix when `0 < d₁` and `0 < d₂`. -/
theorem isNonsingularMMatrix_example3DeathMatrix {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (example3DeathMatrix d₁ d₂).IsNonsingularMMatrix :=
  isNonsingularMMatrix_example3DeathMatrix_iff.mpr ⟨hd₁, hd₂⟩

private lemma inv_example3DeathMatrix {d₁ d₂ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    (example3DeathMatrix d₁ d₂)⁻¹ = Matrix.diagonal ![d₁⁻¹, d₂⁻¹] :=
  Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example3DeathMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd₁, hd₂]

/-- Explicit next-generation matrix $K = F V^{-1} = \begin{bmatrix} b_{11}/d_1 & b_{12}/d_2 \\
b_{21}/d_1 & b_{22}/d_2 \end{bmatrix}$ for Example 3 (`0 < d₁`, `0 < d₂`). -/
theorem nextGenMatrix_example3 (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    nextGenMatrix (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) =
      Matrix.of ![![b₁₁ / d₁, b₁₂ / d₂], ![b₂₁ / d₁, b₂₂ / d₂]] := by
  rw [nextGenMatrix_def, inv_example3DeathMatrix hd₁.ne' hd₂.ne']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example3BirthMatrix, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- Patch 1 reproduction number $R_1 = (b_{11} + b_{21}) / d_1$ in Example 3. -/
theorem patchReprodNumber_example3_zero (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    patchReprodNumber (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 =
      (b₁₁ + b₂₁) / d₁ := by
  rw [patchReprodNumber_def, nextGenMatrix_example3 b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂, Fin.sum_univ_two]
  simp [add_div]

/-- Patch 2 reproduction number $R_2 = (b_{12} + b_{22}) / d_2$ in Example 3. -/
theorem patchReprodNumber_example3_one (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    patchReprodNumber (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1 =
      (b₁₂ + b₂₂) / d₂ := by
  rw [patchReprodNumber_def, nextGenMatrix_example3 b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂, Fin.sum_univ_two]
  simp [add_div]

/-- Patch 1 initial growth rate $\lambda_1 = b_{11} + b_{21} - d_1$ in Example 3. -/
theorem patchInitialGrowthRate_example3_zero (b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ) :
    patchInitialGrowthRate (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) 0 =
      b₁₁ + b₂₁ - d₁ := by
  rw [patchInitialGrowthRate_eq_colSum, example3BirthMatrix_sub_example3DeathMatrix,
    Fin.sum_univ_two]; simp; ring

/-- Patch 2 initial growth rate $\lambda_2 = b_{12} + b_{22} - d_2$ in Example 3. -/
theorem patchInitialGrowthRate_example3_one (b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ) :
    patchInitialGrowthRate (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) 1 =
      b₁₂ + b₂₂ - d₂ := by
  rw [patchInitialGrowthRate_eq_colSum, example3BirthMatrix_sub_example3DeathMatrix,
    Fin.sum_univ_two]; simp; ring

/-- Patch 1 is a source ($R_1 > 1$) iff $0 < b_{11} + b_{21} - d_1$ (`0 < d₁`, `0 < d₂`). -/
theorem isSourcePatch_example3_zero_iff (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsSourcePatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 ↔
      0 < b₁₁ + b₂₁ - d₁ := by
  rw [← patchInitialGrowthRate_example3_zero b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂]
  exact (patchInitialGrowthRate_sub_diagonal_pos_iff_isSourcePatch _
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂) 0).symm

/-- Patch 2 is a source ($R_2 > 1$) iff $0 < b_{12} + b_{22} - d_2$ (`0 < d₁`, `0 < d₂`). -/
theorem isSourcePatch_example3_one_iff (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsSourcePatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1 ↔
      0 < b₁₂ + b₂₂ - d₂ := by
  rw [← patchInitialGrowthRate_example3_one b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂]
  exact (patchInitialGrowthRate_sub_diagonal_pos_iff_isSourcePatch _
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂) 1).symm

/-- Patch 1 is a sink ($R_1 < 1$) iff $b_{11} + b_{21} - d_1 < 0$ (`0 < d₁`, `0 < d₂`). -/
theorem isSinkPatch_example3_zero_iff (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsSinkPatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 ↔
      b₁₁ + b₂₁ - d₁ < 0 := by
  rw [← patchInitialGrowthRate_example3_zero b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂]
  exact (patchInitialGrowthRate_sub_diagonal_lt_zero_iff_isSinkPatch _
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂) 0).symm

/-- Patch 2 is a sink ($R_2 < 1$) iff $b_{12} + b_{22} - d_2 < 0$ (`0 < d₁`, `0 < d₂`). -/
theorem isSinkPatch_example3_one_iff (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsSinkPatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1 ↔
      b₁₂ + b₂₂ - d₂ < 0 := by
  rw [← patchInitialGrowthRate_example3_one b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂]
  exact (patchInitialGrowthRate_sub_diagonal_lt_zero_iff_isSinkPatch _
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂) 1).symm

private lemma isMetzler_example3 (b₁₁ : ℝ) {b₁₂ b₂₁ : ℝ} (b₂₂ d₁ d₂ : ℝ)
    (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂).IsMetzler := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [example3BirthMatrix, example3DeathMatrix, hb₁₂, hb₂₁] at *

/-- Closed-form $\ell_1$ reactivity of Example 3 when dispersal rates `b₁₂, b₂₁` are nonnegative. -/
theorem l1Reactivity_example3 (b₁₁ : ℝ) {b₁₂ b₂₁ : ℝ} (b₂₂ d₁ d₂ : ℝ)
    (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    l1Reactivity (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) =
      max (b₁₁ + b₂₁ - d₁) (b₁₂ + b₂₂ - d₂) := by
  rw [l1Reactivity_eq_sup_patchInitialGrowthRate (isMetzler_example3 b₁₁ b₂₂ d₁ d₂ hb₁₂ hb₂₁),
    sup_univ_fin_two, patchInitialGrowthRate_example3_zero, patchInitialGrowthRate_example3_one]

/-- Closed-form $\ell_1$ attenuation of Example 3 for nonnegative `b₁₂, b₂₁`. -/
theorem l1Attenuation_example3 (b₁₁ : ℝ) {b₁₂ b₂₁ : ℝ} (b₂₂ d₁ d₂ : ℝ)
    (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    l1Attenuation (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) =
      min (b₁₁ + b₂₁ - d₁) (b₁₂ + b₂₂ - d₂) := by
  rw [l1Attenuation_eq_inf_patchInitialGrowthRate (isMetzler_example3 b₁₁ b₂₂ d₁ d₂ hb₁₂ hb₂₁),
    inf_univ_fin_two, patchInitialGrowthRate_example3_zero, patchInitialGrowthRate_example3_one]

/-- **Example 3 source-reactivity equivalence**: for $b_{ij} \ge 0$ and $d_1, d_2 > 0$, the
two-patch system is $\ell_1$-reactive iff patch 1 or patch 2 is a source. -/
theorem isL1Reactive_example3_iff {b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ}
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsL1Reactive (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ↔
      (IsSourcePatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 ∨
        IsSourcePatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1) := by
  rw [example3DeathMatrix_def, isL1Reactive_sub_diagonal_iff_exists_isSourcePatch
    (isEntrywiseNonneg_example3BirthMatrix hb₁₁ hb₁₂ hb₂₁ hb₂₂)
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂), Fin.exists_fin_two,
    ← example3DeathMatrix_def]

/-- Explicit parameter criterion for $\ell_1$ reactivity in Example 3. -/
theorem isL1Reactive_example3_iff_lt {b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ}
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsL1Reactive (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ↔
      (d₁ < b₁₁ + b₂₁ ∨ d₂ < b₁₂ + b₂₂) := by
  rw [isL1Reactive_example3_iff hb₁₁ hb₁₂ hb₂₁ hb₂₂ hd₁ hd₂,
    isSourcePatch_example3_zero_iff b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂,
    isSourcePatch_example3_one_iff b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂, sub_pos, sub_pos]

/-- **Example 3 sink-attenuation equivalence**: for $b_{ij} \ge 0$ and $d_1, d_2 > 0$, the
two-patch system attenuates in $\ell_1$ iff patch 1 or patch 2 is a sink. -/
theorem attenuatesL1_example3_iff {b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ}
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    AttenuatesL1 (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ↔
      (IsSinkPatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 ∨
        IsSinkPatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1) := by
  rw [example3DeathMatrix_def, attenuatesL1_sub_diagonal_iff_exists_isSinkPatch
    (isEntrywiseNonneg_example3BirthMatrix hb₁₁ hb₁₂ hb₂₁ hb₂₂)
    (isNonsingularMMatrix_example3DeathMatrix hd₁ hd₂), Fin.exists_fin_two,
    ← example3DeathMatrix_def]

/-- Explicit parameter criterion for $\ell_1$ attenuation in Example 3. -/
theorem attenuatesL1_example3_iff_lt {b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ}
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    AttenuatesL1 (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ↔
      (b₁₁ + b₂₁ < d₁ ∨ b₁₂ + b₂₂ < d₂) := by
  rw [attenuatesL1_example3_iff hb₁₁ hb₁₂ hb₂₁ hb₂₂ hd₁ hd₂,
    isSinkPatch_example3_zero_iff b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂,
    isSinkPatch_example3_one_iff b₁₁ b₁₂ b₂₁ b₂₂ hd₁ hd₂, sub_neg, sub_neg]

/-- Non-vacuity witness for Example 3 (lines 700–720): $b_{11} = 1/2, b_{12} = 0, b_{21} = 1,
b_{22} = 1/2, d_1 = 1, d_2 = 2$ has patch 1 a source ($R_1 = 3/2$), patch 2 a sink ($R_2 = 1/4$),
simultaneous $\ell_1$ reactivity and attenuation, and Hurwitz stability ($\mu(A) = -1/2 < 0$). -/
theorem exists_example3_source_sink_reactive_and_hurwitzStable :
    ∃ b₁₁ b₁₂ b₂₁ b₂₂ d₁ d₂ : ℝ,
      0 ≤ b₁₁ ∧ 0 ≤ b₁₂ ∧ 0 ≤ b₂₁ ∧ 0 ≤ b₂₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      IsSourcePatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 0 ∧
      IsSinkPatch (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂) (example3DeathMatrix d₁ d₂) 1 ∧
      IsL1Reactive (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ∧
      AttenuatesL1 (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂) ∧
      (example3BirthMatrix b₁₁ b₁₂ b₂₁ b₂₂ - example3DeathMatrix d₁ d₂).IsHurwitzStable := by
  refine ⟨1 / 2, 0, 1, 1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    by rw [isSourcePatch_example3_zero_iff _ _ _ _ (by norm_num) (by norm_num)]; norm_num,
    by rw [isSinkPatch_example3_one_iff _ _ _ _ (by norm_num) (by norm_num)]; norm_num,
    by rw [isL1Reactive_example3_iff_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]; norm_num,
    by rw [attenuatesL1_example3_iff_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]; norm_num, ?_⟩
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
    Matrix.spectralAbscissa_lt_iff_forall_re_lt]
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hz
  simp only [example3BirthMatrix_sub_example3DeathMatrix, Matrix.toComplex_real, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero] at hz
  norm_num at hz
  rcases hz with hz1 | hz2 <;>
    [rw [eq_neg_of_add_eq_zero_left hz1]; rw [eq_neg_of_add_eq_zero_left hz2]] <;> norm_num

end Example3

end Papers.arxiv_2103_09747
