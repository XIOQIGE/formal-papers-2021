module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.Analysis.Matrix.SubspaceSingularValue
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2108_12658.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral and Frobenius Bounds for Nearly Decoupled Markov Chains

Formalizes Section 2.3 (*"Nearly decoupled implies small singular value"*,
`paper.tex`, lines 414–504) of Sam Cole and Steve Kirkland,
*"Clusters in Markov chains via singular vectors of Laplacian matrices"* (`arXiv:2108.12658v1`),
under standard Lean axioms:

1. **Operator norm of a row-stochastic matrix (`\label{2norm}`, L420–426)**:
   `stochastic_singularValue_zero_le_sqrt_card`, `stochastic_singularValue_zero_eq_sqrt_card_iff`
   under `[Nonempty ι]`, and the `Fin 0` hypothesis-sharpness boundary lemma
   `not_lemma_2norm_equality_iff_isEmpty`.
2. **Stochastic-difference blowup (`\label{lemma:blowup}`, L430–441)**:
   `stochastic_sub_blowup` under `[Nontrivial ι]` and the `Fin 1` hypothesis-sharpness boundary
   lemma `not_lemma_blowup_fin_one`.
3. **Operator norm of a difference of stochastic matrices (`\label{lemma:2normdiff}`, L444–451)**:
   `stochastic_sub_singularValue_zero_le` (`2 ε √n`), `stochastic_sub_singularValue_zero_le_sharp`
   (`ε √(2n)`), `singularValue_zero_smul_ones_sub_basis`, and the `Fin 2` disproof
   `not_lemma_2normdiff_equality_iff_fin_two` of the claimed `2 ε √n` equality characterization.
4. **Small Laplacian singular values (`\label{small_sing}`, L456–462)**:
   `nearlyDecoupled_laplacian_singularValues_le`,
   `nearlyDecoupled_laplacian_singularValues_le_sharp`, and
   `nearlyDecoupled_laplacian_singularValues_le_of_isIrreduciblyCompletelyDecoupled`.
5. **Frobenius lower bound and `2k × 2k` equality witness (`\label{thm:frob_sig}`, L475–504)**:
   `frobenius_sub_completelyDecoupled_ge_secondSmallest_sv`, `frobSigExampleT`, `frobSigExampleS`,
   and `frob_sig_equality_example`.

## Main declarations

- `stochastic_singularValue_zero_le_sqrt_card`, `stochastic_singularValue_zero_eq_sqrt_card_iff`,
  `not_lemma_2norm_equality_iff_isEmpty`
- `stochastic_sub_blowup`, `not_lemma_blowup_fin_one`
- `stochastic_sub_singularValue_zero_le`, `stochastic_sub_singularValue_zero_le_sharp`,
  `singularValue_zero_smul_ones_sub_basis`, `not_lemma_2normdiff_equality_iff_fin_two`
- `nearlyDecoupled_laplacian_singularValues_le`,
  `nearlyDecoupled_laplacian_singularValues_le_sharp`,
  `nearlyDecoupled_laplacian_singularValues_le_of_isIrreduciblyCompletelyDecoupled`
- `frobenius_sub_completelyDecoupled_ge_secondSmallest_sv`, `frobSigExampleT`, `frobSigExampleS`,
  `frob_sig_equality_example`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`), Section 2.3 (L414–504):
  - Lemma `\label{2norm}` (L420–426): `stochastic_singularValue_zero_le_sqrt_card`,
    `stochastic_singularValue_zero_eq_sqrt_card_iff`, `not_lemma_2norm_equality_iff_isEmpty`.
  - Lemma `\label{lemma:blowup}` (L430–441): `stochastic_sub_blowup`, `not_lemma_blowup_fin_one`.
  - Lemma `\label{lemma:2normdiff}` (L444–451): `stochastic_sub_singularValue_zero_le`,
    `stochastic_sub_singularValue_zero_le_sharp`, `singularValue_zero_smul_ones_sub_basis`,
    `not_lemma_2normdiff_equality_iff_fin_two`.
  - Theorem `\label{small_sing}` (L456–462): `nearlyDecoupled_laplacian_singularValues_le`,
    `nearlyDecoupled_laplacian_singularValues_le_sharp`,
    `nearlyDecoupled_laplacian_singularValues_le_of_isIrreduciblyCompletelyDecoupled`.
  - Theorem `\label{thm:frob_sig}` (L475–495) & Example (L498–504):
    `frobenius_sub_completelyDecoupled_ge_secondSmallest_sv`, `frobSigExampleT`, `frobSigExampleS`,
    `frob_sig_equality_example`.

## Formalization Notes

- **Lemma `\label{lemma:2normdiff}` (`arXiv:2108.12658v1`, L444–450)**: For `j₁ ≠ j₂` and `ε > 0`,
  `E = ε 1 (e_{j₁}ᵀ - e_{j₂}ᵀ)` has `σ₀(E) = ε √(2n) < 2 ε √n` rather than `2 ε √n`
  (`singularValue_zero_smul_ones_sub_basis`, `not_lemma_2normdiff_equality_iff_fin_two`), and in
  fact `σ₀(E) ≤ ε √(2n)` holds for every difference of row-stochastic matrices
  (`stochastic_sub_singularValue_zero_le_sharp`).
-/

public section

namespace Papers.arxiv_2108_12658

open Module
open scoped Matrix InnerProductSpace

/-! ### 1. Operator Norm of a Row-Stochastic Matrix -/

section StochasticTwoNorm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma sum_sq_singularValues_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ∑ r : Fin (Fintype.card ι), (A.toEuclideanLin).singularValues r ^ 2 =
      ∑ i : ι, ∑ k : ι, A i k ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let e := EuclideanSpace.basisFun ι ℝ
  have hF : ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) A.toEuclideanLin := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hsq : ‖A‖ ^ 2 =
      ∑ r : Fin (finrank ℝ (EuclideanSpace ℝ ι)), (A.toEuclideanLin).singularValues r ^ 2 := by
    rw [hF, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  have hreindex :
      (∑ r : Fin (finrank ℝ (EuclideanSpace ℝ ι)), (A.toEuclideanLin).singularValues r ^ 2) =
        ∑ r : Fin (Fintype.card ι), (A.toEuclideanLin).singularValues r ^ 2 :=
    Fintype.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι))) _ _ fun _ ↦ rfl
  rw [← hreindex, ← hsq, frobenius_norm_sq_eq_sum_sq]

private lemma norm_toEuclideanLin_le_singularValues_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ (A.toEuclideanLin).singularValues 0 * ‖x‖ := by
  refine A.toEuclideanLin.norm_apply_le_singularValues_mul_norm ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  exact fun i hi ↦ absurd (Nat.zero_le (i : ℕ)) hi

private lemma row_sum_sq_le_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) (i : ι) :
    ∑ k : ι, T i k ^ 2 ≤ 1 := by
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Matrix.sum_row_of_mem_rowStochastic hT i)
  nlinarith [Matrix.nonneg_of_mem_rowStochastic hT (i := i) (j := k),
    Matrix.le_one_of_mem_rowStochastic hT (i := i) (j := k)]

/-- For every row-stochastic matrix `T` on `ι`,
`(T.toEuclideanLin).singularValues 0 ≤ Real.sqrt (Fintype.card ι)`. -/
theorem stochastic_singularValue_zero_le_sqrt_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    (T.toEuclideanLin).singularValues 0 ≤ Real.sqrt (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [(T.toEuclideanLin).singularValues_of_finrank_le (by simp [finrank_euclideanSpace])]
    exact Real.sqrt_nonneg _
  | inr _ =>
    refine Real.le_sqrt_of_sq_le ?_
    let r₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    calc (T.toEuclideanLin).singularValues 0 ^ 2
        ≤ ∑ r : Fin (Fintype.card ι), (T.toEuclideanLin).singularValues r ^ 2 :=
          Finset.single_le_sum
            (f := fun r : Fin (Fintype.card ι) ↦ (T.toEuclideanLin).singularValues r ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
      _ = ∑ i : ι, ∑ k : ι, T i k ^ 2 := sum_sq_singularValues_eq_sum_sq T
      _ ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ row_sum_sq_le_one_of_mem_rowStochastic hT i
      _ = Fintype.card ι := by simp

private lemma singularValues_one_identity_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin).singularValues 1 = 1 := by
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hanti : Antitone fun k : Fin 2 ↦ ‖(![1, 1] : Fin 2 → ℝ) (Equiv.refl (Fin 2) k)‖ :=
    fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp
  simpa using Matrix.singularValues_toLin_diagonal
    (EuclideanSpace.basisFun (Fin 2) ℝ) (![1, 1] : Fin 2 → ℝ) (Equiv.refl _) hanti 1

/-- On a nonempty finite state space `ι`, `(T.toEuclideanLin).singularValues 0 = √(card ι)` holds
if and only if `T = 1 eⱼᵀ` for some column `j : ι`. -/
theorem stochastic_singularValue_zero_eq_sqrt_card_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    (T.toEuclideanLin).singularValues 0 = Real.sqrt (Fintype.card ι) ↔
      ∃ j : ι, T = Matrix.of fun _ k ↦ if k = j then 1 else 0 := by
  constructor
  · intro heq
    let r₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have hsq0 : (T.toEuclideanLin).singularValues 0 ^ 2 = (Fintype.card ι : ℝ) := by
      rw [heq, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum_sv :
        ∑ r : Fin (Fintype.card ι), (T.toEuclideanLin).singularValues r ^ 2 = Fintype.card ι := by
      refine le_antisymm ?_ ?_
      · rw [sum_sq_singularValues_eq_sum_sq]
        exact (Finset.sum_le_sum fun i _ ↦
          row_sum_sq_le_one_of_mem_rowStochastic hT i).trans_eq (by simp)
      · rw [← hsq0]
        exact Finset.single_le_sum
          (f := fun r : Fin (Fintype.card ι) ↦ (T.toEuclideanLin).singularValues r ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
    have hrow_sq_eq : ∀ i : ι, ∑ k : ι, T i k ^ 2 = 1 := by
      have hdiff : ∑ i : ι, (1 - ∑ k : ι, T i k ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ← sum_sq_singularValues_eq_sum_sq, hsum_sv]; simp
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (row_sum_sq_le_one_of_mem_rowStochastic hT i)).mp hdiff
      exact fun i ↦ by linarith [hall i (Finset.mem_univ i)]
    have hentry_dichot : ∀ i k : ι, T i k = 0 ∨ T i k = 1 := fun i k ↦ by
      have hdiff : ∑ m : ι, (T i m - T i m ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hT i, hrow_sq_eq i,
          sub_self]
      have hterm_nonneg : ∀ m ∈ (Finset.univ : Finset ι), 0 ≤ T i m - T i m ^ 2 := fun m _ ↦ by
        nlinarith [Matrix.nonneg_of_mem_rowStochastic hT (i := i) (j := m),
          Matrix.le_one_of_mem_rowStochastic hT (i := i) (j := m)]
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff k (Finset.mem_univ k)
      rcases mul_eq_zero.mp (show T i k * (1 - T i k) = 0 by linarith) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hex_col : ∀ i : ι, ∃ j : ι, T i j = 1 := fun i ↦ by
      by_contra hnone; push Not at hnone
      have hall0 : ∀ k : ι, T i k = 0 := fun k ↦ (hentry_dichot i k).resolve_right (hnone k)
      have hsum := Matrix.sum_row_of_mem_rowStochastic hT i; simp [hall0] at hsum
    choose f hf using hex_col
    have hrow_eq : ∀ i k : ι, T i k = if k = f i then 1 else 0 := fun i k ↦ by
      split_ifs with hk
      · subst hk; exact hf i
      · by_contra hne0
        have hk1 : T i k = 1 := (hentry_dichot i k).resolve_left hne0
        have hpair : T i (f i) + T i k ≤ ∑ m : ι, T i m := by
          rw [← Finset.sum_pair (Ne.symm hk) (f := fun m ↦ T i m)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hT
        rw [hf i, hk1, Matrix.sum_row_of_mem_rowStochastic hT i] at hpair; linarith
    have hsv1 : (T.toEuclideanLin).singularValues 1 = 0 := by
      by_cases hcard : 2 ≤ Fintype.card ι
      · let r₁ : Fin (Fintype.card ι) := ⟨1, hcard⟩
        have hr10 : r₁ ≠ r₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [r₁, r₀] at hv
        have herase := Finset.add_sum_erase Finset.univ
          (fun r : Fin (Fintype.card ι) ↦ (T.toEuclideanLin).singularValues r ^ 2)
          (Finset.mem_univ r₀)
        rw [hsum_sv] at herase
        have herase0 :
            ∑ r ∈ Finset.univ.erase r₀, (T.toEuclideanLin).singularValues r ^ 2 = 0 := by
          change (T.toEuclideanLin).singularValues 0 ^ 2 + _ = _ at herase; linarith [hsq0]
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          herase0 r₁ (Finset.mem_erase.mpr ⟨hr10, Finset.mem_univ _⟩))
      · exact (T.toEuclideanLin).singularValues_of_finrank_le
          (by rw [finrank_euclideanSpace]; omega)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨f i₀, ?_⟩
    have hf_const : ∀ i : ι, f i = f i₀ := fun i ↦ by
      by_contra hne
      have hi_ne : i ≠ i₀ := fun h ↦ hne (congrArg f h)
      have hinj_pair : ∀ {u v : ι}, u ≠ v → Function.Injective (![u, v] : Fin 2 → ι) := by
        intro u v huv a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (by simpa using hab) huv
        · exact absurd (by simpa using hab.symm) huv
        · rfl
      have hsub_id : T.submatrix ![i, i₀] ![f i, f i₀] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hrow_eq, hne, Ne.symm hne]
      have hle := Matrix.singularValues_toEuclideanLin_submatrix_le T
        (hinj_pair hi_ne) (hinj_pair hne) 1
      rw [hsub_id, singularValues_one_identity_fin_two, hsv1] at hle; linarith
    ext i k; simp [hrow_eq i k, hf_const i]
  · rintro ⟨j, rfl⟩
    refine le_antisymm (stochastic_singularValue_zero_le_sqrt_card hT) ?_
    let M : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = j then 1 else 0
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j 1)
    have hx_sq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x, Pi.single_apply]
    have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    have hMx_sq : ‖M.toEuclideanLin x‖ ^ 2 = (Fintype.card ι : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hentry : ∀ i : ι, (M.toEuclideanLin x).ofLp i = 1 := fun i ↦ by
        change (M *ᵥ Pi.single j 1) i = 1; simp [M]
      simp [hentry]
    have hle := norm_toEuclideanLin_le_singularValues_zero M x
    rw [hx_norm, mul_one] at hle
    refine Real.sqrt_le_iff.mpr ⟨LinearMap.singularValues_nonneg _ _, ?_⟩
    rw [← hMx_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Boundary counterexample on `Fin 0`: `T = 0` is row-stochastic and satisfies `σ₀(T) = 0 = √0`,
while no column index `j : Fin 0` exists. -/
theorem not_lemma_2norm_equality_iff_isEmpty :
    ∃ T : Matrix (Fin 0) (Fin 0) ℝ,
      T ∈ Matrix.rowStochastic ℝ (Fin 0) ∧
      (T.toEuclideanLin).singularValues 0 = Real.sqrt (Fintype.card (Fin 0)) ∧
      ¬ ∃ j : Fin 0, T = Matrix.of fun _ k ↦ if k = j then 1 else 0 := by
  refine ⟨0, ⟨fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩, ?_, fun ⟨j, _⟩ ↦ Fin.elim0 j⟩
  rw [((0 : Matrix (Fin 0) (Fin 0) ℝ).toEuclideanLin).singularValues_of_finrank_le (by simp)]; simp

end StochasticTwoNorm

/-! ### 2. Blowup of Stochastic Matrix Differences -/

section StochasticBlowup

private lemma maxRowL1Norm_le_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    Matrix.maxRowL1Norm T ≤ 1 := by
  refine (Matrix.maxRowL1Norm_le_iff T).mpr ⟨zero_le_one, fun i ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  have hrow : ∑ j : ι, ‖T i j‖ = ∑ j : ι, T i j := Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hT)]
  rw [hrow, Matrix.sum_row_of_mem_rowStochastic hT i]

private lemma maxRowL1Norm_sub_le_two_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T₁ T₂ : Matrix ι ι ℝ} (hT₁ : T₁ ∈ Matrix.rowStochastic ℝ ι)
    (hT₂ : T₂ ∈ Matrix.rowStochastic ℝ ι) :
    Matrix.maxRowL1Norm (T₁ - T₂) ≤ 2 := by
  calc Matrix.maxRowL1Norm (T₁ - T₂)
      = Matrix.maxRowL1Norm (T₁ + -T₂) := by rw [sub_eq_add_neg]
    _ ≤ Matrix.maxRowL1Norm T₁ + Matrix.maxRowL1Norm (-T₂) := Matrix.maxRowL1Norm_add_le _ _
    _ = Matrix.maxRowL1Norm T₁ + Matrix.maxRowL1Norm T₂ := by rw [Matrix.maxRowL1Norm_neg]
    _ ≤ 1 + 1 := add_le_add (maxRowL1Norm_le_one_of_mem_rowStochastic hT₁)
        (maxRowL1Norm_le_one_of_mem_rowStochastic hT₂)
    _ = 2 := by norm_num

private lemma ones_basis_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    (Matrix.of fun (_ : ι) k ↦ if k = j then (1 : ℝ) else 0) ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ k ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun _ ↦ by simp⟩

private lemma sum_eq_add_of_eq_zero_off_pair {ι : Type*} [Fintype ι]
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂) {f : ι → ℝ} (hf : ∀ k, k ≠ j₁ → k ≠ j₂ → f k = 0) :
    ∑ k : ι, f k = f j₁ + f j₂ := by
  classical
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) f hj₂_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase j₁).erase j₂, f k = 0 := Finset.sum_eq_zero fun k hk ↦
    hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  rw [hrest, add_zero]

private lemma maxRowL1Norm_ones_sub_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    Matrix.maxRowL1Norm
      (Matrix.of fun (_ : ι) k ↦ (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0)) =
      2 := by
  let E₀ : Matrix ι ι ℝ :=
    Matrix.of fun _ k ↦ (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0)
  have hrow : ∀ i : ι, Matrix.rowL1Norm E₀ i = 2 := fun i ↦ by
    rw [Matrix.rowL1Norm_def, sum_eq_add_of_eq_zero_off_pair hne
      (fun k hk₁ hk₂ ↦ by simp [E₀, hk₁, hk₂])]
    simp [E₀, hne, hne.symm]; norm_num
  exact le_antisymm
    ((Matrix.maxRowL1Norm_le_iff E₀).mpr ⟨by norm_num, fun i ↦ (hrow i).le⟩)
    (by simpa [hrow j₁] using Matrix.rowL1Norm_le_maxRowL1Norm E₀ j₁)

private lemma pos_part_sub_neg_part (x : ℝ) : max x 0 - (-min x 0) = x := by
  linarith [max_add_min x 0]

private lemma pos_part_add_neg_part (x : ℝ) : max x 0 + (-min x 0) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, min_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, min_eq_left hx, abs_of_nonpos hx]; ring

private lemma zero_sum_pos_neg_bounds {ι : Type*} [Fintype ι] {v : ι → ℝ} {r : ℝ}
    (hsum : ∑ k : ι, v k = 0) (hl1 : ∑ k : ι, ‖v k‖ ≤ 2 * r) :
    (∑ k : ι, max (v k) 0 = ∑ k : ι, -min (v k) 0) ∧ (∑ k : ι, max (v k) 0 ≤ r) := by
  have heq : ∑ k : ι, max (v k) 0 = ∑ k : ι, -min (v k) 0 := by
    have hdiff : ∑ k : ι, (max (v k) 0 - (-min (v k) 0)) = 0 := by
      simp_rw [pos_part_sub_neg_part]; exact hsum
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  have hle : ∑ k : ι, max (v k) 0 ≤ r := by
    have habs : ∑ k : ι, (max (v k) 0 + (-min (v k) 0)) ≤ 2 * r := by
      have hc : ∀ k, max (v k) 0 + (-min (v k) 0) = ‖v k‖ := fun k ↦ by
        rw [Real.norm_eq_abs]; exact pos_part_add_neg_part (v k)
      simp_rw [hc]; exact hl1
    rw [Finset.sum_add_distrib, ← heq] at habs; linarith
  exact ⟨heq, hle⟩

/-- For any two row-stochastic matrices `T₁, T₂` on a nontrivial finite state space `ι`
(`2 ≤ Fintype.card ι`) with `E := T₁ - T₂` and `ε := Matrix.maxRowL1Norm E / 2`, there exist
`E' : Matrix ι ι ℝ` and `T₁', T₂' ∈ Matrix.rowStochastic ℝ ι` such that `E = ε • E'`,
`Matrix.maxRowL1Norm E' = 2`, `0 ≤ ε`, `ε ≤ 1`, and `E' = T₁' - T₂'`. -/
theorem stochastic_sub_blowup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {T₁ T₂ : Matrix ι ι ℝ} (hT₁ : T₁ ∈ Matrix.rowStochastic ℝ ι)
    (hT₂ : T₂ ∈ Matrix.rowStochastic ℝ ι) :
    let E : Matrix ι ι ℝ := T₁ - T₂
    let ε : ℝ := Matrix.maxRowL1Norm E / 2
    ∃ E' T₁' T₂' : Matrix ι ι ℝ,
      T₁' ∈ Matrix.rowStochastic ℝ ι ∧ T₂' ∈ Matrix.rowStochastic ℝ ι ∧
      E = ε • E' ∧ Matrix.maxRowL1Norm E' = 2 ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ E' = T₁' - T₂' := by
  dsimp only
  set E : Matrix ι ι ℝ := T₁ - T₂ with hE_def
  set ε : ℝ := Matrix.maxRowL1Norm E / 2 with hε_def
  have hε0 : 0 ≤ ε := div_nonneg (Matrix.maxRowL1Norm_nonneg E) (by norm_num)
  have hε1 : ε ≤ 1 := by
    have h2 := maxRowL1Norm_sub_le_two_of_mem_rowStochastic hT₁ hT₂
    rw [← hE_def] at h2; linarith [hε_def]
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  by_cases hε_zero : ε = 0
  · have hmax0 : Matrix.maxRowL1Norm E = 0 := by linarith [hε_def]
    have hE0 : E = 0 := by
      ext i j
      have hrow0 : Matrix.rowL1Norm E i ≤ 0 :=
        (Matrix.rowL1Norm_le_maxRowL1Norm E i).trans_eq hmax0
      rw [Matrix.rowL1Norm_def] at hrow0
      exact norm_le_zero_iff.mp
        ((Finset.single_le_sum (fun k _ ↦ norm_nonneg (E i k)) (Finset.mem_univ j)).trans hrow0)
    let T₁' : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = i₀ then 1 else 0
    let T₂' : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = i₁ then 1 else 0
    refine ⟨T₁' - T₂', T₁', T₂', ones_basis_mem_rowStochastic i₀, ones_basis_mem_rowStochastic i₁,
      by rw [hE0, hε_zero, zero_smul], ?_, hε0, hε1, rfl⟩
    have hEq : T₁' - T₂' = Matrix.of fun (_ : ι) k ↦
        (if k = i₀ then (1 : ℝ) else 0) - (if k = i₁ then 1 else 0) := by ext; rfl
    rw [hEq]; exact maxRowL1Norm_ones_sub_basis hi₀₁
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    let E' : Matrix ι ι ℝ := ε⁻¹ • E
    have hE_smul : E = ε • E' := by rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
    have hE'_norm : Matrix.maxRowL1Norm E' = 2 := by
      have hE_max : Matrix.maxRowL1Norm E = 2 * ε := by linarith [hε_def]
      rw [Matrix.maxRowL1Norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0), hE_max]
      field_simp [hε_pos.ne']
    have hrow_bounds : ∀ j : ι,
        (∑ k : ι, max (E' j k) 0 = ∑ k : ι, -min (E' j k) 0) ∧
        (∑ k : ι, max (E' j k) 0 ≤ 1) := fun j ↦ by
      refine zero_sum_pos_neg_bounds ?_ ?_
      · simp only [E', hE_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hT₁ j,
          Matrix.sum_row_of_mem_rowStochastic hT₂ j, sub_self, mul_zero]
      · rw [← Matrix.rowL1Norm_def]
        exact (Matrix.rowL1Norm_le_maxRowL1Norm E' j).trans_eq (by linarith [hE'_norm])
    let T₁' : Matrix ι ι ℝ :=
      Matrix.of fun j k ↦ max (E' j k) 0 + if k = i₀ then 1 - ∑ m : ι, max (E' j m) 0 else 0
    let T₂' : Matrix ι ι ℝ :=
      Matrix.of fun j k ↦ -min (E' j k) 0 + if k = i₀ then 1 - ∑ m : ι, -min (E' j m) 0 else 0
    have hT₁' : T₁' ∈ Matrix.rowStochastic ℝ ι := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
      · simp only [T₁', Matrix.of_apply]
        split_ifs
        · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr (hrow_bounds j).2)
        · exact add_nonneg (le_max_right _ _) le_rfl
      · simp only [T₁', Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
    have hT₂' : T₂' ∈ Matrix.rowStochastic ℝ ι := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
      · simp only [T₂', Matrix.of_apply]
        have hneg : 0 ≤ -min (E' j k) 0 := neg_nonneg.mpr (min_le_right _ _)
        have hneg_le : ∑ m : ι, -min (E' j m) 0 ≤ 1 := (hrow_bounds j).1 ▸ (hrow_bounds j).2
        split_ifs
        · exact add_nonneg hneg (sub_nonneg.mpr hneg_le)
        · linarith
      · simp only [T₂', Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
    have hE'_sub : E' = T₁' - T₂' := by
      ext j k; simp only [T₁', T₂', Matrix.sub_apply, Matrix.of_apply, ← (hrow_bounds j).1]
      linarith [pos_part_sub_neg_part (E' j k)]
    exact ⟨E', T₁', T₂', hT₁', hT₂', hE_smul, hE'_norm, hε0, hε1, hE'_sub⟩

/-- Counterexample on `Fin 1`: `T₁' - T₂' = 0` for all `T₁', T₂' ∈ rowStochastic ℝ (Fin 1)`, so
`Matrix.maxRowL1Norm E' = 2` is impossible. -/
theorem not_lemma_blowup_fin_one :
    (∀ T₁' T₂' : Matrix (Fin 1) (Fin 1) ℝ,
      T₁' ∈ Matrix.rowStochastic ℝ (Fin 1) → T₂' ∈ Matrix.rowStochastic ℝ (Fin 1) →
      T₁' - T₂' = 0) ∧
    ¬ ∃ E' T₁' T₂' : Matrix (Fin 1) (Fin 1) ℝ,
        T₁' ∈ Matrix.rowStochastic ℝ (Fin 1) ∧ T₂' ∈ Matrix.rowStochastic ℝ (Fin 1) ∧
        Matrix.maxRowL1Norm E' = 2 ∧ E' = T₁' - T₂' := by
  have hsub0 : ∀ T₁' T₂' : Matrix (Fin 1) (Fin 1) ℝ,
      T₁' ∈ Matrix.rowStochastic ℝ (Fin 1) → T₂' ∈ Matrix.rowStochastic ℝ (Fin 1) →
      T₁' - T₂' = 0 := fun T₁' T₂' h1 h2 ↦ by
    have hr1 := Matrix.sum_row_of_mem_rowStochastic h1 0
    have hr2 := Matrix.sum_row_of_mem_rowStochastic h2 0
    simp only [Fin.sum_univ_one] at hr1 hr2
    ext i j; fin_cases i; fin_cases j; simp [hr1, hr2]
  refine ⟨hsub0, fun ⟨E', T₁', T₂', h1, h2, hnorm, hEq⟩ ↦ ?_⟩
  subst hEq; rw [hsub0 T₁' T₂' h1 h2, Matrix.maxRowL1Norm_zero] at hnorm; norm_num at hnorm

end StochasticBlowup

/-! ### 3. Operator Norm of a Difference of Stochastic Matrices -/

section StochasticDiffTwoNorm

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) : ∑ j : ι, a j ^ 2 ≤ (∑ j : ι, a j) ^ 2 := by
  rw [sq (∑ j : ι, a j), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq]; exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_univ j)) (ha j)

/-- Sharp operator-norm bound on stochastic differences: for `T₁, T₂ ∈ rowStochastic ℝ ι` with
`E := T₁ - T₂` and `ε := Matrix.maxRowL1Norm E / 2`,
`(E.toEuclideanLin).singularValues 0 ≤ ε * Real.sqrt (2 * Fintype.card ι)`. -/
theorem stochastic_sub_singularValue_zero_le_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T₁ T₂ : Matrix ι ι ℝ} (hT₁ : T₁ ∈ Matrix.rowStochastic ℝ ι)
    (hT₂ : T₂ ∈ Matrix.rowStochastic ℝ ι) :
    let E : Matrix ι ι ℝ := T₁ - T₂
    let ε : ℝ := Matrix.maxRowL1Norm E / 2
    (E.toEuclideanLin).singularValues 0 ≤ ε * Real.sqrt (2 * Fintype.card ι) := by
  dsimp only
  set E : Matrix ι ι ℝ := T₁ - T₂ with hE_def
  set ε : ℝ := Matrix.maxRowL1Norm E / 2 with hε_def
  have hε0 : 0 ≤ ε := div_nonneg (Matrix.maxRowL1Norm_nonneg E) (by norm_num)
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [(E.toEuclideanLin).singularValues_of_finrank_le (by simp [finrank_euclideanSpace])]
    exact mul_nonneg hε0 (Real.sqrt_nonneg _)
  | inr _ =>
    refine (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _)
      (mul_nonneg hε0 (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    let r₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have hrow_sq : ∀ i : ι, ∑ j : ι, E i j ^ 2 ≤ 2 * ε ^ 2 := fun i ↦ by
      have hpq : (∑ j : ι, max (E i j) 0 = ∑ j : ι, -min (E i j) 0) ∧
          ∑ j : ι, max (E i j) 0 ≤ ε := by
        refine zero_sum_pos_neg_bounds ?_ ?_
        · simp only [hE_def, Matrix.sub_apply, Finset.sum_sub_distrib,
            Matrix.sum_row_of_mem_rowStochastic hT₁ i,
            Matrix.sum_row_of_mem_rowStochastic hT₂ i, sub_self]
        · rw [← Matrix.rowL1Norm_def]; linarith [Matrix.rowL1Norm_le_maxRowL1Norm E i, hε_def]
      have hp_sq : ∑ j : ι, (max (E i j) 0) ^ 2 ≤ ε ^ 2 :=
        (sum_sq_le_sq_sum_of_nonneg fun _ ↦ le_max_right _ _).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hpq.2 2)
      have hq_sq : ∑ j : ι, (-min (E i j) 0) ^ 2 ≤ ε ^ 2 :=
        (sum_sq_le_sq_sum_of_nonneg fun _ ↦ neg_nonneg.mpr (min_le_right _ _)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ neg_nonneg.mpr (min_le_right _ _))
            (hpq.1 ▸ hpq.2) 2)
      have hpq_sq : ∀ j, E i j ^ 2 = (max (E i j) 0) ^ 2 + (-min (E i j) 0) ^ 2 := fun j ↦ by
        rcases le_total 0 (E i j) with h | h
        · rw [max_eq_left h, min_eq_right h]; ring
        · rw [max_eq_right h, min_eq_left h]; ring
      calc ∑ j : ι, E i j ^ 2
          = ∑ j : ι, (max (E i j) 0) ^ 2 + ∑ j : ι, (-min (E i j) 0) ^ 2 := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hpq_sq j
        _ ≤ ε ^ 2 + ε ^ 2 := add_le_add hp_sq hq_sq
        _ = 2 * ε ^ 2 := by ring
    calc (E.toEuclideanLin).singularValues 0 ^ 2
        ≤ ∑ r : Fin (Fintype.card ι), (E.toEuclideanLin).singularValues r ^ 2 :=
          Finset.single_le_sum
            (f := fun r : Fin (Fintype.card ι) ↦ (E.toEuclideanLin).singularValues r ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
      _ = ∑ i : ι, ∑ j : ι, E i j ^ 2 := sum_sq_singularValues_eq_sum_sq E
      _ ≤ ∑ _i : ι, (2 * ε ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = ε ^ 2 * (2 * Fintype.card ι) := by simp; ring

/-- Blowup operator-norm bound on stochastic differences: for `T₁, T₂ ∈ rowStochastic ℝ ι` with
`E := T₁ - T₂` and `ε := Matrix.maxRowL1Norm E / 2`,
`(E.toEuclideanLin).singularValues 0 ≤ 2 * ε * Real.sqrt (Fintype.card ι)`. -/
theorem stochastic_sub_singularValue_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T₁ T₂ : Matrix ι ι ℝ} (hT₁ : T₁ ∈ Matrix.rowStochastic ℝ ι)
    (hT₂ : T₂ ∈ Matrix.rowStochastic ℝ ι) :
    let E : Matrix ι ι ℝ := T₁ - T₂
    let ε : ℝ := Matrix.maxRowL1Norm E / 2
    (E.toEuclideanLin).singularValues 0 ≤ 2 * ε * Real.sqrt (Fintype.card ι) := by
  dsimp only
  set E : Matrix ι ι ℝ := T₁ - T₂
  set ε : ℝ := Matrix.maxRowL1Norm E / 2
  have hε0 : 0 ≤ ε := div_nonneg (Matrix.maxRowL1Norm_nonneg E) (by norm_num)
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨E', T₁', T₂', hT₁', hT₂', hE_smul, _, _, _, hE'_sub⟩ := stochastic_sub_blowup hT₁ hT₂
    change E = ε • E' at hE_smul
    have hsmul_lin : E.toEuclideanLin = ε • E'.toEuclideanLin := by
      rw [hE_smul, Matrix.toEuclideanLin, map_smul]
    have hsv_smul :
        (E.toEuclideanLin).singularValues 0 = ε * (E'.toEuclideanLin).singularValues 0 := by
      rw [hsmul_lin, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg hε0]
    have hsv_sub : (E'.toEuclideanLin).singularValues 0 ≤
        (T₁'.toEuclideanLin).singularValues 0 + (T₂'.toEuclideanLin).singularValues 0 := by
      rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
        ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
        ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
      have hlin_sub : LinearMap.toContinuousLinearMap E'.toEuclideanLin =
          LinearMap.toContinuousLinearMap T₁'.toEuclideanLin -
            LinearMap.toContinuousLinearMap T₂'.toEuclideanLin := by
        ext x; simp [hE'_sub, Matrix.toEuclideanLin]
      rw [hlin_sub]; exact norm_sub_le _ _
    have hsum_le : (E'.toEuclideanLin).singularValues 0 ≤ 2 * Real.sqrt (Fintype.card ι) := by
      linarith [hsv_sub, stochastic_singularValue_zero_le_sqrt_card hT₁',
        stochastic_singularValue_zero_le_sqrt_card hT₂']
    rw [hsv_smul]; exact (mul_le_mul_of_nonneg_left hsum_le hε0).trans_eq (by ring)
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hE0 : E = 0 := by
      ext i j; cases hsub.elim i j
      have hr1 := Matrix.sum_row_of_mem_rowStochastic hT₁ i
      have hr2 := Matrix.sum_row_of_mem_rowStochastic hT₂ i
      have huniv : (Finset.univ : Finset ι) = {i} := by ext k; simp [hsub.elim k i]
      rw [huniv, Finset.sum_singleton] at hr1 hr2; simp [E, hr1, hr2]
    have hlin0 : E.toEuclideanLin = 0 := by rw [hE0, Matrix.toEuclideanLin, map_zero]
    rw [hlin0, LinearMap.singularValues_zero, Finsupp.zero_apply]; positivity

/-- Exact largest singular value of `E = ε • 1 (e_{j₁}ᵀ - e_{j₂}ᵀ)` for `j₁ ≠ j₂` and `0 ≤ ε`:
`(E.toEuclideanLin).singularValues 0 = ε * Real.sqrt (2 * Fintype.card ι)`. -/
theorem singularValue_zero_smul_ones_sub_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂) {ε : ℝ} (hε : 0 ≤ ε) :
    let E : Matrix ι ι ℝ :=
      ε • Matrix.of fun _ k ↦ (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0)
    (E.toEuclideanLin).singularValues 0 = ε * Real.sqrt (2 * Fintype.card ι) := by
  dsimp only
  let T₁ : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = j₁ then 1 else 0
  let T₂ : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = j₂ then 1 else 0
  let E₀ : Matrix ι ι ℝ := T₁ - T₂
  have hE₀_eq : E₀ = Matrix.of fun (_ : ι) k ↦
      (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0) := by ext; rfl
  have hE₀_sv : (E₀.toEuclideanLin).singularValues 0 = Real.sqrt (2 * Fintype.card ι) := by
    refine le_antisymm ?_ ?_
    · have hsharp := stochastic_sub_singularValue_zero_le_sharp
        (ones_basis_mem_rowStochastic j₁) (ones_basis_mem_rowStochastic j₂)
      dsimp only at hsharp
      have hmax : Matrix.maxRowL1Norm (T₁ - T₂) = 2 := by
        change Matrix.maxRowL1Norm E₀ = 2; rw [hE₀_eq]; exact maxRowL1Norm_ones_sub_basis hne
      rw [hmax] at hsharp; linarith
    · let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j₁ 1 - Pi.single j₂ 1)
      have hx_sq : ‖x‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, sum_eq_add_of_eq_zero_off_pair hne
          (fun k hk₁ hk₂ ↦ by simp [x, hk₁, hk₂])]
        have hj₁ : ‖x.ofLp j₁‖ ^ 2 = 1 := by simp [x, hne]
        have hj₂ : ‖x.ofLp j₂‖ ^ 2 = 1 := by simp [x, hne.symm]
        rw [hj₁, hj₂]; norm_num
      have hE₀x_sq : ‖E₀.toEuclideanLin x‖ ^ 2 = 4 * (Fintype.card ι : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        have hentry : ∀ i : ι, (E₀.toEuclideanLin x).ofLp i = 2 := fun i ↦ by
          change (E₀ *ᵥ (Pi.single j₁ 1 - Pi.single j₂ 1)) i = 2
          rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
          simp [hE₀_eq, hne, hne.symm]; norm_num
        simp [hentry]; ring
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _)
        (norm_toEuclideanLin_le_singularValues_zero E₀ x) 2
      rw [hE₀x_sq, mul_pow, hx_sq] at hsq_le
      exact Real.sqrt_le_iff.mpr ⟨LinearMap.singularValues_nonneg _ _, by linarith⟩
  have hsmul : (ε • Matrix.of fun (_ : ι) k ↦
      (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0)).toEuclideanLin =
      ε • E₀.toEuclideanLin := by rw [← hE₀_eq, Matrix.toEuclideanLin, map_smul]
  rw [hsmul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
    Real.norm_of_nonneg hε, hE₀_sv]

/-- Concrete `Fin 2` disproof of the `2 ε √n` equality characterization: for `T₁ = 1 e₀ᵀ` and
`T₂ = 1 e₁ᵀ`, `E = T₁ - T₂ = ε • 1 (e₀ᵀ - e₁ᵀ)` with `ε = 1 > 0` satisfies
`σ₀(E) = 2 < 2 * √2 = 2 * ε * √(card (Fin 2))`. -/
theorem not_lemma_2normdiff_equality_iff_fin_two :
    (∃ T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ,
      T₁ ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ T₂ ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      let E := T₁ - T₂
      let ε := Matrix.maxRowL1Norm E / 2
      ε = 1 ∧
      E = ε • Matrix.of (fun _ k : Fin 2 ↦
        (if k = 0 then (1 : ℝ) else 0) - (if k = 1 then 1 else 0)) ∧
      (E.toEuclideanLin).singularValues 0 = 2 ∧
      (E.toEuclideanLin).singularValues 0 < 2 * ε * Real.sqrt (Fintype.card (Fin 2))) ∧
    ¬ (∀ T₁ T₂ : Matrix (Fin 2) (Fin 2) ℝ,
        T₁ ∈ Matrix.rowStochastic ℝ (Fin 2) → T₂ ∈ Matrix.rowStochastic ℝ (Fin 2) →
        let E := T₁ - T₂
        let ε := Matrix.maxRowL1Norm E / 2
        ((E.toEuclideanLin).singularValues 0 = 2 * ε * Real.sqrt (Fintype.card (Fin 2)) ↔
          ∃ j₁ j₂ : Fin 2, j₁ ≠ j₂ ∧
            E = ε • Matrix.of (fun _ k : Fin 2 ↦
              (if k = j₁ then (1 : ℝ) else 0) - (if k = j₂ then 1 else 0)))) := by
  let T₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then 1 else 0
  let T₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 1 then 1 else 0
  have hT₁ : T₁ ∈ Matrix.rowStochastic ℝ (Fin 2) := ones_basis_mem_rowStochastic 0
  have hT₂ : T₂ ∈ Matrix.rowStochastic ℝ (Fin 2) := ones_basis_mem_rowStochastic 1
  let E : Matrix (Fin 2) (Fin 2) ℝ := T₁ - T₂
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hE_form : E = (1 : ℝ) • Matrix.of (fun _ k : Fin 2 ↦
      (if k = 0 then (1 : ℝ) else 0) - (if k = 1 then 1 else 0)) := by ext; simp [E, T₁, T₂]
  have hmax : Matrix.maxRowL1Norm E = 2 := by
    have hE_raw : E = Matrix.of (fun _ k : Fin 2 ↦
        (if k = 0 then (1 : ℝ) else 0) - (if k = 1 then 1 else 0)) := by ext; rfl
    rw [hE_raw]; exact maxRowL1Norm_ones_sub_basis h01
  have hε : Matrix.maxRowL1Norm E / 2 = 1 := by rw [hmax]; norm_num
  have hsv : (E.toEuclideanLin).singularValues 0 = 2 := by
    rw [hE_form]
    have h := singularValue_zero_smul_ones_sub_basis (ι := Fin 2) h01 zero_le_one
    dsimp only at h; rw [h, Fintype.card_fin]
    have h4 : (2 * ((2 : ℕ) : ℝ)) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]; ring
  have hlt_sqrt : (2 : ℝ) < 2 * 1 * Real.sqrt (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]; push_cast
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  refine ⟨⟨T₁, T₂, hT₁, hT₂, hε, by rw [hε]; exact hE_form, hsv, by rw [hε, hsv]; exact hlt_sqrt⟩,
    fun hall ↦ ?_⟩
  have hiff := hall T₁ T₂ hT₁ hT₂; dsimp only at hiff
  have hlhs := hiff.mpr ⟨0, 1, h01, by rw [hε]; exact hE_form⟩
  rw [hε, hsv] at hlhs; exact absurd hlhs hlt_sqrt.ne

end StochasticDiffTwoNorm

/-! ### 4. Small Laplacian Singular Values for Nearly Decoupled Chains -/

section NearlyDecoupledSmallSingularValues

private noncomputable def blockIndicatorUnitVec {ι : Type*} [Fintype ι]
    {k : ℕ} (π : ι → Fin k) (c : Fin k) : EuclideanSpace ℝ ι :=
  let Fc := Finset.univ.filter (fun i : ι ↦ π i = c)
  WithLp.toLp 2 fun i : ι ↦ if π i = c then (Real.sqrt Fc.card)⁻¹ else 0

private lemma orthonormal_blockIndicatorUnitVec {ι : Type*} [Fintype ι]
    {k : ℕ} {π : ι → Fin k} (hπ : Function.Surjective π) :
    Orthonormal ℝ (blockIndicatorUnitVec π) := by
  rw [orthonormal_iff_ite]; intro c₁ c₂; rw [PiLp.inner_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte, blockIndicatorUnitVec, RCLike.inner_apply, conj_trivial]
    let Fc := Finset.univ.filter (fun i : ι ↦ π i = c₁)
    obtain ⟨i₀, hi₀⟩ := hπ c₁
    have hFc_pos : 0 < (Fc.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hsum : (∑ i : ι, (if π i = c₁ then (Real.sqrt Fc.card)⁻¹ else 0) *
        (if π i = c₁ then (Real.sqrt Fc.card)⁻¹ else 0)) =
        ∑ _i ∈ Fc, ((Real.sqrt Fc.card) ^ 2)⁻¹ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_inv_cancel₀ hFc_pos.ne']
  · simp only [hc, ↓reduceIte, blockIndicatorUnitVec, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h2 h1
    · exact absurd (h1.symm.trans h2) hc
    all_goals ring

private lemma one_sub_mulVec_blockIndicatorUnitVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k} (hS_off : ∀ i j, π i ≠ π j → S i j = 0)
    (hS_diag : ∀ c : Fin k,
      S.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
        Matrix.rowStochastic ℝ {i : ι // π i = c})
    (c : Fin k) :
    (1 - S).toEuclideanLin (blockIndicatorUnitVec π c) = 0 := by
  ext i
  change ((1 - S) *ᵥ (blockIndicatorUnitVec π c).ofLp) i = 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  let Fc := Finset.univ.filter (fun j : ι ↦ π j = c)
  by_cases hic : π i = c
  · have hsum : (S *ᵥ (blockIndicatorUnitVec π c).ofLp) i =
        (Real.sqrt Fc.card)⁻¹ * ∑ j ∈ Fc, S i j := by
      rw [Finset.sum_filter, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, blockIndicatorUnitVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change S i j * (if π j = c then (Real.sqrt Fc.card)⁻¹ else 0) = _
      split_ifs <;> ring
    have hsub_sum : ∑ j ∈ Fc, S i j = ∑ x : {j : ι // π j = c},
        (S.submatrix (fun y : {j : ι // π j = c} ↦ y.1)
          (fun y : {j : ι // π j = c} ↦ y.1)) ⟨i, hic⟩ x :=
      Finset.sum_subtype Fc (fun j ↦ by simp [Fc]) (fun j ↦ S i j)
    rw [hsum, hsub_sum, Matrix.sum_row_of_mem_rowStochastic (hS_diag c) ⟨i, hic⟩, mul_one]
    simp [blockIndicatorUnitVec, Fc, hic]
  · have hsum0 : (S *ᵥ (blockIndicatorUnitVec π c).ofLp) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, blockIndicatorUnitVec]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change S i j * (if π j = c then _ else 0) = 0
      split_ifs with hjc
      · rw [hS_off i j (by rw [hjc]; exact hic), zero_mul]
      · ring
    rw [hsum0]; simp [blockIndicatorUnitVec, hic]

private lemma laplacian_singularValues_le_of_block_partition {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S T : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k}
    (hk : 2 ≤ k) (hπ : Function.Surjective π) (hS_off : ∀ i j, π i ≠ π j → S i j = 0)
    (hS_diag : ∀ c : Fin k,
      S.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
        Matrix.rowStochastic ℝ {i : ι // π i = c})
    {C : ℝ} (hE_bound : ((T - S).toEuclideanLin).singularValues 0 ≤ C)
    {j : ℕ} (hj : Fintype.card ι - k ≤ j) :
    ((1 - T).toEuclideanLin).singularValues j ≤ C := by
  let u := blockIndicatorUnitVec π
  have hu : Orthonormal ℝ u := orthonormal_blockIndicatorUnitVec hπ
  have hker_span : ∀ v ∈ Submodule.span ℝ (Set.range u), (1 - S).toEuclideanLin v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, rfl⟩ := h
      exact one_sub_mulVec_blockIndicatorUnitVec_eq_zero hS_off hS_diag c
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, ha, smul_zero]
  have hspan_bound :
      ∀ v ∈ Submodule.span ℝ (Set.range u), ‖(1 - T).toEuclideanLin v‖ ≤ C * ‖v‖ := fun v hv ↦ by
    have hdiff : (1 - T).toEuclideanLin v = -(T - S).toEuclideanLin v := by
      have hmat : (1 : Matrix ι ι ℝ) - T = (1 - S) - (T - S) := by abel
      rw [hmat, Matrix.toEuclideanLin, map_sub, LinearMap.sub_apply]
      change (1 - S).toEuclideanLin v - (T - S).toEuclideanLin v = _
      rw [hker_span v hv, zero_sub]
    rw [hdiff, norm_neg]
    exact (norm_toEuclideanLin_le_singularValues_zero (T - S) v).trans
      (mul_le_mul_of_nonneg_right hE_bound (norm_nonneg v))
  have hsub := Matrix.singularValues_toEuclideanLin_sub_le_of_orthonormal_norm_apply_le
    (1 - T) hu (by omega : 1 ≤ k) (by simp : k ≤ Fintype.card (Fin k)) hspan_bound
  exact ((1 - T).toEuclideanLin.singularValues_antitone hj).trans hsub

/-- Sharp singular-value bound for nearly decoupled chains: if `S` is decomposed along a surjective
partition `π : ι → Fin k` into `k ≥ 2` row-stochastic blocks and `T` is row-stochastic with
`E := T - S` and `ε := Matrix.maxRowL1Norm E / 2`, then for every `j ≥ Fintype.card ι - k`,
`((1 - T).toEuclideanLin).singularValues j ≤ ε * Real.sqrt (2 * Fintype.card ι)`. -/
theorem nearlyDecoupled_laplacian_singularValues_le_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k}
    (hk : 2 ≤ k) (hπ : Function.Surjective π) (hS_off : ∀ i j, π i ≠ π j → S i j = 0)
    (hS_diag : ∀ c : Fin k,
      S.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
        Matrix.rowStochastic ℝ {i : ι // π i = c})
    (hT : T ∈ Matrix.rowStochastic ℝ ι) {j : ℕ} (hj : Fintype.card ι - k ≤ j) :
    let E : Matrix ι ι ℝ := T - S
    let ε : ℝ := Matrix.maxRowL1Norm E / 2
    ((1 - T).toEuclideanLin).singularValues j ≤ ε * Real.sqrt (2 * Fintype.card ι) := by
  have hS_stoch : S ∈ Matrix.rowStochastic ℝ ι :=
    ((isCompletelyDecoupled_def S).mpr ⟨k, π, hk, hπ, hS_off, hS_diag⟩).mem_rowStochastic
  exact laplacian_singularValues_le_of_block_partition hk hπ hS_off hS_diag
    (stochastic_sub_singularValue_zero_le_sharp hT hS_stoch) hj

/-- If `S` is decomposed along a surjective partition `π : ι → Fin k` into `k ≥ 2` irreducible
row-stochastic blocks and `T` is row-stochastic with `E := T - S` and
`ε := Matrix.maxRowL1Norm E / 2`, then for every `j ≥ Fintype.card ι - k`,
`((1 - T).toEuclideanLin).singularValues j ≤ 2 * ε * Real.sqrt (Fintype.card ι)`. -/
theorem nearlyDecoupled_laplacian_singularValues_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k}
    (hk : 2 ≤ k) (hπ : Function.Surjective π) (hS_off : ∀ i j, π i ≠ π j → S i j = 0)
    (hS_block : ∀ c : Fin k,
      let B := S.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
      B ∈ Matrix.rowStochastic ℝ {i : ι // π i = c} ∧ B.IsIrreducible)
    (hT : T ∈ Matrix.rowStochastic ℝ ι) {j : ℕ} (hj : Fintype.card ι - k ≤ j) :
    let E : Matrix ι ι ℝ := T - S
    let ε : ℝ := Matrix.maxRowL1Norm E / 2
    ((1 - T).toEuclideanLin).singularValues j ≤ 2 * ε * Real.sqrt (Fintype.card ι) := by
  have hS_stoch : S ∈ Matrix.rowStochastic ℝ ι :=
    ((isCompletelyDecoupled_def S).mpr
      ⟨k, π, hk, hπ, hS_off, fun c ↦ (hS_block c).1⟩).mem_rowStochastic
  exact laplacian_singularValues_le_of_block_partition hk hπ hS_off (fun c ↦ (hS_block c).1)
    (stochastic_sub_singularValue_zero_le hT hS_stoch) hj

/-- Bundled `IsIrreduciblyCompletelyDecoupled` form of the small-singular-value bound. -/
theorem nearlyDecoupled_laplacian_singularValues_le_of_isIrreduciblyCompletelyDecoupled
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ}
    (hS : IsIrreduciblyCompletelyDecoupled S) (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ j : ℕ, Fintype.card ι - k ≤ j →
      ((1 - T).toEuclideanLin).singularValues j ≤
        2 * (Matrix.maxRowL1Norm (T - S) / 2) * Real.sqrt (Fintype.card ι) := by
  obtain ⟨k, π, hk, hπ, hS_off, hS_block⟩ := (isIrreduciblyCompletelyDecoupled_def S).mp hS
  exact ⟨k, hk, fun j hj ↦ nearlyDecoupled_laplacian_singularValues_le hk hπ hS_off hS_block hT hj⟩

end NearlyDecoupledSmallSingularValues

/-! ### 5. Frobenius Distance Lower Bound and `2k × 2k` Equality Example -/

section FrobeniusBound

open scoped Matrix.Norms.Frobenius

private lemma frobenius_sub_dnf_pythagorean {α : Type*} [Fintype α] [Nonempty α]
    (M S : Matrix α α ℝ) (hS_row : ∀ i, ∑ j, S i j = 1) :
    ‖M - S‖ ^ 2 = ‖M - dnf M‖ ^ 2 + ‖dnf M - S‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let c : ℝ := (Fintype.card α : ℝ)⁻¹ * (1 - ∑ k : α, M i k)
  have hdecomp : ∀ j : α, (M - S) i j ^ 2 =
      (M - dnf M) i j ^ 2 + (dnf M - S) i j ^ 2 + 2 * (-c) * (dnf M - S) i j := fun j ↦ by
    have hsplit : (M - S) i j = (M - dnf M) i j + (dnf M - S) i j := by
      simp only [Matrix.sub_apply]; ring
    have hdnf_diff : (M - dnf M) i j = -c := by simp [dnf_apply, c]
    rw [hsplit, hdnf_diff]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have horth : ∑ j : α, (dnf M - S) i j = 0 := by
    have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.sub_apply, dnf_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hS_row i]
    field_simp [hcard_ne]; ring
  rw [horth, mul_zero, add_zero]

private lemma sum_sub_sq_ge_inv_card_mul_deficit_sq {ι : Type*}
    (F : Finset ι) (hF : F.Nonempty) (T S : Matrix ι ι ℝ) (hS_row : ∀ i ∈ F, ∑ j ∈ F, S i j = 1) :
    (F.card : ℝ)⁻¹ * ∑ i ∈ F, (1 - ∑ j ∈ F, T i j) ^ 2 ≤
      ∑ i ∈ F, ∑ j ∈ F, (T i j - S i j) ^ 2 := by
  have : Nonempty F := hF.to_subtype
  let M : Matrix F F ℝ := T.submatrix Subtype.val Subtype.val
  let S₀ : Matrix F F ℝ := S.submatrix Subtype.val Subtype.val
  have hS₀_row : ∀ x : F, ∑ y : F, S₀ x y = 1 := fun x ↦ by
    rw [show (∑ y : F, S₀ x y) = ∑ y : F, S x.1 y.1 from rfl,
      Finset.sum_coe_sort F (fun j ↦ S x.1 j)]; exact hS_row x.1 x.2
  have hle : ‖M - dnf M‖ ^ 2 ≤ ‖M - S₀‖ ^ 2 := by
    linarith [frobenius_sub_dnf_pythagorean M S₀ hS₀_row, sq_nonneg ‖dnf M - S₀‖]
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hM_dnf : ‖M - dnf M‖ ^ 2 = (F.card : ℝ)⁻¹ * ∑ i ∈ F, (1 - ∑ j ∈ F, T i j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hrow : ∀ x : F,
        ∑ y : F, (M - dnf M) x y ^ 2 = (F.card : ℝ)⁻¹ * (1 - ∑ j ∈ F, T x.1 j) ^ 2 := fun x ↦ by
      have hs : (∑ z : F, M x z) = ∑ j ∈ F, T x.1 j := Finset.sum_coe_sort F (fun j ↦ T x.1 j)
      have he : ∀ y : F,
          (M - dnf M) x y ^ 2 = ((F.card : ℝ)⁻¹) ^ 2 * (1 - ∑ j ∈ F, T x.1 j) ^ 2 := fun y ↦ by
        simp only [Matrix.sub_apply, dnf_apply, Fintype.card_coe, hs]; ring
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp [hpos.ne']
    simp_rw [hrow, ← Finset.mul_sum]
    exact congrArg ((F.card : ℝ)⁻¹ * ·) (Finset.sum_coe_sort F fun i ↦ (1 - ∑ j ∈ F, T i j) ^ 2)
  have hM_S₀ : ‖M - S₀‖ ^ 2 = ∑ i ∈ F, ∑ j ∈ F, (T i j - S i j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp_rw [show ∀ x : F, ∑ y : F, (M - S₀) x y ^ 2 = ∑ j ∈ F, (T x.1 j - S x.1 j) ^ 2 from
      fun x ↦ Finset.sum_coe_sort F fun j ↦ (T x.1 j - S x.1 j) ^ 2]
    exact Finset.sum_coe_sort F fun i ↦ ∑ j ∈ F, (T i j - S i j) ^ 2
  rwa [hM_dnf, hM_S₀] at hle

/-- For any row-stochastic matrix `T` and any completely decoupled transition matrix `S` on `ι`,
`((1 - T).toEuclideanLin).singularValues (Fintype.card ι - 2) ≤ ‖T - S‖` in Frobenius norm. -/
theorem frobenius_sub_completelyDecoupled_ge_secondSmallest_sv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T S : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    (hS : IsCompletelyDecoupled S) :
    ((1 - T).toEuclideanLin).singularValues (Fintype.card ι - 2) ≤ ‖T - S‖ := by
  have hn : 2 ≤ Fintype.card ι := hS.two_le_card
  have hS_stoch : S ∈ Matrix.rowStochastic ℝ ι := hS.mem_rowStochastic
  obtain ⟨k, π, hk, hsurj, hoff, _⟩ := (isCompletelyDecoupled_def S).mp hS
  let c₀ : Fin k := ⟨0, by omega⟩
  let c₁ : Fin k := ⟨1, by omega⟩
  have hc₀₁ : c₁ ≠ c₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [c₁, c₀] at hv
  let A : Finset ι := Finset.univ.filter fun i ↦ π i = c₀
  let B : Finset ι := Finset.univ.filter fun i ↦ π i ≠ c₀
  obtain ⟨i₀, hi₀⟩ := hsurj c₀
  obtain ⟨i₁, hi₁⟩ := hsurj c₁
  have hA_ne : A.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hB_ne : B.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁ ▸ hc₀₁⟩⟩
  let p : ℝ := A.card
  let q : ℝ := B.card
  let n : ℝ := Fintype.card ι
  have hp_pos : 0 < p := Nat.cast_pos.mpr hA_ne.card_pos
  have hq_pos : 0 < q := Nat.cast_pos.mpr hB_ne.card_pos
  have hn_pos : 0 < n := by positivity
  have hpq_eq_n : p + q = n := by
    simpa [p, q, n, A, B] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ π i = c₀) (fun _ ↦ (1 : ℝ))
  let d₁ : ι → ℝ := fun i ↦ ∑ j ∈ B, T i j
  let d₂ : ι → ℝ := fun i ↦ ∑ j ∈ A, T i j
  have hT_split : ∀ i : ι, ∑ j ∈ A, T i j + ∑ j ∈ B, T i j = 1 := fun i ↦ by
    rw [Finset.sum_filter_add_sum_filter_not, Matrix.sum_row_of_mem_rowStochastic hT i]
  have hS_AB : ∀ i ∈ A, ∀ j ∈ B, S i j = 0 := fun i hi j hj ↦
    hoff i j (by rw [(Finset.mem_filter.mp hi).2]; exact (Finset.mem_filter.mp hj).2.symm)
  have hS_BA : ∀ i ∈ B, ∀ j ∈ A, S i j = 0 := fun i hi j hj ↦
    hoff i j (by rw [(Finset.mem_filter.mp hj).2]; exact (Finset.mem_filter.mp hi).2)
  have hS_rowA : ∀ i ∈ A, ∑ j ∈ A, S i j = 1 := fun i hi ↦ by
    have hsplit : ∑ j ∈ A, S i j + ∑ j ∈ B, S i j = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, Matrix.sum_row_of_mem_rowStochastic hS_stoch i]
    linarith [Finset.sum_eq_zero fun j hj ↦ hS_AB i hi j hj]
  have hS_rowB : ∀ i ∈ B, ∑ j ∈ B, S i j = 1 := fun i hi ↦ by
    have hsplit : ∑ j ∈ A, S i j + ∑ j ∈ B, S i j = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, Matrix.sum_row_of_mem_rowStochastic hS_stoch i]
    linarith [Finset.sum_eq_zero fun j hj ↦ hS_BA i hi j hj]
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if π i = c₀ then q else -p
  have hy0 : y ≠ 0 := fun hy ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i₀) hy; simp [y] at h
  have hyKer : (1 - T) *ᵥ y.ofLp = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact sub_eq_zero.mpr (hT.2 : T *ᵥ y.ofLp = 1).symm
  have hyz : ⟪y, z⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; simp only [y, z, RCLike.inner_apply, conj_trivial, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ π i = c₀)]
    have hA_sum : ∑ i ∈ A, (if π i = c₀ then q else -p) = p * q := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ q) fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have hB_sum : ∑ i ∈ B, (if π i = c₀ then q else -p) = q * (-p) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ -p) fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    change ∑ i ∈ A, _ + ∑ i ∈ B, _ = 0; rw [hA_sum, hB_sum]; ring
  have hz_sq : ‖z‖ ^ 2 = n * p * q := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ π i = c₀)]
    have hA_sq : ∑ i ∈ A, ‖z.ofLp i‖ ^ 2 = p * q ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ q ^ 2) fun i hi ↦ by
          simp [z, (Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have hB_sq : ∑ i ∈ B, ‖z.ofLp i‖ ^ 2 = q * p ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ p ^ 2) fun i hi ↦ by
          simp [z, (Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    change ∑ i ∈ A, _ + ∑ i ∈ B, _ = _; rw [hA_sq, hB_sq, ← hpq_eq_n]; ring
  have hLz_sq :
      ‖(1 - T).toEuclideanLin z‖ ^ 2 = n ^ 2 * (∑ i ∈ A, d₁ i ^ 2 + ∑ i ∈ B, d₂ i ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ π i = c₀)]
    have hLz_entry : ∀ i : ι,
        ((1 - T).toEuclideanLin z).ofLp i = if π i = c₀ then n * d₁ i else -(n * d₂ i) := fun i ↦ by
      change ((1 - T) *ᵥ z.ofLp) i = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hTz : (T *ᵥ z.ofLp) i = q * (∑ j ∈ A, T i j) - p * (∑ j ∈ B, T i j) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ π j = c₀)]
        have h1 : ∑ j ∈ A, T i j * z.ofLp j = q * ∑ j ∈ A, T i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [z, (Finset.mem_filter.mp hj).2, mul_comm]
        have h2 : ∑ j ∈ B, T i j * z.ofLp j = -(p * ∑ j ∈ B, T i j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [z, (Finset.mem_filter.mp hj).2, mul_comm]
        change ∑ j ∈ A, _ + ∑ j ∈ B, _ = _; rw [h1, h2]; ring
      change (if π i = c₀ then q else -p) - (T *ᵥ z.ofLp) i = _; rw [hTz]
      have hsum_i := hT_split i
      split_ifs
      · rw [← hpq_eq_n, show ∑ j ∈ A, T i j = 1 - ∑ j ∈ B, T i j by linarith [hsum_i]]
        dsimp [d₁]; ring
      · rw [← hpq_eq_n, show ∑ j ∈ B, T i j = 1 - ∑ j ∈ A, T i j by linarith [hsum_i]]
        dsimp [d₂]; ring
    have hA_Lz : ∑ i ∈ A, ‖((1 - T).toEuclideanLin z).ofLp i‖ ^ 2 = n ^ 2 * ∑ i ∈ A, d₁ i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hLz_entry i]
      simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
    have hB_Lz : ∑ i ∈ B, ‖((1 - T).toEuclideanLin z).ofLp i‖ ^ 2 = n ^ 2 * ∑ i ∈ B, d₂ i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hLz_entry i]
      simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
    change ∑ i ∈ A, _ + ∑ i ∈ B, _ = _; rw [hA_Lz, hB_Lz]; ring
  set σ := ((1 - T).toEuclideanLin).singularValues (Fintype.card ι - 2)
  have hcoerc := Matrix.singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero
    (1 - T) hn hy0 hyKer hyz
  have hσ_sq_le : σ ^ 2 ≤ (p⁻¹ + q⁻¹) * (∑ i ∈ A, d₁ i ^ 2 + ∑ i ∈ B, d₂ i ^ 2) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (LinearMap.singularValues_nonneg _ _) (norm_nonneg z))
      hcoerc 2
    rw [mul_pow, hz_sq, hLz_sq, ← le_div_iff₀ (by positivity : 0 < n * p * q)] at hsq
    refine hsq.trans_eq ?_
    have hfrac : n ^ 2 / (n * p * q) = p⁻¹ + q⁻¹ := by
      rw [← hpq_eq_n]; field_simp [hp_pos.ne', hq_pos.ne', hn_pos.ne']; ring
    rw [mul_div_right_comm, hfrac]
  have h11 : p⁻¹ * ∑ i ∈ A, d₁ i ^ 2 ≤ ∑ i ∈ A, ∑ j ∈ A, (T i j - S i j) ^ 2 := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ A) ↦
      show d₁ i ^ 2 = (1 - ∑ j ∈ A, T i j) ^ 2 by dsimp [d₁]; congr 1; linarith [hT_split i]]
    exact sum_sub_sq_ge_inv_card_mul_deficit_sq A hA_ne T S hS_rowA
  have h22 : q⁻¹ * ∑ i ∈ B, d₂ i ^ 2 ≤ ∑ i ∈ B, ∑ j ∈ B, (T i j - S i j) ^ 2 := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ B) ↦
      show d₂ i ^ 2 = (1 - ∑ j ∈ B, T i j) ^ 2 by dsimp [d₂]; congr 1; linarith [hT_split i]]
    exact sum_sub_sq_ge_inv_card_mul_deficit_sq B hB_ne T S hS_rowB
  have h12 : q⁻¹ * ∑ i ∈ A, d₁ i ^ 2 ≤ ∑ i ∈ A, ∑ j ∈ B, (T i j - S i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hS_AB i hi j hj, sub_zero]]
    exact (inv_mul_le_iff₀ hq_pos).mpr (sq_sum_le_card_mul_sum_sq (s := B) (f := fun j ↦ T i j))
  have h21 : p⁻¹ * ∑ i ∈ B, d₂ i ^ 2 ≤ ∑ i ∈ B, ∑ j ∈ A, (T i j - S i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hS_BA i hi j hj, sub_zero]]
    exact (inv_mul_le_iff₀ hp_pos).mpr (sq_sum_le_card_mul_sum_sq (s := A) (f := fun j ↦ T i j))
  have hfrob_decomp : ‖T - S‖ ^ 2 =
      (∑ i ∈ A, ∑ j ∈ A, (T i j - S i j) ^ 2) + (∑ i ∈ B, ∑ j ∈ B, (T i j - S i j) ^ 2) +
      (∑ i ∈ A, ∑ j ∈ B, (T i j - S i j) ^ 2) + (∑ i ∈ B, ∑ j ∈ A, (T i j - S i j) ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp_rw [Matrix.sub_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ π i = c₀)]
    have hsplit (F : Finset ι) : (∑ i ∈ F, ∑ j : ι, (T i j - S i j) ^ 2) =
        (∑ i ∈ F, ∑ j ∈ A, (T i j - S i j) ^ 2) + ∑ i ∈ F, ∑ j ∈ B, (T i j - S i j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    change (∑ i ∈ A, _) + (∑ i ∈ B, _) = _; rw [hsplit A, hsplit B]; ring
  refine (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg _)).mp ?_
  calc σ ^ 2 ≤ (p⁻¹ + q⁻¹) * (∑ i ∈ A, d₁ i ^ 2 + ∑ i ∈ B, d₂ i ^ 2) := hσ_sq_le
    _ = p⁻¹ * ∑ i ∈ A, d₁ i ^ 2 + q⁻¹ * ∑ i ∈ B, d₂ i ^ 2 +
          q⁻¹ * ∑ i ∈ A, d₁ i ^ 2 + p⁻¹ * ∑ i ∈ B, d₂ i ^ 2 := by ring
    _ ≤ (∑ i ∈ A, ∑ j ∈ A, (T i j - S i j) ^ 2) + (∑ i ∈ B, ∑ j ∈ B, (T i j - S i j) ^ 2) +
          (∑ i ∈ A, ∑ j ∈ B, (T i j - S i j) ^ 2) + (∑ i ∈ B, ∑ j ∈ A, (T i j - S i j) ^ 2) := by
        linarith
    _ = ‖T - S‖ ^ 2 := hfrob_decomp.symm

/-! #### `2k × 2k` Equality Example -/

/-- The `2k × 2k` block-uniform stochastic matrix
`T = [[((1 - a)/k) J, (a/k) J], [(a/k) J, ((1 - a)/k) J]]` on `Fin k ⊕ Fin k`. -/
noncomputable def frobSigExampleT (k : ℕ) (a : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (((1 - a) / k) • Matrix.of fun _ _ : Fin k ↦ 1) ((a / k) • Matrix.of fun _ _ : Fin k ↦ 1)
    ((a / k) • Matrix.of fun _ _ : Fin k ↦ 1) (((1 - a) / k) • Matrix.of fun _ _ : Fin k ↦ 1)

/-- Definitional unfolding of `frobSigExampleT`. -/
theorem frobSigExampleT_def (k : ℕ) (a : ℝ) :
    frobSigExampleT k a =
      Matrix.fromBlocks
        (((1 - a) / k) • Matrix.of fun _ _ : Fin k ↦ 1) ((a / k) • Matrix.of fun _ _ : Fin k ↦ 1)
        ((a / k) • Matrix.of fun _ _ : Fin k ↦ 1) (((1 - a) / k) • Matrix.of fun _ _ : Fin k ↦ 1) :=
  by rfl

@[simp, grind =] theorem frobSigExampleT_inl_inl (k : ℕ) (a : ℝ) (i j : Fin k) :
    frobSigExampleT k a (Sum.inl i) (Sum.inl j) = (1 - a) / k := by simp [frobSigExampleT]

@[simp, grind =] theorem frobSigExampleT_inl_inr (k : ℕ) (a : ℝ) (i j : Fin k) :
    frobSigExampleT k a (Sum.inl i) (Sum.inr j) = a / k := by simp [frobSigExampleT]

@[simp, grind =] theorem frobSigExampleT_inr_inl (k : ℕ) (a : ℝ) (i j : Fin k) :
    frobSigExampleT k a (Sum.inr i) (Sum.inl j) = a / k := by simp [frobSigExampleT]

@[simp, grind =] theorem frobSigExampleT_inr_inr (k : ℕ) (a : ℝ) (i j : Fin k) :
    frobSigExampleT k a (Sum.inr i) (Sum.inr j) = (1 - a) / k := by simp [frobSigExampleT]

/-- The `2k × 2k` completely decoupled matrix `S = [[(1/k) J, 0], [0, (1/k) J]]` on
`Fin k ⊕ Fin k`. -/
noncomputable def frobSigExampleS (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (((k : ℝ)⁻¹) • Matrix.of fun _ _ : Fin k ↦ 1) 0 0 (((k : ℝ)⁻¹) • Matrix.of fun _ _ : Fin k ↦ 1)

/-- Definitional unfolding of `frobSigExampleS`. -/
theorem frobSigExampleS_def (k : ℕ) :
    frobSigExampleS k = Matrix.fromBlocks
      (((k : ℝ)⁻¹) • Matrix.of fun _ _ : Fin k ↦ 1) 0
      0 (((k : ℝ)⁻¹) • Matrix.of fun _ _ : Fin k ↦ 1) := by rfl

@[simp, grind =] theorem frobSigExampleS_inl_inl (k : ℕ) (i j : Fin k) :
    frobSigExampleS k (Sum.inl i) (Sum.inl j) = (k : ℝ)⁻¹ := by simp [frobSigExampleS]

@[simp, grind =] theorem frobSigExampleS_inl_inr (k : ℕ) (i j : Fin k) :
    frobSigExampleS k (Sum.inl i) (Sum.inr j) = 0 := by simp [frobSigExampleS]

@[simp, grind =] theorem frobSigExampleS_inr_inl (k : ℕ) (i j : Fin k) :
    frobSigExampleS k (Sum.inr i) (Sum.inl j) = 0 := by simp [frobSigExampleS]

@[simp, grind =] theorem frobSigExampleS_inr_inr (k : ℕ) (i j : Fin k) :
    frobSigExampleS k (Sum.inr i) (Sum.inr j) = (k : ℝ)⁻¹ := by simp [frobSigExampleS]

private lemma le_singularValues_of_forall_mem_le_norm_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (V : Submodule ℝ E) {j : ℕ}
    (hj : j < finrank ℝ E) (hdim : finrank ℝ E < finrank ℝ V + (finrank ℝ E - j))
    {c : ℝ} (hV : ∀ x ∈ V, c * ‖x‖ ≤ ‖L x‖) :
    c ≤ L.singularValues j := by
  let m : Fin (finrank ℝ E) := ⟨j, hj⟩
  let b := L.rightSingularBasis
  let W := b.spanIndices (↑(Finset.Ici m) : Set (Fin (finrank ℝ E)))
  have hWdim : finrank ℝ W = finrank ℝ E - j := by rw [b.finrank_spanIndices, Fin.card_Ici]
  have hinf : V ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hxV, hxW⟩ := Submodule.mem_inf.mp hx
  have hxW' : x ∈ b.spanIndices {i | j ≤ (i : ℕ)} := by simpa [W, Fin.le_def, m] using hxW
  exact le_of_mul_le_mul_right
    ((hV x hxV).trans (L.norm_apply_le_singularValues_mul_norm hxW')) (norm_pos_iff.mpr hx0)

/-- For `1 ≤ k` and `0 < a < 1 / 2`, `T := frobSigExampleT k a` and `S := frobSigExampleS k`
satisfy `T ∈ rowStochastic`, `IsCompletelyDecoupled S`, `‖T - S‖ = 2 * a`,
`((1 - T).toEuclideanLin).singularValues (2 * k - 2) = 2 * a`, and the full singular-value
spectrum `{1, …, 1, 2 * a, 0}` of `1 - T`. -/
theorem frob_sig_equality_example {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    let T := frobSigExampleT k a
    let S := frobSigExampleS k
    T ∈ Matrix.rowStochastic ℝ (Fin k ⊕ Fin k) ∧
    IsCompletelyDecoupled S ∧
    ‖T - S‖ = 2 * a ∧
    ((1 - T).toEuclideanLin).singularValues (2 * k - 2) = 2 * a ∧
    (∀ i < 2 * k - 2, ((1 - T).toEuclideanLin).singularValues i = 1) ∧
    ((1 - T).toEuclideanLin).singularValues (2 * k - 1) = 0 := by
  dsimp only
  set T := frobSigExampleT k a
  set S := frobSigExampleS k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hcard_sum : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hT_stoch : T ∈ Matrix.rowStochastic ℝ (Fin k ⊕ Fin k) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rcases i with i | i <;> rcases j with j | j
      · rw [show T (Sum.inl i) (Sum.inl j) = (1 - a) / k by simp [T]]
        exact div_nonneg (by linarith) hk_pos.le
      · rw [show T (Sum.inl i) (Sum.inr j) = a / k by simp [T]]
        exact div_nonneg ha0.le hk_pos.le
      · rw [show T (Sum.inr i) (Sum.inl j) = a / k by simp [T]]
        exact div_nonneg ha0.le hk_pos.le
      · rw [show T (Sum.inr i) (Sum.inr j) = (1 - a) / k by simp [T]]
        exact div_nonneg (by linarith) hk_pos.le
    · rcases i with i | i <;>
        simp [T, Fintype.sum_sum_type, Finset.sum_const, nsmul_eq_mul] <;>
        field_simp [hk_ne] <;> ring
  have hS_cd : IsCompletelyDecoupled S := by
    rw [isCompletelyDecoupled_def]
    let π : Fin k ⊕ Fin k → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    refine ⟨2, π, le_rfl, fun c ↦ ?_, fun i j hne ↦ ?_, fun c ↦ ?_⟩
    · fin_cases c
      · exact ⟨Sum.inl ⟨0, hk⟩, rfl⟩
      · exact ⟨Sum.inr ⟨0, hk⟩, rfl⟩
    · rcases i with i | i <;> rcases j with j | j <;> simp [π, S] at hne ⊢
    · rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · rcases x with ⟨i | i, hx⟩ <;> rcases y with ⟨j | j, hy⟩ <;>
          simp [S, inv_nonneg, Nat.cast_nonneg]
      · fin_cases c
        · rcases x with ⟨i | i, hx⟩
          · have hsum : (∑ y : {u : Fin k ⊕ Fin k // π u = 0}, S (Sum.inl i) y.1) =
                ∑ j : Fin k, S (Sum.inl i) (Sum.inl j) :=
              Fintype.sum_equiv
                { toFun := fun ⟨u, hu⟩ ↦ match u, hu with | Sum.inl j, _ => j
                  invFun := fun j ↦ ⟨Sum.inl j, rfl⟩
                  left_inv := fun ⟨u, hu⟩ ↦ by cases u with | inl _ => rfl | inr _ => simp [π] at hu
                  right_inv := fun _ ↦ rfl } _ _
                fun ⟨u, hu⟩ ↦ by cases u with | inl _ => rfl | inr _ => simp [π] at hu
            change (∑ y : {u : Fin k ⊕ Fin k // π u = 0}, S (Sum.inl i) y.1) = 1
            rw [hsum]; simp [S, mul_inv_cancel₀ hk_ne]
          · simp [π] at hx
        · rcases x with ⟨i | i, hx⟩
          · simp [π] at hx
          · have hsum : (∑ y : {u : Fin k ⊕ Fin k // π u = 1}, S (Sum.inr i) y.1) =
                ∑ j : Fin k, S (Sum.inr i) (Sum.inr j) :=
              Fintype.sum_equiv
                { toFun := fun ⟨u, hu⟩ ↦ match u, hu with | Sum.inr j, _ => j
                  invFun := fun j ↦ ⟨Sum.inr j, rfl⟩
                  left_inv := fun ⟨u, hu⟩ ↦ by cases u with | inl _ => simp [π] at hu | inr _ => rfl
                  right_inv := fun _ ↦ rfl } _ _
                fun ⟨u, hu⟩ ↦ by cases u with | inl _ => simp [π] at hu | inr _ => rfl
            change (∑ y : {u : Fin k ⊕ Fin k // π u = 1}, S (Sum.inr i) y.1) = 1
            rw [hsum]; simp [S, mul_inv_cancel₀ hk_ne]
  have hfrob : ‖T - S‖ = 2 * a := by
    have hsq : ‖T - S‖ ^ 2 = (2 * a) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hentry_sq : ∀ u v : Fin k ⊕ Fin k, (T - S) u v ^ 2 = (a / k) ^ 2 := fun u v ↦ by
        rcases u with i | i <;> rcases v with j | j <;> simp [T, S] <;> field_simp [hk_ne] <;> ring
      simp_rw [hentry_sq, Finset.sum_const, Finset.card_univ, hcard_sum, nsmul_eq_mul]
      push_cast; field_simp [hk_ne]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let L := (1 - T).toEuclideanLin
  let r_inv : ℝ := (Real.sqrt (2 * (k : ℝ)))⁻¹
  let u₀ : EuclideanSpace ℝ (Fin k ⊕ Fin k) := WithLp.toLp 2 fun _ ↦ r_inv
  let u₁ : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ r_inv) (fun _ ↦ -r_inv))
  have h2k_pos : (0 : ℝ) < 2 * k := by positivity
  have hr_sq : r_inv * r_inv = (2 * (k : ℝ))⁻¹ := by
    dsimp [r_inv]; rw [← sq, inv_pow, Real.sq_sqrt h2k_pos.le]
  have hu₀_norm_sq : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [u₀, RCLike.inner_apply, conj_trivial, hr_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]; ring
  have hu₁_norm_sq : ⟪u₁, u₁⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [u₁, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, mul_neg, neg_mul,
      neg_neg, hr_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]; ring
  have hu₀₁_orth : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [u₀, u₁, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hu₁₀_orth : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, hu₀₁_orth]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    rw [h, inner_zero_left] at hu₀_norm_sq; norm_num at hu₀_norm_sq
  have hLu₀ : L u₀ = 0 := by
    ext x; change ((1 - T) *ᵥ u₀.ofLp) x = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rcases x with i | i <;>
      simp [T, u₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> field_simp [hk_ne] <;> ring
  have hLu₁ : L u₁ = (2 * a) • u₁ := by
    ext x; change ((1 - T) *ᵥ u₁.ofLp) x = (2 * a) * u₁.ofLp x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rcases x with i | i <;>
      simp [T, u₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> field_simp [hk_ne] <;> ring
  have hLw_id : ∀ w : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      ⟪u₀, w⟫_ℝ = 0 → ⟪u₁, w⟫_ℝ = 0 → L w = w := fun w hw₀ hw₁ ↦ by
    have hr_ne : r_inv ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr h2k_pos)
    have h₀_eq : ⟪u₀, w⟫_ℝ =
        r_inv * ((∑ i : Fin k, w.ofLp (Sum.inl i)) + ∑ i : Fin k, w.ofLp (Sum.inr i)) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [u₀, RCLike.inner_apply, conj_trivial]
      simp_rw [mul_comm _ r_inv, ← Finset.mul_sum, ← mul_add]
    have h₁_eq : ⟪u₁, w⟫_ℝ =
        r_inv * ((∑ i : Fin k, w.ofLp (Sum.inl i)) - ∑ i : Fin k, w.ofLp (Sum.inr i)) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [u₁, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, mul_neg,
        Finset.sum_neg_distrib]
      simp_rw [mul_comm _ r_inv, ← Finset.mul_sum]; ring
    rw [h₀_eq] at hw₀; rw [h₁_eq] at hw₁
    have hadd0 := (mul_eq_zero.mp hw₀).resolve_left hr_ne
    have hsub0 := (mul_eq_zero.mp hw₁).resolve_left hr_ne
    have hs₁ : ∑ i : Fin k, w.ofLp (Sum.inl i) = 0 := by linarith
    have hs₂ : ∑ i : Fin k, w.ofLp (Sum.inr i) = 0 := by linarith
    ext x; change ((1 - T) *ᵥ w.ofLp) x = w.ofLp x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rcases x with i | i <;>
      simp [T, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.mul_sum, hs₁, hs₂]
  have hfinrank_E : finrank ℝ (EuclideanSpace ℝ (Fin k ⊕ Fin k)) = 2 * k := by
    rw [finrank_euclideanSpace, hcard_sum]
  have hL_decomp : ∀ x : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      ‖L x‖ ^ 2 = (2 * a) ^ 2 * ⟪u₁, x⟫_ℝ ^ 2 + ‖x - ⟪u₀, x⟫_ℝ • u₀ - ⟪u₁, x⟫_ℝ • u₁‖ ^ 2 ∧
      ‖x‖ ^ 2 = ⟪u₀, x⟫_ℝ ^ 2 + ⟪u₁, x⟫_ℝ ^ 2 + ‖x - ⟪u₀, x⟫_ℝ • u₀ - ⟪u₁, x⟫_ℝ • u₁‖ ^ 2 := by
    intro x
    set c₀ := ⟪u₀, x⟫_ℝ; set c₁ := ⟪u₁, x⟫_ℝ; set w := x - c₀ • u₀ - c₁ • u₁
    have hw₀ : ⟪u₀, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, hu₀_norm_sq, hu₀₁_orth]; ring
    have hw₁ : ⟪u₁, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, hu₁_norm_sq, hu₁₀_orth]; ring
    have hx_eq : x = c₀ • u₀ + (c₁ • u₁ + w) := by dsimp only [w]; abel
    have hLx_eq : L x = (2 * a * c₁) • u₁ + w := by
      rw [hx_eq, map_add, map_add, map_smul, map_smul, hLu₀, hLu₁, hLw_id w hw₀ hw₁,
        smul_zero, zero_add, smul_smul, mul_comm c₁ (2 * a)]
    have hw₀' : ⟪w, u₀⟫_ℝ = 0 := by rw [real_inner_comm, hw₀]
    have hw₁' : ⟪w, u₁⟫_ℝ = 0 := by rw [real_inner_comm, hw₁]
    refine ⟨?_, ?_⟩
    · rw [hLx_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        hu₁_norm_sq, hw₁, hw₁', real_inner_self_eq_norm_sq]; ring
    · rw [hx_eq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        hu₀_norm_sq, hu₁_norm_sq, hu₀₁_orth, hu₁₀_orth, hw₀, hw₀', hw₁, hw₁',
        real_inner_self_eq_norm_sq]; ring
  have h2a_sq_le_one : (2 * a) ^ 2 ≤ 1 := by nlinarith
  have hsv_le_one : ∀ i : ℕ, L.singularValues i ≤ 1 := by
    refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    obtain ⟨hLx, hx⟩ := hL_decomp x
    linarith [mul_le_of_le_one_left (sq_nonneg ⟪u₁, x⟫_ℝ) h2a_sq_le_one, sq_nonneg ⟪u₀, x⟫_ℝ]
  have hsv_2k_sub_2 : L.singularValues (2 * k - 2) = 2 * a := by
    refine le_antisymm ?_ ?_
    · have hle := frobenius_sub_completelyDecoupled_ge_secondSmallest_sv hT_stoch hS_cd
      rwa [hcard_sum, hfrob] at hle
    · let S₀ := Submodule.span ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k)))
      have hdim_S₀ : finrank ℝ S₀ = 1 := finrank_span_singleton hu₀_ne
      have hdim_orth : finrank ℝ S₀ᗮ = 2 * k - 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal S₀; omega
      refine le_singularValues_of_forall_mem_le_norm_apply L S₀ᗮ (by omega) (by omega) fun x hx ↦ ?_
      have hx₀ : ⟪u₀, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx u₀
        (Submodule.subset_span (Set.mem_singleton u₀))
      refine (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg x)) (norm_nonneg _)).mp ?_
      rw [mul_pow]
      obtain ⟨hLx, hx_sq⟩ := hL_decomp x
      set w := x - ⟪u₀, x⟫_ℝ • u₀ - ⟪u₁, x⟫_ℝ • u₁
      have hx₀_sq : ⟪u₀, x⟫_ℝ ^ 2 = 0 := by rw [hx₀]; ring
      have hw_le : (2 * a) ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) h2a_sq_le_one
      rw [hLx, hx_sq, hx₀_sq, zero_add, mul_add]
      linarith
  have hsv_lt_eq_one : ∀ i < 2 * k - 2, L.singularValues i = 1 := fun i hi ↦ by
    refine le_antisymm (hsv_le_one i) ?_
    let u_pair : Fin 2 → EuclideanSpace ℝ (Fin k ⊕ Fin k) := ![u₀, u₁]
    have hu_pair : Orthonormal ℝ u_pair := by
      rw [orthonormal_iff_ite]; intro p q; fin_cases p <;> fin_cases q
      · simpa [u_pair] using hu₀_norm_sq
      · simpa [u_pair] using hu₀₁_orth
      · simpa [u_pair] using hu₁₀_orth
      · simpa [u_pair] using hu₁_norm_sq
    let S₂ := Submodule.span ℝ (Set.range u_pair)
    have hdim_S₂ : finrank ℝ S₂ = 2 := by
      rw [finrank_span_eq_card hu_pair.linearIndependent, Fintype.card_fin]
    have hdim_orth₂ : finrank ℝ S₂ᗮ = 2 * k - 2 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal S₂; omega
    refine le_singularValues_of_forall_mem_le_norm_apply L S₂ᗮ (by omega) (by omega) fun x hx ↦ ?_
    have hx₀ : ⟪u₀, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx u₀ (Submodule.subset_span ⟨0, rfl⟩)
    have hx₁ : ⟪u₁, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx u₁ (Submodule.subset_span ⟨1, rfl⟩)
    rw [hLw_id x hx₀ hx₁, one_mul]
  have hsv_last_zero : L.singularValues (2 * k - 1) = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    have hsub : Submodule.span ℝ ({u₀} : Set _) ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hLu₀)
    have hker_ge : 1 ≤ finrank ℝ (LinearMap.ker L) := by
      simpa [finrank_span_singleton hu₀_ne] using Submodule.finrank_mono hsub
    have hrn := L.finrank_range_add_finrank_ker; omega
  exact ⟨hT_stoch, hS_cd, hfrob, hsv_2k_sub_2, hsv_lt_eq_one, hsv_last_zero⟩

end FrobeniusBound

end Papers.arxiv_2108_12658
