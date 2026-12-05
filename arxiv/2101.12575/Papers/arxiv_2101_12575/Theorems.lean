module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Liang Wu, Cui-Xia Li, "Sufficient
   conditions for the unique solution of a class of new Sylvester-like absolute value equation",
   arXiv:2101.12575 (v1), https://arxiv.org/abs/2101.12575. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12575.Lemmas

import PaperLib.Analysis.Matrix.SingularValueRearrangement
import PaperLib.LinearAlgebra.Matrix.NextGeneration
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Tactic.TFAE

/-!
# Main Results for New Sylvester-Like Absolute Value Equations

This module formalizes Theorems 2.1, 2.2, 2.3, 2.4 (repaired for square coefficient matrices with
possibly rectangular unknowns), and 2.5 (4-way unconditional equivalence of the matrix criteria,
unconditional sufficiency for unique solvability, Kronecker-unit equivalence, and repaired 5-way
equivalence when `C, D` are nonsingular) of `arXiv:2101.12575v1` (Wu & Li, 2021). Intended-domain
non-vacuity and separation witnesses and compiling counterexamples live in
`Papers.arxiv_2101_12575.Witnesses`.

## Main declarations

* `existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one` and
  `existsUnique_isNSAVESolution_of_perronRoot_kronecker_mul_lt_one`: **Theorem 2.1** and its
  right-multiplied scaling variant, unique solvability of `A * X * B - |C * X * D| = F` when
  `A, B` are nonsingular and
  `perronRoot ((1 - 2 • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹))) < 1` (or with `1 - 2 • Λ` on
  the right) for all `[0, 1]`-diagonal `Λ`.
* `existsUnique_isNSAVESolution_of_perronRoot_entrywiseAbs_mul_lt_one`: **Theorem 2.2**, unique
  solvability when `A, B` are nonsingular and `perronRoot |B⁻¹ * D| * perronRoot |C * A⁻¹| < 1`.
* `existsUnique_isNSAVESolution_of_singularValues_zero_mul_lt_one`: **Theorem 2.3**, unique
  solvability when `A, B` are nonsingular and `σ₀(B⁻¹ * D) * σ₀(C * A⁻¹) < 1`.
* `existsUnique_isNSAVESolution_of_singularValues_lt` and
  `existsUnique_isNSAVESolution_of_singularValues_lt_types`: **Theorem 2.4** (repaired), unique
  solvability for square coefficient matrices `A, C ∈ ℝ^{m × m}` and `B, D ∈ ℝ^{p × p}` (with
  possibly rectangular `X, F ∈ ℝ^{m × p}`) when `σ₀(C) * σ₀(D) < σ_{m-1}(A) * σ_{p-1}(B)`.
* `tfae_rowWProperty_nsave` and `forall_existsUnique_isNSAVESolution_of_rowWProperty`:
  **Theorem 2.5** (unconditional 4-way TFAE of items `(2)`–`(5)` and unconditional sufficiency
  `(2..5) → (1)`).
* `forall_existsUnique_isNSAVESolution_iff_rowWProperty_of_isUnit_kronecker`,
  `tfae_existsUnique_isNSAVESolution_of_isUnit`, and
  `tfae_existsUnique_isNSAVESolution_fin_of_isUnit`: **Theorem 2.5** (repaired equivalence under
  nonsingularity of `Dᵀ ⊗ₖ C` and 5-way TFAE of items `(1)`–`(5)` under nonsingularity of `C`
  and `D`).

## Source correspondence

* Theorem 2.1 (``): `existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one`,
  `existsUnique_isNSAVESolution_of_perronRoot_kronecker_mul_lt_one`.
* Theorem 2.2 (`` first):
  `existsUnique_isNSAVESolution_of_perronRoot_entrywiseAbs_mul_lt_one`.
* Theorem 2.3 (`` second):
  `existsUnique_isNSAVESolution_of_singularValues_zero_mul_lt_one`.
* Theorem 2.4 (`` third): `existsUnique_isNSAVESolution_of_singularValues_lt`,
  `existsUnique_isNSAVESolution_of_singularValues_lt_types`.
* Theorem 2.5: `tfae_rowWProperty_nsave`, `forall_existsUnique_isNSAVESolution_of_rowWProperty`,
  `forall_existsUnique_isNSAVESolution_iff_rowWProperty_of_isUnit_kronecker`,
  `tfae_existsUnique_isNSAVESolution_of_isUnit`, `tfae_existsUnique_isNSAVESolution_fin_of_isUnit`.

## Formalization notes

1. **Lemma 2.2 necessity** (`main.tex:174-178`): `∀ d, ∃! x, A *ᵥ x - |B *ᵥ x| = d` does not imply
   nonsingularity of `A + (I - 2D)B` for all `[0, 1]`-diagonal `D` when `B` is singular
   (`counterexample_lemma_2_2_necessity`, `not_forall_lemma_2_2_necessity` in
   `Papers.arxiv_2101_12575.Witnesses`).
2. **Theorem 2.4 rectangular coefficient matrices** (`main.tex:308-321`): the inequality
   `σ₀(C) * σ₀(D) < σ_min(A) * σ_min(B)` does not imply unique NSAVE solvability when `A, C` or
   `B, D` are non-square rectangular matrices (`counterexample_theorem_2_4_rectangular`,
   `not_forall_theorem_2_4_rectangular` in `Papers.arxiv_2101_12575.Witnesses`); the theorem
   holds when `A, C ∈ ℝ^{m × m}` and `B, D ∈ ℝ^{p × p}` are square, while `X, F ∈ ℝ^{m × p}` may
   still be rectangular (`existsUnique_isNSAVESolution_of_singularValues_lt`).
3. **Theorem 2.5 necessity (`(1) → (2)..(5)`)** (`main.tex:336-351`): unique NSAVE solvability for
   all `F` does not imply conditions `(2)`–`(5)` when `C` or `D` is singular
   (`counterexample_theorem_2_5_necessity`, `not_forall_theorem_2_5_necessity` in
   `Papers.arxiv_2101_12575.Witnesses`); equivalence is restored when `IsUnit (Dᵀ ⊗ₖ C)`
   (`forall_existsUnique_isNSAVESolution_iff_rowWProperty_of_isUnit_kronecker`) and in particular
   when `IsUnit C` and `IsUnit D` (`tfae_existsUnique_isNSAVESolution_of_isUnit`).
-/

public section

namespace Papers.arxiv_2101_12575

open Filter Matrix
open scoped BigOperators Kronecker Matrix NNReal Topology

/-! ### 1. Main sufficient conditions (Theorems 2.1–2.4) -/

section MainTheorems

private lemma isUnit_transpose_kronecker {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {A : Matrix m m ℝ} {B : Matrix p p ℝ}
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (Bᵀ ⊗ₖ A) ∧ (Bᵀ ⊗ₖ A)⁻¹ = (B⁻¹)ᵀ ⊗ₖ A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let S : Matrix (p × m) (p × m) ℝ := Bᵀ ⊗ₖ A
  let Sinv : Matrix (p × m) (p × m) ℝ := (B⁻¹)ᵀ ⊗ₖ A⁻¹
  have hSSinv : S * Sinv = 1 := by
    dsimp only [S, Sinv]
    rw [← Matrix.mul_kronecker_mul Bᵀ (B⁻¹)ᵀ A A⁻¹, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul B hdetB, Matrix.mul_nonsing_inv A hdetA,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  have hSinvS : Sinv * S = 1 := by
    dsimp only [S, Sinv]
    rw [← Matrix.mul_kronecker_mul (B⁻¹)ᵀ Bᵀ A⁻¹ A, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv B hdetB, Matrix.nonsing_inv_mul A hdetA,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  exact ⟨⟨⟨S, Sinv, hSSinv, hSinvS⟩, rfl⟩, Matrix.inv_eq_right_inv hSSinv⟩

/-- If `A` and `B` are nonsingular square real matrices and
`perronRoot ((1 - 2 • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹))) < 1` for every diagonal matrix `Λ`
with entries in `[0, 1]`, then the NSAVE `A * X * B - |C * X * D| = F` has a unique solution for
every `F : Matrix m p ℝ`. -/
theorem existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hA : IsUnit A) (hB : IsUnit B)
    (hρ : ∀ Λ : p × m → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
      perronRoot ((1 - (2 : ℝ) • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹))) < 1)
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X := by
  rw [existsUnique_isNSAVESolution_iff_vec]
  obtain ⟨hS, hinv_eq⟩ := isUnit_transpose_kronecker hA hB
  have hTS : (Dᵀ ⊗ₖ C) * (Bᵀ ⊗ₖ A)⁻¹ = (B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹) := by
    rw [hinv_eq, ← Matrix.mul_kronecker_mul Dᵀ (B⁻¹)ᵀ C A⁻¹, ← Matrix.transpose_mul]
  refine existsUnique_isNGAVESolution_of_perronRoot_lt_one hS (fun Λ hΛ ↦ ?_) F.vec
  simpa only [Matrix.mul_assoc, hTS] using hρ Λ hΛ

/-- If `A` and `B` are nonsingular square real matrices and
`perronRoot (((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹)) * (1 - 2 • diagonal Λ)) < 1` for every diagonal matrix `Λ`
with entries in `[0, 1]`, then the NSAVE `A * X * B - |C * X * D| = F` has a unique solution for
every `F : Matrix m p ℝ`. -/
theorem existsUnique_isNSAVESolution_of_perronRoot_kronecker_mul_lt_one
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hA : IsUnit A) (hB : IsUnit B)
    (hρ : ∀ Λ : p × m → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
      perronRoot (((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹)) * (1 - (2 : ℝ) • diagonal Λ)) < 1)
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X :=
  existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one hA hB
    (fun Λ hΛ ↦ (perronRoot_mul_comm _ _).trans_lt (hρ Λ hΛ)) F

/-- If `A` and `B` are nonsingular square real matrices and
`perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1`, then the NSAVE
`A * X * B - |C * X * D| = F` has a unique solution for every `F : Matrix m p ℝ`. -/
theorem existsUnique_isNSAVESolution_of_perronRoot_entrywiseAbs_mul_lt_one
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hA : IsUnit A) (hB : IsUnit B)
    (hρ : perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1)
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X := by
  refine existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one hA hB (fun Λ hΛ ↦ ?_) F
  let M : Matrix (p × m) (p × m) ℝ :=
    (1 - (2 : ℝ) • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹))
  have h12 : (1 : Matrix (p × m) (p × m) ℝ) - (2 : ℝ) • diagonal Λ =
      diagonal (fun i ↦ 1 - 2 * Λ i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hentry : ∀ i j : p × m,
      M.entrywiseAbs i j ≤ ((B⁻¹ * D).entrywiseAbsᵀ ⊗ₖ (C * A⁻¹).entrywiseAbs) i j := by
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [M, h12, Matrix.entrywiseAbs_apply, Real.norm_eq_abs, Matrix.diagonal_mul,
      Matrix.kronecker_apply, Matrix.transpose_apply]
    rw [abs_mul, abs_mul]
    have habs : |1 - 2 * Λ (i₁, i₂)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hΛ (i₁, i₂)).2], by linarith [(hΛ (i₁, i₂)).1]⟩
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) habs
  calc perronRoot M
      ≤ perronRoot M.entrywiseAbs := Matrix.perronRoot_le_perronRoot_entrywiseAbs M
    _ ≤ perronRoot ((B⁻¹ * D).entrywiseAbsᵀ ⊗ₖ (C * A⁻¹).entrywiseAbs) :=
        perronRoot_le_of_entrywise_le (fun _ _ ↦ norm_nonneg _) hentry
    _ ≤ perronRoot (B⁻¹ * D).entrywiseAbsᵀ * perronRoot (C * A⁻¹).entrywiseAbs :=
        perronRoot_kronecker_le _ _
    _ = perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs := by
        rw [perronRoot_transpose]
    _ < 1 := hρ

/-- If `A` and `B` are nonsingular square real matrices and
`σ₀(B⁻¹ * D) * σ₀(C * A⁻¹) < 1`, then the NSAVE `A * X * B - |C * X * D| = F` has a unique
solution for every `F : Matrix m p ℝ`. -/
theorem existsUnique_isNSAVESolution_of_singularValues_zero_mul_lt_one
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hA : IsUnit A) (hB : IsUnit B)
    (hσ : (toEuclideanLin (B⁻¹ * D)).singularValues 0 *
      (toEuclideanLin (C * A⁻¹)).singularValues 0 < 1)
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X := by
  refine existsUnique_isNSAVESolution_of_perronRoot_kronecker_lt_one hA hB (fun Λ hΛ ↦ ?_) F
  calc perronRoot ((1 - (2 : ℝ) • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹)))
      ≤ (toEuclideanLin
          ((1 - (2 : ℝ) • diagonal Λ) * ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹)))).singularValues 0 :=
        perronRoot_le_singularValues_zero _
    _ ≤ (toEuclideanLin ((B⁻¹ * D)ᵀ ⊗ₖ (C * A⁻¹))).singularValues 0 :=
        singularValues_one_sub_two_smul_diagonal_mul_le hΛ _ 0
    _ ≤ (toEuclideanLin (B⁻¹ * D)ᵀ).singularValues 0 *
          (toEuclideanLin (C * A⁻¹)).singularValues 0 :=
        singularValues_zero_kronecker_le _ _
    _ = (toEuclideanLin (B⁻¹ * D)).singularValues 0 *
          (toEuclideanLin (C * A⁻¹)).singularValues 0 := by
        rw [Matrix.singularValues_toEuclideanLin_transpose]
    _ < 1 := hσ

/-- If square coefficient matrices `A, C : Matrix (Fin m) (Fin m) ℝ` and
`B, D : Matrix (Fin p) (Fin p) ℝ` satisfy `σ₀(C) * σ₀(D) < σ_{m - 1}(A) * σ_{p - 1}(B)`, then the
NSAVE `A * X * B - |C * X * D| = F` has a unique solution `X : Matrix (Fin m) (Fin p) ℝ` for every
`F : Matrix (Fin m) (Fin p) ℝ`. -/
theorem existsUnique_isNSAVESolution_of_singularValues_lt {m p : ℕ}
    {A C : Matrix (Fin m) (Fin m) ℝ} {B D : Matrix (Fin p) (Fin p) ℝ}
    (hσ : (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
      (toEuclideanLin A).singularValues (m - 1) *
        (toEuclideanLin B).singularValues (p - 1))
    (F : Matrix (Fin m) (Fin p) ℝ) :
    ∃! X : Matrix (Fin m) (Fin p) ℝ, IsNSAVESolution A C B D F X := by
  have hnn : 0 ≤ (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 :=
    mul_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have h0 : (toEuclideanLin A).singularValues (0 - 1) = 0 := by
      rw [Subsingleton.elim (toEuclideanLin A) 0, LinearMap.singularValues_zero]
      rfl
    rw [h0, zero_mul] at hσ
    exact absurd hσ (not_lt_of_ge hnn)
  have hp : 0 < p := by
    by_contra hp0
    have hp_eq : p = 0 := Nat.eq_zero_of_not_pos hp0
    subst hp_eq
    have h0 : (toEuclideanLin B).singularValues (0 - 1) = 0 := by
      rw [Subsingleton.elim (toEuclideanLin B) 0, LinearMap.singularValues_zero]
      rfl
    rw [h0, mul_zero] at hσ
    exact absurd hσ (not_lt_of_ge hnn)
  rw [existsUnique_isNSAVESolution_iff_vec]
  have hσ1 : (toEuclideanLin (Dᵀ ⊗ₖ C)).singularValues 0 ≤
      (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 := by
    refine (singularValues_zero_kronecker_le Dᵀ C).trans_eq ?_
    rw [Matrix.singularValues_toEuclideanLin_transpose, mul_comm]
  have hσ2 : (toEuclideanLin A).singularValues (m - 1) *
      (toEuclideanLin B).singularValues (p - 1) ≤
      (toEuclideanLin (Bᵀ ⊗ₖ A)).singularValues (p * m - 1) := by
    rw [mul_comm ((toEuclideanLin A).singularValues (m - 1))]
    simpa only [Matrix.singularValues_toEuclideanLin_transpose] using
      le_singularValues_last_kronecker hp hm Bᵀ A
  have h_lt : (toEuclideanLin (Dᵀ ⊗ₖ C)).singularValues 0 <
      (toEuclideanLin (Bᵀ ⊗ₖ A)).singularValues (Fintype.card (Fin p × Fin m) - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  exact existsUnique_isNGAVESolution_of_singularValues_lt h_lt F.vec

private lemma isNSAVESolution_reindex_iff {m p m' p' : Type*} [Fintype m] [Fintype p]
    [Fintype m'] [Fintype p'] (em : m' ≃ m) (ep : p' ≃ p)
    (A C : Matrix m m ℝ) (B D : Matrix p p ℝ) (F X : Matrix m p ℝ) :
    IsNSAVESolution A C B D F X ↔
      IsNSAVESolution (A.submatrix em em) (C.submatrix em em)
        (B.submatrix ep ep) (D.submatrix ep ep)
        (F.submatrix em ep) (X.submatrix em ep) := by
  have hmul : ∀ (U : Matrix m m ℝ) (V : Matrix p p ℝ) i' j',
      ((U.submatrix em em) * (X.submatrix em ep) * (V.submatrix ep ep)) i' j' =
        (U * X * V) (em i') (ep j') := by
    intro U V i' j'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    have h1 : ∀ k', (∑ x : m', U (em i') (em x) * X (em x) (ep k')) =
        ∑ x : m, U (em i') x * X x (ep k') :=
      fun k' ↦ em.sum_comp fun x ↦ U (em i') x * X x (ep k')
    simp_rw [h1]
    exact ep.sum_comp fun k ↦ (∑ x : m, U (em i') x * X x k) * V k (ep j')
  simp only [isNSAVESolution_iff, hmul, Matrix.submatrix_apply]
  exact ⟨fun h i' j' ↦ h (em i') (ep j'),
    fun h i j ↦ by simpa using h (em.symm i) (ep.symm j)⟩

/-- For finite index types `m` and `p`, if square coefficient matrices `A, C` and `B, D` satisfy
`σ₀(C) * σ₀(D) < σ_{card m - 1}(A) * σ_{card p - 1}(B)`, then the NSAVE
`A * X * B - |C * X * D| = F` has a unique solution for every `F : Matrix m p ℝ`. -/
theorem existsUnique_isNSAVESolution_of_singularValues_lt_types
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hσ : (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
      (toEuclideanLin A).singularValues (Fintype.card m - 1) *
        (toEuclideanLin B).singularValues (Fintype.card p - 1))
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X := by
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let ep : Fin (Fintype.card p) ≃ p := (Fintype.equivFin p).symm
  have hσ' : (toEuclideanLin (C.submatrix em em)).singularValues 0 *
      (toEuclideanLin (D.submatrix ep ep)).singularValues 0 <
      (toEuclideanLin (A.submatrix em em)).singularValues (Fintype.card m - 1) *
        (toEuclideanLin (B.submatrix ep ep)).singularValues (Fintype.card p - 1) := by
    simpa only [singularValues_submatrix_equiv] using hσ
  obtain ⟨X', hX', huniq'⟩ := existsUnique_isNSAVESolution_of_singularValues_lt
    hσ' (F.submatrix em ep)
  refine ⟨X'.submatrix em.symm ep.symm, ?_, fun Y hY ↦ ?_⟩
  · change IsNSAVESolution A C B D F (X'.submatrix em.symm ep.symm)
    rw [isNSAVESolution_reindex_iff em ep]
    have h1 : (X'.submatrix em.symm ep.symm).submatrix em ep = X' := by
      ext i' j'; simp
    rwa [h1]
  · have hY' : Y.submatrix em ep = X' :=
      huniq' (Y.submatrix em ep) ((isNSAVESolution_reindex_iff em ep A C B D F Y).mp hY)
    ext i j
    simpa using congr_fun₂ hY' (em.symm i) (ep.symm j)

end MainTheorems

/-! ### 2. Necessary and sufficient conditions (Theorem 2.5) -/

section Theorem25

/-- Unconditional four-way equivalence of matrix criteria for `S = Bᵀ ⊗ₖ A` and `T = Dᵀ ⊗ₖ C`:
the row `W`-property of `(S + T, S - T)`, nonsingularity of all nontrivial nonnegative diagonal
combinations `diagonal f₁ * (S + T) + diagonal f₂ * (S - T)`, nonsingularity of `S + T` together
with the P-matrix property of `(S - T) * (S + T)⁻¹`, and nonsingularity of
`S + (1 - 2 • diagonal Λ) * T` for all diagonal `Λ` with entries in `[0, 1]`. -/
theorem tfae_rowWProperty_nsave {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A C : Matrix m m ℝ) (B D : Matrix p p ℝ) :
    let S : Matrix (p × m) (p × m) ℝ := Bᵀ ⊗ₖ A
    let T : Matrix (p × m) (p × m) ℝ := Dᵀ ⊗ₖ C
    List.TFAE
      [ HasRowWProperty (S + T) (S - T),
        ∀ f₁ f₂ : p × m → ℝ, (∀ i, 0 ≤ f₁ i) → (∀ i, 0 ≤ f₂ i) → (∀ i, 0 < f₁ i + f₂ i) →
          (diagonal f₁ * (S + T) + diagonal f₂ * (S - T)).det ≠ 0,
        IsUnit (S + T) ∧ ((S - T) * (S + T)⁻¹).IsPMatrix,
        ∀ Λ : p × m → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
          IsUnit (S + (1 - (2 : ℝ) • diagonal Λ) * T) ] := by
  intro S T
  tfae_have 1 ↔ 2 := hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero (S + T) (S - T)
  tfae_have 1 ↔ 3 := hasRowWProperty_iff_isUnit_and_isPMatrix (S + T) (S - T)
  tfae_have 2 → 4 := fun h2 Λ hΛ ↦ by
    have hdet := h2 (fun i ↦ 1 - Λ i) Λ (fun i ↦ sub_nonneg.mpr (hΛ i).2)
      (fun i ↦ (hΛ i).1) (fun i ↦ by linarith)
    have h12Λ : (1 : Matrix (p × m) (p × m) ℝ) - (2 : ℝ) • diagonal Λ =
        diagonal (fun i ↦ 1 - 2 * Λ i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hmat : diagonal (fun i ↦ 1 - Λ i) * (S + T) + diagonal Λ * (S - T) =
        S + (1 - (2 : ℝ) • diagonal Λ) * T := by
      ext i j
      simp only [h12Λ, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul]
      ring
    rw [hmat] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  tfae_have 4 → 2 := fun h4 f₁ f₂ hf₁ hf₂ hf12 ↦ by
    let Λ : p × m → ℝ := fun i ↦ f₂ i / (f₁ i + f₂ i)
    have hΛ : ∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨div_nonneg (hf₂ i) (hf12 i).le, (div_le_one (hf12 i)).mpr (by linarith [hf₁ i])⟩
    have h12Λ : (1 : Matrix (p × m) (p × m) ℝ) - (2 : ℝ) • diagonal Λ =
        diagonal (fun i ↦ 1 - 2 * Λ i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hfac : diagonal f₁ * (S + T) + diagonal f₂ * (S - T) =
        diagonal (fun i ↦ f₁ i + f₂ i) * (S + (1 - (2 : ℝ) • diagonal Λ) * T) := by
      ext i j
      simp only [h12Λ, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul]
      have hi : (f₁ i + f₂ i) * (1 - 2 * Λ i) = f₁ i - f₂ i := by
        dsimp only [Λ]
        field_simp [(hf12 i).ne']
        ring
      calc f₁ i * (S i j + T i j) + f₂ i * (S i j - T i j)
          = (f₁ i + f₂ i) * S i j + (f₁ i - f₂ i) * T i j := by ring
        _ = (f₁ i + f₂ i) * S i j + ((f₁ i + f₂ i) * (1 - 2 * Λ i)) * T i j := by rw [hi]
        _ = (f₁ i + f₂ i) * (S i j + (1 - 2 * Λ i) * T i j) := by ring
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf12 i).ne') ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (h4 Λ hΛ)).ne_zero
  tfae_finish

/-- Unconditional sufficiency: if `(Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C, Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C)` has the row
`W`-property, then the NSAVE `A * X * B - |C * X * D| = F` has a unique solution for every
`F : Matrix m p ℝ`. -/
theorem forall_existsUnique_isNSAVESolution_of_rowWProperty
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hW : HasRowWProperty (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C))
    (F : Matrix m p ℝ) :
    ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X := by
  have h5 := ((tfae_rowWProperty_nsave A C B D).out 1 4).mp hW
  rw [existsUnique_isNSAVESolution_iff_vec]
  exact existsUnique_isNGAVESolution_of_forall_isUnit h5 F.vec

/-- Equivalence between unique NSAVE solvability and the row `W`-property under nonsingularity of
`Dᵀ ⊗ₖ C`: when `IsUnit (Dᵀ ⊗ₖ C)`, unique solvability of `A * X * B - |C * X * D| = F` for all
`F : Matrix m p ℝ` is equivalent to `HasRowWProperty (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C)`. -/
theorem forall_existsUnique_isNSAVESolution_iff_rowWProperty_of_isUnit_kronecker
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A C : Matrix m m ℝ} {B D : Matrix p p ℝ} (hT : IsUnit (Dᵀ ⊗ₖ C)) :
    (∀ F : Matrix m p ℝ, ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X) ↔
      HasRowWProperty (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) :=
  ((forall_existsUnique_isNSAVESolution_iff A C B D).trans
    (forall_existsUnique_isNGAVESolution_iff_of_isUnit hT)).trans
    ((tfae_rowWProperty_nsave A C B D).out 1 4).symm

/-- Five-way equivalence under nonsingularity of `C` and `D`: when `IsUnit C` and `IsUnit D`,
unique solvability of `A * X * B - |C * X * D| = F` for all `F : Matrix m p ℝ` is equivalent to
each of the four matrix criteria for `S = Bᵀ ⊗ₖ A` and `T = Dᵀ ⊗ₖ C`. -/
theorem tfae_existsUnique_isNSAVESolution_of_isUnit {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {A C : Matrix m m ℝ} {B D : Matrix p p ℝ}
    (hC : IsUnit C) (hD : IsUnit D) :
    let S : Matrix (p × m) (p × m) ℝ := Bᵀ ⊗ₖ A
    let T : Matrix (p × m) (p × m) ℝ := Dᵀ ⊗ₖ C
    List.TFAE
      [ ∀ F : Matrix m p ℝ, ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X,
        HasRowWProperty (S + T) (S - T),
        ∀ f₁ f₂ : p × m → ℝ, (∀ i, 0 ≤ f₁ i) → (∀ i, 0 ≤ f₂ i) → (∀ i, 0 < f₁ i + f₂ i) →
          (diagonal f₁ * (S + T) + diagonal f₂ * (S - T)).det ≠ 0,
        IsUnit (S + T) ∧ ((S - T) * (S + T)⁻¹).IsPMatrix,
        ∀ Λ : p × m → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
          IsUnit (S + (1 - (2 : ℝ) • diagonal Λ) * T) ] := by
  intro S T
  have h12 := forall_existsUnique_isNSAVESolution_iff_rowWProperty_of_isUnit_kronecker
    (A := A) (B := B) (isUnit_transpose_kronecker hC hD).1
  have hsub := tfae_rowWProperty_nsave A C B D
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := hsub.out 1 2
  tfae_have 2 ↔ 4 := hsub.out 1 3
  tfae_have 2 ↔ 5 := hsub.out 1 4
  tfae_finish

/-- Five-way equivalence for square `n × n` real matrices `A, C, B, D : Matrix (Fin n) (Fin n) ℝ`
under nonsingularity of `C` and `D`. -/
theorem tfae_existsUnique_isNSAVESolution_fin_of_isUnit {n : ℕ}
    {A C B D : Matrix (Fin n) (Fin n) ℝ} (hC : IsUnit C) (hD : IsUnit D) :
    let S : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Bᵀ ⊗ₖ A
    let T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Dᵀ ⊗ₖ C
    List.TFAE
      [ ∀ F : Matrix (Fin n) (Fin n) ℝ,
          ∃! X : Matrix (Fin n) (Fin n) ℝ, IsNSAVESolution A C B D F X,
        HasRowWProperty (S + T) (S - T),
        ∀ f₁ f₂ : Fin n × Fin n → ℝ,
          (∀ i, 0 ≤ f₁ i) → (∀ i, 0 ≤ f₂ i) → (∀ i, 0 < f₁ i + f₂ i) →
            (diagonal f₁ * (S + T) + diagonal f₂ * (S - T)).det ≠ 0,
        IsUnit (S + T) ∧ ((S - T) * (S + T)⁻¹).IsPMatrix,
        ∀ Λ : Fin n × Fin n → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
          IsUnit (S + (1 - (2 : ℝ) • diagonal Λ) * T) ] :=
  tfae_existsUnique_isNSAVESolution_of_isUnit hC hD

end Theorem25

end Papers.arxiv_2101_12575
