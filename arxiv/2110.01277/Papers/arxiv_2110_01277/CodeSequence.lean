module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Alizadeh, S. P. Glasby, Cheryl E.
   Praeger, "Sequences of linear codes where the rate times distance grows rapidly",
   arXiv:2110.01277 (v1), https://arxiv.org/abs/2110.01277. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2110_01277.BoundedConstruction
public import Papers.arxiv_2110_01277.MatrixFamily

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Sequence of Linear Codes with Unbounded `k * d / n`

This module constructs the matrix-column codes `matrixCode F i`, their bounded iterated family
`iterCode (matrixCodeBasis F i) _ j`, and the main sequence `seqCode F i` over an arbitrary field
`F` achieving `k_i * d_i / n_i = 2i > √k_i - 1 > 2i - 1` for all `i ≥ 1`, together with formal
counterexamples demonstrating why the repaired index `4 * i ^ 2 + 2 * i - 1` and the squared
factor `(2 * i - 1) ^ 2` are required.

## Main declarations

* `Papers.arxiv_2110_01277.matrixCode` and
  `Papers.arxiv_2110_01277.matrixCodeBasis`: the `F`-linear code `C(i)` and ordered basis `B(i)`
  spanned by the first `2 * i - 1` columns of `matA F i`.
* `Papers.arxiv_2110_01277.finrank_matrixCode`,
  `Papers.arxiv_2110_01277.hammingMinDist_matrixCode`,
  `Papers.arxiv_2110_01277.isUBounded_matrixCode`,
  `Papers.arxiv_2110_01277.isBounded_matrixCode`,
  `Papers.arxiv_2110_01277.not_isBounded_matrixCode_one`,
  `Papers.arxiv_2110_01277.finrank_iterMatrixCode`,
  `Papers.arxiv_2110_01277.hammingMinDist_iterMatrixCode`,
  `Papers.arxiv_2110_01277.isUBounded_iterMatrixCode`,
  `Papers.arxiv_2110_01277.iterLen_eq_two_mul_hammingMinDist_iterMatrixCode`,
  `Papers.arxiv_2110_01277.rateTimesDist_iterMatrixCode`, and
  `Papers.arxiv_2110_01277.iterMatrixCode_u_mul_k`: parameters, boundedness, sharpness at `i = 1`,
  and product identities for `C(i)` and its iterated family.
* `Papers.arxiv_2110_01277.seqCode` and `Papers.arxiv_2110_01277.seqBasis`: the main sequence
  of bounded linear codes using `j = 4 * (i + 1)^2 - 6 * (i + 1) + 1 = 4 * i^2 + 2 * i - 1`.
* `Papers.arxiv_2110_01277.finrank_seqCode`,
  `Papers.arxiv_2110_01277.hammingMinDist_seqCode`,
  `Papers.arxiv_2110_01277.isUBounded_seqCode`,
  `Papers.arxiv_2110_01277.isBounded_seqCode`, and
  `Papers.arxiv_2110_01277.rateTimesDist_seqCode`: exact parameters and linear growth of
  `seqCode F i`.
* `Papers.arxiv_2110_01277.rateTimesDist_seqCode_bounds` and
  `Papers.arxiv_2110_01277.exists_code_sequence_rateTimesDist`: main existence and square-root
  growth bounds over every field `F`.
* `Papers.arxiv_2110_01277.seqCodeLiteral_counterexample_forall`,
  `Papers.arxiv_2110_01277.seqCodeLiteral_zmod2_one`, and
  `Papers.arxiv_2110_01277.iterMatrixCode_u_mul_k_literal_ne`: counterexamples to the
  un-repaired literal formulas.

## Source correspondence

* Section 4.2, `Definition \ref{defff}` (`main.tex:585-590`, `arXiv:2110.01277v1`): `matrixCode`,
  `matrixCodeBasis`.
* Section 4.2, `Proposition \ref{propf}` (`main.tex:594-627`, `arXiv:2110.01277v1`):
  `isUBounded_matrixCode`, `isUBounded_iterMatrixCode`,
  `iterLen_eq_two_mul_hammingMinDist_iterMatrixCode`, `iterMatrixCode_u_mul_k`, and associated
  parameter formulas.
* Section 4.2, `Definition \ref{def:Fi}` and `Theorem \ref{corf}` (`main.tex:631-669`,
  `arXiv:2110.01277v1`): `seqCode`, `seqBasis`, `seqLen_eq`, `finrank_seqCode`,
  `hammingMinDist_seqCode`, `isUBounded_seqCode`, `rateTimesDist_seqCode` (with repaired index
  `4 * i ^ 2 + 2 * i - 1`).
* Section 1 and Section 4.2, `Theorem \ref{main}` (`main.tex:180-183, 671-674`,
  `arXiv:2110.01277v1`): `rateTimesDist_seqCode_bounds`, `exists_code_sequence_rateTimesDist`.

## Formalization Notes

* `Definition \ref{def:Fi}` and `Theorem \ref{corf}` (`main.tex:634, 650, 655`) write
  `4i^2 - 2i - 1` when substituting `i ↦ i + 1` into `4i^2 - 6i + 1`, whereas
  `4(i + 1)^2 - 6(i + 1) + 1 = 4i^2 + 2i - 1`. With the literal `4i^2 - 2i - 1`, `K_i = 4i^2`,
  `K_i D_i / N_i = 2i^2 / (i + 1) < 2i`, and `K_i D_i / N_i > √K_i - 1` fails for all `i ≥ 1`
  (proved in `seqCodeLiteral_counterexample_forall` and `seqCodeLiteral_zmod2_one`).
* The proof of `Theorem \ref{corf}` (`main.tex:668`) also prints denominator `2i` in place of
  `2(i + 1)` in `4(i + 1)i / (2(i + 1)) = 2i`.
* Line `main.tex:622` writes `u_j (2i + j - 1) = (2i - 1) d_j`, omitting the square on `2i - 1`;
  the true identity is `u_j (2i + j - 1) = (2i - 1)^2 d_j` (`iterMatrixCode_u_mul_k`, with
  disproof of the unsquared equation in `iterMatrixCode_u_mul_k_literal_ne`).
-/

public section

namespace Papers.arxiv_2110_01277

open TauCeti

section MatrixCodes

/-- The first `2 * i - 1` columns `(a_1, ..., a_{2i-1})` of `matA F i`. -/
def matAInitCols (F : Type*) [Ring F] (i : ℕ) :
    Fin (2 * i - 1) → (Fin (2 * i) → F) :=
  fun j r ↦ matA F i r ⟨j.1, by omega⟩

/-- Definitional formula for `matAInitCols`. -/
theorem matAInitCols_def (F : Type*) [Ring F] (i : ℕ) :
    matAInitCols F i = fun j r ↦ matA F i r ⟨j.1, by omega⟩ := by
  unfold matAInitCols
  rfl

@[simp]
theorem matAInitCols_apply (F : Type*) [Ring F] (i : ℕ)
    (j : Fin (2 * i - 1)) (r : Fin (2 * i)) :
    matAInitCols F i j r = matA F i r ⟨j.1, by omega⟩ := by
  rw [matAInitCols_def]

/-- The columns `(a_1, ..., a_{2i-1})` of `matA F i` are linearly independent over any field `F`.
-/
theorem linearIndependent_matAInitCols {F : Type*} [Field F] (i : ℕ) :
    LinearIndependent F (matAInitCols F i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : IsEmpty (Fin (2 * 0 - 1)) := ⟨Fin.elim0⟩
    exact linearIndependent_empty_type
  · have hdet : (matA F i).det ≠ 0 := by
      rw [det_matA hi]
      exact one_ne_zero
    have hcols : LinearIndependent F (matA F i).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hinj : Function.Injective (Fin.castLE (by omega : 2 * i - 1 ≤ 2 * i)) :=
      Fin.castLE_injective _
    have hcomp : matAInitCols F i = (matA F i).col ∘ Fin.castLE (by omega) := by
      ext j r
      rfl
    rw [hcomp]
    exact hcols.comp _ hinj

/-- The `F`-linear code `C(i) ≤ F^{2i}` spanned by the first `2 * i - 1` columns of `matA F i`. -/
noncomputable def matrixCode (F : Type*) [Field F] (i : ℕ) :
    LinearCode F (Fin (2 * i)) :=
  Submodule.span F (Set.range (matAInitCols F i))

/-- Definitional formula for `matrixCode`. -/
theorem matrixCode_def (F : Type*) [Field F] (i : ℕ) :
    matrixCode F i = Submodule.span F (Set.range (matAInitCols F i)) := by
  unfold matrixCode
  rfl

/-- The ordered basis `B(i) = (a_1, ..., a_{2i-1})` of `matrixCode F i`. -/
noncomputable def matrixCodeBasis (F : Type*) [Field F] (i : ℕ) :
    Module.Basis (Fin (2 * i - 1)) F (matrixCode F i) :=
  (Module.Basis.span (linearIndependent_matAInitCols (F := F) i)).map
    (LinearEquiv.ofEq _ _ (matrixCode_def F i).symm)

@[simp]
theorem coe_matrixCodeBasis_apply (F : Type*) [Field F] (i : ℕ)
    (j : Fin (2 * i - 1)) :
    ((matrixCodeBasis F i j : matrixCode F i) : Fin (2 * i) → F) = matAInitCols F i j := by
  simp [matrixCodeBasis]

/-- Dimension of `matrixCode F i` equals `2 * i - 1`. -/
theorem finrank_matrixCode (F : Type*) [Field F] (i : ℕ) :
    Module.finrank F (matrixCode F i) = 2 * i - 1 := by
  rw [Module.finrank_eq_card_basis (matrixCodeBasis F i), Fintype.card_fin]

/-- For `1 ≤ i`, `matrixCode F i` is nonzero. -/
theorem matrixCode_ne_bot (F : Type*) [Field F] {i : ℕ} (hi : 1 ≤ i) :
    matrixCode F i ≠ ⊥ := by
  intro hbot
  have hdim := finrank_matrixCode F i
  rw [hbot, finrank_bot] at hdim
  omega

/-- Minimum distance of `matrixCode F i` equals `1` for `1 ≤ i`. -/
theorem hammingMinDist_matrixCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) = 1 := by
  have hne : matrixCode F i ≠ ⊥ := matrixCode_ne_bot F hi
  have hnt : (matrixCode F i : Set (Fin (2 * i) → F)).Nontrivial := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨0, (matrixCode F i).zero_mem, x, hx, hx0.symm⟩
  have hge : 1 ≤ Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) :=
    Set.hammingMinDist_pos_iff.mpr hnt
  let w : Fin (2 * i) → F := ∑ j : Fin (2 * i - 1), matAInitCols F i j
  have hw_mem : w ∈ matrixCode F i := by
    rw [matrixCode_def]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  have hw_norm : hammingNorm w = 1 := by
    have hcols : w = ∑ j : Fin (2 * i - 1), fun r ↦ matA F i r ⟨j.1, by omega⟩ := by
      ext r
      simp [w]
    rw [hcols]
    exact hammingNorm_sum_matA_col_init hi
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hw_norm
    omega
  have hle : Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) ≤ 1 := by
    simpa [hw_norm] using Set.hammingMinDist_le_hammingNorm (matrixCode F i).zero_mem hw_mem hw_ne
  omega

/-- For `2 ≤ i`, `matrixCode F i` is `(2 * i - 1)`-bounded relative to `matrixCodeBasis F i`. -/
theorem isUBounded_matrixCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 2 ≤ i) :
    IsUBounded (2 * i - 1) (matrixCode F i) (matrixCodeBasis F i) := by
  have hi1 : 1 ≤ i := by omega
  have hmin : Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) = 1 :=
    hammingMinDist_matrixCode F hi1
  refine
    { u_pos := by omega
      k_pos := by omega
      weight_basis := fun j ↦ ?_
      weight_sum := ?_
      bound := ?_ }
  · rw [coe_matrixCodeBasis_apply]
    have hcol : matAInitCols F i j = fun r ↦ matA F i r ⟨j.1, by omega⟩ := by
      ext r
      simp
    rw [hcol]
    exact hammingNorm_matA_col hi1 ⟨j.1, by omega⟩
  · rw [hmin]
    have hsum : (∑ j : Fin (2 * i - 1),
        ((matrixCodeBasis F i j : matrixCode F i) : Fin (2 * i) → F)) =
        ∑ j : Fin (2 * i - 1), fun r ↦ matA F i r ⟨j.1, by omega⟩ := by
      ext r
      simp [Finset.sum_apply]
    rw [hsum]
    exact hammingNorm_sum_matA_col_init hi1
  · rw [hmin, rat_bounded_ineq_iff (by omega : 1 ≤ 2 * i - 1)]
    have hmul : 2 * i ≤ (2 * i - 1) * (2 * i - 1) := by
      have hi2 : 2 ≤ i := hi
      zify [show 1 ≤ 2 * i by omega]
      nlinarith
    omega

/-- For `2 ≤ i`, `matrixCode F i` satisfies `IsBounded`. -/
theorem isBounded_matrixCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ} (hi : 2 ≤ i) :
    IsBounded (matrixCode F i) :=
  (isBounded_def _).mpr ⟨2 * i - 1, 2 * i - 1, matrixCodeBasis F i, isUBounded_matrixCode F hi⟩

/-- Sharpness of `2 ≤ i` for boundedness of `matrixCode`: at `i = 1`, `matrixCode F 1` is not
bounded relative to any basis. -/
theorem not_isBounded_matrixCode_one (F : Type*) [Field F] [DecidableEq F] :
    ¬ IsBounded (matrixCode F 1) := by
  rw [isBounded_def]
  rintro ⟨u, k, B, hu⟩
  have hk : k = 1 := by
    have hdim := finrank_matrixCode F 1
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin] at hdim
    omega
  subst hk
  exact not_isUBounded_of_fin_one B hu

/-- `rateTimesDist (matrixCode F i) = (2 * i - 1) / (2 * i)` for `1 ≤ i`. -/
theorem rateTimesDist_matrixCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    rateTimesDist (matrixCode F i) = ((2 * i - 1 : ℕ) : ℚ) / (2 * (i : ℚ)) := by
  rw [rateTimesDist_def, Fintype.card_fin, finrank_matrixCode, hammingMinDist_matrixCode F hi]
  push_cast
  ring

private lemma matrixCode_iter_cond_succ {i j : ℕ} (hi : 2 ≤ i)
    (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    (1 : ℚ) * (1 + ((j + 1 : ℕ) : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤
      ((2 * i - 1 : ℕ) : ℚ) := by
  have hk : 1 ≤ 2 * i - 1 := by omega
  have h46 : 6 * i ≤ 4 * i ^ 2 := by nlinarith
  have hj1 : j + 1 ≤ (2 * i - 1) * (2 * i - 2) := by
    zify [h46, show 1 ≤ 2 * i by omega, show 2 ≤ 2 * i by omega] at hj ⊢
    nlinarith
  have hnat : (2 * i - 1) + (j + 1) ≤ (2 * i - 1) * (2 * i - 1) := by
    zify [show 1 ≤ 2 * i by omega, show 2 ≤ 2 * i by omega] at hj1 ⊢
    nlinarith
  have hk_pos : (0 : ℚ) < ((2 * i - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr hk
  rw [one_mul, ← mul_le_mul_iff_of_pos_left hk_pos]
  calc
    ((2 * i - 1 : ℕ) : ℚ) * (1 + ((j + 1 : ℕ) : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) =
        ((2 * i - 1 : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ) := by
      field_simp [hk_pos.ne']
    _ ≤ ((2 * i - 1 : ℕ) : ℚ) * ((2 * i - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat

private lemma matrixCode_iter_cond {i j : ℕ} (hi : 2 ≤ i)
    (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    (1 : ℚ) * (1 + (j : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤ ((2 * i - 1 : ℕ) : ℚ) := by
  refine le_trans ?_ (matrixCode_iter_cond_succ hi hj)
  have hinc : (j : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by norm_cast; omega
  gcongr

/-- Code length formula `n_j = 2i * ∏_{ℓ=1}^j (2i - 1 + ℓ)` for the `j`-th iterate of `C(i)`. -/
theorem iterLen_matrixCode (i j : ℕ) :
    iterLen (2 * i) (2 * i - 1) j = 2 * i * ∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l) :=
  iterLen_eq_prod (2 * i) (2 * i - 1) j

/-- Dimension formula `k_j = 2i - 1 + j` for the `j`-th iterate of `matrixCode F i` (`1 ≤ i`). -/
theorem finrank_iterMatrixCode (F : Type*) [Field F] {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    Module.finrank F (iterCode (matrixCodeBasis F i) (by omega) j) = 2 * i - 1 + j :=
  finrank_iterCode (matrixCodeBasis F i) (by omega) j

/-- Minimum distance `d_j = ∏_{ℓ=1}^j (2i - 1 + ℓ)` of the `j`-th iterate of `matrixCode F i`
for `2 ≤ i` and `j ≤ 4 * i ^ 2 - 6 * i + 1`. -/
theorem hammingMinDist_iterMatrixCode (F : Type*) [Field F] [DecidableEq F] {i j : ℕ}
    (hi : 2 ≤ i) (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    Set.hammingMinDist
        (iterCode (matrixCodeBasis F i) (by omega) j :
          Set (Fin (iterLen (2 * i) (2 * i - 1) j) → F)) =
      ∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l) := by
  have hcond : (Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) : ℚ) *
      (1 + (j : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤ ((2 * i - 1 : ℕ) : ℚ) := by
    rw [hammingMinDist_matrixCode F (by omega)]
    exact matrixCode_iter_cond hi hj
  rw [hammingMinDist_iterCode_of_isUBounded (isUBounded_matrixCode F hi) j hcond,
    hammingMinDist_matrixCode F (by omega), one_mul]

/-- Length-to-distance proportionality `n_j = 2 * i * d_j` for `2 ≤ i` and
`j ≤ 4 * i ^ 2 - 6 * i + 1`. -/
theorem iterLen_eq_two_mul_hammingMinDist_iterMatrixCode (F : Type*) [Field F] [DecidableEq F]
    {i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    iterLen (2 * i) (2 * i - 1) j =
      2 * i *
        Set.hammingMinDist
          (iterCode (matrixCodeBasis F i) (by omega) j :
            Set (Fin (iterLen (2 * i) (2 * i - 1) j) → F)) := by
  rw [hammingMinDist_iterMatrixCode F hi hj, iterLen_matrixCode]

/-- For `2 ≤ i` and `j ≤ 4 * i ^ 2 - 6 * i + 1`, `iterCode (matrixCodeBasis F i) _ j` is
`u_j`-bounded relative to `iterBasis (matrixCodeBasis F i) _ j` with
`u_j = (2i - 1) * ∏_{ℓ=1}^j (2i - 2 + ℓ)`. -/
theorem isUBounded_iterMatrixCode (F : Type*) [Field F] [DecidableEq F] {i j : ℕ}
    (hi : 2 ≤ i) (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    IsUBounded ((2 * i - 1) * ∏ l ∈ Finset.Icc 1 j, (2 * i - 2 + l))
      (iterCode (matrixCodeBasis F i) (by omega) j)
      (iterBasis (matrixCodeBasis F i) (by omega) j) := by
  have hcond : (Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) : ℚ) *
      (1 + (j : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤ ((2 * i - 1 : ℕ) : ℚ) := by
    rw [hammingMinDist_matrixCode F (by omega)]
    exact matrixCode_iter_cond hi hj
  have hcond_succ : (Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) : ℚ) *
      (1 + ((j + 1 : ℕ) : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤ ((2 * i - 1 : ℕ) : ℚ) := by
    rw [hammingMinDist_matrixCode F (by omega)]
    exact matrixCode_iter_cond_succ hi hj
  have hbdd := (isUBounded_iterCode_iff (isUBounded_matrixCode F hi) j hcond).mpr hcond_succ
  have hprod_eq : (∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l - 1)) =
      ∏ l ∈ Finset.Icc 1 j, (2 * i - 2 + l) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    omega
  rwa [hprod_eq] at hbdd

/-- Explicit formula `(2i - 1 + j) / (2i)` for `rateTimesDist` of the `j`-th iterate of
`matrixCode F i` when `2 ≤ i` and `j ≤ 4 * i ^ 2 - 6 * i + 1`. -/
theorem rateTimesDist_iterMatrixCode (F : Type*) [Field F] [DecidableEq F] {i j : ℕ}
    (hi : 2 ≤ i) (hj : j ≤ 4 * i ^ 2 - 6 * i + 1) :
    rateTimesDist (iterCode (matrixCodeBasis F i) (by omega) j) =
      ((2 * i - 1 + j : ℕ) : ℚ) / (2 * (i : ℚ)) := by
  have hcond : (Set.hammingMinDist (matrixCode F i : Set (Fin (2 * i) → F)) : ℚ) *
      (1 + (j : ℚ) * ((2 * i - 1 : ℕ) : ℚ)⁻¹) ≤ ((2 * i - 1 : ℕ) : ℚ) := by
    rw [hammingMinDist_matrixCode F (by omega)]
    exact matrixCode_iter_cond hi hj
  rw [rateTimesDist_iterCode (isUBounded_matrixCode F hi) j hcond,
    rateTimesDist_matrixCode F (by omega), hammingMinDist_matrixCode F (by omega)]
  have hi_ne : (i : ℚ) ≠ 0 := by
    have : (0 : ℚ) < i := by norm_cast; omega
    exact this.ne'
  field_simp [hi_ne]
  push_cast [show 1 ≤ 2 * i by omega]
  ring

/-- Telescoping product identity `u_j * (2i + j - 1) = (2i - 1)^2 * d_j` for all `2 ≤ i` and
`j : ℕ`. -/
theorem iterMatrixCode_u_mul_k {i j : ℕ} (hi : 2 ≤ i) :
    ((2 * i - 1) * ∏ l ∈ Finset.Icc 1 j, (2 * i - 2 + l)) * (2 * i + j - 1) =
      (2 * i - 1) ^ 2 * ∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l) := by
  induction j with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have hm1 : 2 * i + (m + 1) - 1 = 2 * i + m := by omega
    have hm2 : 2 * i - 2 + (m + 1) = 2 * i + m - 1 := by omega
    have hm3 : 2 * i - 1 + (m + 1) = 2 * i + m := by omega
    rw [hm1, hm2, hm3]
    calc
      ((2 * i - 1) * ((∏ l ∈ Finset.Icc 1 m, (2 * i - 2 + l)) * (2 * i + m - 1))) *
          (2 * i + m) =
          (((2 * i - 1) * ∏ l ∈ Finset.Icc 1 m, (2 * i - 2 + l)) * (2 * i + m - 1)) *
            (2 * i + m) := by ring
      _ = ((2 * i - 1) ^ 2 * ∏ l ∈ Finset.Icc 1 m, (2 * i - 1 + l)) * (2 * i + m) := by
          rw [ih]
      _ = (2 * i - 1) ^ 2 * ((∏ l ∈ Finset.Icc 1 m, (2 * i - 1 + l)) * (2 * i + m)) := by
          ring

/-- Disproof of the unsquared equation `u_j * (2i + j - 1) = (2i - 1) * d_j` for every `2 ≤ i`
and `j : ℕ`. -/
theorem iterMatrixCode_u_mul_k_literal_ne {i j : ℕ} (hi : 2 ≤ i) :
    ((2 * i - 1) * ∏ l ∈ Finset.Icc 1 j, (2 * i - 2 + l)) * (2 * i + j - 1) ≠
      (2 * i - 1) * ∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l) := by
  rw [iterMatrixCode_u_mul_k hi]
  have hd_pos : 0 < ∏ l ∈ Finset.Icc 1 j, (2 * i - 1 + l) :=
    Finset.prod_pos fun _ _ ↦ by omega
  have h2i : 3 ≤ 2 * i - 1 := by omega
  intro h
  have hsq : (2 * i - 1) ^ 2 = 2 * i - 1 := Nat.eq_of_mul_eq_mul_right hd_pos h
  nlinarith

end MatrixCodes

section MainSequence

/-- Code length `N_i` of the main sequence `seqCode F i`, using iteration count
`4 * (i + 1)^2 - 6 * (i + 1) + 1 = 4 * i^2 + 2 * i - 1`. -/
@[expose]
def seqLen (i : ℕ) : ℕ :=
  iterLen (2 * (i + 1)) (2 * (i + 1) - 1) (4 * i ^ 2 + 2 * i - 1)

/-- The `i`-th code `seqCode F i` in the main sequence of linear codes over `F`, obtained by
iterating `matrixCodeBasis F (i + 1)` exactly `4 * i ^ 2 + 2 * i - 1` times. -/
@[expose]
noncomputable def seqCode (F : Type*) [Field F] (i : ℕ) :
    LinearCode F (Fin (seqLen i)) :=
  iterCode (matrixCodeBasis F (i + 1)) (by omega) (4 * i ^ 2 + 2 * i - 1)

/-- The ordered basis `seqBasis F i` of `seqCode F i`. -/
@[expose]
noncomputable def seqBasis (F : Type*) [Field F] (i : ℕ) :
    Module.Basis (Fin (2 * (i + 1) - 1 + (4 * i ^ 2 + 2 * i - 1))) F (seqCode F i) :=
  iterBasis (matrixCodeBasis F (i + 1)) (by omega) (4 * i ^ 2 + 2 * i - 1)

private lemma repaired_j_eq (i : ℕ) (hi : 1 ≤ i) :
    4 * (i + 1) ^ 2 - 6 * (i + 1) + 1 = 4 * i ^ 2 + 2 * i - 1 := by
  have h1 : 6 * (i + 1) ≤ 4 * (i + 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ 4 * i ^ 2 + 2 * i := by nlinarith
  zify [h1, h2]
  ring

/-- Explicit product formula `seqLen i = 2(i + 1) * ∏_{ℓ=1}^{4i^2+2i-1} (2i + 1 + ℓ)`. -/
theorem seqLen_eq (i : ℕ) :
    seqLen i = 2 * (i + 1) * ∏ l ∈ Finset.Icc 1 (4 * i ^ 2 + 2 * i - 1), (2 * i + 1 + l) := by
  have h := iterLen_matrixCode (i + 1) (4 * i ^ 2 + 2 * i - 1)
  simpa [seqLen, show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using h

/-- For `1 ≤ i`, `dim(seqCode F i) = 4 * (i + 1) * i`. -/
theorem finrank_seqCode (F : Type*) [Field F] {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank F (seqCode F i) = 4 * (i + 1) * i := by
  have h := finrank_iterMatrixCode F (by omega : 1 ≤ i + 1) (4 * i ^ 2 + 2 * i - 1)
  change Module.finrank F (seqCode F i) = _ at h
  rw [h]
  have h1 : 1 ≤ 4 * i ^ 2 + 2 * i := by nlinarith
  zify [h1, show 1 ≤ 2 * (i + 1) by omega]
  ring

/-- For `1 ≤ i`, `d(seqCode F i) = ∏_{ℓ=1}^{4i^2+2i-1} (2i + 1 + ℓ)`. -/
theorem hammingMinDist_seqCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    Set.hammingMinDist (seqCode F i : Set (Fin (seqLen i) → F)) =
      ∏ l ∈ Finset.Icc 1 (4 * i ^ 2 + 2 * i - 1), (2 * i + 1 + l) := by
  have hj : 4 * i ^ 2 + 2 * i - 1 ≤ 4 * (i + 1) ^ 2 - 6 * (i + 1) + 1 :=
    (repaired_j_eq i hi).symm.le
  have h := hammingMinDist_iterMatrixCode F (by omega : 2 ≤ i + 1) hj
  change Set.hammingMinDist (seqCode F i : Set (Fin (seqLen i) → F)) = _ at h
  rw [h]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  omega

/-- For `1 ≤ i`, `seqCode F i` is `U_i`-bounded relative to `seqBasis F i` with
`U_i = (2i + 1) * ∏_{ℓ=1}^{4i^2+2i-1} (2i + ℓ)`. -/
theorem isUBounded_seqCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    IsUBounded ((2 * i + 1) * ∏ l ∈ Finset.Icc 1 (4 * i ^ 2 + 2 * i - 1), (2 * i + l))
      (seqCode F i) (seqBasis F i) := by
  have hj : 4 * i ^ 2 + 2 * i - 1 ≤ 4 * (i + 1) ^ 2 - 6 * (i + 1) + 1 :=
    (repaired_j_eq i hi).symm.le
  have h := isUBounded_iterMatrixCode F (by omega : 2 ≤ i + 1) hj
  have hcoeff : (2 * (i + 1) - 1) * ∏ l ∈ Finset.Icc 1 (4 * i ^ 2 + 2 * i - 1),
        (2 * (i + 1) - 2 + l) =
      (2 * i + 1) * ∏ l ∈ Finset.Icc 1 (4 * i ^ 2 + 2 * i - 1), (2 * i + l) := by
    rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
    congr 1
  rw [hcoeff] at h
  exact h

/-- Every code `seqCode F i` (`1 ≤ i`) in the main sequence is bounded. -/
theorem isBounded_seqCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ} (hi : 1 ≤ i) :
    IsBounded (seqCode F i) :=
  (isBounded_def _).mpr ⟨_, _, seqBasis F i, isUBounded_seqCode F hi⟩

/-- For all `1 ≤ i`, `rateTimesDist (seqCode F i) = 2 * i`. -/
theorem rateTimesDist_seqCode (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    rateTimesDist (seqCode F i) = 2 * (i : ℚ) := by
  have hj : 4 * i ^ 2 + 2 * i - 1 ≤ 4 * (i + 1) ^ 2 - 6 * (i + 1) + 1 :=
    (repaired_j_eq i hi).symm.le
  have h := rateTimesDist_iterMatrixCode F (by omega : 2 ≤ i + 1) hj
  change rateTimesDist (seqCode F i) = _ at h
  rw [h]
  have h1 : 1 ≤ 4 * i ^ 2 + 2 * i := by nlinarith
  have hi1_ne : ((i : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < i + 1 := by norm_cast; omega
    exact this.ne'
  push_cast [h1, show 1 ≤ 2 * (i + 1) by omega]
  field_simp [hi1_ne]
  ring

/-- For every field `F` and `1 ≤ i`, `seqCode F i` satisfies
`rateTimesDist (seqCode F i) = 2i > √(dim(seqCode F i)) - 1 > 2i - 1`. -/
theorem rateTimesDist_seqCode_bounds (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    ((rateTimesDist (seqCode F i) : ℚ) : ℝ) = 2 * (i : ℝ) ∧
      2 * (i : ℝ) > Real.sqrt (Module.finrank F (seqCode F i) : ℝ) - 1 ∧
      Real.sqrt (Module.finrank F (seqCode F i) : ℝ) - 1 > 2 * (i : ℝ) - 1 := by
  have hrate : ((rateTimesDist (seqCode F i) : ℚ) : ℝ) = 2 * (i : ℝ) := by
    rw [rateTimesDist_seqCode F hi]
    push_cast
    ring
  have hdim : (Module.finrank F (seqCode F i) : ℝ) = 4 * ((i : ℝ) + 1) * (i : ℝ) := by
    rw [finrank_seqCode F hi]
    push_cast
    ring
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hsq_lt : (2 * (i : ℝ)) ^ 2 < 4 * ((i : ℝ) + 1) * (i : ℝ) := by nlinarith
  have hlt_sq : 4 * ((i : ℝ) + 1) * (i : ℝ) < (2 * (i : ℝ) + 1) ^ 2 := by nlinarith
  have hsqrt_gt : 2 * (i : ℝ) < Real.sqrt (4 * ((i : ℝ) + 1) * (i : ℝ)) := by
    calc
      2 * (i : ℝ) = Real.sqrt ((2 * (i : ℝ)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (4 * ((i : ℝ) + 1) * (i : ℝ)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hsqrt_lt : Real.sqrt (4 * ((i : ℝ) + 1) * (i : ℝ)) < 2 * (i : ℝ) + 1 := by
    calc
      Real.sqrt (4 * ((i : ℝ) + 1) * (i : ℝ)) < Real.sqrt ((2 * (i : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hlt_sq
      _ = 2 * (i : ℝ) + 1 := Real.sqrt_sq (by linarith)
  refine ⟨hrate, ?_, ?_⟩
  · rw [hdim]
    linarith
  · rw [hdim]
    linarith

/-- For each field `F`, there exists an infinite sequence of `F`-linear codes `(C_i)_{i ≥ 1}`
whose parameters satisfy `k_i * d_i / n_i = 2i > √k_i - 1 > 2i - 1`. -/
theorem exists_code_sequence_rateTimesDist (F : Type*) [Field F] [DecidableEq F] :
    ∃ (len : ℕ → ℕ) (C : ∀ i, LinearCode F (Fin (len i))),
      ∀ i, 1 ≤ i →
        ((rateTimesDist (C i) : ℚ) : ℝ) = 2 * (i : ℝ) ∧
        2 * (i : ℝ) > Real.sqrt (Module.finrank F (C i) : ℝ) - 1 ∧
        Real.sqrt (Module.finrank F (C i) : ℝ) - 1 > 2 * (i : ℝ) - 1 :=
  ⟨seqLen, seqCode F, fun _ hi ↦ rateTimesDist_seqCode_bounds F hi⟩

end MainSequence

section LiteralDefFiCounterexamples

/-- Code length produced by the un-repaired literal upper index `4 * i ^ 2 - 2 * i - 1`. -/
@[expose]
def seqLenLiteral (i : ℕ) : ℕ :=
  iterLen (2 * (i + 1)) (2 * (i + 1) - 1) (4 * i ^ 2 - 2 * i - 1)

/-- Linear code produced by the un-repaired literal upper index `4 * i ^ 2 - 2 * i - 1`. -/
@[expose]
noncomputable def seqCodeLiteral (F : Type*) [Field F] (i : ℕ) :
    LinearCode F (Fin (seqLenLiteral i)) :=
  iterCode (matrixCodeBasis F (i + 1)) (by omega) (4 * i ^ 2 - 2 * i - 1)

private lemma literal_k_add_j {i : ℕ} (hi : 1 ≤ i) :
    2 * (i + 1) - 1 + (4 * i ^ 2 - 2 * i - 1) = 4 * i ^ 2 := by
  have h1 : 2 * i + 1 ≤ 4 * i ^ 2 := by nlinarith
  omega

private lemma literal_j_le {i : ℕ} (hi : 1 ≤ i) :
    4 * i ^ 2 - 2 * i - 1 ≤ 4 * (i + 1) ^ 2 - 6 * (i + 1) + 1 := by
  have h2_1 : 2 * i + 1 ≤ 4 * i ^ 2 := by nlinarith
  have h2a : 2 * i ≤ 4 * i ^ 2 := by omega
  have h2b : 1 ≤ 4 * i ^ 2 - 2 * i := by omega
  have h3 : 6 * (i + 1) ≤ 4 * (i + 1) ^ 2 := by nlinarith
  zify [h2a, h2b, h3]
  nlinarith

/-- Under the literal `4 * i ^ 2 - 2 * i - 1` index, `dim(seqCodeLiteral F i) = 4 * i ^ 2`. -/
theorem finrank_seqCodeLiteral (F : Type*) [Field F] {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank F (seqCodeLiteral F i) = 4 * i ^ 2 := by
  have h := finrank_iterMatrixCode F (by omega : 1 ≤ i + 1) (4 * i ^ 2 - 2 * i - 1)
  change Module.finrank F (seqCodeLiteral F i) = _ at h
  rw [h, literal_k_add_j hi]

/-- Under the literal `4 * i ^ 2 - 2 * i - 1` index, `rateTimesDist = 2 * i ^ 2 / (i + 1)`. -/
theorem rateTimesDist_seqCodeLiteral (F : Type*) [Field F] [DecidableEq F] {i : ℕ}
    (hi : 1 ≤ i) :
    rateTimesDist (seqCodeLiteral F i) = 2 * (i : ℚ) ^ 2 / ((i : ℚ) + 1) := by
  have h := rateTimesDist_iterMatrixCode F (by omega : 2 ≤ i + 1) (literal_j_le hi)
  change rateTimesDist (seqCodeLiteral F i) = _ at h
  rw [h, literal_k_add_j hi]
  have hi1_ne : ((i : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < i + 1 := by norm_cast; omega
    exact this.ne'
  push_cast
  field_simp [hi1_ne]
  ring

/-- Counterexample for every field `F` and every `1 ≤ i`: the literal `4 * i ^ 2 - 2 * i - 1`
formula fails `K_i = 4(i + 1)i`, fails `K_i D_i / N_i = 2i`, and fails
`K_i D_i / N_i > √K_i - 1`. -/
theorem seqCodeLiteral_counterexample_forall (F : Type*) [Field F] [DecidableEq F]
    {i : ℕ} (hi : 1 ≤ i) :
    Module.finrank F (seqCodeLiteral F i) ≠ 4 * (i + 1) * i ∧
      rateTimesDist (seqCodeLiteral F i) ≠ 2 * (i : ℚ) ∧
      ¬ ((rateTimesDist (seqCodeLiteral F i) : ℝ) >
        Real.sqrt (Module.finrank F (seqCodeLiteral F i) : ℝ) - 1) := by
  have hdim := finrank_seqCodeLiteral F hi
  have hrate := rateTimesDist_seqCodeLiteral F hi
  have hi_pos : (0 : ℚ) < i := Nat.cast_pos.mpr hi
  have hi1_pos : (0 : ℚ) < (i : ℚ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hdim]
    nlinarith
  · rw [hrate, ne_eq, div_eq_iff hi1_pos.ne']
    nlinarith
  · have hsqrt : Real.sqrt ((4 * i ^ 2 : ℕ) : ℝ) = 2 * (i : ℝ) := by
      have hcast : ((4 * i ^ 2 : ℕ) : ℝ) = (2 * (i : ℝ)) ^ 2 := by
        push_cast
        ring
      rw [hcast, Real.sqrt_sq (by positivity)]
    rw [hrate, hdim, hsqrt]
    push_cast
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hle : 2 * (i : ℝ) ^ 2 / ((i : ℝ) + 1) ≤ 2 * (i : ℝ) - 1 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Concrete binary counterexample (`F = ZMod 2`, `i = 1`): `seqCodeLiteral (ZMod 2) 1` has
length `16`, dimension `4 ≠ 8`, minimum distance `4`, and `rateTimesDist = 1 = √4 - 1`. -/
theorem seqCodeLiteral_zmod2_one :
    seqLenLiteral 1 = 16 ∧
      Module.finrank (ZMod 2) (seqCodeLiteral (ZMod 2) 1) = 4 ∧
      Set.hammingMinDist
        (seqCodeLiteral (ZMod 2) 1 : Set (Fin (seqLenLiteral 1) → ZMod 2)) = 4 ∧
      rateTimesDist (seqCodeLiteral (ZMod 2) 1) = 1 ∧
      ¬ ((rateTimesDist (seqCodeLiteral (ZMod 2) 1) : ℝ) >
        Real.sqrt (Module.finrank (ZMod 2) (seqCodeLiteral (ZMod 2) 1) : ℝ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, (seqCodeLiteral_counterexample_forall (ZMod 2) le_rfl).2.2⟩
  · unfold seqLenLiteral
    rw [iterLen_matrixCode]
    decide
  · exact finrank_seqCodeLiteral (ZMod 2) le_rfl
  · have h := hammingMinDist_iterMatrixCode (ZMod 2) (by omega : 2 ≤ 1 + 1)
      (literal_j_le le_rfl)
    change Set.hammingMinDist
      (seqCodeLiteral (ZMod 2) 1 : Set (Fin (seqLenLiteral 1) → ZMod 2)) = _ at h
    rw [h]
    decide
  · rw [rateTimesDist_seqCodeLiteral (ZMod 2) le_rfl]
    norm_num

end LiteralDefFiCounterexamples

end Papers.arxiv_2110_01277
