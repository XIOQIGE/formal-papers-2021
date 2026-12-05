module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Tolosa, "Two eigenvectors for the
   price of one", arXiv:2106.13595 (v1), https://arxiv.org/abs/2106.13595. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13595.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triple Eigenvalue with Two-Dimensional Eigenspace (`arXiv:2106.13595v1`)

This module formalizes the analysis of a `3 × 3` matrix `A` having a triple eigenvalue `μ`
whose geometric eigenspace has dimension `2`, following Juan Tolosa,
*Two eigenvectors for the price of one* (`arXiv:2106.13595v1`).

Setting `B = A - μ • 1`, we formalize:
- The characterization `B.charpoly = X ^ 3 ∧ finrank K (eigenspace B.mulVecLin 0) = 2 ↔
  B ≠ 0 ∧ B ^ 2 = 0` and its shifted counterpart for `A - μ • 1`.
- The `3 × 3` all-ones counterexample over `ℚ` showing that `rank B = 1` alone does not imply
  `B ^ 2 = 0`.
- The three column-dependence cases for `B ≠ 0` with `B ^ 2 = 0` (`B.col 0 ≠ 0`,
  `B.col 0 = 0 ∧ B.col 1 ≠ 0`, and `B.col 0 = 0 ∧ B.col 1 = 0 ∧ B.col 2 ≠ 0`), including the
  exact polynomial condition for `B ^ 2 = 0`, explicit two-vector bases for
  `LinearMap.ker B.mulVecLin` and `Module.End.eigenspace A.mulVecLin μ`, explicit length-2 Jordan
  chains and order-2 generalized eigenvectors, and the worked examples over `ℚ`.
- The unified three-case synthesis for any `3 × 3` matrix with a triple eigenvalue and a
  2-dimensional eigenspace.

## Main declarations

- `Papers.arxiv_2106_13595.charpoly_eq_X_pow_three_and_finrank_eigenspace_zero_iff`:
  characterization of nilpotent `3 × 3` matrices of index `2`.
- `Papers.arxiv_2106_13595.allOnes3_col_eq_and_rank_eq_one_and_sq_ne_zero`: counterexample over
  `ℚ` with `1`-dimensional column space and `B ^ 2 ≠ 0`.
- `Papers.arxiv_2106_13595.case1Matrix`, `Papers.arxiv_2106_13595.case2Matrix`,
  `Papers.arxiv_2106_13595.case3Matrix`: canonical column-parameterized forms for the three
  cases, with `*_sq_eq_zero_iff`, `span_*_eq_eigenspace`, and `*_jordanChain2` theorems.
- `Papers.arxiv_2106_13595.triple_eigenvalue_two_dim_eigenspace_cases`: unified three-case
  classification and explicit basis + Jordan chain construction.

## Source correspondence

- `main.tex` (`arXiv:2106.13595v1`), Section 5 (lines 417–673).
-/

public section

namespace Papers.arxiv_2106_13595

section Characterization

variable {K : Type*} [Field K]

/-- Rank of a `3 × 3` matrix `B` with `2`-dimensional `0`-eigenspace equals `1`. -/
private theorem rank_eq_one_of_finrank_eigenspace_zero_eq_two
    {B : Matrix (Fin 3) (Fin 3) K}
    (hdim : Module.finrank K (Module.End.eigenspace B.mulVecLin 0) = 2) :
    B.rank = 1 := by
  have hrn := finrank_eigenspace_add_rank_sub_smul B 0
  simp only [zero_smul, sub_zero, Fintype.card_fin] at hrn
  omega

/-- For `B : Matrix (Fin 3) (Fin 3) K`, `B.charpoly = X ^ 3` and
`finrank K (eigenspace B.mulVecLin 0) = 2` if and only if `B ≠ 0` and `B ^ 2 = 0`. -/
theorem charpoly_eq_X_pow_three_and_finrank_eigenspace_zero_iff
    (B : Matrix (Fin 3) (Fin 3) K) :
    B.charpoly = Polynomial.X ^ 3 ∧
      Module.finrank K (Module.End.eigenspace B.mulVecLin 0) = 2 ↔
      B ≠ 0 ∧ B ^ 2 = 0 := by
  constructor
  · rintro ⟨hcp, hdim⟩
    have hrank : B.rank = 1 := rank_eq_one_of_finrank_eigenspace_zero_eq_two hdim
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at hrank
    · have hB3 : B ^ 3 = 0 := by
        have hch := Matrix.aeval_self_charpoly B
        rw [hcp, map_pow, Polynomial.aeval_X] at hch
        exact hch
      let R1 : Submodule K (Fin 3 → K) := LinearMap.range B.mulVecLin
      let R2 : Submodule K (Fin 3 → K) := LinearMap.range (B ^ 2).mulVecLin
      have hR1_dim : Module.finrank K R1 = 1 := hrank
      have hR2_eq_map : R2 = Submodule.map B.mulVecLin R1 := by
        ext v
        simp only [R1, R2, LinearMap.mem_range, Submodule.mem_map, sq, Matrix.mulVecLin_mul]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨B.mulVecLin x, ⟨x, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, rfl⟩
      have hR2_le : R2 ≤ R1 := by
        rw [hR2_eq_map]
        rintro _ ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩
      have hR2_bot : R2 = ⊥ := by
        by_contra hne
        have hpos : Module.finrank K R2 ≠ 0 := fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
        have hle : Module.finrank K R2 ≤ 1 := hR1_dim ▸ Submodule.finrank_mono hR2_le
        have hdim2 : Module.finrank K R2 = Module.finrank K R1 := by omega
        have hR2_eq_R1 : R2 = R1 := Submodule.eq_of_le_of_finrank_eq hR2_le hdim2
        have hR3 : Submodule.map B.mulVecLin R2 = ⊥ := by
          ext v
          simp only [Submodule.mem_map, Submodule.mem_bot]
          constructor
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
            change B.mulVec ((B ^ 2).mulVec x) = 0
            rw [Matrix.mulVec_mulVec, ← pow_succ', hB3, Matrix.zero_mulVec]
          · rintro rfl
            exact ⟨0, Submodule.zero_mem R2, map_zero B.mulVecLin⟩
        rw [hR2_eq_R1, ← hR2_eq_map] at hR3
        exact hne hR3
      ext i j
      have hcol : (B ^ 2).mulVec (Pi.single j 1) = 0 := by
        have hmem : (B ^ 2).mulVecLin (Pi.single j 1) ∈ R2 := ⟨Pi.single j 1, rfl⟩
        rw [hR2_bot, Submodule.mem_bot] at hmem
        exact hmem
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hcol i
  · rintro ⟨hB, hB2⟩
    refine ⟨?_, ?_⟩
    · have hnil : IsNilpotent B.mulVecLin := by
        refine ⟨2, LinearMap.ext fun v ↦ ?_⟩
        rw [sq]
        change B.mulVec (B.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hB2, Matrix.zero_mulVec]
      have hcp := hnil.charpoly_eq_X_pow_finrank
      change B.toLin'.charpoly = _ at hcp
      rw [Matrix.charpoly_toLin', Module.finrank_pi, Fintype.card_fin] at hcp
      exact hcp
    · have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        change B.mulVec (B.mulVec x) = 0
        rw [Matrix.mulVec_mulVec, ← sq, hB2, Matrix.zero_mulVec]
      have hle : B.rank ≤ Module.finrank K (LinearMap.ker B.mulVecLin) :=
        Submodule.finrank_mono hsub
      have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      have hpos : B.rank ≠ 0 := by
        intro h0
        have hbot : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
        apply hB
        ext i j
        have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin :=
          ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hmem i
      have hker_eq : LinearMap.ker B.mulVecLin = Module.End.eigenspace B.mulVecLin 0 := by
        have hk := ker_sub_smul_mulVecLin_eq_eigenspace B 0
        simp only [zero_smul, sub_zero] at hk
        exact hk
      rw [← hker_eq]
      change B.rank + Module.finrank K (LinearMap.ker B.mulVecLin) = 3 at hrn
      omega

/-- Helper relating `(A - μ • 1).charpoly = X ^ 3` to `A.charpoly = (X - C μ) ^ 3`. -/
private theorem charpoly_sub_smul_eq_X_pow_three_iff
    (A : Matrix (Fin 3) (Fin 3) K) (μ : K) :
    (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).charpoly = Polynomial.X ^ 3 ↔
      A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3 := by
  have hsc : μ • (1 : Matrix (Fin 3) (Fin 3) K) = Matrix.scalar (Fin 3) μ := by
    ext i j
    simp [Matrix.scalar, Matrix.one_apply, Matrix.diagonal]
  rw [hsc, Matrix.charpoly_sub_scalar]
  constructor
  · intro h
    have hcomp := congr_arg (fun p : Polynomial K ↦ p.comp (Polynomial.X - Polynomial.C μ)) h
    rw [Polynomial.comp_assoc] at hcomp
    have hshift :
        (Polynomial.X + Polynomial.C μ).comp (Polynomial.X - Polynomial.C μ) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hshift, Polynomial.comp_X, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
    exact hcomp
  · intro h
    rw [h, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring

/-- A `3 × 3` matrix `A` over `K` has characteristic polynomial `(X - C μ) ^ 3` and a
`2`-dimensional eigenspace for `μ` if and only if `A - μ • 1 ≠ 0` and `(A - μ • 1) ^ 2 = 0`. -/
theorem charpoly_eq_sub_C_pow_three_and_finrank_eigenspace_iff
    (A : Matrix (Fin 3) (Fin 3) K) (μ : K) :
    A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3 ∧
      Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2 ↔
      A - μ • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 ∧
        (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 := by
  have heig :
      Module.End.eigenspace (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVecLin 0 =
        Module.End.eigenspace A.mulVecLin μ := by
    have h1 := ker_sub_smul_mulVecLin_eq_eigenspace (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) 0
    have h2 := ker_sub_smul_mulVecLin_eq_eigenspace A μ
    simp only [zero_smul, sub_zero] at h1
    rw [← h1, h2]
  rw [← charpoly_sub_smul_eq_X_pow_three_iff, ← heig]
  exact charpoly_eq_X_pow_three_and_finrank_eigenspace_zero_iff (A - μ • 1)

/-- If `B : Matrix (Fin 3) (Fin 3) K` satisfies `B ≠ 0` and `B ^ 2 = 0`, any two linearly
independent vectors in `LinearMap.ker B.mulVecLin` span `LinearMap.ker B.mulVecLin`. -/
private theorem span_pair_eq_ker_of_sq_eq_zero {B : Matrix (Fin 3) (Fin 3) K}
    (hB : B ≠ 0) (hB2 : B ^ 2 = 0) {v₁ v₂ : Fin 3 → K}
    (hv₁ : B.mulVec v₁ = 0) (hv₂ : B.mulVec v₂ = 0)
    (hli : LinearIndependent K ![v₁, v₂]) :
    Submodule.span K ({v₁, v₂} : Set (Fin 3 → K)) = LinearMap.ker B.mulVecLin := by
  have hdim := ((charpoly_eq_X_pow_three_and_finrank_eigenspace_zero_iff B).mpr ⟨hB, hB2⟩).2
  have hker : LinearMap.ker B.mulVecLin = Module.End.eigenspace B.mulVecLin 0 := by
    have hk := ker_sub_smul_mulVecLin_eq_eigenspace B 0
    simp only [zero_smul, sub_zero] at hk
    exact hk
  rw [hker]
  exact span_pair_eq_of_finrank_eq_two
    (by rw [← hker, LinearMap.mem_ker]; exact hv₁)
    (by rw [← hker, LinearMap.mem_ker]; exact hv₂)
    hli hdim

end Characterization

section Counterexample

/-- The `3 × 3` all-ones matrix over `ℚ` has every column equal to `![1, 1, 1]` (so its column
space has dimension `1`), yet its square is nonzero. -/
theorem allOnes3_col_eq_and_rank_eq_one_and_sq_ne_zero :
    (∀ j : Fin 3,
      (!![(1 : ℚ), 1, 1; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).col j = ![1, 1, 1]) ∧
      Module.finrank ℚ
        (LinearMap.range
          (!![(1 : ℚ), 1, 1; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).mulVecLin) = 1 ∧
      (!![(1 : ℚ), 1, 1; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ) ^ 2 ≠ 0 := by
  set B : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
  have hcol : ∀ j : Fin 3, B.col j = ![1, 1, 1] := by
    intro j
    fin_cases j <;> ext i <;> fin_cases i <;> rfl
  refine ⟨hcol, ?_, ?_⟩
  · have hrange : LinearMap.range B.mulVecLin = Submodule.span ℚ ({(![1, 1, 1] : Fin 3 → ℚ)} :
        Set (Fin 3 → ℚ)) := by
      rw [range_mulVecLin_eq_span_cols]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [hcol j]
        exact Submodule.subset_span rfl
      · rw [Submodule.span_singleton_le_iff_mem]
        rw [← hcol 0]
        exact Submodule.subset_span ⟨0, rfl⟩
    rw [hrange]
    refine finrank_span_singleton ?_
    intro h0
    have h00 := congr_fun h0 0
    norm_num at h00
  · intro hsq
    have h00 : (B ^ 2) 0 0 = 0 := by rw [hsq]; rfl
    norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_three] at h00

end Counterexample

section Case1

variable {K : Type*} [Field K]

/-- The `3 × 3` matrix with columns `![x, y, z]`, `t • ![x, y, z]`, and `s • ![x, y, z]`. -/
def case1Matrix (x y z t s : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![x, t * x, s * x], ![y, t * y, s * y], ![z, t * z, s * z]]

/-- Column `0` of `case1Matrix x y z t s` is `![x, y, z]`. -/
@[simp]
theorem case1Matrix_col_zero (x y z t s : K) :
    (case1Matrix x y z t s).col 0 = ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Column `1` of `case1Matrix x y z t s` is `t • ![x, y, z]`. -/
@[simp]
theorem case1Matrix_col_one (x y z t s : K) :
    (case1Matrix x y z t s).col 1 = t • ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Column `2` of `case1Matrix x y z t s` is `s • ![x, y, z]`. -/
@[simp]
theorem case1Matrix_col_two (x y z t s : K) :
    (case1Matrix x y z t s).col 2 = s • ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Squaring `case1Matrix x y z t s` scales it by `x + t * y + s * z`. -/
private theorem case1Matrix_sq (x y z t s : K) :
    case1Matrix x y z t s ^ 2 = (x + t * y + s * z) • case1Matrix x y z t s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three, case1Matrix] <;> ring

/-- In Case 1, when `![x, y, z] ≠ 0`, `case1Matrix x y z t s ^ 2 = 0` if and only if
`x + t * y + s * z = 0`. -/
theorem case1Matrix_sq_eq_zero_iff {x y z t s : K} (hv : (![x, y, z] : Fin 3 → K) ≠ 0) :
    case1Matrix x y z t s ^ 2 = 0 ↔ x + t * y + s * z = 0 := by
  rw [case1Matrix_sq, smul_eq_zero]
  have hB : case1Matrix x y z t s ≠ 0 := by
    intro h0
    apply hv
    rw [← case1Matrix_col_zero x y z t s, h0]
    rfl
  exact or_iff_left hB

/-- The two candidate eigenvectors `![-t, 1, 0]` and `![-s, 0, 1]` in Case 1 are linearly
independent over `K`. -/
theorem linearIndependent_case1Vecs (t s : K) :
    LinearIndependent K ![(![-t, 1, 0] : Fin 3 → K), ![-s, 0, 1]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    simpa using congr_fun hg 1
  have hg1 : g 1 = 0 := by
    simpa using congr_fun hg 2
  intro i
  fin_cases i <;> assumption

/-- `case1Matrix x y z t s` annihilates `![-t, 1, 0]`. -/
theorem case1Matrix_mulVec_v1 (x y z t s : K) :
    (case1Matrix x y z t s).mulVec ![-t, 1, 0] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case1Matrix] <;> ring

/-- `case1Matrix x y z t s` annihilates `![-s, 0, 1]`. -/
theorem case1Matrix_mulVec_v2 (x y z t s : K) :
    (case1Matrix x y z t s).mulVec ![-s, 0, 1] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case1Matrix] <;> ring

/-- In Case 1, when `![x, y, z] ≠ 0` and `x + t * y + s * z = 0`, the vectors `![-t, 1, 0]` and
`![-s, 0, 1]` span `LinearMap.ker (case1Matrix x y z t s).mulVecLin`. -/
theorem span_case1Vecs_eq_ker {x y z t s : K} (hv : (![x, y, z] : Fin 3 → K) ≠ 0)
    (hrel : x + t * y + s * z = 0) :
    Submodule.span K ({(![-t, 1, 0] : Fin 3 → K), ![-s, 0, 1]} : Set (Fin 3 → K)) =
      LinearMap.ker (case1Matrix x y z t s).mulVecLin := by
  set B := case1Matrix x y z t s
  have hB : B ≠ 0 := by
    intro h0
    apply hv
    have hc : (case1Matrix x y z t s).col 0 = 0 := by
      change B.col 0 = 0
      rw [h0]
      rfl
    rwa [← case1Matrix_col_zero x y z t s]
  have hB2 : B ^ 2 = 0 := (case1Matrix_sq_eq_zero_iff hv).mpr hrel
  exact span_pair_eq_ker_of_sq_eq_zero hB hB2
    (case1Matrix_mulVec_v1 x y z t s) (case1Matrix_mulVec_v2 x y z t s)
    (linearIndependent_case1Vecs t s)

/-- In Case 1, when `A - μ • 1 = case1Matrix x y z t s` with `![x, y, z] ≠ 0` and
`x + t * y + s * z = 0`, `![-t, 1, 0]` and `![-s, 0, 1]` span
`Module.End.eigenspace A.mulVecLin μ`. -/
theorem span_case1Vecs_eq_eigenspace {A : Matrix (Fin 3) (Fin 3) K} {μ x y z t s : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case1Matrix x y z t s)
    (hv : (![x, y, z] : Fin 3 → K) ≠ 0) (hrel : x + t * y + s * z = 0) :
    Submodule.span K ({(![-t, 1, 0] : Fin 3 → K), ![-s, 0, 1]} : Set (Fin 3 → K)) =
      Module.End.eigenspace A.mulVecLin μ := by
  rw [← ker_sub_smul_mulVecLin_eq_eigenspace A μ, hB]
  exact span_case1Vecs_eq_ker hv hrel

/-- Multiplying `case1Matrix x y z t s` by `![1, 0, 0]` extracts its first column `![x, y, z]`. -/
theorem case1Matrix_mulVec_e1 (x y z t s : K) :
    (case1Matrix x y z t s).mulVec ![1, 0, 0] = ![x, y, z] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case1Matrix]

/-- In Case 1, `![1, 0, 0]` forms a length-2 Jordan chain with `![x, y, z]` and is a generalized
eigenvector of order `2`. -/
theorem case1_jordanChain2 {A : Matrix (Fin 3) (Fin 3) K} {μ x y z t s : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case1Matrix x y z t s)
    (hv : (![x, y, z] : Fin 3 → K) ≠ 0) (hrel : x + t * y + s * z = 0) :
    isJordanChain2 A μ ![x, y, z] ![1, 0, 0] ∧ isGenEigenvector A μ 2 ![1, 0, 0] := by
  have hsq : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 := by
    rw [hB]
    exact (case1Matrix_sq_eq_zero_iff hv).mpr hrel
  have hw : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec ![1, 0, 0] = ![x, y, z] := by
    rw [hB, case1Matrix_mulVec_e1]
  have hres := isJordanChain2_of_sub_smul hsq (by rw [hw]; exact hv)
  rwa [hw] at hres

/-- Worked Case 1 example over `ℚ` with triple eigenvalue `3`: `A - 3 • 1` has columns
`v = ![-5, -1, 2]`, `-v`, `2 • v`, its `3`-eigenspace is spanned by `![1, 1, 0]` and
`![-2, 0, 1]`, and `![1, 0, 0]` is a generalized eigenvector for `![-5, -1, 2]`. -/
theorem case1_example_rat :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![-2, 5, -10; -1, 4, -2; 2, -2, 7]
    A - (3 : ℚ) • 1 = case1Matrix (-5) (-1) 2 (-1) 2 ∧
      Submodule.span ℚ ({(![1, 1, 0] : Fin 3 → ℚ), ![-2, 0, 1]} : Set (Fin 3 → ℚ)) =
        Module.End.eigenspace A.mulVecLin 3 ∧
      isJordanChain2 A 3 ![-5, -1, 2] ![1, 0, 0] ∧
      isGenEigenvector A 3 2 ![1, 0, 0] := by
  intro A
  have hB : A - (3 : ℚ) • 1 = case1Matrix (-5) (-1) 2 (-1) 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, case1Matrix]
  have hv : (![(-5 : ℚ), -1, 2] : Fin 3 → ℚ) ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    norm_num at h00
  have hrel : (-5 : ℚ) + (-1) * (-1) + 2 * 2 = 0 := by norm_num
  have hspan := span_case1Vecs_eq_eigenspace hB hv hrel
  have hv1 : (-(-1 : ℚ)) = 1 := by norm_num
  have hv2 : (-(2 : ℚ)) = -2 := by norm_num
  rw [hv1, hv2] at hspan
  exact ⟨hB, hspan, case1_jordanChain2 hB hv hrel⟩

end Case1

section Case2

variable {K : Type*} [Field K]

/-- The `3 × 3` matrix with columns `0`, `![x, y, z]`, and `t • ![x, y, z]`. -/
def case2Matrix (x y z t : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, x, t * x], ![0, y, t * y], ![0, z, t * z]]

/-- Column `0` of `case2Matrix x y z t` is `0`. -/
@[simp]
theorem case2Matrix_col_zero (x y z t : K) :
    (case2Matrix x y z t).col 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Column `1` of `case2Matrix x y z t` is `![x, y, z]`. -/
@[simp]
theorem case2Matrix_col_one (x y z t : K) :
    (case2Matrix x y z t).col 1 = ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Column `2` of `case2Matrix x y z t` is `t • ![x, y, z]`. -/
@[simp]
theorem case2Matrix_col_two (x y z t : K) :
    (case2Matrix x y z t).col 2 = t • ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Squaring `case2Matrix x y z t` scales it by `y + t * z`. -/
private theorem case2Matrix_sq (x y z t : K) :
    case2Matrix x y z t ^ 2 = (y + t * z) • case2Matrix x y z t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three, case2Matrix] <;> ring

/-- In Case 2, when `![x, y, z] ≠ 0`, `case2Matrix x y z t ^ 2 = 0` if and only if
`y + t * z = 0`. -/
theorem case2Matrix_sq_eq_zero_iff {x y z t : K} (hv : (![x, y, z] : Fin 3 → K) ≠ 0) :
    case2Matrix x y z t ^ 2 = 0 ↔ y + t * z = 0 := by
  rw [case2Matrix_sq, smul_eq_zero]
  have hB : case2Matrix x y z t ≠ 0 := by
    intro h0
    apply hv
    rw [← case2Matrix_col_one x y z t, h0]
    rfl
  exact or_iff_left hB

/-- The two candidate eigenvectors `![0, -t, 1]` and `![1, 0, 0]` in Case 2 are linearly
independent over `K`. -/
theorem linearIndependent_case2Vecs (t : K) :
    LinearIndependent K ![(![0, -t, 1] : Fin 3 → K), ![1, 0, 0]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    simpa using congr_fun hg 0
  have hg0 : g 0 = 0 := by
    simpa using congr_fun hg 2
  intro i
  fin_cases i <;> assumption

/-- `case2Matrix x y z t` annihilates `![0, -t, 1]`. -/
theorem case2Matrix_mulVec_v1 (x y z t : K) :
    (case2Matrix x y z t).mulVec ![0, -t, 1] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case2Matrix] <;> ring

/-- `case2Matrix x y z t` annihilates `![1, 0, 0]`. -/
theorem case2Matrix_mulVec_v2 (x y z t : K) :
    (case2Matrix x y z t).mulVec ![1, 0, 0] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case2Matrix]

/-- In Case 2, when `![x, y, z] ≠ 0` and `y + t * z = 0`, the vectors `![0, -t, 1]` and
`![1, 0, 0]` span `LinearMap.ker (case2Matrix x y z t).mulVecLin`. -/
theorem span_case2Vecs_eq_ker {x y z t : K} (hv : (![x, y, z] : Fin 3 → K) ≠ 0)
    (hrel : y + t * z = 0) :
    Submodule.span K ({(![0, -t, 1] : Fin 3 → K), ![1, 0, 0]} : Set (Fin 3 → K)) =
      LinearMap.ker (case2Matrix x y z t).mulVecLin := by
  set B := case2Matrix x y z t
  have hB : B ≠ 0 := by
    intro h0
    apply hv
    have hc : (case2Matrix x y z t).col 1 = 0 := by
      change B.col 1 = 0
      rw [h0]
      rfl
    rwa [← case2Matrix_col_one x y z t]
  have hB2 : B ^ 2 = 0 := (case2Matrix_sq_eq_zero_iff hv).mpr hrel
  exact span_pair_eq_ker_of_sq_eq_zero hB hB2
    (case2Matrix_mulVec_v1 x y z t) (case2Matrix_mulVec_v2 x y z t)
    (linearIndependent_case2Vecs t)

/-- In Case 2, when `A - μ • 1 = case2Matrix x y z t` with `![x, y, z] ≠ 0` and
`y + t * z = 0`, `![0, -t, 1]` and `![1, 0, 0]` span
`Module.End.eigenspace A.mulVecLin μ`. -/
theorem span_case2Vecs_eq_eigenspace {A : Matrix (Fin 3) (Fin 3) K} {μ x y z t : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case2Matrix x y z t)
    (hv : (![x, y, z] : Fin 3 → K) ≠ 0) (hrel : y + t * z = 0) :
    Submodule.span K ({(![0, -t, 1] : Fin 3 → K), ![1, 0, 0]} : Set (Fin 3 → K)) =
      Module.End.eigenspace A.mulVecLin μ := by
  rw [← ker_sub_smul_mulVecLin_eq_eigenspace A μ, hB]
  exact span_case2Vecs_eq_ker hv hrel

/-- Multiplying `case2Matrix x y z t` by `![0, 1, 0]` extracts its second column `![x, y, z]`. -/
theorem case2Matrix_mulVec_e2 (x y z t : K) :
    (case2Matrix x y z t).mulVec ![0, 1, 0] = ![x, y, z] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case2Matrix]

/-- In Case 2, `![0, 1, 0]` forms a length-2 Jordan chain with `![x, y, z]` and is a generalized
eigenvector of order `2`. -/
theorem case2_jordanChain2 {A : Matrix (Fin 3) (Fin 3) K} {μ x y z t : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case2Matrix x y z t)
    (hv : (![x, y, z] : Fin 3 → K) ≠ 0) (hrel : y + t * z = 0) :
    isJordanChain2 A μ ![x, y, z] ![0, 1, 0] ∧ isGenEigenvector A μ 2 ![0, 1, 0] := by
  have hsq : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 := by
    rw [hB]
    exact (case2Matrix_sq_eq_zero_iff hv).mpr hrel
  have hw : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec ![0, 1, 0] = ![x, y, z] := by
    rw [hB, case2Matrix_mulVec_e2]
  have hres := isJordanChain2_of_sub_smul hsq (by rw [hw]; exact hv)
  rwa [hw] at hres

/-- Worked Case 2 example over `ℚ` with triple eigenvalue `2`: `A - 2 • 1` has columns `0`,
`v = ![-1, -6, -3]`, and `-2 • v`, its `2`-eigenspace is spanned by `![0, 2, 1]` and
`![1, 0, 0]`, and `![0, 1, 0]` is a generalized eigenvector for `![-1, -6, -3]`. -/
theorem case2_example_rat :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![2, -1, 2; 0, -4, 12; 0, -3, 8]
    A - (2 : ℚ) • 1 = case2Matrix (-1) (-6) (-3) (-2) ∧
      Submodule.span ℚ ({(![0, 2, 1] : Fin 3 → ℚ), ![1, 0, 0]} : Set (Fin 3 → ℚ)) =
        Module.End.eigenspace A.mulVecLin 2 ∧
      isJordanChain2 A 2 ![-1, -6, -3] ![0, 1, 0] ∧
      isGenEigenvector A 2 2 ![0, 1, 0] := by
  intro A
  have hB : A - (2 : ℚ) • 1 = case2Matrix (-1) (-6) (-3) (-2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, case2Matrix]
  have hv : (![(-1 : ℚ), -6, -3] : Fin 3 → ℚ) ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    norm_num at h00
  have hrel : (-6 : ℚ) + (-2) * (-3) = 0 := by norm_num
  have hspan := span_case2Vecs_eq_eigenspace hB hv hrel
  have hv1 : (-(-2 : ℚ)) = 2 := by norm_num
  rw [hv1] at hspan
  exact ⟨hB, hspan, case2_jordanChain2 hB hv hrel⟩

end Case2

section Case3

variable {K : Type*} [Field K]

/-- The `3 × 3` matrix with first two columns zero and third column `![x, y, z]`. -/
def case3Matrix (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![0, 0, x], ![0, 0, y], ![0, 0, z]]

/-- Column `0` of `case3Matrix x y z` is `0`. -/
@[simp]
theorem case3Matrix_col_zero (x y z : K) :
    (case3Matrix x y z).col 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Column `1` of `case3Matrix x y z` is `0`. -/
@[simp]
theorem case3Matrix_col_one (x y z : K) :
    (case3Matrix x y z).col 1 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Column `2` of `case3Matrix x y z` is `![x, y, z]`. -/
@[simp]
theorem case3Matrix_col_two (x y z : K) :
    (case3Matrix x y z).col 2 = ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

/-- Squaring `case3Matrix x y z` scales it by `z`. -/
private theorem case3Matrix_sq (x y z : K) :
    case3Matrix x y z ^ 2 = z • case3Matrix x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three, case3Matrix] <;> ring

/-- In Case 3, when `![x, y, z] ≠ 0`, `case3Matrix x y z ^ 2 = 0` if and only if `z = 0`. -/
theorem case3Matrix_sq_eq_zero_iff {x y z : K} (hv : (![x, y, z] : Fin 3 → K) ≠ 0) :
    case3Matrix x y z ^ 2 = 0 ↔ z = 0 := by
  rw [case3Matrix_sq, smul_eq_zero]
  have hB : case3Matrix x y z ≠ 0 := by
    intro h0
    apply hv
    rw [← case3Matrix_col_two x y z, h0]
    rfl
  exact or_iff_left hB

/-- The two standard basis vectors `![1, 0, 0]` and `![0, 1, 0]` in Case 3 are linearly
independent over `K`. -/
theorem linearIndependent_case3Vecs :
    LinearIndependent K ![(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    simpa using congr_fun hg 0
  have hg1 : g 1 = 0 := by
    simpa using congr_fun hg 1
  intro i
  fin_cases i <;> assumption

/-- `case3Matrix x y 0` annihilates `![1, 0, 0]`. -/
theorem case3Matrix_mulVec_e1 (x y : K) :
    (case3Matrix x y 0).mulVec ![1, 0, 0] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case3Matrix]

/-- `case3Matrix x y 0` annihilates `![0, 1, 0]`. -/
theorem case3Matrix_mulVec_e2 (x y : K) :
    (case3Matrix x y 0).mulVec ![0, 1, 0] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case3Matrix]

/-- In Case 3, when `![x, y, 0] ≠ 0`, the vectors `![1, 0, 0]` and `![0, 1, 0]` span
`LinearMap.ker (case3Matrix x y 0).mulVecLin`. -/
theorem span_case3Vecs_eq_ker {x y : K} (hv : (![x, y, 0] : Fin 3 → K) ≠ 0) :
    Submodule.span K ({(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]} : Set (Fin 3 → K)) =
      LinearMap.ker (case3Matrix x y 0).mulVecLin := by
  set B := case3Matrix x y 0
  have hB : B ≠ 0 := by
    intro h0
    apply hv
    have hc : (case3Matrix x y 0).col 2 = 0 := by
      change B.col 2 = 0
      rw [h0]
      rfl
    rwa [← case3Matrix_col_two x y 0]
  have hB2 : B ^ 2 = 0 := (case3Matrix_sq_eq_zero_iff hv).mpr rfl
  exact span_pair_eq_ker_of_sq_eq_zero hB hB2
    (case3Matrix_mulVec_e1 x y) (case3Matrix_mulVec_e2 x y)
    linearIndependent_case3Vecs

/-- In Case 3, when `A - μ • 1 = case3Matrix x y 0` with `![x, y, 0] ≠ 0`, `![1, 0, 0]` and
`![0, 1, 0]` span `Module.End.eigenspace A.mulVecLin μ`. -/
theorem span_case3Vecs_eq_eigenspace {A : Matrix (Fin 3) (Fin 3) K} {μ x y : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case3Matrix x y 0)
    (hv : (![x, y, 0] : Fin 3 → K) ≠ 0) :
    Submodule.span K ({(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]} : Set (Fin 3 → K)) =
      Module.End.eigenspace A.mulVecLin μ := by
  rw [← ker_sub_smul_mulVecLin_eq_eigenspace A μ, hB]
  exact span_case3Vecs_eq_ker hv

/-- Multiplying `case3Matrix x y 0` by `![0, 0, 1]` extracts its third column `![x, y, 0]`. -/
theorem case3Matrix_mulVec_e3 (x y : K) :
    (case3Matrix x y 0).mulVec ![0, 0, 1] = ![x, y, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, case3Matrix]

/-- In Case 3, `![0, 0, 1]` forms a length-2 Jordan chain with `![x, y, 0]` and is a generalized
eigenvector of order `2`. -/
theorem case3_jordanChain2 {A : Matrix (Fin 3) (Fin 3) K} {μ x y : K}
    (hB : A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = case3Matrix x y 0)
    (hv : (![x, y, 0] : Fin 3 → K) ≠ 0) :
    isJordanChain2 A μ ![x, y, 0] ![0, 0, 1] ∧ isGenEigenvector A μ 2 ![0, 0, 1] := by
  have hsq : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 := by
    rw [hB]
    exact (case3Matrix_sq_eq_zero_iff hv).mpr rfl
  have hw : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec ![0, 0, 1] = ![x, y, 0] := by
    rw [hB, case3Matrix_mulVec_e3]
  have hres := isJordanChain2_of_sub_smul hsq (by rw [hw]; exact hv)
  rwa [hw] at hres

end Case3

section Synthesis

variable {K : Type*} [Field K]

/-- Every column of a rank-`1` matrix `B : Matrix (Fin 3) (Fin 3) K` is a scalar multiple of any
nonzero column `B.col j₀`. -/
private theorem exists_smul_col_of_rank_eq_one {B : Matrix (Fin 3) (Fin 3) K}
    (hrank : B.rank = 1) {j₀ : Fin 3} (hj₀ : B.col j₀ ≠ 0) (j : Fin 3) :
    ∃ c : K, B.col j = c • B.col j₀ := by
  have hmem0 : B.col j₀ ∈ LinearMap.range B.mulVecLin := by
    rw [range_mulVecLin_eq_span_cols]
    exact Submodule.subset_span ⟨j₀, rfl⟩
  have hspan : Submodule.span K ({B.col j₀} : Set (Fin 3 → K)) = LinearMap.range B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hmem0
    · rw [finrank_span_singleton hj₀]
      exact hrank.symm
  have hmem : B.col j ∈ Submodule.span K ({B.col j₀} : Set (Fin 3 → K)) := by
    rw [hspan, range_mulVecLin_eq_span_cols]
    exact Submodule.subset_span ⟨j, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Complete three-case synthesis: for any `3 × 3` matrix `A` over `K` with characteristic
polynomial `(X - C μ) ^ 3` and `2`-dimensional `μ`-eigenspace, `B = A - μ • 1` satisfies
`B ≠ 0` and `B ^ 2 = 0` and falls into one of the three column cases, each yielding an explicit
`2`-vector basis of `Module.End.eigenspace A.mulVecLin μ` and a length-2 Jordan chain `(v, w)`. -/
theorem triple_eigenvalue_two_dim_eigenspace_cases (A : Matrix (Fin 3) (Fin 3) K) (μ : K)
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3)
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2) :
    let B := A - μ • (1 : Matrix (Fin 3) (Fin 3) K)
    (B ≠ 0 ∧ B ^ 2 = 0) ∧
      ((B.col 0 ≠ 0 ∧
        ∃ x y z t s : K,
          (![x, y, z] : Fin 3 → K) ≠ 0 ∧ x + t * y + s * z = 0 ∧
          B = case1Matrix x y z t s ∧
          LinearIndependent K ![(![-t, 1, 0] : Fin 3 → K), ![-s, 0, 1]] ∧
          Submodule.span K ({(![-t, 1, 0] : Fin 3 → K), ![-s, 0, 1]} : Set (Fin 3 → K)) =
            Module.End.eigenspace A.mulVecLin μ ∧
          isJordanChain2 A μ ![x, y, z] ![1, 0, 0] ∧
          isGenEigenvector A μ 2 ![1, 0, 0]) ∨
      ((B.col 0 = 0 ∧ B.col 1 ≠ 0) ∧
        ∃ x y z t : K,
          (![x, y, z] : Fin 3 → K) ≠ 0 ∧ y + t * z = 0 ∧
          B = case2Matrix x y z t ∧
          LinearIndependent K ![(![0, -t, 1] : Fin 3 → K), ![1, 0, 0]] ∧
          Submodule.span K ({(![0, -t, 1] : Fin 3 → K), ![1, 0, 0]} : Set (Fin 3 → K)) =
            Module.End.eigenspace A.mulVecLin μ ∧
          isJordanChain2 A μ ![x, y, z] ![0, 1, 0] ∧
          isGenEigenvector A μ 2 ![0, 1, 0]) ∨
      ((B.col 0 = 0 ∧ B.col 1 = 0 ∧ B.col 2 ≠ 0) ∧
        ∃ x y : K,
          (![x, y, 0] : Fin 3 → K) ≠ 0 ∧
          B = case3Matrix x y 0 ∧
          LinearIndependent K ![(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]] ∧
          Submodule.span K ({(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]} : Set (Fin 3 → K)) =
            Module.End.eigenspace A.mulVecLin μ ∧
          isJordanChain2 A μ ![x, y, 0] ![0, 0, 1] ∧
          isGenEigenvector A μ 2 ![0, 0, 1])) := by
  intro B
  have hBprops : B ≠ 0 ∧ B ^ 2 = 0 :=
    (charpoly_eq_sub_C_pow_three_and_finrank_eigenspace_iff A μ).mp ⟨hcp, hdim⟩
  have hrank : B.rank = 1 := by
    have hrn := finrank_eigenspace_add_rank_sub_smul A μ
    rw [hdim, Fintype.card_fin] at hrn
    change 2 + B.rank = 3 at hrn
    omega
  refine ⟨hBprops, ?_⟩
  by_cases hc0 : B.col 0 ≠ 0
  · left
    rcases exists_smul_col_of_rank_eq_one hrank hc0 1 with ⟨t, ht⟩
    rcases exists_smul_col_of_rank_eq_one hrank hc0 2 with ⟨s, hs⟩
    have hv0 : (![B 0 0, B 1 0, B 2 0] : Fin 3 → K) ≠ 0 := by
      convert hc0 using 1
      ext i
      fin_cases i <;> rfl
    have hform : B = case1Matrix (B 0 0) (B 1 0) (B 2 0) t s := by
      ext i j
      fin_cases j
      · fin_cases i <;> rfl
      · have hij := congr_fun ht i
        fin_cases i <;> simpa [case1Matrix, Matrix.col] using hij
      · have hij := congr_fun hs i
        fin_cases i <;> simpa [case1Matrix, Matrix.col] using hij
    have hrel : B 0 0 + t * B 1 0 + s * B 2 0 = 0 :=
      (case1Matrix_sq_eq_zero_iff hv0).mp (hform ▸ hBprops.2)
    rcases case1_jordanChain2 hform hv0 hrel with ⟨hjc, hge⟩
    exact ⟨hc0, B 0 0, B 1 0, B 2 0, t, s, hv0, hrel, hform,
      linearIndependent_case1Vecs t s, span_case1Vecs_eq_eigenspace hform hv0 hrel, hjc, hge⟩
  · push Not at hc0
    by_cases hc1 : B.col 1 ≠ 0
    · right; left
      rcases exists_smul_col_of_rank_eq_one hrank hc1 2 with ⟨t, ht⟩
      have hv1 : (![B 0 1, B 1 1, B 2 1] : Fin 3 → K) ≠ 0 := by
        convert hc1 using 1
        ext i
        fin_cases i <;> rfl
      have hform : B = case2Matrix (B 0 1) (B 1 1) (B 2 1) t := by
        ext i j
        fin_cases j
        · have hij := congr_fun hc0 i
          fin_cases i <;> simpa [case2Matrix, Matrix.col] using hij
        · fin_cases i <;> rfl
        · have hij := congr_fun ht i
          fin_cases i <;> simpa [case2Matrix, Matrix.col] using hij
      have hrel : B 1 1 + t * B 2 1 = 0 :=
        (case2Matrix_sq_eq_zero_iff hv1).mp (hform ▸ hBprops.2)
      rcases case2_jordanChain2 hform hv1 hrel with ⟨hjc, hge⟩
      exact ⟨⟨hc0, hc1⟩, B 0 1, B 1 1, B 2 1, t, hv1, hrel, hform,
        linearIndependent_case2Vecs t, span_case2Vecs_eq_eigenspace hform hv1 hrel, hjc, hge⟩
    · push Not at hc1
      right; right
      have hc2 : B.col 2 ≠ 0 := by
        rcases exists_col_ne_zero_of_ne_zero hBprops.1 with ⟨j, hj⟩
        fin_cases j
        · exact absurd hc0 hj
        · exact absurd hc1 hj
        · exact hj
      have hform3 : B = case3Matrix (B 0 2) (B 1 2) (B 2 2) := by
        ext i j
        fin_cases j
        · have hij := congr_fun hc0 i
          fin_cases i <;> simpa [case3Matrix, Matrix.col] using hij
        · have hij := congr_fun hc1 i
          fin_cases i <;> simpa [case3Matrix, Matrix.col] using hij
        · fin_cases i <;> rfl
      have hv2_raw : (![B 0 2, B 1 2, B 2 2] : Fin 3 → K) ≠ 0 := by
        convert hc2 using 1
        ext i
        fin_cases i <;> rfl
      have hz : B 2 2 = 0 :=
        (case3Matrix_sq_eq_zero_iff hv2_raw).mp (hform3 ▸ hBprops.2)
      have hform : B = case3Matrix (B 0 2) (B 1 2) 0 := by
        conv_lhs => rw [hform3, hz]
      have hv2 : (![B 0 2, B 1 2, 0] : Fin 3 → K) ≠ 0 := by
        rwa [← hz]
      rcases case3_jordanChain2 hform hv2 with ⟨hjc, hge⟩
      exact ⟨⟨hc0, hc1, hc2⟩, B 0 2, B 1 2, hv2, hform,
        linearIndependent_case3Vecs, span_case3Vecs_eq_eigenspace hform hv2, hjc, hge⟩

/-- Corollary extracting an explicit `2`-vector basis `v₁, v₂` of
`Module.End.eigenspace A.mulVecLin μ` and an explicit length-2 Jordan chain `(v, w)` with
order-2 generalized eigenvector `w` whenever `A : Matrix (Fin 3) (Fin 3) K` has characteristic
polynomial `(X - C μ) ^ 3` and a `2`-dimensional `μ`-eigenspace. -/
theorem exists_eigenspace_basis_and_jordanChain2_of_triple_eigenvalue
    (A : Matrix (Fin 3) (Fin 3) K) (μ : K)
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3)
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2) :
    ∃ v₁ v₂ v w : Fin 3 → K,
      LinearIndependent K ![v₁, v₂] ∧
      Submodule.span K ({v₁, v₂} : Set (Fin 3 → K)) = Module.End.eigenspace A.mulVecLin μ ∧
      isJordanChain2 A μ v w ∧
      isGenEigenvector A μ 2 w := by
  rcases (triple_eigenvalue_two_dim_eigenspace_cases A μ hcp hdim).2 with
    ⟨_, x, y, z, t, s, _, _, _, hli, hspan, hjc, hge⟩ |
    ⟨_, x, y, z, t, _, _, _, hli, hspan, hjc, hge⟩ |
    ⟨_, x, y, _, _, hli, hspan, hjc, hge⟩
  · exact ⟨![-t, 1, 0], ![-s, 0, 1], ![x, y, z], ![1, 0, 0], hli, hspan, hjc, hge⟩
  · exact ⟨![0, -t, 1], ![1, 0, 0], ![x, y, z], ![0, 1, 0], hli, hspan, hjc, hge⟩
  · exact ⟨![1, 0, 0], ![0, 1, 0], ![x, y, 0], ![0, 0, 1], hli, hspan, hjc, hge⟩

end Synthesis

end Papers.arxiv_2106_13595

end
