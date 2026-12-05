module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Dilation of
   stochastic matrices by coarse graining", arXiv:2106.03513 (v1),
   https://arxiv.org/abs/2106.03513. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03513.ComparisonAndEntropy

/-!
# Worked Examples: 2×2 Stochastic Matrices, Sinkhorn Scaling, and Maxwell's Demon

Formalization of the two worked examples illustrating dilations of stochastic matrices:
1. General `2 × 2` stochastic matrices, their explicit `4 × 4` bi-stochastic standard dilation `R`,
   and comparison with Sinkhorn diagonal scaling `S = D^{(1)} T D^{(2)}` (including the Erratum 5
   counterexample to the paper's formula for `D^{(2)}_{11}` and the repaired formula).
2. A four-state classical model of Maxwell's demon, its fixed-point face `F(T) ⊆ D(T)`, single-step
   and asymptotic entropy reduction `H(p_∞) < H(q) < H(p)`, its `16 × 16` standard dilation `R`,
   and the total entropy balance `H(P) < H(Q) < H(Q^{(1)}) + H(Q^{(2)})`.

## Main declarations

- `Papers.arxiv_2106_03513.finTwoStochasticMatrix`,
  `Papers.arxiv_2106_03513.isLeftStochastic_finTwoStochasticMatrix`,
  `Papers.arxiv_2106_03513.finTwoStandardDilation`,
  `Papers.arxiv_2106_03513.isStandardDilation_finTwoStandardDilation`,
  `Papers.arxiv_2106_03513.finTwoBlockMatrix`,
  `Papers.arxiv_2106_03513.finTwoBlockMatrix_eq_reindex`,
  `Papers.arxiv_2106_03513.finTwoStochasticMatrix_eq_add_blocks`: general `2 × 2` stochastic
  matrices and their `4 × 4` standard dilation.
- `Papers.arxiv_2106_03513.sinkhornLeft`,
  `Papers.arxiv_2106_03513.paperSinkhornRight`,
  `Papers.arxiv_2106_03513.counterexample_sinkhorn_D2_11`,
  `Papers.arxiv_2106_03513.sinkhornRight`,
  `Papers.arxiv_2106_03513.sinkhornParam`,
  `Papers.arxiv_2106_03513.sinkhornTarget`,
  `Papers.arxiv_2106_03513.isBiStochastic_sinkhornTarget`,
  `Papers.arxiv_2106_03513.sinkhorn_eq_target`: Sinkhorn scaling comparison, counterexample to
  the paper's `D^{(2)}_{11}` formula, and the repaired Sinkhorn identity.
- `Papers.arxiv_2106_03513.maxwellDemonMatrix`,
  `Papers.arxiv_2106_03513.isLeftStochastic_maxwellDemonMatrix`,
  `Papers.arxiv_2106_03513.maxwellFixedPointVec`,
  `Papers.arxiv_2106_03513.mem_fixedPointsVec_maxwellDemon_iff`,
  `Papers.arxiv_2106_03513.isExtreme_fixedPointsVec_maxwellDemon`,
  `Papers.arxiv_2106_03513.maxwellInit`,
  `Papers.arxiv_2106_03513.maxwellStep1`,
  `Papers.arxiv_2106_03513.maxwellLimit`,
  `Papers.arxiv_2106_03513.tendsto_maxwellDemonMatrix_pow_mulVec`,
  `Papers.arxiv_2106_03513.maxwell_object_entropy_chain`,
  `Papers.arxiv_2106_03513.maxwellStandardDilation`,
  `Papers.arxiv_2106_03513.isStandardDilation_maxwellStandardDilation`,
  `Papers.arxiv_2106_03513.maxwellBlockMatrix`,
  `Papers.arxiv_2106_03513.maxwellBlockMatrix_eq_reindex`,
  `Papers.arxiv_2106_03513.maxwellJointInit`,
  `Papers.arxiv_2106_03513.maxwellJointOut`,
  `Papers.arxiv_2106_03513.simplexEntropy_maxwellJointOut`,
  `Papers.arxiv_2106_03513.maxwell_entropy_balance`: four-state Maxwell's demon transition
  matrix, fixed-point face geometry, single-step and asymptotic entropy decrease, `16 × 16` standard
  dilation, and total object–environment entropy balance.

## Source correspondence

In `DSM_6.tex` (`arXiv:2106.03513v1`, Section `\label{sec:EX}`):
- Subsection `\label{sec:EX2}`, Eqs. `\ref{T2}`–`\ref{R4}`: `finTwoStochasticMatrix`,
  `isLeftStochastic_finTwoStochasticMatrix`, `finTwoStandardDilation`,
  `isStandardDilation_finTwoStandardDilation`, `finTwoBlockMatrix`,
  `finTwoBlockMatrix_eq_reindex`, `finTwoStochasticMatrix_eq_add_blocks`.
- Eqs. `\ref{D11}`–`\ref{pex}`: `sinkhornLeft`, `paperSinkhornRight`,
  `counterexample_sinkhorn_D2_11`, `sinkhornRight`, `sinkhornParam`, `sinkhornTarget`,
  `isBiStochastic_sinkhornTarget`, `sinkhorn_eq_target`.
- Subsection `\label{sec:EXM}`, Eq. `\ref{MDT}`, Figure `\label{FIGG4}`, Eq. `\ref{limT}`:
  `maxwellDemonMatrix`, `isLeftStochastic_maxwellDemonMatrix`, `maxwellFixedPointVec`,
  `mem_fixedPointsVec_maxwellDemon_iff`, `isExtreme_fixedPointsVec_maxwellDemon`,
  `maxwell_vertices_geometry`, `maxwellInit`, `maxwellStep1`,
  `applyStochastic_maxwellDemonMatrix_init`, `maxwellLimit`,
  `tendsto_maxwellDemonMatrix_pow_mulVec`, `maxwell_object_entropy_chain`.
- Eqs. `\ref{MaxR}`–`\ref{entropy}`: `maxwellStandardDilation`,
  `isStandardDilation_maxwellStandardDilation`, `maxwellBlockMatrix`,
  `maxwellBlockMatrix_eq_reindex`, `maxwellJointInit`, `simplexEntropy_maxwellJointInit`,
  `maxwellJointOut`, `maxwellJointOut_apply`, `firstMarginalSimplex_maxwellJointOut`,
  `secondMarginalSimplex_maxwellJointOut`, `simplexEntropy_maxwellJointOut`,
  `maxwell_entropy_balance`.

## Formalization Notes

- **Subsection `\label{sec:EX2}`, Eq. `\ref{D21}` (`DSM_6.tex`, `arXiv:2106.03513v1`, line 901)**:
  The source writes `D^{(2)}_{11} = √((1-a)/(1-b)) / (√((1-a)(1-b)) + √(ab))`. Because
  `(D^{(1)} T)_{11} = √((1-a)(1-b))` and `(D^{(1)} T)_{21} = √(ab)`, the factor `√((1-a)/(1-b))`
  is extraneous; at `a = 1/2, b = 1/5` it yields `(D^{(1)} T D^{(2)})_{11} = √10 / 6 ≠ 2/3` and a
  first column sum of `√10 / 4 ≠ 1` (`counterexample_sinkhorn_D2_11`). Omitting that factor gives
  `D^{(2)}_{11} = 1 / (√((1-a)(1-b)) + √(ab))` (`sinkhornRight`), which makes
  `D^{(1)} T D^{(2)} = S` bi-stochastic for all `0 < a, b < 1` (`sinkhorn_eq_target`).
-/

@[expose] public section

open Convexity Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2106_03513

/-! ### 1. General 2×2 stochastic matrices, 4×4 standard dilation, and Sinkhorn scaling -/

section TwoByTwoAndSinkhorn

/-- General `2 × 2` left-stochastic matrix `T = [[1 - b, a], [b, 1 - a]]`. -/
def finTwoStochasticMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - b
    | 0, 1 => a
    | 1, 0 => b
    | 1, 1 => 1 - a

/-- Entrywise evaluation of `finTwoStochasticMatrix`. -/
@[simp, grind =]
lemma finTwoStochasticMatrix_apply (a b : ℝ) (i j : Fin 2) :
    finTwoStochasticMatrix a b i j =
      match i, j with
      | 0, 0 => 1 - b
      | 0, 1 => a
      | 1, 0 => b
      | 1, 1 => 1 - a :=
  rfl

/-- `finTwoStochasticMatrix a b` is left-stochastic whenever `0 ≤ a ≤ 1` and `0 ≤ b ≤ 1`. -/
theorem isLeftStochastic_finTwoStochasticMatrix {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsLeftStochastic (finTwoStochasticMatrix a b) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases j <;> simp

/-- Direct standard dilation `R` of `finTwoStochasticMatrix a b` on `Fin 2 × Fin 2` with base index
`j₀ = 0`. -/
noncomputable def finTwoStandardDilation (a b : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  directStandardDilation (0 : Fin 2) (finTwoStochasticMatrix a b)

/-- Definitional unfolding of `finTwoStandardDilation`. -/
lemma finTwoStandardDilation_def (a b : ℝ) :
    finTwoStandardDilation a b =
      directStandardDilation (0 : Fin 2) (finTwoStochasticMatrix a b) :=
  rfl

/-- For `0 ≤ a ≤ 1` and `0 ≤ b ≤ 1`, `finTwoStandardDilation a b` is a standard dilation of
`finTwoStochasticMatrix a b` (in particular, bi-stochastic). -/
theorem isStandardDilation_finTwoStandardDilation {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsStandardDilation (finTwoStochasticMatrix a b) (finTwoStandardDilation a b) :=
  isStandardDilation_directStandardDilation (0 : Fin 2)
    (isLeftStochastic_finTwoStochasticMatrix ha0 ha1 hb0 hb1)

/-- Explicit `4 × 4` block matrix `R` from Eq. `\ref{R4}`:
`[[1-b, 0, b/2, b/2], [b, 0, (1-b)/2, (1-b)/2], [0, a, (1-a)/2, (1-a)/2], [0, 1-a, a/2, a/2]]`.
-/
noncomputable def finTwoBlockMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - b
    | 0, 1 => 0
    | 0, 2 => b / 2
    | 0, 3 => b / 2
    | 1, 0 => b
    | 1, 1 => 0
    | 1, 2 => (1 - b) / 2
    | 1, 3 => (1 - b) / 2
    | 2, 0 => 0
    | 2, 1 => a
    | 2, 2 => (1 - a) / 2
    | 2, 3 => (1 - a) / 2
    | 3, 0 => 0
    | 3, 1 => 1 - a
    | 3, 2 => a / 2
    | 3, 3 => a / 2

/-- Column-major product equivalence `Fin 2 × Fin 2 ≃ Fin 4` sending `(r, c) ↦ 2 * c + r`. -/
def finTwoProdEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.2.val + p.1.val, by omega⟩
  invFun k := (⟨k.val % 2, by omega⟩, ⟨k.val / 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Under `finTwoProdEquiv`, the `4 × 4` matrix `finTwoBlockMatrix a b` equals the reindexing of
`finTwoStandardDilation a b`. -/
theorem finTwoBlockMatrix_eq_reindex (a b : ℝ) :
    finTwoBlockMatrix a b =
      (finTwoStandardDilation a b).reindex finTwoProdEquiv finTwoProdEquiv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finTwoBlockMatrix, finTwoStandardDilation_def, finTwoProdEquiv,
      directStandardDilation_apply] <;>
    ring

/-- Adding the two left `2 × 2` blocks of `finTwoBlockMatrix a b` recovers
`finTwoStochasticMatrix a b`. -/
theorem finTwoStochasticMatrix_eq_add_blocks (a b : ℝ) (m n : Fin 2) :
    finTwoStochasticMatrix a b m n =
      finTwoBlockMatrix a b ⟨m.val, by omega⟩ ⟨n.val, by omega⟩ +
        finTwoBlockMatrix a b ⟨2 + m.val, by omega⟩ ⟨n.val, by omega⟩ := by
  fin_cases m <;> fin_cases n <;> simp [finTwoBlockMatrix]

/-- Left Sinkhorn diagonal scaling matrix `D^{(1)} = \mathrm{diag}(\sqrt{(1-a)/(1-b)}, \sqrt{a/b})`.
-/
noncomputable def sinkhornLeft (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.sqrt ((1 - a) / (1 - b)), Real.sqrt (a / b)]

/-- Candidate right Sinkhorn diagonal scaling matrix from Eq. `\ref{D21}` of the source, which
includes an extraneous factor `\sqrt{(1-a)/(1-b)}` in the `(0, 0)` entry. -/
noncomputable def paperSinkhornRight (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![Real.sqrt ((1 - a) / (1 - b)) / (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b)),
      Real.sqrt (((1 - b) * b) / ((1 - a) * a)) /
        (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b))]

/-- Repaired right Sinkhorn diagonal scaling matrix
`D^{(2)} = \mathrm{diag}(1 / \Delta, \sqrt{((1-b)b)/((1-a)a)} / \Delta)` where
`\Delta = \sqrt{(1-a)(1-b)} + \sqrt{ab}`. -/
noncomputable def sinkhornRight (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![1 / (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b)),
      Real.sqrt (((1 - b) * b) / ((1 - a) * a)) /
        (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b))]

/-- Target off-diagonal parameter `p = \sqrt{ab} / (\sqrt{(1-a)(1-b)} + \sqrt{ab})` in Eq.
`\ref{pex}`. -/
noncomputable def sinkhornParam (a b : ℝ) : ℝ :=
  Real.sqrt (a * b) / (Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b))

/-- Target bi-stochastic Sinkhorn matrix `S = [[1 - p, p], [p, 1 - p]]` from Eq. `\ref{Smat}`. -/
noncomputable def sinkhornTarget (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - sinkhornParam a b else sinkhornParam a b

/-- Entrywise evaluation of `sinkhornTarget`. -/
@[simp, grind =]
lemma sinkhornTarget_apply (a b : ℝ) (i j : Fin 2) :
    sinkhornTarget a b i j = if i = j then 1 - sinkhornParam a b else sinkhornParam a b :=
  rfl

/-- For `0 < a < 1` and `0 < b < 1`, `sinkhornParam a b` satisfies `0 < p < 1`. -/
theorem sinkhornParam_pos_and_lt_one {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < sinkhornParam a b ∧ sinkhornParam a b < 1 := by
  have h1 : 0 < Real.sqrt ((1 - a) * (1 - b)) :=
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1))
  have h2 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha0 hb0)
  have hden : 0 < Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b) := add_pos h1 h2
  refine ⟨div_pos h2 hden, ?_⟩
  rw [sinkhornParam, div_lt_one hden]
  linarith

/-- For `0 < a < 1` and `0 < b < 1`, `sinkhornTarget a b` is bi-stochastic. -/
theorem isBiStochastic_sinkhornTarget {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    IsBiStochastic (sinkhornTarget a b) := by
  obtain ⟨hp0, hp1⟩ := sinkhornParam_pos_and_lt_one ha0 ha1 hb0 hb1
  rw [isBiStochastic_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases j <;> simp
  · fin_cases i <;> simp

/-- Erratum 5 disproof: at `a = 1/2` and `b = 1/5` (`0 < a, b < 1`), the candidate matrix
`paperSinkhornRight a b` from Eq. `\ref{D21}` produces `(D^{(1)} T D^{(2)})_{0,0} = \sqrt{10} / 6`
rather than `1 - p = 2/3` and a first column sum of `\sqrt{10} / 4 \ne 1`, so
`D^{(1)} T D^{(2)}` fails to be bi-stochastic. -/
theorem counterexample_sinkhorn_D2_11 :
    let a : ℝ := 1 / 2
    let b : ℝ := 1 / 5
    let S := sinkhornLeft a b * finTwoStochasticMatrix a b * paperSinkhornRight a b
    0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      sinkhornParam a b = 1 / 3 ∧
      S 0 0 = Real.sqrt 10 / 6 ∧
      S 0 0 ≠ 1 - sinkhornParam a b ∧
      ¬ IsBiStochastic S := by
  intro a b S
  have h1 : Real.sqrt ((1 - a) * (1 - b)) = 2 / Real.sqrt 10 := by
    have hsq : ((1 - a) * (1 - b)) = (2 / Real.sqrt 10) ^ 2 := by
      have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      dsimp [a, b]
      rw [div_pow, h10]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (a * b) = 1 / Real.sqrt 10 := by
    have hsq : a * b = (1 / Real.sqrt 10) ^ 2 := by
      have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      dsimp [a, b]
      rw [div_pow, h10]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hden : Real.sqrt ((1 - a) * (1 - b)) + Real.sqrt (a * b) = 3 / Real.sqrt 10 := by
    rw [h1, h2]
    ring
  have h_r1 : Real.sqrt ((1 - a) / (1 - b)) = Real.sqrt 10 / 4 := by
    have hsq : ((1 - a) / (1 - b)) = (Real.sqrt 10 / 4) ^ 2 := by
      have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      dsimp [a, b]
      rw [div_pow, h10]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h_r2 : Real.sqrt (a / b) = Real.sqrt 10 / 2 := by
    have hsq : a / b = (Real.sqrt 10 / 2) ^ 2 := by
      have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      dsimp [a, b]
      rw [div_pow, h10]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h10_ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hp : sinkhornParam a b = 1 / 3 := by
    rw [sinkhornParam, hden, h2]
    field_simp
  have hS00 : S 0 0 = Real.sqrt 10 / 6 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, sinkhornLeft, paperSinkhornRight,
      Matrix.diagonal_apply, finTwoStochasticMatrix_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      mul_zero, add_zero, zero_mul]
    rw [hden]
    simp only [Matrix.cons_val_zero]
    rw [h_r1]
    dsimp [b]
    field_simp
    ring_nf
    rw [h10_sq]
    norm_num
  have hS10 : S 1 0 = Real.sqrt 10 / 12 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, sinkhornLeft, paperSinkhornRight,
      Matrix.diagonal_apply, finTwoStochasticMatrix_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, add_zero, mul_zero]
    rw [hden]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h_r2, h_r1]
    dsimp [b]
    field_simp
    ring_nf
    rw [h10_sq]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hp, hS00, ?_, ?_⟩
  · rw [hS00, hp]
    intro heq
    have hsqrt10 : Real.sqrt 10 = 4 := by linarith
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    rw [hsqrt10] at h10
    norm_num at h10
  · intro hbi
    have hcol := hbi.sum_col 0
    rw [Fin.sum_univ_two, hS00, hS10] at hcol
    have hsqrt10 : Real.sqrt 10 = 4 := by linarith
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    rw [hsqrt10] at h10
    norm_num at h10

/-- Repaired Sinkhorn scaling identity: for all `0 < a < 1` and `0 < b < 1`,
`sinkhornLeft a b * finTwoStochasticMatrix a b * sinkhornRight a b = sinkhornTarget a b`. -/
theorem sinkhorn_eq_target {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    sinkhornLeft a b * finTwoStochasticMatrix a b * sinkhornRight a b = sinkhornTarget a b := by
  set u : ℝ := Real.sqrt (1 - a)
  set v : ℝ := Real.sqrt a
  set w : ℝ := Real.sqrt (1 - b)
  set z : ℝ := Real.sqrt b
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr ha0
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr hb1)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hb0
  have hu2 : u ^ 2 = 1 - a := Real.sq_sqrt (sub_pos.mpr ha1).le
  have hv2 : v ^ 2 = a := Real.sq_sqrt ha0.le
  have hw2 : w ^ 2 = 1 - b := Real.sq_sqrt (sub_pos.mpr hb1).le
  have hz2 : z ^ 2 = b := Real.sq_sqrt hb0.le
  have huv : u ^ 2 + v ^ 2 = 1 := by linarith
  have hwz : w ^ 2 + z ^ 2 = 1 := by linarith
  have ha_eq : a = v ^ 2 := hv2.symm
  have hb_eq : b = z ^ 2 := hz2.symm
  have h_1a_1b : Real.sqrt ((1 - a) / (1 - b)) = u / w := by
    rw [Real.sqrt_div (sub_pos.mpr ha1).le]
  have h_ab : Real.sqrt (a / b) = v / z := by
    rw [Real.sqrt_div ha0.le]
  have h_prod1 : Real.sqrt ((1 - a) * (1 - b)) = u * w := by
    rw [Real.sqrt_mul (sub_pos.mpr ha1).le]
  have h_prod2 : Real.sqrt (a * b) = v * z := by
    rw [Real.sqrt_mul ha0.le]
  have h_ratio : Real.sqrt (((1 - b) * b) / ((1 - a) * a)) = (w * z) / (u * v) := by
    rw [Real.sqrt_div (mul_nonneg (sub_pos.mpr hb1).le hb0.le),
      Real.sqrt_mul (sub_pos.mpr hb1).le, Real.sqrt_mul (sub_pos.mpr ha1).le]
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hden_ne : u * w + v * z ≠ 0 := (add_pos (mul_pos hu_pos hw_pos) (mul_pos hv_pos hz_pos)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.mul_apply, Fin.sum_univ_two, sinkhornLeft, sinkhornRight, sinkhornTarget,
      sinkhornParam, Matrix.diagonal_apply, finTwoStochasticMatrix_apply, Matrix.of_apply] <;>
    simp only [h_1a_1b, h_ab, h_prod1, h_prod2, h_ratio] <;>
    simp only [ha_eq, hb_eq] <;>
    simp <;>
    field_simp <;>
    nlinarith [huv, hwz]

end TwoByTwoAndSinkhorn

/-! ### 2. Maxwell's demon (4-state Markov chain and 16×16 standard dilation) -/

section MaxwellDemon

/-- Transition matrix `T` of the four-state conditional action of Maxwell's demon (Eq. `\ref{MDT}`)
with state ordering `(0, 1, 2, 3) ↔ (rh, rc, lh, lc)`. -/
noncomputable def maxwellDemonMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 2 => 1 / 2
    | 1, 1 => 1 / 2
    | 2, 2 => 1 / 2
    | 3, 1 => 1 / 2
    | 3, 3 => 1
    | _, _ => 0

/-- Entrywise evaluation of `maxwellDemonMatrix`. -/
@[simp, grind =]
lemma maxwellDemonMatrix_apply (i j : Fin 4) :
    maxwellDemonMatrix i j =
      match i, j with
      | 0, 0 => 1
      | 0, 2 => 1 / 2
      | 1, 1 => 1 / 2
      | 2, 2 => 1 / 2
      | 3, 1 => 1 / 2
      | 3, 3 => 1
      | _, _ => 0 :=
  rfl

/-- `maxwellDemonMatrix` is left-stochastic. -/
theorem isLeftStochastic_maxwellDemonMatrix :
    IsLeftStochastic maxwellDemonMatrix := by
  rw [isLeftStochastic_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

/-- All four diagonal entries of `maxwellDemonMatrix` are strictly positive. -/
lemma maxwellDemonMatrix_diag_pos (i : Fin 4) :
    0 < maxwellDemonMatrix i i := by
  fin_cases i <;> norm_num

/-- Parametrized fixed-point vector `(α, 0, 0, 1 - α)` on the edge connecting `rh` and `lc`. -/
noncomputable def maxwellFixedPointVec (α : ℝ) : Fin 4 → ℝ :=
  ![α, 0, 0, 1 - α]

/-- Characterization of the fixed-point set `F(T) = {(α, 0, 0, 1 - α) | 0 ≤ α ≤ 1}` of
`maxwellDemonMatrix`. -/
theorem mem_fixedPointsVec_maxwellDemon_iff (p : Fin 4 → ℝ) :
    p ∈ fixedPointsVec maxwellDemonMatrix ↔
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ p = maxwellFixedPointVec α := by
  refine ⟨fun ⟨⟨hp_nn, hp_sum⟩, hp_fix⟩ ↦ ?_, fun ⟨α, h0, h1, hp⟩ ↦ ?_⟩
  · have h1 : (maxwellDemonMatrix *ᵥ p) 1 = p 1 := congrFun hp_fix 1
    have h2 : (maxwellDemonMatrix *ᵥ p) 2 = p 2 := congrFun hp_fix 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, maxwellDemonMatrix_apply] at h1 h2
    have hp1 : p 1 = 0 := by linarith
    have hp2 : p 2 = 0 := by linarith
    rw [Fin.sum_univ_four, hp1, hp2] at hp_sum
    have hp3 : p 3 = 1 - p 0 := by linarith
    refine ⟨p 0, hp_nn 0, by linarith [hp_nn 3], ?_⟩
    ext i
    fin_cases i <;> simp [maxwellFixedPointVec, hp1, hp2, hp3]
  · subst hp
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp [maxwellFixedPointVec] <;> linarith
    · simp [Fin.sum_univ_four, maxwellFixedPointVec]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, maxwellFixedPointVec]

/-- For `maxwellDemonMatrix`, the fixed-point edge `F(T)` is a face (`IsExtreme ℝ`) of the
entropy-decreasing set `D(T)`. -/
theorem isExtreme_fixedPointsVec_maxwellDemon :
    IsExtreme ℝ (entropyDecreaseVec maxwellDemonMatrix)
      (fixedPointsVec maxwellDemonMatrix) :=
  isExtreme_fixedPointsVec_of_diag_pos isLeftStochastic_maxwellDemonMatrix
    maxwellDemonMatrix_diag_pos

/-- Vertex geometry of Figure `\ref{FIGG4}`: `rh = single 0` and `lc = single 3` are fixed points
(and hence lie in `D(T)`), while `rc = single 1` and `lh = single 2` lie outside `D(T)`. -/
theorem maxwell_vertices_geometry :
    let hT := isLeftStochastic_maxwellDemonMatrix
    StdSimplex.single (R := ℝ) (0 : Fin 4) ∈ fixedPointsSimplex maxwellDemonMatrix ∧
    StdSimplex.single (R := ℝ) (3 : Fin 4) ∈ fixedPointsSimplex maxwellDemonMatrix ∧
    StdSimplex.single (R := ℝ) (1 : Fin 4) ∉ entropyDecreaseSimplex maxwellDemonMatrix hT ∧
    StdSimplex.single (R := ℝ) (2 : Fin 4) ∉ entropyDecreaseSimplex maxwellDemonMatrix hT := by
  intro hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_fixedPointsSimplex_iff, isFixedPoint_iff_forall]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four]
  · rw [mem_fixedPointsSimplex_iff, isFixedPoint_iff_forall]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four]
  · rw [mem_entropyDecreaseSimplex_iff, simplexEntropy_single, simplexEntropy_eq_sum,
      Fin.sum_univ_four]
    have h0 : (applyStochastic maxwellDemonMatrix hT (.single 1)).weights 0 = 0 := by
      simp [Fin.sum_univ_four]
    have h1 : (applyStochastic maxwellDemonMatrix hT (.single 1)).weights 1 = 1 / 2 := by
      simp [Fin.sum_univ_four]
    have h2 : (applyStochastic maxwellDemonMatrix hT (.single 1)).weights 2 = 0 := by
      simp [Fin.sum_univ_four]
    have h3 : (applyStochastic maxwellDemonMatrix hT (.single 1)).weights 3 = 1 / 2 := by
      simp [Fin.sum_univ_four]
    rw [h0, h1, h2, h3, Real.negMulLog_zero, zero_add, add_zero]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · rw [mem_entropyDecreaseSimplex_iff, simplexEntropy_single, simplexEntropy_eq_sum,
      Fin.sum_univ_four]
    have h0 : (applyStochastic maxwellDemonMatrix hT (.single 2)).weights 0 = 1 / 2 := by
      simp [Fin.sum_univ_four]
    have h1 : (applyStochastic maxwellDemonMatrix hT (.single 2)).weights 1 = 0 := by
      simp [Fin.sum_univ_four]
    have h2 : (applyStochastic maxwellDemonMatrix hT (.single 2)).weights 2 = 1 / 2 := by
      simp [Fin.sum_univ_four]
    have h3 : (applyStochastic maxwellDemonMatrix hT (.single 2)).weights 3 = 0 := by
      simp [Fin.sum_univ_four]
    rw [h0, h1, h2, h3, Real.negMulLog_zero, add_zero, add_zero]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- Uniform initial probability distribution `p = (1/4, 1/4, 1/4, 1/4)` on `Fin 4`. -/
noncomputable def maxwellInit : StdSimplex ℝ (Fin 4) :=
  barycenterSimplex (Fin 4)

/-- Shannon entropy of `maxwellInit` equals `Real.log 4`. -/
theorem simplexEntropy_maxwellInit :
    simplexEntropy maxwellInit = Real.log 4 := by
  simp [maxwellInit]

/-- Single-step distribution `q = (3/8, 1/8, 1/8, 3/8)` after applying Maxwell's demon to
`maxwellInit`. -/
noncomputable def maxwellStep1 : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 8, 1 / 8, 1 / 8, 3 / 8]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_four]
    norm_num

/-- Applying `maxwellDemonMatrix` to `maxwellInit` yields `maxwellStep1`. -/
theorem applyStochastic_maxwellDemonMatrix_init :
    applyStochastic maxwellDemonMatrix isLeftStochastic_maxwellDemonMatrix maxwellInit =
      maxwellStep1 := by
  ext i
  fin_cases i <;>
    simp [maxwellInit, maxwellStep1, Fin.sum_univ_four] <;>
    norm_num

/-- Shannon entropy of `maxwellStep1` equals `(3/4) log(8/3) + (1/4) log 8`. -/
theorem simplexEntropy_maxwellStep1 :
    simplexEntropy maxwellStep1 = (3 / 4) * Real.log (8 / 3) + Real.log 8 / 4 := by
  rw [simplexEntropy_eq_sum, Fin.sum_univ_four]
  have h0 : maxwellStep1.weights 0 = 3 / 8 := rfl
  have h1 : maxwellStep1.weights 1 = 1 / 8 := rfl
  have h2 : maxwellStep1.weights 2 = 1 / 8 := rfl
  have h3 : maxwellStep1.weights 3 = 3 / 8 := rfl
  rw [h0, h1, h2, h3]
  simp only [Real.negMulLog]
  have hlog38 : Real.log (3 / 8) = -Real.log (8 / 3) := by
    rw [← Real.log_inv, inv_div]
  have hlog18 : Real.log (1 / 8) = -Real.log 8 := by
    rw [one_div, Real.log_inv]
  rw [hlog38, hlog18]
  ring

/-- Asymptotic fixed-point distribution `p_∞ = (1/2, 0, 0, 1/2)` of Maxwell's demon (Eq.
`\ref{limT}`). -/
noncomputable def maxwellLimit : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (maxwellFixedPointVec (1 / 2))
  nonneg i := by
    fin_cases i <;> simp [maxwellFixedPointVec]
    norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_four, maxwellFixedPointVec]

/-- `maxwellLimit` is a fixed point of `maxwellDemonMatrix` with Shannon entropy `Real.log 2`. -/
theorem isFixedPoint_maxwellLimit_and_entropy :
    IsFixedPoint maxwellDemonMatrix maxwellLimit ∧
      simplexEntropy maxwellLimit = Real.log 2 := by
  refine ⟨?_, ?_⟩
  · rw [isFixedPoint_iff_forall]
    intro i
    fin_cases i <;>
      simp [maxwellLimit, maxwellFixedPointVec, Fin.sum_univ_four]
  · rw [simplexEntropy_eq_sum, Fin.sum_univ_four]
    have h0 : maxwellLimit.weights 0 = 1 / 2 := by
      simp [maxwellLimit, maxwellFixedPointVec]
    have h1 : maxwellLimit.weights 1 = 0 := by
      simp [maxwellLimit, maxwellFixedPointVec]
    have h2 : maxwellLimit.weights 2 = 0 := by
      simp [maxwellLimit, maxwellFixedPointVec]
    have h3 : maxwellLimit.weights 3 = 1 / 2 := by
      simp [maxwellLimit, maxwellFixedPointVec]; norm_num
    rw [h0, h1, h2, h3, Real.negMulLog_zero]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    ring

private lemma maxwellDemonMatrix_pow_mulVec_init (n : ℕ) :
    (maxwellDemonMatrix ^ n) *ᵥ maxwellInit.weights =
      ![1 / 2 - (1 / 4) * (1 / 2) ^ n, (1 / 4) * (1 / 2) ^ n,
        (1 / 4) * (1 / 2) ^ n, 1 / 2 - (1 / 4) * (1 / 2) ^ n] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp [maxwellInit] <;> norm_num
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      ring

/-- Convergence `lim_{n → ∞} T^n p = p_∞ = (1/2, 0, 0, 1/2)` (Eq. `\ref{limT}`). -/
theorem tendsto_maxwellDemonMatrix_pow_mulVec :
    Filter.Tendsto
      (fun n : ℕ ↦ (maxwellDemonMatrix ^ n) *ᵥ (maxwellInit.weights : Fin 4 → ℝ))
      Filter.atTop (nhds (maxwellLimit.weights : Fin 4 → ℝ)) := by
  simp_rw [maxwellDemonMatrix_pow_mulVec_init]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendsto_pi_nhds]
  intro i
  have hlim : (maxwellLimit.weights : Fin 4 → ℝ) i =
      ![1 / 2 - (1 / 4) * (0 : ℝ), (1 / 4) * (0 : ℝ),
        (1 / 4) * (0 : ℝ), 1 / 2 - (1 / 4) * (0 : ℝ)] i := by
    fin_cases i <;> simp [maxwellLimit, maxwellFixedPointVec]
    norm_num
  rw [hlim]
  fin_cases i <;> dsimp only
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hzero)
  · exact tendsto_const_nhds.mul hzero
  · exact tendsto_const_nhds.mul hzero
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hzero)

/-- Strict entropy decrease chain for Maxwell's demon: `H(p_∞) < H(q) < H(p)`. -/
theorem maxwell_object_entropy_chain :
    simplexEntropy maxwellLimit < simplexEntropy maxwellStep1 ∧
      simplexEntropy maxwellStep1 < simplexEntropy maxwellInit := by
  rw [isFixedPoint_maxwellLimit_and_entropy.2, simplexEntropy_maxwellStep1,
    simplexEntropy_maxwellInit]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog83 : Real.log (8 / 3) = 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog8]
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    norm_num
  have hlog27 : Real.log 27 = 3 * Real.log 3 := by
    have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
    rw [h27, Real.log_pow]
    norm_num
  have hlog256 : Real.log 256 = 8 * Real.log 2 := by
    have h256 : (256 : ℝ) = 2 ^ 8 := by norm_num
    rw [h256, Real.log_pow]
    norm_num
  have h27_256 : Real.log 27 < Real.log 256 := Real.log_lt_log (by norm_num) (by norm_num)
  have h16_27 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [hlog8, hlog4, hlog83]
  refine ⟨?_, ?_⟩ <;> linarith

/-- Standard dilation `R` of `maxwellDemonMatrix` on `Fin 4 × Fin 4` with base index `j₀ = 0`
(Eq. `\ref{MaxR}`). -/
noncomputable def maxwellStandardDilation :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  directStandardDilation (0 : Fin 4) maxwellDemonMatrix

/-- `maxwellStandardDilation` is a standard dilation of `maxwellDemonMatrix` (in particular,
bi-stochastic). -/
theorem isStandardDilation_maxwellStandardDilation :
    IsStandardDilation maxwellDemonMatrix maxwellStandardDilation :=
  isStandardDilation_directStandardDilation (0 : Fin 4) isLeftStochastic_maxwellDemonMatrix

/-- Column-major product equivalence `Fin 4 × Fin 4 ≃ Fin 16` sending `(r, c) ↦ 4 * c + r`. -/
def finFourProdEquiv : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun p := ⟨4 * p.2.val + p.1.val, by omega⟩
  invFun k := (⟨k.val % 4, by omega⟩, ⟨k.val / 4, by omega⟩)
  left_inv p := by
    rcases p with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Explicit `16 × 16` bi-stochastic matrix `(1 / 24) * M` from Eq. `\ref{MaxR}`. -/
noncomputable def maxwellBlockMatrix : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    (1 / 24 : ℝ) *
      if j.val < 4 then
        if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 15 ∧ j.val = 3) then 24
        else if (i.val = 5 ∧ j.val = 1) ∨ (i.val = 7 ∧ j.val = 1) ∨
            (i.val = 8 ∧ j.val = 2) ∨ (i.val = 10 ∧ j.val = 2) then 12
        else 0
      else
        if i.val = 0 ∨ i.val = 15 then 0
        else if i.val = 5 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 10 then 1
        else 2

/-- Entrywise agreement of `maxwellBlockMatrix` (Eq. `\ref{MaxR}`) with the reindexing of
`maxwellStandardDilation` under `finFourProdEquiv`. -/
theorem maxwellBlockMatrix_eq_reindex :
    maxwellBlockMatrix =
      maxwellStandardDilation.reindex finFourProdEquiv finFourProdEquiv := by
  ext i j
  rcases hpi : finFourProdEquiv.symm i with ⟨m, r⟩
  rcases hpj : finFourProdEquiv.symm j with ⟨n, c⟩
  have hi : finFourProdEquiv (m, r) = i := by
    simpa [hpi] using finFourProdEquiv.apply_symm_apply i
  have hj : finFourProdEquiv (n, c) = j := by
    simpa [hpj] using finFourProdEquiv.apply_symm_apply j
  rw [← hi, ← hj, Matrix.reindex_apply, Matrix.submatrix_apply,
    finFourProdEquiv.symm_apply_apply, finFourProdEquiv.symm_apply_apply]
  change maxwellBlockMatrix ⟨4 * r.val + m.val, _⟩ ⟨4 * c.val + n.val, _⟩ =
    directStandardDilation (0 : Fin 4) maxwellDemonMatrix (m, r) (n, c)
  by_cases hc : c = 0
  · subst hc
    have hj4 : (⟨4 * (0 : Fin 4).val + n.val, by omega⟩ : Fin 16).val < 4 := by simp
    simp only [maxwellBlockMatrix, Matrix.of_apply, hj4, ↓reduceIte, directStandardDilation_apply]
    fin_cases m <;> fin_cases r <;> fin_cases n <;> simp
    all_goals norm_num
  · have hc_ne : c.val ≠ 0 := fun h ↦ hc (Fin.ext h)
    have hj4 : ¬ (⟨4 * c.val + n.val, by omega⟩ : Fin 16).val < 4 := by
      simp
      omega
    simp only [maxwellBlockMatrix, Matrix.of_apply, hj4, ↓reduceIte, directStandardDilation_apply,
      hc]
    fin_cases m <;> fin_cases r <;> simp <;> norm_num

/-- Initial joint object–environment state `P = p ⊗ (1, 0, 0, 0)` on `Fin 4 × Fin 4`. -/
noncomputable def maxwellJointInit : StdSimplex ℝ (Fin 4 × Fin 4) :=
  productSimplex maxwellInit (.single 0)

/-- Initial joint entropy `H(P) = H(p) + H(1, 0, 0, 0) = log 4`. -/
theorem simplexEntropy_maxwellJointInit :
    simplexEntropy maxwellJointInit = Real.log 4 := by
  rw [maxwellJointInit, simplexEntropy_productSimplex, simplexEntropy_single, add_zero,
    simplexEntropy_maxwellInit]

/-- Post-interaction joint state `Q = R P` under `maxwellStandardDilation`. -/
noncomputable def maxwellJointOut : StdSimplex ℝ (Fin 4 × Fin 4) :=
  applyStochastic maxwellStandardDilation
    isStandardDilation_maxwellStandardDilation.1.1 maxwellJointInit

/-- Explicit coordinate formula `Q = (2,0,0,0, 0,1,0,1, 1,0,1,0, 0,0,0,2) / 8` for
`maxwellJointOut`. -/
theorem maxwellJointOut_apply (m i : Fin 4) :
    maxwellJointOut.weights (m, i) =
      (1 / 8 : ℝ) *
        if i = 0 ∧ m = 0 then 2
        else if i = 1 ∧ (m = 1 ∨ m = 3) then 1
        else if i = 2 ∧ (m = 0 ∨ m = 2) then 1
        else if i = 3 ∧ m = 3 then 2
        else 0 := by
  rw [maxwellJointOut, applyStochastic_apply, Fintype.sum_prod_type]
  have hinner : ∀ n : Fin 4,
      (∑ j : Fin 4,
        maxwellStandardDilation (m, i) (n, j) * maxwellJointInit.weights (n, j)) =
        maxwellStandardDilation (m, i) (n, 0) * (1 / 4) := fun n ↦ by
    have h0 : maxwellJointInit.weights (n, 0) = 1 / 4 := by
      simp [maxwellJointInit, maxwellInit]
    have h1 : maxwellJointInit.weights (n, 1) = 0 := by
      simp [maxwellJointInit]
    have h2 : maxwellJointInit.weights (n, 2) = 0 := by
      simp [maxwellJointInit]
    have h3 : maxwellJointInit.weights (n, 3) = 0 := by
      simp [maxwellJointInit]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  simp_rw [hinner, Fin.sum_univ_four, maxwellStandardDilation, directStandardDilation_apply]
  fin_cases m <;> fin_cases i <;> simp <;> norm_num

/-- First marginal of `maxwellJointOut` equals `maxwellStep1` (`Q^{(1)} = q`). -/
theorem firstMarginalSimplex_maxwellJointOut :
    firstMarginalSimplex maxwellJointOut = maxwellStep1 := by
  ext m
  rw [firstMarginalSimplex_apply, Fin.sum_univ_four]
  simp_rw [maxwellJointOut_apply]
  fin_cases m <;> simp [maxwellStep1] <;> norm_num

/-- Second marginal of `maxwellJointOut` equals `maxwellInit` (`Q^{(2)} = p`). -/
theorem secondMarginalSimplex_maxwellJointOut :
    secondMarginalSimplex maxwellJointOut = maxwellInit := by
  ext i
  rw [secondMarginalSimplex_apply, Fin.sum_univ_four]
  simp_rw [maxwellJointOut_apply]
  fin_cases i <;> simp [maxwellInit] <;> norm_num

/-- Post-interaction joint entropy `H(Q) = (1/2) log 32` for
`Q = R P = (2,0,0,0, 0,1,0,1, 1,0,1,0, 0,0,0,2) / 8`. -/
theorem simplexEntropy_maxwellJointOut :
    simplexEntropy maxwellJointOut = (1 / 2) * Real.log 32 := by
  rw [simplexEntropy_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_four, maxwellJointOut_apply]
  norm_num [Real.negMulLog]
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    have h : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [h, Real.log_zpow]
    norm_num
  have hlog8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    have h : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
    rw [h, Real.log_zpow]
    norm_num
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    have h : (32 : ℝ) = 2 ^ 5 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  rw [hlog4, hlog8, hlog32]
  ring

/-- Total second-law entropy balance for the Maxwell's demon environmental dilation (Eq.
`\ref{entropy}`):
`H(P) < H(Q) < H(Q^{(1)}) + H(Q^{(2)}) = ((3/4) log(8/3) + log(8)/4) + log 4`. -/
theorem maxwell_entropy_balance :
    let Q₁ := firstMarginalSimplex maxwellJointOut
    let Q₂ := secondMarginalSimplex maxwellJointOut
    simplexEntropy Q₁ + simplexEntropy Q₂ =
      ((3 / 4) * Real.log (8 / 3) + Real.log 8 / 4) + Real.log 4 ∧
    simplexEntropy maxwellJointInit < simplexEntropy maxwellJointOut ∧
    simplexEntropy maxwellJointOut < simplexEntropy Q₁ + simplexEntropy Q₂ := by
  intro Q₁ Q₂
  have hQ1 : Q₁ = maxwellStep1 := firstMarginalSimplex_maxwellJointOut
  have hQ2 : Q₂ = maxwellInit := secondMarginalSimplex_maxwellJointOut
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    have h : (32 : ℝ) = 2 ^ 5 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hlog83 : Real.log (8 / 3) = 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog8]
  have hlog27 : Real.log 27 = 3 * Real.log 3 := by
    have h : (27 : ℝ) = 3 ^ 3 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hlog1024 : Real.log 1024 = 10 * Real.log 2 := by
    have h : (1024 : ℝ) = 2 ^ 10 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h27_1024 : Real.log 27 < Real.log 1024 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ1, hQ2, simplexEntropy_maxwellStep1, simplexEntropy_maxwellInit]
  · rw [simplexEntropy_maxwellJointInit, simplexEntropy_maxwellJointOut, hlog4, hlog32]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · rw [hQ1, hQ2, simplexEntropy_maxwellJointOut, simplexEntropy_maxwellStep1,
      simplexEntropy_maxwellInit, hlog32, hlog8, hlog4, hlog83]
    linarith

end MaxwellDemon

end Papers.arxiv_2106_03513

end
