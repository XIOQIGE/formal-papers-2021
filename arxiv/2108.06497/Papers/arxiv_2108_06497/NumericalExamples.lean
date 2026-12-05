module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06497.HomotopySystem
public import Papers.arxiv_2108_06497.MatrixPrelims

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Examples for the KKT-Based LCP Homotopy

This module formalizes seven numerical examples (``–``) from
Section 4 of Dutta, Das, and Jana (`arXiv:2108.06497v2`, `homotopy.tex:657-966`), verifying
matrix-class membership, strict extended feasibility of each initial point `y⁽⁰⁾ ∈ ℱ₁`, extended
feasibility `ȳ ∈ ℱ̄₁`, satisfaction of the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`, and LCP optimality
`IsLCPSol A q ȳ.1`:

1. **Example 4.1 (``, `n = 2`)**: `ex1_A` is an N-matrix (`ex1_isNMatrix`) with
   initial point `ex1_y0` and limiting LCP solution `ex1_ybar`.
2. **Example 4.2 (``, `n = 2`)**: `ex2_A` is a symmetric positive semidefinite
   (monotone, hence P*) matrix (`ex2_isMonotone`, `ex2_isPStar`) with `ex2_y0` and `ex2_ybar`.
3. **Example 4.3 (``, `n = 2`)**: `ex3_A` is a singular Q₀-matrix (`ex3_det_zero`,
   `ex3_isQ0`) with `ex3_y0` and `ex3_ybar`.
4. **Example 4.5 (``, `n = 3`)**: `ex4_A` has positive determinant `3 / 4` and is
   not an N-matrix (`ex4_not_isNMatrix`). The paper's 4-decimal solver output
   `ex4_x_approx = ![18333/10000, 0, 20833/10000]` (`1.8333, 2.0833` approximating `11/6, 25/12`)
   is feasible (`ex4_A *ᵥ ex4_x_approx + ex4_q = ![0, 48499/40000, 1/20000] ≥ 0`) but fails
   complementarity at coordinate `2` (`20833/10000 * 1/20000 ≠ 0`, `ex4_approx_not_sol`), while
   `ex4_ybar_exact` is the exact rational solution satisfying `limitingSystem` and `IsLCPSol`.
5. **Example 4.6 (``, `n = 3`)**: `ex5_A` is almost copositive
   (`ex5_isAlmostCopositive`) with degenerate LCP solution `ex5_ybar`.
6. **Example 4.7 (``, `n = 4`)**: `ex6_A` is a Q-matrix (`ex6_isQMatrix`) and an
   almost N̄-matrix (`ex6_isAlmostNBarMatrix`) with degenerate LCP solution `ex6_ybar`.
7. **Example 4.9 (``, `n = 5`)**: `ex7_A` is an N₀-matrix of exact order `2`
   (`ex7_isN0ExactOrder2`) with `ex7_y0` and `ex7_ybar`.

## Source correspondence

Read against `homotopy.tex`:

- Example `` (`homotopy.tex:657-677`): `ex1_A`, `ex1_q`, `ex1_y0`, `ex1_ybar`,
  `ex1_isNMatrix`, `ex1_y0_mem`, `ex1_ybar_mem`, `ex1_limiting`, `ex1_sol`.
- Example `` (`homotopy.tex:686-706`): `ex2_A`, `ex2_q`, `ex2_y0`, `ex2_ybar`,
  `ex2_isMonotone`, `ex2_isPStar`, `ex2_y0_mem`, `ex2_ybar_mem`, `ex2_limiting`, `ex2_sol`.
- Example `` (`homotopy.tex:716-736`): `ex3_A`, `ex3_q`, `ex3_y0`, `ex3_ybar`,
  `ex3_det_zero`, `ex3_isQ0`, `ex3_y0_mem`, `ex3_ybar_mem`, `ex3_limiting`, `ex3_sol`.
- Example `` (`homotopy.tex:781-807`): `ex4_A`, `ex4_q`, `ex4_y0`,
  `ex4_x_approx`, `ex4_ybar_exact`, `ex4_det_eq`, `ex4_not_isNMatrix`, `ex4_y0_mem`,
  `ex4_approx_not_sol`, `ex4_ybar_mem`, `ex4_limiting`, `ex4_sol`.
- Example `` (`homotopy.tex:817-843`): `ex5_A`, `ex5_q`, `ex5_y0`, `ex5_ybar`,
  `ex5_isAlmostCopositive`, `ex5_y0_mem`, `ex5_ybar_mem`, `ex5_limiting`, `ex5_sol`.
- Example `` (`homotopy.tex:852-884`): `ex6_A`, `ex6_q`, `ex6_y0`, `ex6_ybar`,
  `ex6_isQMatrix`, `ex6_isQ0Matrix`, `ex6_isAlmostNBarMatrix`, `ex6_y0_mem`, `ex6_ybar_mem`,
  `ex6_limiting`, `ex6_sol`.
- Example `` (`homotopy.tex:927-966`): `ex7_A`, `ex7_q`, `ex7_y0`, `ex7_ybar`,
  `ex7_det_eq`, `ex7_isN0ExactOrder2`, `ex7_y0_mem`, `ex7_ybar_mem`, `ex7_limiting`, `ex7_sol`.
-/

public section

open Matrix

namespace Papers.arxiv_2108_06497

noncomputable section

/-! ### Private coordinate and determinant helpers -/

section Helpers

private lemma mem_extendedFeasibleSet_of_coord {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y : ExtPoint n} (hx : ∀ i, 0 < y.1 i)
    (hw : ∀ i, 0 < ∑ j : Fin n, A i j * y.1 j + q i) (hz₁ : ∀ i, 0 < y.2.1 i)
    (hz₂ : ∀ i, 0 < y.2.2 i) : y ∈ extendedFeasibleSet A q :=
  mem_extendedFeasibleSet.mpr ⟨mem_feasibleSet.mpr ⟨hx, hw⟩, hz₁, hz₂⟩

private lemma mem_clExtendedFeasibleSet_of_coord {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y : ExtPoint n} (hx : ∀ i, 0 ≤ y.1 i)
    (hw : ∀ i, 0 ≤ ∑ j : Fin n, A i j * y.1 j + q i) (hz₁ : ∀ i, 0 ≤ y.2.1 i)
    (hz₂ : ∀ i, 0 ≤ y.2.2 i) : y ∈ clExtendedFeasibleSet A q :=
  mem_clExtendedFeasibleSet.mpr ⟨mem_clFeasibleSet.mpr ⟨hx, hw⟩, hz₁, hz₂⟩

private lemma limitingSystem_of_coord {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n}
    (hstat : ∀ i, ∑ j : Fin n, (A i j + A j i) * y.1 j + q i - y.2.1 i -
      ∑ j : Fin n, A j i * y.2.2 j = 0)
    (hc₁ : ∀ i, y.2.1 i * y.1 i = 0)
    (hc₂ : ∀ i, y.2.2 i * (∑ j : Fin n, A i j * y.1 j + q i) = 0) :
    limitingSystem A q y := by
  rw [← kktHomotopy_zero_eq_zero_iff A q y y]
  ext i
  · simpa [kktHomotopy_fst_apply, mulVec, dotProduct] using hstat i
  · simpa [kktHomotopy_snd_fst_apply] using hc₁ i
  · simpa [kktHomotopy_snd_snd_apply, mulVec, dotProduct] using hc₂ i

private lemma isLCPSol_of_cl_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hy : y ∈ clExtendedFeasibleSet A q)
    (hcomp : ∀ i, y.1 i * (∑ j : Fin n, A i j * y.1 j + q i) = 0) : IsLCPSol A q y.1 := by
  have hcl := mem_clFeasibleSet.mp (mem_clExtendedFeasibleSet.mp hy).1
  exact isLCPSol_iff.mpr ⟨hcl.1, hcl.2, hcomp⟩

private lemma finset_fin_two_cases (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  fin_cases s <;> decide

private lemma finset_fin_three_cases (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨
      s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = Finset.univ := by
  fin_cases s <;> decide

private lemma submatrix_quadForm_eq_extend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (y : {i // i ∈ s} → ℝ) :
    y ⬝ᵥ ((A.submatrix (Subtype.val : {i // i ∈ s} → Fin n) Subtype.val) *ᵥ y) =
      (fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0) ⬝ᵥ
        (A *ᵥ fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0) := by
  let x : Fin n → ℝ := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
  have hinner : ∀ i₀ : Fin n,
      (∑ b : {i // i ∈ s}, A i₀ b.1 * y b) = ∑ j : Fin n, A i₀ j * x j := fun i₀ ↦ by
    have hs : (∑ b : {i // i ∈ s}, A i₀ b.1 * y b) = ∑ j ∈ s, A i₀ j * x j :=
      (Finset.sum_congr rfl fun b _ ↦ by simp [x, b.2]).trans
        (Finset.sum_coe_sort s fun j ↦ A i₀ j * x j)
    rw [hs]
    exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [x, hj]
  simp only [dotProduct, mulVec, submatrix_apply]
  simp_rw [hinner]
  have houter : (∑ a : {i // i ∈ s}, y a * ∑ j : Fin n, A a.1 j * x j) =
      ∑ i ∈ s, x i * ∑ j : Fin n, A i j * x j :=
    (Finset.sum_congr rfl fun a _ ↦ by simp [x, a.2]).trans
      (Finset.sum_coe_sort s fun i ↦ x i * ∑ j : Fin n, A i j * x j)
  rw [houter]
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [x, hi]

private lemma principalMinor_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n)
    (hab : a ≠ b) :
    A.principalMinor ({a, b} : Finset (Fin n)) = A a a * A b b - A a b * A b a := by
  let e : Fin 2 ≃ ({a, b} : Finset (Fin n)) :=
    { toFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x ↦ if x.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hxa | hxb
        · exact Subtype.ext (by simp [hxa])
        · have hxb' : x.1 = b := Finset.mem_singleton.mp hxb
          exact Subtype.ext (by simp [hxb', hab.symm]) }
  rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
  simp [e]

private lemma principalMinor_triple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A.principalMinor ({a, b, c} : Finset (Fin n)) = (A.submatrix ![a, b, c] ![a, b, c]).det := by
  let e : Fin 3 ≃ ({a, b, c} : Finset (Fin n)) :=
    { toFun := fun i ↦
        match i with
        | 0 => ⟨a, by simp⟩
        | 1 => ⟨b, by simp⟩
        | 2 => ⟨c, by simp⟩
      invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hxa | hbcx
        · exact Subtype.ext (by simp [hxa])
        · rcases Finset.mem_insert.mp hbcx with hxb | hxc
          · exact Subtype.ext (by simp [hxb, hab.symm])
          · have hxc' : x.1 = c := Finset.mem_singleton.mp hxc
            exact Subtype.ext (by simp [hxc', hac.symm, hbc.symm]) }
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det = ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]

private lemma det_fin_five (M : Matrix (Fin 5) (Fin 5) ℝ) :
    M.det = ∑ j : Fin 5, (-1 : ℝ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]

end Helpers

/-! ### Example 4.1 (``, `n = 2`, N-matrix) -/

section Example41

/-- Matrix `A` in Example 4.1 (`homotopy.tex:658-661`). -/
def ex1_A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 3, -1]

/-- Vector `q` in Example 4.1 (`homotopy.tex:661-664`). -/
def ex1_q : Fin 2 → ℝ := ![1, -1 / 2]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.1 (`homotopy.tex:664-673`). -/
def ex1_y0 : ExtPoint 2 := (![2 / 5, 1 / 10], ![1, 1], ![1, 1])

/-- Limiting point `ȳ` at `λ = 0` in Example 4.1 (`homotopy.tex:673-676`). -/
def ex1_ybar : ExtPoint 2 := (![1, 0], ![0, 5 / 2], ![1, 0])

/-- `ex1_A` is an N-matrix (`homotopy.tex:664`). -/
theorem ex1_isNMatrix : ex1_A.IsNMatrix := by
  rw [Matrix.isNMatrix_iff]
  intro s hs
  rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl
  · exact absurd hs Finset.not_nonempty_empty
  · rw [principalMinor_singleton]; norm_num [ex1_A]
  · rw [principalMinor_singleton]; norm_num [ex1_A]
  · rw [principalMinor_univ, det_fin_two]; norm_num [ex1_A]

/-- `ex1_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex1_y0_mem : ex1_y0 ∈ extendedFeasibleSet ex1_A ex1_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex1_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex1_A, ex1_q, ex1_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex1_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex1_y0])

/-- `ex1_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex1_ybar_mem : ex1_ybar ∈ clExtendedFeasibleSet ex1_A ex1_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex1_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex1_A, ex1_q, ex1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex1_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex1_ybar])

/-- `ex1_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex1_limiting : limitingSystem ex1_A ex1_q ex1_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex1_A, ex1_q, ex1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex1_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex1_A, ex1_q, ex1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)

/-- `ex1_ybar.1` solves `LCP(ex1_q, ex1_A)`. -/
theorem ex1_sol : IsLCPSol ex1_A ex1_q ex1_ybar.1 :=
  isLCPSol_of_cl_mem ex1_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_two, ex1_A, ex1_q, ex1_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num

end Example41

/-! ### Example 4.2 (``, `n = 2`, positive semidefinite / monotone matrix) -/

section Example42

/-- Matrix `A` in Example 4.2 (`homotopy.tex:687-690`). -/
def ex2_A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- Vector `q` in Example 4.2 (`homotopy.tex:690-693`). -/
def ex2_q : Fin 2 → ℝ := ![-1 / 2, 2]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.2 (`homotopy.tex:693-702`). -/
def ex2_y0 : ExtPoint 2 := (![2, 1], ![1, 1], ![1, 1])

/-- Exact limiting point `ȳ` at `λ = 0` in Example 4.2 (`homotopy.tex:702-705`). -/
def ex2_ybar : ExtPoint 2 := (![1 / 2, 0], ![0, 3 / 2], ![1 / 2, 0])

/-- `ex2_A` is positive semidefinite (monotone) (`homotopy.tex:693`). -/
theorem ex2_isMonotone : Complementarity.IsMonotoneMatrix ex2_A := by
  intro x
  have hquad : x ⬝ᵥ (ex2_A *ᵥ x) = (x 0 - x 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, ex2_A]
    ring
  rw [hquad]
  exact sq_nonneg _

/-- Consequently, `ex2_A` is a P*-matrix. -/
theorem ex2_isPStar : ex2_A.IsPStarMatrix :=
  ex2_isMonotone.isPStarMatrix

/-- `ex2_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex2_y0_mem : ex2_y0 ∈ extendedFeasibleSet ex2_A ex2_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex2_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex2_A, ex2_q, ex2_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex2_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex2_y0])

/-- `ex2_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex2_ybar_mem : ex2_ybar ∈ clExtendedFeasibleSet ex2_A ex2_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex2_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex2_A, ex2_q, ex2_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex2_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex2_ybar])

/-- `ex2_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex2_limiting : limitingSystem ex2_A ex2_q ex2_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex2_A, ex2_q, ex2_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex2_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex2_A, ex2_q, ex2_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)

/-- `ex2_ybar.1` solves `LCP(ex2_q, ex2_A)`. -/
theorem ex2_sol : IsLCPSol ex2_A ex2_q ex2_ybar.1 :=
  isLCPSol_of_cl_mem ex2_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_two, ex2_A, ex2_q, ex2_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num

end Example42

/-! ### Example 4.3 (``, `n = 2`, singular Q₀-matrix) -/

section Example43

/-- Matrix `A` in Example 4.3 (`homotopy.tex:717-720`). -/
def ex3_A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

/-- Vector `q` in Example 4.3 (`homotopy.tex:720-723`). -/
def ex3_q : Fin 2 → ℝ := ![-1, 1]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.3 (`homotopy.tex:723-732`). -/
def ex3_y0 : ExtPoint 2 := (![1, 1 / 5], ![1, 1], ![1, 1])

/-- Limiting point `ȳ` at `λ = 0` in Example 4.3 (`homotopy.tex:732-735`). -/
def ex3_ybar : ExtPoint 2 := (![1, 0], ![0, 1], ![1, 0])

/-- `ex3_A` is singular (`det = 0`). -/
theorem ex3_det_zero : ex3_A.det = 0 := by
  rw [det_fin_two]
  norm_num [ex3_A]

/-- `ex3_A` is a Q₀-matrix (`homotopy.tex:723`). -/
theorem ex3_isQ0 : ex3_A.IsQ0Matrix := by
  rw [Matrix.isQ0Matrix_iff]
  rintro q' ⟨_, _, hAx⟩
  have hq1 : 0 ≤ q' 1 := by
    simpa [ex3_A] using hAx 1
  let z : Fin 2 → ℝ := ![max (-q' 0) 0, 0]
  have hAz0 : (ex3_A *ᵥ z + q') 0 = max (-q' 0) 0 + q' 0 := by
    simp [ex3_A, z]
  have hAz1 : (ex3_A *ᵥ z + q') 1 = q' 1 := by
    simp [ex3_A, z]
  refine ⟨z, Complementarity.isLCPSolution_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact le_max_right _ 0
    · exact le_rfl
  · intro i
    fin_cases i
    · change 0 ≤ (ex3_A *ᵥ z + q') 0
      rw [hAz0]
      rcases le_total (-q' 0) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · change 0 ≤ (ex3_A *ᵥ z + q') 1
      rw [hAz1]
      exact hq1
  · intro i
    fin_cases i
    · change z 0 * (ex3_A *ᵥ z + q') 0 = 0
      rw [hAz0]
      change max (-q' 0) 0 * (max (-q' 0) 0 + q' 0) = 0
      rcases le_total (-q' 0) 0 with h | h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring
    · simp [z]

/-- `ex3_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex3_y0_mem : ex3_y0 ∈ extendedFeasibleSet ex3_A ex3_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex3_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex3_A, ex3_q, ex3_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex3_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex3_y0])

/-- `ex3_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex3_ybar_mem : ex3_ybar ∈ clExtendedFeasibleSet ex3_A ex3_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex3_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex3_A, ex3_q, ex3_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex3_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex3_ybar])

/-- `ex3_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex3_limiting : limitingSystem ex3_A ex3_q ex3_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex3_A, ex3_q, ex3_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex3_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_two, ex3_A, ex3_q, ex3_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num)

/-- `ex3_ybar.1` solves `LCP(ex3_q, ex3_A)`. -/
theorem ex3_sol : IsLCPSol ex3_A ex3_q ex3_ybar.1 :=
  isLCPSol_of_cl_mem ex3_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_two, ex3_A, ex3_q, ex3_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num

end Example43

/-! ### Example 4.5 (``, `n = 3`, non-N-matrix and 4-decimal solver output) -/

section Example44

/-- Matrix `A` in Example 4.5 (`homotopy.tex:782-786`). -/
def ex4_A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 2, 1; 1, -1 / 2, -1 / 4; -1 / 2, -1, -1]

/-- Vector `q` in Example 4.5 (`homotopy.tex:786-790`). -/
def ex4_q : Fin 3 → ℝ := ![-1 / 4, -1 / 10, 3]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.5 (`homotopy.tex:790-802`). -/
def ex4_y0 : ExtPoint 3 := (![23 / 10, 1, 7 / 10], ![1, 1, 1], ![1, 1, 1])

/-- The 4-decimal solver output vector `(1.8333, 0, 2.0833)ᵀ` printed in Example 4.5
(`homotopy.tex:802-806`, approximating `(11/6, 0, 25/12)ᵀ`). -/
def ex4_x_approx : Fin 3 → ℝ := ![18333 / 10000, 0, 20833 / 10000]

/-- Exact rational limiting point `(x̄, z̄₁, z̄₂)` at `λ = 0` for Example 4.5, where
`11/6 ≈ 1.8333`, `25/12 ≈ 2.0833`, and `97/80 = 1.2125`. -/
def ex4_ybar_exact : ExtPoint 3 :=
  (![11 / 6, 0, 25 / 12], ![0, 97 / 80, 0], ![11 / 6, 0, 25 / 12])

/-- `ex4_A` has determinant `3 / 4`. -/
theorem ex4_det_eq : ex4_A.det = 3 / 4 := by
  rw [det_fin_three]
  norm_num [ex4_A]

/-- `ex4_A` is not an N-matrix because `det(ex4_A) = 3 / 4 > 0` (`homotopy.tex:790`). -/
theorem ex4_not_isNMatrix : ¬ ex4_A.IsNMatrix := by
  intro hN
  have hneg := hN.det_neg
  linarith [ex4_det_eq]

/-- `ex4_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex4_y0_mem : ex4_y0 ∈ extendedFeasibleSet ex4_A ex4_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex4_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex4_A, ex4_q, ex4_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex4_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex4_y0])

/-- `ex4_x_approx = ![18333/10000, 0, 20833/10000]` is the paper's 4-decimal solver output
(`homotopy.tex:802-806`, where `1.8333, 2.0833` approximate `11/6, 25/12`): it is feasible
(`ex4_A *ᵥ ex4_x_approx + ex4_q = ![0, 48499/40000, 1/20000] ≥ 0`) but fails complementarity at
coordinate `2` (`20833/10000 * 1/20000 ≠ 0`), while `ex4_ybar_exact` is the exact rational
solution. -/
theorem ex4_approx_not_sol : ¬ IsLCPSol ex4_A ex4_q ex4_x_approx := by
  refine not_isLCPSol_of_coord_ne_zero (i := 2) ?_ ?_
  · norm_num [ex4_x_approx]
  · simp [ex4_A, ex4_q, ex4_x_approx]
    norm_num

/-- `ex4_ybar_exact` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex4_ybar_mem : ex4_ybar_exact ∈ clExtendedFeasibleSet ex4_A ex4_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex4_ybar_exact])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex4_A, ex4_q, ex4_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex4_ybar_exact])
    (fun i ↦ by fin_cases i <;> norm_num [ex4_ybar_exact])

/-- `ex4_ybar_exact` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex4_limiting : limitingSystem ex4_A ex4_q ex4_ybar_exact :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex4_A, ex4_q, ex4_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex4_ybar_exact])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex4_A, ex4_q, ex4_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)

/-- The exact rational limit `ex4_ybar_exact.1` solves `LCP(ex4_q, ex4_A)`. -/
theorem ex4_sol : IsLCPSol ex4_A ex4_q ex4_ybar_exact.1 :=
  isLCPSol_of_cl_mem ex4_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_three, ex4_A, ex4_q, ex4_ybar_exact, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num

end Example44

/-! ### Example 4.6 (``, `n = 3`, almost copositive matrix) -/

section Example45

/-- Matrix `A` in Example 4.6 (`homotopy.tex:818-822`). -/
def ex5_A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 0; 0, 1, -2; -2, 0, 1]

/-- Vector `q` in Example 4.6 (`homotopy.tex:822-826`). -/
def ex5_q : Fin 3 → ℝ := ![-1, 1, 7]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.6 (`homotopy.tex:826-838`). -/
def ex5_y0 : ExtPoint 3 := (![3, 1 / 2, 1 / 2], ![1, 1, 1], ![1, 1, 1])

/-- Limiting point `ȳ` at `λ = 0` in Example 4.6 (`homotopy.tex:838-842`). -/
def ex5_ybar : ExtPoint 3 := (![1, 0, 0], ![0, 1, 5], ![1, 0, 0])

/-- `ex5_A` is an almost copositive matrix (`homotopy.tex:826`). -/
theorem ex5_isAlmostCopositive : ex5_A.IsAlmostCopositive := by
  rw [Matrix.isAlmostCopositive_iff]
  refine ⟨?_, ?_⟩
  · intro s hne y _
    rw [submatrix_quadForm_eq_extend]
    let x : Fin 3 → ℝ := fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
    change 0 ≤ x ⬝ᵥ (ex5_A *ᵥ x)
    have hquad : x ⬝ᵥ (ex5_A *ᵥ x) =
        x 0 ^ 2 - 2 * x 0 * x 1 + x 1 ^ 2 - 2 * x 1 * x 2 + x 2 ^ 2 - 2 * x 2 * x 0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, ex5_A]
      ring
    rcases finset_fin_three_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [x, dotProduct]
    · have hx1 : x 1 = 0 := by simp [x]
      have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx1, hx2]; nlinarith [sq_nonneg (x 0)]
    · have hx0 : x 0 = 0 := by simp [x]
      have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx0, hx2]; nlinarith [sq_nonneg (x 1)]
    · have hx0 : x 0 = 0 := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      rw [hquad, hx0, hx1]; nlinarith [sq_nonneg (x 2)]
    · have hx2 : x 2 = 0 := by simp [x]
      rw [hquad, hx2]; nlinarith [sq_nonneg (x 0 - x 1)]
    · have hx1 : x 1 = 0 := by simp [x]
      rw [hquad, hx1]; nlinarith [sq_nonneg (x 2 - x 0)]
    · have hx0 : x 0 = 0 := by simp [x]
      rw [hquad, hx0]; nlinarith [sq_nonneg (x 1 - x 2)]
    · exact absurd rfl hne
  · intro hcop
    have hneg := hcop ![1, 1, 1] fun i ↦ by fin_cases i <;> norm_num
    simp [dotProduct, mulVec, Fin.sum_univ_three, ex5_A] at hneg
    linarith

/-- `ex5_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex5_y0_mem : ex5_y0 ∈ extendedFeasibleSet ex5_A ex5_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex5_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex5_A, ex5_q, ex5_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex5_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex5_y0])

/-- `ex5_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex5_ybar_mem : ex5_ybar ∈ clExtendedFeasibleSet ex5_A ex5_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex5_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex5_A, ex5_q, ex5_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex5_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex5_ybar])

/-- `ex5_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex5_limiting : limitingSystem ex5_A ex5_q ex5_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex5_A, ex5_q, ex5_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex5_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex5_A, ex5_q, ex5_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)

/-- `ex5_ybar.1` solves `LCP(ex5_q, ex5_A)`. -/
theorem ex5_sol : IsLCPSol ex5_A ex5_q ex5_ybar.1 :=
  isLCPSol_of_cl_mem ex5_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_three, ex5_A, ex5_q, ex5_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num

end Example45

/-! ### Example 4.7 (``, `n = 4`, Q-matrix and almost N̄-matrix) -/

section Example46

/-- Matrix `A` in Example 4.7 (`homotopy.tex:853-858`). -/
def ex6_A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, -1; 1, 0, -1, 0]

/-- Vector `q` in Example 4.7 (`homotopy.tex:858-863`). -/
def ex6_q : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.7 (`homotopy.tex:863-878`). -/
def ex6_y0 : ExtPoint 4 := (![4, 4, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1])

/-- Limiting point `ȳ` at `λ = 0` in Example 4.7 (`homotopy.tex:878-883`). -/
def ex6_ybar : ExtPoint 4 := (![1, 0, 2, 0], ![0, 2, 0, 0], ![1, 0, 2, 0])

private lemma ex6_isLCPSol_of_coords {q' : Fin 4 → ℝ} {x0 x1 x2 x3 : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hw0 : 0 ≤ -x0 + x1 + x2 + x3 + q' 0) (hw1 : 0 ≤ x0 + q' 1)
    (hw2 : 0 ≤ x0 - x3 + q' 2) (hw3 : 0 ≤ x0 - x2 + q' 3)
    (hc0 : x0 * (-x0 + x1 + x2 + x3 + q' 0) = 0) (hc1 : x1 * (x0 + q' 1) = 0)
    (hc2 : x2 * (x0 - x3 + q' 2) = 0) (hc3 : x3 * (x0 - x2 + q' 3) = 0) :
    Complementarity.IsLCPSolution ex6_A q' ![x0, x1, x2, x3] := by
  refine Complementarity.isLCPSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i
    fin_cases i <;> simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four, ex6_A] <;>
      norm_num <;> linarith
  · intro i
    fin_cases i <;> simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four, ex6_A]
      <;> norm_num
    · exact mul_eq_zero.mp hc0
    · exact mul_eq_zero.mp hc1
    · exact mul_eq_zero.mp hc2
    · exact mul_eq_zero.mp hc3

/-- `ex6_A` is a Q-matrix (`homotopy.tex:863`): `LCP(q', ex6_A)` is solvable for every
`q' : Fin 4 → ℝ`. -/
theorem ex6_isQMatrix : ex6_A.IsQMatrix := by
  rw [Matrix.isQMatrix_iff]
  intro q'
  by_cases hnonneg : 0 ≤ q' 1 ∧ 0 ≤ q' 2 ∧ 0 ≤ q' 3
  · rcases hnonneg with ⟨hq1, hq2, hq3⟩
    by_cases hsum : 0 ≤ q' 0 + q' 2 + q' 3
    · exact ⟨![0, 0, q' 3, q' 2], ex6_isLCPSol_of_coords le_rfl le_rfl hq3 hq2
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by ring) (by ring) (by ring) (by ring)⟩
    · exact ⟨![-(q' 0 + q' 2 + q' 3), 0, -(q' 0 + q' 2), -(q' 0 + q' 3)],
        ex6_isLCPSol_of_coords (by linarith) le_rfl (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
          (by ring) (by ring) (by ring) (by ring)⟩
  · by_cases h1min : q' 1 ≤ q' 2 ∧ q' 1 ≤ q' 3
    · have hq1 : q' 1 < 0 := by
        by_contra h1; exact hnonneg ⟨not_lt.mp h1, by linarith, by linarith⟩
      by_cases h01 : 0 < q' 0 + q' 1
      · exact ⟨![q' 0, 0, 0, 0], ex6_isLCPSol_of_coords (by linarith) le_rfl le_rfl le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith)
          (by ring) (by ring) (by ring) (by ring)⟩
      · exact ⟨![-q' 1, -q' 0 - q' 1, 0, 0],
          ex6_isLCPSol_of_coords (by linarith) (by linarith) le_rfl le_rfl
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by ring) (by ring) (by ring) (by ring)⟩
    · by_cases h23 : q' 2 ≤ q' 3
      · have hq21 : q' 2 < q' 1 := by
          by_contra h; exact h1min ⟨not_lt.mp h, le_trans (not_lt.mp h) h23⟩
        have hq2 : q' 2 < 0 := by
          by_contra h2; exact hnonneg ⟨by linarith, not_lt.mp h2, by linarith⟩
        by_cases h02 : 0 < q' 0 + q' 2
        · exact ⟨![q' 0, 0, 0, 0], ex6_isLCPSol_of_coords (by linarith) le_rfl le_rfl le_rfl
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by ring) (by ring) (by ring) (by ring)⟩
        · by_cases h03 : 0 ≤ q' 0 + q' 3
          · exact ⟨![-q' 2, 0, -q' 0 - q' 2, 0],
              ex6_isLCPSol_of_coords (by linarith) le_rfl (by linarith) le_rfl
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by ring) (by ring) (by ring) (by ring)⟩
          · exact ⟨![-(q' 0 + q' 2 + q' 3), 0, -(q' 0 + q' 2), -(q' 0 + q' 3)],
              ex6_isLCPSol_of_coords (by linarith) le_rfl (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by ring) (by ring) (by ring) (by ring)⟩
      · have hq32 : q' 3 < q' 2 := not_le.mp h23
        have hq31 : q' 3 < q' 1 := by
          by_contra h; exact h1min ⟨le_trans (not_lt.mp h) (le_of_lt hq32), not_lt.mp h⟩
        have hq3 : q' 3 < 0 := by
          by_contra h3; exact hnonneg ⟨by linarith, by linarith, not_lt.mp h3⟩
        by_cases h03 : 0 < q' 0 + q' 3
        · exact ⟨![q' 0, 0, 0, 0], ex6_isLCPSol_of_coords (by linarith) le_rfl le_rfl le_rfl
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by ring) (by ring) (by ring) (by ring)⟩
        · by_cases h02 : 0 ≤ q' 0 + q' 2
          · exact ⟨![-q' 3, 0, 0, -q' 0 - q' 3],
              ex6_isLCPSol_of_coords (by linarith) le_rfl le_rfl (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by ring) (by ring) (by ring) (by ring)⟩
          · exact ⟨![-(q' 0 + q' 2 + q' 3), 0, -(q' 0 + q' 2), -(q' 0 + q' 3)],
              ex6_isLCPSol_of_coords (by linarith) le_rfl (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by ring) (by ring) (by ring) (by ring)⟩

/-- Consequently, `ex6_A` is a Q₀-matrix. -/
theorem ex6_isQ0Matrix : ex6_A.IsQ0Matrix :=
  ex6_isQMatrix.isQ0Matrix

private def ex6_eps (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k : ℝ) + 2)

private lemma ex6_eps_pos (k : ℕ) : 0 < ex6_eps k := by
  unfold ex6_eps
  positivity

private lemma ex6_one_sub_eps_pos (k : ℕ) : 0 < 1 - ex6_eps k := by
  have hk : (1 : ℝ) < (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [sub_pos, ex6_eps, div_lt_one (by linarith)]
  exact hk

private def ex6_B (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 1, 1, 1; 1, -ex6_eps k ^ 3, -ex6_eps k, -ex6_eps k;
    1, -ex6_eps k, -ex6_eps k ^ 2, -1; 1, -ex6_eps k, -1, -ex6_eps k ^ 2]

private lemma ex6_eps_tendsto : Filter.Tendsto ex6_eps Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
  refine h2.congr fun k ↦ ?_
  simp only [Function.comp_apply, ex6_eps, Nat.cast_add, Nat.cast_one]
  ring

private lemma ex6_B_val (k : ℕ) (i j : Fin 4) :
    ex6_B k i j = match i, j with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => -ex6_eps k ^ 3 | 1, 2 => -ex6_eps k | 1, 3 => -ex6_eps k
      | 2, 0 => 1 | 2, 1 => -ex6_eps k | 2, 2 => -ex6_eps k ^ 2 | 2, 3 => -1
      | 3, 0 => 1 | 3, 1 => -ex6_eps k | 3, 2 => -1 | 3, 3 => -ex6_eps k ^ 2 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ex6_A_val (i j : Fin 4) :
    ex6_A i j = match i, j with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => -1
      | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => -1 | 3, 3 => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ex6_B_tendsto (i j : Fin 4) :
    Filter.Tendsto (fun k ↦ ex6_B k i j) Filter.atTop (nhds (ex6_A i j)) := by
  have h1 : Filter.Tendsto (fun k ↦ -ex6_eps k) Filter.atTop (nhds 0) := by
    simpa using ex6_eps_tendsto.neg
  have h2 : Filter.Tendsto (fun k ↦ -ex6_eps k ^ 2) Filter.atTop (nhds 0) := by
    simpa using (ex6_eps_tendsto.pow 2).neg
  have h3 : Filter.Tendsto (fun k ↦ -ex6_eps k ^ 3) Filter.atTop (nhds 0) := by
    simpa using (ex6_eps_tendsto.pow 3).neg
  rw [ex6_A_val i j]
  simp_rw [ex6_B_val]
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals
    first
    | exact tendsto_const_nhds
    | exact h1
    | exact h2
    | exact h3

private lemma finset_fin_four_proper_cases (s : Finset (Fin 4)) (hs : s.Nonempty)
    (hne : s ≠ Finset.univ) :
    s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨
      s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {1, 3} ∨ s = {2, 3} ∨
      s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3} := by
  revert hs hne
  fin_cases s <;> decide

private lemma det_submatrix_triple (M : Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) :
    (M.submatrix ![a, b, c] ![a, b, c]).det =
      M a a * (M b b * M c c - M b c * M c b) -
      M a b * (M b a * M c c - M b c * M c a) +
      M a c * (M b a * M c b - M b b * M c a) := by
  have h : (M.submatrix ![a, b, c] ![a, b, c]).det =
      M a a * M b b * M c c - M a a * M b c * M c b -
      M a b * M b a * M c c + M a b * M b c * M c a +
      M a c * M b a * M c b - M a c * M b b * M c a :=
    det_fin_three _
  rw [h]
  ring

private lemma lt_zero_of_neg_eq {a p : ℝ} (hp : 0 < p) (h : p = -a) : a < 0 := by
  linarith

private lemma ex6_B_principalMinor_neg (k : ℕ) {u : Finset (Fin 4)} (hu : u.Nonempty)
    (hne : u ≠ Finset.univ) : (ex6_B k).principalMinor u < 0 := by
  have hpos : 0 < ex6_eps k := ex6_eps_pos k
  have hsub : 0 < 1 - ex6_eps k := ex6_one_sub_eps_pos k
  rcases finset_fin_four_proper_cases u hu hne with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [principalMinor_singleton, ex6_B_val]
    norm_num
  · rw [principalMinor_singleton]
    exact lt_zero_of_neg_eq (p := ex6_eps k ^ 3)
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_singleton]
    exact lt_zero_of_neg_eq (p := ex6_eps k ^ 2)
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_singleton]
    exact lt_zero_of_neg_eq (p := ex6_eps k ^ 2)
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 0 1 (by decide)]
    exact lt_zero_of_neg_eq (p := (1 - ex6_eps k) * (ex6_eps k ^ 2 + ex6_eps k + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 0 2 (by decide)]
    exact lt_zero_of_neg_eq (p := (1 - ex6_eps k) * (ex6_eps k + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 0 3 (by decide)]
    exact lt_zero_of_neg_eq (p := (1 - ex6_eps k) * (ex6_eps k + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 1 2 (by decide)]
    exact lt_zero_of_neg_eq
      (p := ex6_eps k ^ 2 * (1 - ex6_eps k) * (ex6_eps k ^ 2 + ex6_eps k + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 1 3 (by decide)]
    exact lt_zero_of_neg_eq
      (p := ex6_eps k ^ 2 * (1 - ex6_eps k) * (ex6_eps k ^ 2 + ex6_eps k + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_pair (ex6_B k) 2 3 (by decide)]
    exact lt_zero_of_neg_eq (p := (1 - ex6_eps k) * (ex6_eps k + 1) * (ex6_eps k ^ 2 + 1))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_triple (ex6_B k) 0 1 2 (by decide) (by decide) (by decide),
      det_submatrix_triple]
    exact lt_zero_of_neg_eq
      (p := ex6_eps k * (1 - ex6_eps k) ^ 2 * (ex6_eps k ^ 2 + 2 * ex6_eps k + 2))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_triple (ex6_B k) 0 1 3 (by decide) (by decide) (by decide),
      det_submatrix_triple]
    exact lt_zero_of_neg_eq
      (p := ex6_eps k * (1 - ex6_eps k) ^ 2 * (ex6_eps k ^ 2 + 2 * ex6_eps k + 2))
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_triple (ex6_B k) 0 2 3 (by decide) (by decide) (by decide),
      det_submatrix_triple]
    exact lt_zero_of_neg_eq (p := (1 - ex6_eps k) ^ 2 * (ex6_eps k + 1) ^ 2)
      (by positivity) (by simp only [ex6_B_val]; ring)
  · rw [principalMinor_triple (ex6_B k) 1 2 3 (by decide) (by decide) (by decide),
      det_submatrix_triple]
    exact lt_zero_of_neg_eq
      (p := ex6_eps k ^ 2 * (1 - ex6_eps k) ^ 2 * (ex6_eps k + 1) *
        (ex6_eps k ^ 2 + ex6_eps k + 2))
      (by positivity) (by simp only [ex6_B_val]; ring)

/-- `ex6_A` is an almost `N̄`-matrix (``, `homotopy.tex:863`): every proper
nonempty principal submatrix lies in `IsNBarMatrix` via the uniform `N`-matrix perturbation
`ex6_B k` with `ε(k) = 1 / (k + 2)`, and `ex6_A.det = 1 > 0`. -/
theorem ex6_isAlmostNBarMatrix : IsAlmostNBarMatrix ex6_A := by
  rw [isAlmostNBarMatrix_iff]
  refine ⟨fun s hs hne ↦ ?_, ?_⟩
  · rw [isNBarMatrix_iff_entrywise_seq]
    let emb : {i // i ∈ s} ↪ Fin 4 := ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨fun k ↦ (ex6_B k).submatrix emb emb, fun k ↦ ?_, fun a b ↦ ex6_B_tendsto a.1 b.1⟩
    rw [Matrix.isNMatrix_iff]
    intro t ht
    rw [principalMinor_submatrix]
    refine ex6_B_principalMinor_neg k (Finset.Nonempty.map ht) fun huniv ↦ hne ?_
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx : x ∈ t.map emb := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact a.2
  · have hdet : ex6_A.det = 1 := by
      rw [det_fin_four]
      simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove, ex6_A]
    linarith

/-- `ex6_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex6_y0_mem : ex6_y0 ∈ extendedFeasibleSet ex6_A ex6_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex6_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex6_A, ex6_q, ex6_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex6_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex6_y0])

/-- `ex6_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex6_ybar_mem : ex6_ybar ∈ clExtendedFeasibleSet ex6_A ex6_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex6_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex6_A, ex6_q, ex6_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex6_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex6_ybar])

/-- `ex6_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex6_limiting : limitingSystem ex6_A ex6_q ex6_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex6_A, ex6_q, ex6_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex6_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex6_A, ex6_q, ex6_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)

/-- `ex6_ybar.1` solves `LCP(ex6_q, ex6_A)`. -/
theorem ex6_sol : IsLCPSol ex6_A ex6_q ex6_ybar.1 :=
  isLCPSol_of_cl_mem ex6_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_four, ex6_A, ex6_q, ex6_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num

end Example46

/-! ### Example 4.9 (``, `n = 5`, N₀-matrix of exact order `2`) -/

section Example47

/-- Matrix `A` in Example 4.9 (`homotopy.tex:928-934`). -/
def ex7_A : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 1, 2; 0, 0, -1, -1, 2; 0, -1, 0, -1, 1; 1, -1, -1, 0, 0; 2, 1, 0, 0, 0]

/-- Vector `q` in Example 4.9 (`homotopy.tex:934-940`). -/
def ex7_q : Fin 5 → ℝ := ![-2, -1, 7, 2, -1]

/-- Strictly feasible starting point `y⁽⁰⁾` in Example 4.9 (`homotopy.tex:940-958`). -/
def ex7_y0 : ExtPoint 5 := (![3, 1, 1, 1, 3], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1])

/-- Limiting point `ȳ` at `λ = 0` in Example 4.9 (`homotopy.tex:958-964`). -/
def ex7_ybar : ExtPoint 5 := (![1 / 2, 0, 0, 0, 1], ![0, 1, 8, 5 / 2, 0], ![1 / 2, 0, 0, 0, 1])

/-- `ex7_A` has determinant `17`. -/
theorem ex7_det_eq : ex7_A.det = 17 := by
  rw [det_fin_five]
  simp [Fin.sum_univ_five, Fin.sum_univ_four, det_fin_four, det_fin_three, Fin.succAbove, ex7_A]
  norm_num

private lemma ex7_principalMinor_nonpos_of_card_le_three {s : Finset (Fin 5)} (hs : s.Nonempty)
    (hscard : s.card ≤ 3) : ex7_A.principalMinor s ≤ 0 := by
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
  interval_cases hcard : s.card
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [principalMinor_singleton]
    fin_cases i <;> norm_num [ex7_A]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [principalMinor_pair ex7_A a b hab]
    fin_cases a <;> fin_cases b <;> norm_num [ex7_A]
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [principalMinor_triple ex7_A a b c hab hac hbc, det_fin_three]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [ex7_A]

private def succAboveEmb5 (k : Fin 5) : Fin 4 ↪ Fin 5 :=
  ⟨k.succAbove, fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert k h <;> decide⟩

private lemma map_succAbove_univ (k : Fin 5) :
    (Finset.univ : Finset (Fin 4)).map (succAboveEmb5 k) = Finset.univ.erase k := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ Fin.succAbove_ne k j, trivial⟩,
    fun ⟨hxk, _⟩ ↦ Fin.exists_succAbove_eq hxk⟩

private lemma ex7_principalMinor_erase_pos (k : Fin 5) :
    0 < ex7_A.principalMinor (Finset.univ.erase k) := by
  rw [← map_succAbove_univ k,
    ← principalMinor_submatrix ex7_A (succAboveEmb5 k) Finset.univ,
    principalMinor_univ, det_fin_four]
  fin_cases k <;>
    simp [Fin.sum_univ_four, det_fin_three, succAboveEmb5, Fin.succAbove, ex7_A] <;>
    norm_num

/-- `ex7_A` is an N₀-matrix of exact order `2` (`homotopy.tex:940`). -/
theorem ex7_isN0ExactOrder2 : ex7_A.IsN0MatrixOfExactOrder 2 := by
  rw [Matrix.isN0MatrixOfExactOrder_iff]
  simp_rw [Matrix.isN0Matrix_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro s hscard t ht
    let emb : {i // i ∈ s} ↪ Fin 5 := ⟨Subtype.val, Subtype.val_injective⟩
    change (ex7_A.submatrix emb emb).principalMinor t ≤ 0
    rw [principalMinor_submatrix ex7_A emb t]
    refine ex7_principalMinor_nonpos_of_card_le_three (Finset.Nonempty.map ht) ?_
    rw [Finset.card_map]
    calc t.card ≤ (Finset.univ : Finset {i // i ∈ s}).card :=
          Finset.card_le_card (Finset.subset_univ t)
      _ = s.card := Fintype.card_coe s
      _ ≤ 3 := by simpa using hscard.le
  · intro s hscard
    have hgt : 3 < s.card := by simpa using hscard
    have hle : s.card ≤ 5 := Finset.card_le_univ s
    interval_cases hcard : s.card
    · have hcompl : (Finset.univ \ s).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ s),
          Finset.card_univ, Fintype.card_fin, hcard]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
      have hs_eq : s = Finset.univ.erase k := by
        ext x
        have hx : x ∈ Finset.univ \ s ↔ x = k := by rw [hk, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        tauto
      rw [hs_eq]
      exact ex7_principalMinor_erase_pos k
    · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
      rw [huniv, principalMinor_univ, ex7_det_eq]
      norm_num

/-- `ex7_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex7_y0_mem : ex7_y0 ∈ extendedFeasibleSet ex7_A ex7_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex7_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex7_A, ex7_q, ex7_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex7_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex7_y0])

/-- `ex7_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex7_ybar_mem : ex7_ybar ∈ clExtendedFeasibleSet ex7_A ex7_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex7_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex7_A, ex7_q, ex7_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex7_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex7_ybar])

/-- `ex7_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex7_limiting : limitingSystem ex7_A ex7_q ex7_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex7_A, ex7_q, ex7_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex7_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex7_A, ex7_q, ex7_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)

/-- `ex7_ybar.1` solves `LCP(ex7_q, ex7_A)`. -/
theorem ex7_sol : IsLCPSol ex7_A ex7_q ex7_ybar.1 :=
  isLCPSol_of_cl_mem ex7_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_five, ex7_A, ex7_q, ex7_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four] <;>
      norm_num

end Example47

end

end Papers.arxiv_2108_06497
