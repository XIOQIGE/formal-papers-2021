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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Additional Numerical Examples (`v2`) for the KKT-Based LCP Homotopy

This module formalizes the three additional numerical examples added in `v2` of Section 4 of
Dutta, Das, and Jana (`arXiv:2108.06497v2`, `homotopy.tex:754-780, 885-917, 974-1014`):

1. **Example `` (`homotopy.tex:754-780`, `n = 3`, `E₀^s`-matrix)**:
   `ex_matx1_A` is an `E₀^s`-matrix (`ex_matx1_isE0sMatrix`), `ex_matx1_y0 ∈ ℱ₁`
   (`ex_matx1_y0_mem`), `ex_matx1_ybar ∈ ℱ̄₁` (`ex_matx1_ybar_mem`), `limitingSystem` holds
   (`ex_matx1_limiting`), and `ex_matx1_ybar.1` solves `LCP(ex_matx1_q, ex_matx1_A)`
   (`ex_matx1_sol`).
2. **Example `` (`homotopy.tex:885-917`, `n = 4`, almost `N₀`-matrix, not `Q`)**:
   `ex_maat4_A` has determinant `8` (`ex_maat4_det_eq`), is an almost `N₀`-matrix
   (`ex_maat4_isAlmostN0Matrix`), is not a `Q`-matrix (`ex_maat4_not_isQMatrix`), and satisfies
   `ex_maat4_y0 ∈ ℱ₁`, `ex_maat4_ybar ∈ ℱ̄₁`, `limitingSystem`, and `IsLCPSol`.
3. **Example `` (`homotopy.tex:974-1014`, `n = 5`, `N̄`-matrix of exact order `2`)**:
   `ex_mtx5_A` has determinant `74460` (`ex_mtx5_det_eq`) and is an `N̄`-matrix of exact order `2`
   (`ex_mtx5_isNBarExactOrder2`) via a uniform `5 × 5` `N`-matrix perturbation sequence; the
   printed decimal approximation `ex_mtx5_x_approx` fails exact complementarity
   (`ex_mtx5_approx_not_sol`), whereas the exact rational point `ex_mtx5_ybar_exact` satisfies
   `ex_mtx5_ybar_mem`, `ex_mtx5_limiting`, and `ex_mtx5_sol`.

## Main declarations

- `Papers.arxiv_2108_06497.ex_matx1_A`, `Papers.arxiv_2108_06497.ex_matx1_q`,
  `Papers.arxiv_2108_06497.ex_matx1_y0`, `Papers.arxiv_2108_06497.ex_matx1_ybar`,
  `Papers.arxiv_2108_06497.ex_matx1_isE0sMatrix`, `Papers.arxiv_2108_06497.ex_matx1_y0_mem`,
  `Papers.arxiv_2108_06497.ex_matx1_ybar_mem`, `Papers.arxiv_2108_06497.ex_matx1_limiting`,
  `Papers.arxiv_2108_06497.ex_matx1_sol`.
- `Papers.arxiv_2108_06497.ex_maat4_A`, `Papers.arxiv_2108_06497.ex_maat4_q`,
  `Papers.arxiv_2108_06497.ex_maat4_y0`, `Papers.arxiv_2108_06497.ex_maat4_ybar`,
  `Papers.arxiv_2108_06497.ex_maat4_det_eq`,
  `Papers.arxiv_2108_06497.ex_maat4_isAlmostN0Matrix`,
  `Papers.arxiv_2108_06497.ex_maat4_not_isQMatrix`, `Papers.arxiv_2108_06497.ex_maat4_y0_mem`,
  `Papers.arxiv_2108_06497.ex_maat4_ybar_mem`, `Papers.arxiv_2108_06497.ex_maat4_limiting`,
  `Papers.arxiv_2108_06497.ex_maat4_sol`.
- `Papers.arxiv_2108_06497.ex_mtx5_A`, `Papers.arxiv_2108_06497.ex_mtx5_q`,
  `Papers.arxiv_2108_06497.ex_mtx5_y0`, `Papers.arxiv_2108_06497.ex_mtx5_x_approx`,
  `Papers.arxiv_2108_06497.ex_mtx5_ybar_exact`, `Papers.arxiv_2108_06497.ex_mtx5_det_eq`,
  `Papers.arxiv_2108_06497.ex_mtx5_isNBarExactOrder2`,
  `Papers.arxiv_2108_06497.ex_mtx5_y0_mem`,
  `Papers.arxiv_2108_06497.ex_mtx5_approx_not_sol`,
  `Papers.arxiv_2108_06497.ex_mtx5_ybar_mem`, `Papers.arxiv_2108_06497.ex_mtx5_limiting`,
  `Papers.arxiv_2108_06497.ex_mtx5_sol`.

## Source correspondence

Read against `homotopy.tex`:

- Example `` (`homotopy.tex:754-780`): `ex_matx1_A`, `ex_matx1_q`, `ex_matx1_y0`,
  `ex_matx1_ybar`, `ex_matx1_isE0sMatrix`, `ex_matx1_y0_mem`, `ex_matx1_ybar_mem`,
  `ex_matx1_limiting`, `ex_matx1_sol`.
- Example `` (`homotopy.tex:885-917`): `ex_maat4_A`, `ex_maat4_q`, `ex_maat4_y0`,
  `ex_maat4_ybar`, `ex_maat4_det_eq`, `ex_maat4_isAlmostN0Matrix`, `ex_maat4_not_isQMatrix`,
  `ex_maat4_y0_mem`, `ex_maat4_ybar_mem`, `ex_maat4_limiting`, `ex_maat4_sol`.
- Example `` (`homotopy.tex:974-1014`): `ex_mtx5_A`, `ex_mtx5_q`, `ex_mtx5_y0`,
  `ex_mtx5_x_approx`, `ex_mtx5_ybar_exact`, `ex_mtx5_det_eq`, `ex_mtx5_isNBarExactOrder2`,
  `ex_mtx5_y0_mem`, `ex_mtx5_approx_not_sol`, `ex_mtx5_ybar_mem`, `ex_mtx5_limiting`,
  `ex_mtx5_sol`.
-/

public section

open Matrix
open scoped Topology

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
    A.principalMinor ({a, b, c} : Finset (Fin n)) =
      (A.submatrix ![a, b, c] ![a, b, c]).det := by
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

private def succAboveEmb4 (k : Fin 4) : Fin 3 ↪ Fin 4 :=
  ⟨k.succAbove, Fin.succAbove_right_injective⟩

private lemma map_succAbove_univ4 (k : Fin 4) :
    (Finset.univ : Finset (Fin 3)).map (succAboveEmb4 k) = Finset.univ.erase k := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ Fin.succAbove_ne k j, trivial⟩,
    fun ⟨hxk, _⟩ ↦ Fin.exists_succAbove_eq hxk⟩

private def succAboveEmb5 (k : Fin 5) : Fin 4 ↪ Fin 5 :=
  ⟨k.succAbove, Fin.succAbove_right_injective⟩

private lemma map_succAbove_univ5 (k : Fin 5) :
    (Finset.univ : Finset (Fin 4)).map (succAboveEmb5 k) = Finset.univ.erase k := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ Fin.succAbove_ne k j, trivial⟩,
    fun ⟨hxk, _⟩ ↦ Fin.exists_succAbove_eq hxk⟩

end Helpers

/-! ### Example `` (`n = 3`, `E₀^s`-matrix) -/

section ExampleMatx1

/-- Matrix `A` in the `3 × 3` `E₀^s`-matrix example. -/
def ex_matx1_A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 2, 0, 1; -4, -5, 0]

/-- Vector `q` in the `3 × 3` `E₀^s`-matrix example. -/
def ex_matx1_q : Fin 3 → ℝ := ![-4, -7, 10]

/-- Strictly feasible starting point `y⁽⁰⁾` in the `3 × 3` `E₀^s`-matrix example. -/
def ex_matx1_y0 : ExtPoint 3 := (![1, 1, 6], ![1, 1, 1], ![1, 1, 1])

/-- Limiting point `ȳ` at `λ = 0` in the `3 × 3` `E₀^s`-matrix example. -/
def ex_matx1_ybar : ExtPoint 3 := (![0, 2, 7], ![5, 0, 0], ![0, 2, 7])

/-- `ex_matx1_A` is an `E₀^s`-matrix. -/
theorem ex_matx1_isE0sMatrix : IsE0sMatrix ex_matx1_A := by
  rw [isE0sMatrix_iff]
  intro x _ hAx hx i
  have hAx2 : 0 ≤ (ex_matx1_A *ᵥ x) 2 := hAx 2
  simp [dotProduct, Fin.sum_univ_three, ex_matx1_A] at hAx2
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hx0_zero : x 0 = 0 := by linarith
  have hx1_zero : x 1 = 0 := by linarith
  fin_cases i <;>
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three, ex_matx1_A,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
    linarith

/-- `ex_matx1_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex_matx1_y0_mem : ex_matx1_y0 ∈ extendedFeasibleSet ex_matx1_A ex_matx1_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex_matx1_A, ex_matx1_q, ex_matx1_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_y0])

/-- `ex_matx1_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex_matx1_ybar_mem : ex_matx1_ybar ∈ clExtendedFeasibleSet ex_matx1_A ex_matx1_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex_matx1_A, ex_matx1_q, ex_matx1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_ybar])

/-- `ex_matx1_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex_matx1_limiting : limitingSystem ex_matx1_A ex_matx1_q ex_matx1_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex_matx1_A, ex_matx1_q, ex_matx1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_matx1_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_three, ex_matx1_A, ex_matx1_q, ex_matx1_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        norm_num)

/-- `ex_matx1_ybar.1` solves `LCP(ex_matx1_q, ex_matx1_A)`. -/
theorem ex_matx1_sol : IsLCPSol ex_matx1_A ex_matx1_q ex_matx1_ybar.1 :=
  isLCPSol_of_cl_mem ex_matx1_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_three, ex_matx1_A, ex_matx1_q, ex_matx1_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num

end ExampleMatx1

/-! ### Example `` (`n = 4`, almost `N₀`-matrix, not `Q`-matrix) -/

section ExampleMaat4

/-- Matrix `A` in the `4 × 4` almost `N₀`-matrix (non-`Q`) example. -/
def ex_maat4_A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2, -2, -2, 2; -2, -1, -3, 3; -2, -3, -1, 3; 2, 3, 3, 0]

/-- Vector `q` in the `4 × 4` almost `N₀`-matrix example. -/
def ex_maat4_q : Fin 4 → ℝ := ![-1001, -500, -500, -500]

/-- Strictly feasible starting point `y⁽⁰⁾` in the `4 × 4` almost `N₀`-matrix example. -/
def ex_maat4_y0 : ExtPoint 4 := (![100, 100, 200, 1000], ![1, 1, 1, 1], ![1, 1, 1, 1])

/-- Limiting point `ȳ` at `λ = 0` in the `4 × 4` almost `N₀`-matrix example. -/
def ex_maat4_ybar : ExtPoint 4 :=
  (![250, 0, 0, 1501 / 2], ![0, 2503 / 2, 2503 / 2, 0], ![250, 0, 0, 1501 / 2])

/-- `ex_maat4_A` has determinant `8`. -/
theorem ex_maat4_det_eq : ex_maat4_A.det = 8 := by
  rw [det_fin_four]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove, ex_maat4_A]
  norm_num

private lemma ex_maat4_principalMinor_erase_nonpos (k : Fin 4) :
    ex_maat4_A.principalMinor (Finset.univ.erase k) ≤ 0 := by
  rw [← map_succAbove_univ4 k,
    ← principalMinor_submatrix ex_maat4_A (succAboveEmb4 k) Finset.univ,
    principalMinor_univ, det_fin_three]
  fin_cases k <;> simp [succAboveEmb4, Fin.succAbove, ex_maat4_A] <;> norm_num

/-- `ex_maat4_A` is an almost `N₀`-matrix: every proper nonempty principal minor is nonpositive
and `det(ex_maat4_A) = 8 > 0`. -/
theorem ex_maat4_isAlmostN0Matrix : IsAlmostN0Matrix ex_maat4_A := by
  rw [isAlmostN0Matrix_iff]
  refine ⟨fun s hs hne ↦ ?_, by linarith [ex_maat4_det_eq]⟩
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
  have hlt : s.card < 4 := by
    have hssub : s ⊂ Finset.univ := ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hne⟩
    simpa using Finset.card_lt_card hssub
  interval_cases hcard : s.card
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [principalMinor_singleton]
    fin_cases a <;> norm_num [ex_maat4_A]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [principalMinor_pair ex_maat4_A a b hab]
    fin_cases a <;> fin_cases b <;> norm_num [ex_maat4_A]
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
    exact ex_maat4_principalMinor_erase_nonpos k

/-- `ex_maat4_A` is not a `Q`-matrix, as witnessed by `q' = ![-1, -1, -1, 1]`. -/
theorem ex_maat4_not_isQMatrix : ¬ ex_maat4_A.IsQMatrix := by
  intro hQ
  let q' : Fin 4 → ℝ := ![-1, -1, -1, 1]
  obtain ⟨x, hx⟩ := hQ q'
  rw [Complementarity.isLCPSolution_iff] at hx
  rcases hx with ⟨hx_nn, hw_nn, hcomp⟩
  have hx0 : 0 ≤ x 0 := hx_nn 0
  have hx1 : 0 ≤ x 1 := hx_nn 1
  have hx2 : 0 ≤ x 2 := hx_nn 2
  have hw3 : 0 < (ex_maat4_A *ᵥ x + q') 3 := by
    simp [dotProduct, Fin.sum_univ_four, ex_maat4_A, q']
    linarith
  have hx3 : x 3 = 0 := (mul_eq_zero.mp (hcomp 3)).resolve_right hw3.ne'
  have hw0 : 0 ≤ (ex_maat4_A *ᵥ x + q') 0 := hw_nn 0
  simp [dotProduct, Fin.sum_univ_four, ex_maat4_A, q', hx3] at hw0
  linarith

/-- `ex_maat4_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex_maat4_y0_mem : ex_maat4_y0 ∈ extendedFeasibleSet ex_maat4_A ex_maat4_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex_maat4_A, ex_maat4_q, ex_maat4_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_y0])

/-- `ex_maat4_ybar` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex_maat4_ybar_mem : ex_maat4_ybar ∈ clExtendedFeasibleSet ex_maat4_A ex_maat4_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex_maat4_A, ex_maat4_q, ex_maat4_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_ybar])
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_ybar])

/-- `ex_maat4_ybar` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex_maat4_limiting : limitingSystem ex_maat4_A ex_maat4_q ex_maat4_ybar :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex_maat4_A, ex_maat4_q, ex_maat4_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_maat4_ybar])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_four, ex_maat4_A, ex_maat4_q, ex_maat4_ybar, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
        norm_num)

/-- `ex_maat4_ybar.1` solves `LCP(ex_maat4_q, ex_maat4_A)`. -/
theorem ex_maat4_sol : IsLCPSol ex_maat4_A ex_maat4_q ex_maat4_ybar.1 :=
  isLCPSol_of_cl_mem ex_maat4_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_four, ex_maat4_A, ex_maat4_q, ex_maat4_ybar, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num

end ExampleMaat4

/-! ### Example `` (`n = 5`, `N̄`-matrix of exact order `2`) -/

section ExampleMtx5

/-- Matrix `A` in the `5 × 5` `N̄`-matrix of exact order `2` example. -/
def ex_mtx5_A : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -90, -80, -70, 0;
     -90, -2, -2, -2, 2;
     -70, -2, -1, -3, 3;
     -50, -2, -3, -4 / 5, 3;
     0, 2, 3, 3, 0]

/-- Vector `q` in the `5 × 5` `N̄`-matrix of exact order `2` example. -/
def ex_mtx5_q : Fin 5 → ℝ := ![400, 50, 30, 20, -10]

/-- Strictly feasible starting point `y⁽⁰⁾` in the `5 × 5` `N̄`-matrix of exact order `2`
example. -/
def ex_mtx5_y0 : ExtPoint 5 :=
  (![1 / 10, 1 / 10, 1 / 10, 5, 100], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1])

/-- Rounded decimal vector printed as the limiting iterate in the `5 × 5` `N̄`-matrix of exact
order `2` example. -/
def ex_mtx5_x_approx : Fin 5 → ℝ :=
  ![2403846 / 10 ^ 7, 0, 1634615 / 10 ^ 6, 3846154 / 10 ^ 6, 0]

/-- Exact rational limiting point `(x̄, z̄₁, z̄₂)` at `λ = 0` for the `5 × 5` `N̄`-matrix of
exact order `2` example. -/
def ex_mtx5_ybar_exact : ExtPoint 5 :=
  (![25 / 104, 0, 85 / 52, 50 / 13, 0],
   ![0, 905 / 52, 0, 0, 335 / 52],
   ![25 / 104, 0, 85 / 52, 50 / 13, 0])

/-- `ex_mtx5_A` has determinant `74460`. -/
theorem ex_mtx5_det_eq : ex_mtx5_A.det = 74460 := by
  rw [det_fin_five]
  simp [Fin.sum_univ_five, Fin.sum_univ_four, det_fin_four, det_fin_three, Fin.succAbove,
    ex_mtx5_A]
  norm_num

private def mtx5Approx (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-ε ^ 2, -90, -80, -70, ε;
     -90, -2, -2, -2, 2;
     -70, -2, -1, -3, 3;
     -50, -2, -3, -4 / 5, 3;
     ε, 2, 3, 3, -ε ^ 2]

private lemma mtx5Approx_zero : mtx5Approx 0 = ex_mtx5_A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mtx5Approx, ex_mtx5_A]

private lemma continuous_mtx5Approx_apply (i j : Fin 5) :
    Continuous fun ε : ℝ ↦ mtx5Approx ε i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [mtx5Approx, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero] <;>
    fun_prop

private lemma finset_fin_five_card_three (u : Finset (Fin 5)) (hu : u.card = 3) :
    u = {0, 1, 2} ∨ u = {0, 1, 3} ∨ u = {0, 1, 4} ∨ u = {0, 2, 3} ∨ u = {0, 2, 4} ∨
      u = {0, 3, 4} ∨ u = {1, 2, 3} ∨ u = {1, 2, 4} ∨ u = {1, 3, 4} ∨ u = {2, 3, 4} := by
  fin_cases u <;> revert hu <;> decide

private lemma mtx5Approx_principalMinor_card_two_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (a b : Fin 5) (hab : a ≠ b) :
    (mtx5Approx ε).principalMinor ({a, b} : Finset (Fin 5)) < 0 := by
  rw [principalMinor_pair (mtx5Approx ε) a b hab]
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hε4 : ε ^ 4 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
  fin_cases a <;> fin_cases b <;>
    simp only [mtx5Approx, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  all_goals first | exact absurd rfl hab | nlinarith

private lemma mtx5Approx_principalMinor_card_three_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    {u : Finset (Fin 5)} (hu : u.card = 3) :
    (mtx5Approx ε).principalMinor u < 0 := by
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hε4 : ε ^ 4 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
  rcases finset_fin_five_card_three u hu with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [principalMinor_triple _ 0 1 2 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 0 1 3 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 0 1 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 0 2 3 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 0 2 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 0 3 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 1 2 3 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  · rw [principalMinor_triple _ 1 2 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 1 3 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · rw [principalMinor_triple _ 2 3 4 (by decide) (by decide) (by decide), det_fin_three]
    simp only [mtx5Approx, submatrix_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith

private lemma mtx5Approx_principalMinor_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    {u : Finset (Fin 5)} (hu : u.Nonempty) (hucard : u.card ≤ 3) :
    (mtx5Approx ε).principalMinor u < 0 := by
  have hpos : 1 ≤ u.card := Finset.card_pos.mpr hu
  interval_cases hcard : u.card
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [principalMinor_singleton]
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
    fin_cases a <;>
      simp only [mtx5Approx, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    exact mtx5Approx_principalMinor_card_two_neg hε0 hε1 a b hab
  · exact mtx5Approx_principalMinor_card_three_neg hε0 hε1 hcard

private lemma ex_mtx5_principalMinor_erase_pos (k : Fin 5) :
    0 < ex_mtx5_A.principalMinor (Finset.univ.erase k) := by
  rw [← map_succAbove_univ5 k,
    ← principalMinor_submatrix ex_mtx5_A (succAboveEmb5 k) Finset.univ,
    principalMinor_univ, det_fin_four]
  fin_cases k <;>
    simp [Fin.sum_univ_four, det_fin_three, succAboveEmb5, Fin.succAbove, ex_mtx5_A] <;>
    norm_num

/-- `ex_mtx5_A` is an `N̄`-matrix of exact order `2`: every `3 × 3` principal submatrix lies in
the closure of real `N`-matrices (witnessed by a uniform `5 × 5` perturbation with
`ε(k) = 1 / (k + 100)`), while every principal minor of order `4` or `5` is strictly positive. -/
theorem ex_mtx5_isNBarExactOrder2 : IsNBarMatrixOfExactOrder ex_mtx5_A 2 := by
  rw [isNBarMatrixOfExactOrder_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro s hscard
    rw [isNBarMatrix_iff_entrywise_seq]
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 100)
    have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
      have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 100) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hcomp : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 100)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hden
      have heq : ε = fun k : ℕ ↦ ((k : ℝ) + 100)⁻¹ := funext fun k ↦ one_div _
      exact heq ▸ hcomp
    refine ⟨fun k ↦ (mtx5Approx (ε k)).submatrix (Subtype.val : {i // i ∈ s} → Fin 5)
      Subtype.val, fun k ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.isNMatrix_iff]
      intro t ht
      let emb : {i // i ∈ s} ↪ Fin 5 := ⟨Subtype.val, Subtype.val_injective⟩
      change ((mtx5Approx (ε k)).submatrix emb emb).principalMinor t < 0
      rw [principalMinor_submatrix (mtx5Approx (ε k)) emb t]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hε0 : 0 < ε k := by
        dsimp only [ε]
        positivity
      have hε1 : ε k ≤ 1 / 100 := by
        have hk : (100 : ℝ) ≤ (k : ℝ) + 100 := by linarith
        exact one_div_le_one_div_of_le (by norm_num) hk
      refine mtx5Approx_principalMinor_neg hε0 hε1 (Finset.Nonempty.map ht) ?_
      rw [Finset.card_map]
      calc t.card ≤ (Finset.univ : Finset {i // i ∈ s}).card :=
            Finset.card_le_card (Finset.subset_univ t)
        _ = s.card := Fintype.card_coe s
        _ ≤ 3 := by simpa using hscard.le
    · have hcont : Filter.Tendsto (fun k ↦ mtx5Approx (ε k) i.1 j.1) Filter.atTop
          (𝓝 (mtx5Approx 0 i.1 j.1)) :=
        ((continuous_mtx5Approx_apply i.1 j.1).tendsto 0).comp hε_tendsto
      simpa [mtx5Approx_zero] using hcont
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
      exact ex_mtx5_principalMinor_erase_pos k
    · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
      rw [huniv, principalMinor_univ, ex_mtx5_det_eq]
      norm_num

/-- `ex_mtx5_y0` lies in the open extended feasible set `ℱ₁`. -/
theorem ex_mtx5_y0_mem : ex_mtx5_y0 ∈ extendedFeasibleSet ex_mtx5_A ex_mtx5_q :=
  mem_extendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_y0])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex_mtx5_A, ex_mtx5_q, ex_mtx5_y0, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_y0])
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_y0])

/-- The rounded decimal vector `ex_mtx5_x_approx` fails exact LCP complementarity at coordinate
`0`. -/
theorem ex_mtx5_approx_not_sol : ¬ IsLCPSol ex_mtx5_A ex_mtx5_q ex_mtx5_x_approx := by
  refine not_isLCPSol_of_coord_ne_zero (i := 0) ?_ ?_
  · norm_num [ex_mtx5_x_approx]
  · simp [ex_mtx5_A, ex_mtx5_q, ex_mtx5_x_approx]
    norm_num

/-- `ex_mtx5_ybar_exact` lies in the closed extended feasible set `ℱ̄₁`. -/
theorem ex_mtx5_ybar_mem : ex_mtx5_ybar_exact ∈ clExtendedFeasibleSet ex_mtx5_A ex_mtx5_q :=
  mem_clExtendedFeasibleSet_of_coord
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_ybar_exact])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex_mtx5_A, ex_mtx5_q, ex_mtx5_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_ybar_exact])
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_ybar_exact])

/-- `ex_mtx5_ybar_exact` solves the limiting system `H(ȳ, y⁽⁰⁾, 0) = 0`. -/
theorem ex_mtx5_limiting : limitingSystem ex_mtx5_A ex_mtx5_q ex_mtx5_ybar_exact :=
  limitingSystem_of_coord
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex_mtx5_A, ex_mtx5_q, ex_mtx5_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ex_mtx5_ybar_exact])
    (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.sum_univ_five, ex_mtx5_A, ex_mtx5_q, ex_mtx5_ybar_exact, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four] <;>
        norm_num)

/-- The exact rational limit `ex_mtx5_ybar_exact.1` solves `LCP(ex_mtx5_q, ex_mtx5_A)`. -/
theorem ex_mtx5_sol : IsLCPSol ex_mtx5_A ex_mtx5_q ex_mtx5_ybar_exact.1 :=
  isLCPSol_of_cl_mem ex_mtx5_ybar_mem fun i ↦ by
    fin_cases i <;>
      simp only [Fin.sum_univ_five, ex_mtx5_A, ex_mtx5_q, ex_mtx5_ybar_exact, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four] <;>
      norm_num

end ExampleMtx5

end

end Papers.arxiv_2108_06497
