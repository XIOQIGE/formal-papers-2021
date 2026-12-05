module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Casteels, "Scaffoldings of Totally
   Positive Matrices and Line Insertion", arXiv:2109.06369, https://arxiv.org/abs/2109.06369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06369.LScaffolding

import Mathlib.Tactic.Field
import Papers.arxiv_2109_06369.GammaMinors

/-!
# Bordering Totally Positive Matrices (`arXiv:2109.06369v1`)

This module formalizes row bordering in Section 4.1 ("Bordering") of Karel Casteels,
*Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`): top and
bottom row bordering (`borderTopMatrix`, `borderBotMatrix`) and their compatibility with Cauchon's
deleting derivations algorithms (`cauchonOutput_borderTopMatrix`, `lCauchonOutput_borderBotMatrix`),
the forward, converse, and bijective characterization theorems for top bordering via
$\Gamma$-scaffoldings (`\label{BorderingTheorem1}`, Eq. `\ref{BorderingTheoremEquation}`) and for
bottom bordering via $\reflectbox{L}$-scaffoldings (`\label{BorderingTheorem2}`,
Eq. `\ref{BorderingTheoremEquation2}`), and the `3 × 3` top-bordering numerical example.

## Main declarations

* Matrix bordering & Cauchon compatibility: `borderTopMatrix`, `borderTopMatrix_def`,
  `borderTopMatrix_zero`, `borderTopMatrix_succ`, `borderTopMatrix_submatrix_succ`,
  `cauchonOutput_borderTopMatrix`, `borderBotMatrix`, `borderBotMatrix_def`,
  `borderBotMatrix_castSucc`, `borderBotMatrix_last`, `borderBotMatrix_submatrix_castSucc`,
  `lCauchonOutput_borderBotMatrix`.
* Top bordering: `gammaVertStartWeightSum`, `gammaVertStartWeightSum_borderTopMatrix`,
  `gammaVertStartWeightSum_borderTopMatrix_eq_div_det`, `borderingTopEntry`,
  `borderingTopEntry_zero`, `borderingTopEntry_add`, `borderingTopEntry_smul`,
  `gammaScaffoldingMatrix_borderTopMatrix_zero_row`,
  `gammaScaffoldingMatrix_borderTopMatrix_succ`, `borderingTop_of_isTotallyPositive`,
  `isTotallyPositive_borderTopMatrix_of_stronglyPositive`, `borderingTop_bijOn`,
  `isTotallyPositive_borderTopMatrix_iff`, `borderingTop_example`.
* Bottom bordering: `lVertStartWeightSum`, `lVertStartWeightSum_borderBotMatrix`,
  `lVertStartWeightSum_borderBotMatrix_eq_div_det`, `borderingBotEntry`,
  `borderingBotEntry_zero`, `borderingBotEntry_add`, `borderingBotEntry_smul`,
  `lScaffoldingMatrix_borderBotMatrix_last_row`, `lScaffoldingMatrix_borderBotMatrix_castSucc`,
  `borderingBot_of_isTotallyPositive`, `isTotallyPositive_borderBotMatrix_of_stronglyPositive`,
  `borderingBot_bijOn`, `isTotallyPositive_borderBotMatrix_iff`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 4.1:
  - Top bordering & `\label{BorderingTheorem1}`:
    `borderTopMatrix`, `cauchonOutput_borderTopMatrix`, `gammaVertStartWeightSum`,
    `borderingTopEntry`, `borderingTop_of_isTotallyPositive`,
    `isTotallyPositive_borderTopMatrix_of_stronglyPositive`, `borderingTop_bijOn`,
    `isTotallyPositive_borderTopMatrix_iff`.
  - Unlabeled `3 × 3` top-bordering example: `borderingTop_example`.
  - Bottom bordering & `\label{BorderingTheorem2}`:
    `borderBotMatrix`, `lCauchonOutput_borderBotMatrix`, `lVertStartWeightSum`,
    `borderingBotEntry`, `borderingBot_of_isTotallyPositive`,
    `isTotallyPositive_borderBotMatrix_of_stronglyPositive`, `borderingBot_bijOn`,
    `isTotallyPositive_borderBotMatrix_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Top and bottom matrix bordering and Cauchon compatibility -/

section BorderOperations

/-- Border an `m × n` real matrix `X` on the top by prepending a row `x₀ : Fin n → ℝ` at
row index `0`. -/
def borderTopMatrix {m n : ℕ} (x₀ : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.cons x₀ X)

theorem borderTopMatrix_def {m n : ℕ} (x₀ : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    borderTopMatrix x₀ X = Matrix.of (Fin.cons x₀ X) := rfl

@[simp, grind =]
theorem borderTopMatrix_zero {m n : ℕ} (x₀ : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    borderTopMatrix x₀ X 0 j = x₀ j := rfl

@[simp, grind =]
theorem borderTopMatrix_succ {m n : ℕ} (x₀ : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    borderTopMatrix x₀ X i.succ j = X i j := rfl

@[simp, grind =]
theorem borderTopMatrix_submatrix_succ {m n : ℕ} (x₀ : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (borderTopMatrix x₀ X).submatrix Fin.succ id = X := by
  ext i j; rfl

theorem isPositiveMatrix_borderTopMatrix_iff {m n : ℕ} (x₀ : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix (borderTopMatrix x₀ X) ↔ IsStronglyPositive x₀ ∧ IsPositiveMatrix X := by
  refine ⟨fun h ↦ ⟨fun j ↦ h 0 j, fun i j ↦ h i.succ j⟩, fun ⟨hx₀, hX⟩ i j ↦ ?_⟩
  cases i using Fin.cases with
  | zero => exact hx₀ j
  | succ i => exact hX i j

theorem cauchonOutput_borderTopMatrix_submatrix_succ {m n : ℕ} (x₀ : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.cauchonOutput (borderTopMatrix x₀ X)).submatrix Fin.succ id =
      Matrix.cauchonOutput X := by
  rw [cauchonOutput_eq_cauchonAt_pred_mul, Nat.add_sub_cancel,
    Matrix.cauchonAt_submatrix_succ _ le_rfl, borderTopMatrix_submatrix_succ,
    ← Matrix.cauchonOutput_def]

/-- Cauchon's deleting derivations algorithm on a top-bordered matrix leaves row `0` as its new
top output row and agrees with `Matrix.cauchonOutput X` on rows `1, ..., m`. -/
theorem cauchonOutput_borderTopMatrix {m n : ℕ} (x₀ : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.cauchonOutput (borderTopMatrix x₀ X) =
      borderTopMatrix ((Matrix.cauchonOutput (borderTopMatrix x₀ X)) 0)
        (Matrix.cauchonOutput X) := by
  ext i j
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simpa using congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j)
      (cauchonOutput_borderTopMatrix_submatrix_succ x₀ X)

/-- Border an `m × n` real matrix `X` on the bottom by appending a row `x_last : Fin n → ℝ` at
row index `Fin.last m`. -/
def borderBotMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (x_last : Fin n → ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.snoc X x_last)

theorem borderBotMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (x_last : Fin n → ℝ) :
    borderBotMatrix X x_last = Matrix.of (Fin.snoc X x_last) := rfl

@[simp, grind =]
theorem borderBotMatrix_castSucc {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (x_last : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    borderBotMatrix X x_last i.castSucc j = X i j := by
  rw [borderBotMatrix_def, Matrix.of_apply]
  exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℝ) x_last X i) j

@[simp, grind =]
theorem borderBotMatrix_last {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (x_last : Fin n → ℝ)
    (j : Fin n) :
    borderBotMatrix X x_last (Fin.last m) j = x_last j := by
  rw [borderBotMatrix_def, Matrix.of_apply]
  exact congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → ℝ) x_last X) j

@[simp, grind =]
theorem borderBotMatrix_submatrix_castSucc {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (x_last : Fin n → ℝ) :
    (borderBotMatrix X x_last).submatrix Fin.castSucc id = X := by
  ext i j; simp

theorem isPositiveMatrix_borderBotMatrix_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (x_last : Fin n → ℝ) :
    IsPositiveMatrix (borderBotMatrix X x_last) ↔
      IsPositiveMatrix X ∧ IsStronglyPositive x_last := by
  refine ⟨fun h ↦ ⟨fun i j ↦ by simpa using h i.castSucc j, fun j ↦ by
    simpa using h (Fin.last m) j⟩, fun ⟨hX, hx⟩ i j ↦ ?_⟩
  cases i using Fin.lastCases with
  | last => simpa using hx j
  | cast i => simpa using hX i j

/-- The direct $\reflectbox{L}$-Cauchon algorithm on a bottom-bordered matrix agrees with
`lCauchonOutput X` on rows `0, ..., m - 1`. -/
theorem lCauchonOutput_borderBotMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (x_last : Fin n → ℝ) :
    lCauchonOutput (borderBotMatrix X x_last) =
      borderBotMatrix (lCauchonOutput X)
        ((lCauchonOutput (borderBotMatrix X x_last)) (Fin.last m)) := by
  ext i j
  cases i using Fin.lastCases with
  | last => simp
  | cast i =>
    have h := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j)
      (lCauchonOutput_submatrix_castSucc (borderBotMatrix X x_last))
    simpa using h

end BorderOperations

/-! ### 2. Top bordering and $\Gamma$-scaffoldings -/

section TopBordering

@[reducible] private def liftGammaVertex {m n : ℕ} : GammaVertex m n → GammaVertex (m + 1) n
  | .row i => .row i.succ
  | .grid i j => .grid i.succ j
  | .col j => .col j

private theorem liftGammaVertex_injective {m n : ℕ} :
    Function.Injective (liftGammaVertex (m := m) (n := n)) := by
  intro x y h
  cases x with
  | grid i₁ j₁ => cases y with
    | grid i₂ j₂ =>
      injection h with h1 h2
      exact congrArg₂ GammaVertex.grid (Fin.succ_inj.mp h1) h2
    | row _ => cases h
    | col _ => cases h
  | row i₁ => cases y with
    | grid _ _ => cases h
    | row i₂ =>
      injection h with h1
      exact congrArg GammaVertex.row (Fin.succ_inj.mp h1)
    | col _ => cases h
  | col j₁ => cases y with
    | grid _ _ => cases h
    | row _ => cases h
    | col j₂ => injection h with h1; exact congrArg GammaVertex.col h1

private theorem liftGammaAdj_iff {m n : ℕ} (u v : GammaVertex m n) :
    (gammaDigraph (m + 1) n).Adj (liftGammaVertex u) (liftGammaVertex v) ↔
      (gammaDigraph m n).Adj u v := by
  cases u with
  | row i => cases v with
    | row _ | col _ => simp [liftGammaVertex]
    | grid i' j' => simp [liftGammaVertex]
  | grid i₁ j₁ => cases v with
    | row _ => simp [liftGammaVertex]
    | grid i₂ j₂ => simp [liftGammaVertex, Fin.succ_inj]
    | col j' => simp [liftGammaVertex]
  | col _ => cases v <;> simp [liftGammaVertex]

private theorem gammaRowBound_liftGammaVertex {m n : ℕ} (v : GammaVertex m n) :
    1 ≤ gammaRowBound (liftGammaVertex v) := by
  cases v with
  | row i => simp [liftGammaVertex]
  | grid i j => simp [liftGammaVertex]
  | col j => simp [liftGammaVertex]

private theorem exists_liftGammaVertex_of_one_le_gammaRowBound {m n : ℕ}
    {w : GammaVertex (m + 1) n} (hw : 1 ≤ gammaRowBound w) :
    ∃ u : GammaVertex m n, liftGammaVertex u = w := by
  cases w with
  | row i =>
    simp only [gammaRowBound_row] at hw
    exact ⟨.row ⟨i.1 - 1, by omega⟩, congrArg GammaVertex.row (Fin.ext (by simp; omega))⟩
  | grid i j =>
    simp only [gammaRowBound_grid] at hw
    exact ⟨.grid ⟨i.1 - 1, by omega⟩ j,
      congrArg (fun a ↦ GammaVertex.grid a j) (Fin.ext (by simp; omega))⟩
  | col j => exact ⟨.col j, rfl⟩

private def liftGammaWalk {m n : ℕ} :
    ∀ {x y : GammaVertex m n}, TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y →
      TauCeti.ArrowWalk (gammaDigraph (m + 1) n).AdjHom (liftGammaVertex x) (liftGammaVertex y)
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _ => TauCeti.ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ p e =>
    (liftGammaWalk p).cons ⟨(liftGammaAdj_iff _ _).mpr e.down⟩

private theorem vertices_liftGammaWalk {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    (liftGammaWalk p).vertices = p.vertices.map liftGammaVertex := by
  induction p with
  | nil => simp [liftGammaWalk]
  | cons p e ih =>
    rw [liftGammaWalk, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton, ih]

private theorem liftGammaWalk_injective {m n : ℕ} {x y : GammaVertex m n} :
    Function.Injective (liftGammaWalk (m := m) (n := n) (x := x) (y := y)) := by
  intro p₁ p₂ h
  have hv := congrArg TauCeti.ArrowWalk.vertices h
  rw [vertices_liftGammaWalk, vertices_liftGammaWalk] at hv
  exact TauCeti.ArrowWalk.vertices_injective
    ((List.map_injective_iff.mpr liftGammaVertex_injective) hv)

private theorem liftGammaWalk_surj {m n : ℕ} (x : GammaVertex m n) :
    ∀ {w : GammaVertex (m + 1) n}
      (q : TauCeti.ArrowWalk (gammaDigraph (m + 1) n).AdjHom (liftGammaVertex x) w),
      ∃ (y : GammaVertex m n) (hy : liftGammaVertex y = w)
        (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y),
        q = TauCeti.ArrowWalk.castTarget hy (liftGammaWalk p) := by
  intro w q
  induction q with
  | nil =>
    refine ⟨x, rfl, TauCeti.ArrowWalk.nil x, TauCeti.ArrowWalk.vertices_injective ?_⟩
    rw [TauCeti.ArrowWalk.vertices_castTarget, vertices_liftGammaWalk,
      TauCeti.ArrowWalk.vertices_nil]
    rfl
  | @cons z w q' e ih =>
    obtain ⟨z₀, rfl, p', rfl⟩ := ih
    have hw : 1 ≤ gammaRowBound w :=
      (gammaRowBound_liftGammaVertex z₀).trans (gammaRowBound_le_of_adj e.down)
    obtain ⟨w₀, rfl⟩ := exists_liftGammaVertex_of_one_le_gammaRowBound hw
    refine ⟨w₀, rfl, p'.cons ⟨(liftGammaAdj_iff z₀ w₀).mp e.down⟩,
      TauCeti.ArrowWalk.vertices_injective ?_⟩
    rw [TauCeti.ArrowWalk.vertices_castTarget, vertices_liftGammaWalk]
    change TauCeti.ArrowWalk.vertices
        ((TauCeti.ArrowWalk.castTarget rfl (liftGammaWalk p')).cons e) =
      (TauCeti.ArrowWalk.vertices
        (p'.cons ⟨(liftGammaAdj_iff z₀ w₀).mp e.down⟩)).map liftGammaVertex
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_castTarget, vertices_liftGammaWalk,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton]

private theorem pathWeight_liftGammaWalk_borderTopMatrix {m n : ℕ} (r : Fin n → ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ) {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    TauCeti.pathWeight (gammaEdgeWeight (borderTopMatrix r T)) (liftGammaWalk p) =
      TauCeti.pathWeight (gammaEdgeWeight T) p := by
  induction p with
  | nil => simp [liftGammaWalk]
  | @cons z w p' e ih =>
    rw [liftGammaWalk, TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih]
    congr 1
    cases z with
    | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
    | row _ => cases w with
      | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
      | grid i' j' => simp [liftGammaVertex]
    | grid i₁ j₁ => cases w with
      | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
      | col _ => simp [liftGammaVertex]
      | grid i₂ j₂ =>
        by_cases h : i₁ = i₂ <;> simp [liftGammaVertex, h, Fin.succ_inj]

/-- Sum of path weights in `G^Γ_{m+1,n}(T')` over all walks starting at `(0, l)` whose first step
goes vertically down to `(1, l)` and ending at column sink `col j`. -/
noncomputable def gammaVertStartWeightSum {m n : ℕ} (hm : 0 < m)
    (T' : Matrix (Fin (m + 1)) (Fin n) ℝ) (j l : Fin n) : ℝ :=
  ∑ P ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic (m + 1) n) (.grid 0 l) (.col j)).filter
      (fun P ↦ GammaVertex.grid (Fin.succ ⟨0, hm⟩) l ∈ P.vertices),
    TauCeti.pathWeight (gammaEdgeWeight T') P

theorem gammaVertStartWeightSum_def {m n : ℕ} (hm : 0 < m)
    (T' : Matrix (Fin (m + 1)) (Fin n) ℝ) (j l : Fin n) :
    gammaVertStartWeightSum hm T' j l =
      ∑ P ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic (m + 1) n) (.grid 0 l) (.col j)).filter
          (fun P ↦ GammaVertex.grid (Fin.succ ⟨0, hm⟩) l ∈ P.vertices),
        TauCeti.pathWeight (gammaEdgeWeight T') P := rfl

/-- On a top-bordered scaffolding `borderTopMatrix r T`, `gammaVertStartWeightSum hm _ j l`
equals the total path weight from `(0, l)` to `col j` in `G^Γ_{m,n}(T)`. -/
theorem gammaVertStartWeightSum_borderTopMatrix {m n : ℕ} (hm : 0 < m) (r : Fin n → ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ) (j l : Fin n) :
    gammaVertStartWeightSum hm (borderTopMatrix r T) j l =
      TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n) (gammaEdgeWeight T)
        (.grid ⟨0, hm⟩ l) (.col j) := by
  let _ : _root_.Quiver (GammaVertex (m + 1) n) := ⟨(gammaDigraph (m + 1) n).AdjHom⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let vWalk : TauCeti.ArrowWalk (gammaDigraph (m + 1) n).AdjHom
      (.grid 0 l) (.grid (Fin.succ i₀) l) :=
    gammaVertWalk l (Fin.zero_le (Fin.succ i₀))
  rw [gammaVertStartWeightSum_def, TauCeti.totalPathWeight_def]
  refine (Finset.sum_bij (fun p _ ↦ vWalk.comp (liftGammaWalk p)) ?_ ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨(gammaDigraph (m + 1) n).AdjHom⟩ _ _
      (liftGammaWalk p))
  · intro p₁ _ p₂ _ h
    exact liftGammaWalk_injective
      ((TauCeti.arrowWalk_comp_inj_of_isAcyclic (gammaQuiver_isAcyclic (m + 1) n) h).2)
  · intro P hP
    have hv : GammaVertex.grid (Fin.succ i₀) l ∈ P.vertices := (Finset.mem_filter.mp hP).2
    have hpre : TauCeti.splitPrefix P hv = vWalk :=
      eq_gammaVertWalk l (Fin.zero_le (Fin.succ i₀)) (TauCeti.splitPrefix P hv)
    obtain ⟨y, hy, p, hp⟩ := liftGammaWalk_surj (.grid i₀ l) (TauCeti.splitSuffix P hv)
    have hy_eq : y = .col j := liftGammaVertex_injective hy
    subst hy_eq
    have hp' : TauCeti.splitSuffix P hv = liftGammaWalk p := by
      simpa [TauCeti.ArrowWalk.castTarget_rfl] using hp
    refine ⟨p, TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    rw [← hp', ← hpre, TauCeti.splitPrefix_comp_splitSuffix]
  · intro p _
    rw [TauCeti.pathWeight_comp, pathWeight_gammaVertWalk, one_mul,
      pathWeight_liftGammaWalk_borderTopMatrix]

/-- Determinant-ratio evaluation of `gammaVertStartWeightSum` for `j ≤ l` when `T` is positive. -/
theorem gammaVertStartWeightSum_borderTopMatrix_eq_div_det {m n : ℕ} (hm : 0 < m)
    (r : Fin n → ℝ) {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    {j l : Fin n} (hjl : j ≤ l) :
    gammaVertStartWeightSum hm (borderTopMatrix r T) j l =
      (extSuffixSubmatrix (gammaScaffoldingMatrix T) ⟨0, hm⟩ 1 j (l.1 + 1)
          (Nat.lt_succ_self _) (Nat.lt_succ_of_le hjl)).det /
        (suffixSubmatrix (gammaScaffoldingMatrix T) 0 l.1).det := by
  have h1 := gammaBoundedTotalWeight_eq_mul_totalPathWeight hT ⟨0, hm⟩ j l
  have h2 := gammaBoundedTotalWeight_eq_div_det hT ⟨0, hm⟩ j l hjl
  have h3 := gammaScaffolding_entry_eq_div_det hT ⟨0, hm⟩ l
  have hTP := isTotallyPositive_gammaScaffoldingMatrix hT
  have hd0 : (suffixSubmatrix (gammaScaffoldingMatrix T) 0 l.1).det ≠ 0 :=
    (det_suffixSubmatrix_pos hTP 0 l.1).ne'
  have hd1 : (suffixSubmatrix (gammaScaffoldingMatrix T) 1 (l.1 + 1)).det ≠ 0 :=
    (det_suffixSubmatrix_pos hTP 1 (l.1 + 1)).ne'
  have hTpos : T ⟨0, hm⟩ l ≠ 0 := (hT ⟨0, hm⟩ l).ne'
  rw [gammaVertStartWeightSum_borderTopMatrix]
  rw [h1] at h2
  rw [h3] at h2 hTpos
  field_simp at h2 ⊢
  linarith

/-- Explicit linear formula for the `j`-th entry of the top bordering row `x₀` in terms of
minor ratios of `X` and the top scaffolding row `r`. -/
noncomputable def borderingTopEntry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (r : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ l : Fin n,
    if hjl : j ≤ l then
      ((extSuffixSubmatrix X ⟨0, hm⟩ 1 j (l.1 + 1) (Nat.lt_succ_self _)
        (Nat.lt_succ_of_le hjl)).det / (suffixSubmatrix X 0 l.1).det) * r l
    else 0

theorem borderingTopEntry_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (r : Fin n → ℝ) (j : Fin n) :
    borderingTopEntry X hm r j = ∑ l : Fin n,
      if hjl : j ≤ l then
        ((extSuffixSubmatrix X ⟨0, hm⟩ 1 j (l.1 + 1) (Nat.lt_succ_self _)
          (Nat.lt_succ_of_le hjl)).det / (suffixSubmatrix X 0 l.1).det) * r l
      else 0 := rfl

theorem borderingTopEntry_zero_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (j : Fin n) : borderingTopEntry X hm 0 j = 0 := by
  simp [borderingTopEntry_def]

theorem borderingTopEntry_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    borderingTopEntry X hm 0 = 0 := by
  ext j; exact borderingTopEntry_zero_apply X hm j

theorem borderingTopEntry_add_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (r₁ r₂ : Fin n → ℝ) (j : Fin n) :
    borderingTopEntry X hm (r₁ + r₂) j =
      borderingTopEntry X hm r₁ j + borderingTopEntry X hm r₂ j := by
  simp only [borderingTopEntry_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

theorem borderingTopEntry_add {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (r₁ r₂ : Fin n → ℝ) :
    borderingTopEntry X hm (r₁ + r₂) =
      borderingTopEntry X hm r₁ + borderingTopEntry X hm r₂ := by
  ext j; exact borderingTopEntry_add_apply X hm r₁ r₂ j

theorem borderingTopEntry_smul_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (c : ℝ) (r : Fin n → ℝ) (j : Fin n) :
    borderingTopEntry X hm (c • r) j = c * borderingTopEntry X hm r j := by
  simp only [borderingTopEntry_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

theorem borderingTopEntry_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (c : ℝ) (r : Fin n → ℝ) :
    borderingTopEntry X hm (c • r) = c • borderingTopEntry X hm r := by
  ext j; exact borderingTopEntry_smul_apply X hm c r j

/-- Rows `1, ..., m` of `gammaScaffoldingMatrix (borderTopMatrix r T)` agree identically with
`gammaScaffoldingMatrix T`. -/
theorem gammaScaffoldingMatrix_borderTopMatrix_succ {m n : ℕ} (r : Fin n → ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    gammaScaffoldingMatrix (borderTopMatrix r T) i.succ j = gammaScaffoldingMatrix T i j := by
  rw [gammaScaffoldingMatrix_apply, gammaScaffoldingMatrix_apply,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  symm
  refine Finset.sum_bij (fun p _ ↦ liftGammaWalk p) (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ liftGammaWalk_injective h) ?_ ?_
  · intro q _
    obtain ⟨y, hy, p, hp⟩ := liftGammaWalk_surj (.row i) q
    obtain rfl : y = .col j := liftGammaVertex_injective hy
    refine ⟨p, TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    simpa [TauCeti.ArrowWalk.castTarget_rfl] using hp.symm
  · intro p _
    exact (pathWeight_liftGammaWalk_borderTopMatrix r T p).symm

/-- Row `0` of `gammaScaffoldingMatrix (borderTopMatrix r T)` satisfies both the vertical-start
path expansion and the minor-ratio formula `borderingTopEntry (gammaScaffoldingMatrix T) hm r j`. -/
theorem gammaScaffoldingMatrix_borderTopMatrix_zero_row {m n : ℕ} (hm : 0 < m)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {r : Fin n → ℝ}
    (hr : IsStronglyPositive r) (j : Fin n) :
    gammaScaffoldingMatrix (borderTopMatrix r T) 0 j =
        (∑ l : Fin n,
          if j ≤ l then gammaVertStartWeightSum hm (borderTopMatrix r T) j l * r l else 0) ∧
      gammaScaffoldingMatrix (borderTopMatrix r T) 0 j =
        borderingTopEntry (gammaScaffoldingMatrix T) hm r j := by
  classical
  let _ : _root_.Quiver (GammaVertex (m + 1) n) := ⟨(gammaDigraph (m + 1) n).AdjHom⟩
  let T' := borderTopMatrix r T
  let s := TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic (m + 1) n) (.row (0 : Fin (m + 1)))
    (.col j)
  have hsplit : ∑ l : Fin n, ∑ p ∈ s.filter (fun p ↦ gammaFirstTurnCol p = l),
      TauCeti.pathWeight (gammaEdgeWeight T') p = gammaScaffoldingMatrix T' 0 j := by
    rw [gammaScaffoldingMatrix_apply, TauCeti.totalPathWeight_def]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hterm : ∀ l : Fin n, ∑ p ∈ s.filter (fun p ↦ gammaFirstTurnCol p = l),
      TauCeti.pathWeight (gammaEdgeWeight T') p =
      if j ≤ l then gammaVertStartWeightSum hm T' j l * r l else 0 := by
    intro l
    by_cases hjl : j ≤ l
    · rw [ite_eq_left hjl, gammaVertStartWeightSum_def, Finset.sum_mul]
      refine (Finset.sum_bij (fun P _ ↦ (gammaRowToGrid (0 : Fin (m + 1)) l).comp P)
        ?_ ?_ ?_ ?_).symm
      · intro P hP
        have hv1 : GammaVertex.grid (Fin.succ ⟨0, hm⟩) l ∈ P.vertices :=
          (Finset.mem_filter.mp hP).2
        refine Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, ?_⟩
        let p := (gammaRowToGrid (0 : Fin (m + 1)) l).comp P
        have hle1 : gammaFirstTurnCol p ≤ l := by
          rw [gammaFirstTurnCol_le_iff_mem_vertices, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append]
          exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ P)
        have hle2 : l ≤ gammaFirstTurnCol p := by
          have hc := gammaFirstTurnCol_mem_vertices p
          rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hc
          rcases hc with hpre | hPmem
          · have hcb := (gammaColBound_mem_vertices (gammaRowToGrid (0 : Fin (m + 1)) l)
              (List.dropLast_subset _ hpre)).1
            simpa using hcb
          · rw [← TauCeti.splitPrefix_comp_splitSuffix P hv1, TauCeti.ArrowWalk.vertices_comp,
              List.mem_append] at hPmem
            rcases hPmem with hPpre | hPsuf
            · have hcb := (gammaColBound_mem_vertices (TauCeti.splitPrefix P hv1)
                (List.dropLast_subset _ hPpre)).1
              simpa using hcb
            · have hrb := (gammaRowBound_mem_vertices (TauCeti.splitSuffix P hv1) hPsuf).1
              simp at hrb
        exact le_antisymm hle1 hle2
      · intro P₁ _ P₂ _ h
        exact (TauCeti.arrowWalk_comp_inj_of_isAcyclic (gammaQuiver_isAcyclic (m + 1) n) h).2
      · intro p hp
        have hturn : gammaFirstTurnCol p = l := (Finset.mem_filter.mp hp).2
        have hv : GammaVertex.grid (0 : Fin (m + 1)) l ∈ p.vertices := by
          simpa [hturn] using gammaFirstTurnCol_mem_vertices p
        have hv1 : GammaVertex.grid (Fin.succ ⟨0, hm⟩) l ∈ p.vertices := by
          have hs := grid_succ_firstTurnCol_mem_vertices
            (by simpa using hm : (0 : Fin (m + 1)).1 + 1 < m + 1) p
          simpa [hturn] using hs
        have hsp_pre : TauCeti.splitPrefix p hv = gammaRowToGrid (0 : Fin (m + 1)) l :=
          eq_gammaRowToGrid 0 l _
        have hv1_suf :
            GammaVertex.grid (Fin.succ ⟨0, hm⟩) l ∈ (TauCeti.splitSuffix p hv).vertices := by
          have hv_comp := hv1
          rw [← TauCeti.splitPrefix_comp_splitSuffix p hv, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append] at hv_comp
          rcases hv_comp with hpre | hsuf
          · have hrb := (gammaRowBound_mem_vertices (TauCeti.splitPrefix p hv)
              (List.dropLast_subset _ hpre)).2
            simp at hrb
          · exact hsuf
        refine ⟨TauCeti.splitSuffix p hv, Finset.mem_filter.mpr
          ⟨TauCeti.mem_arrowWalkFinset _ _, hv1_suf⟩, ?_⟩
        rw [← hsp_pre, TauCeti.splitPrefix_comp_splitSuffix]
      · intro P _
        rw [TauCeti.pathWeight_comp, pathWeight_gammaRowToGrid_of_ne_zero T' 0 l
          (fun b _ ↦ by simpa [T'] using (hr b).ne'), mul_comm]
        simp [T']
    · rw [ite_eq_right hjl, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
      intro p _ heq
      exact hjl (heq ▸ le_gammaFirstTurnCol p)
  have h1 : gammaScaffoldingMatrix T' 0 j =
      ∑ l : Fin n, if j ≤ l then gammaVertStartWeightSum hm T' j l * r l else 0 := by
    rw [← hsplit]
    exact Finset.sum_congr rfl fun l _ ↦ hterm l
  refine ⟨h1, ?_⟩
  rw [h1, borderingTopEntry_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hjl : j ≤ l
  · rw [ite_eq_left hjl, dite_eq_left hjl,
      gammaVertStartWeightSum_borderTopMatrix_eq_div_det hm r hT hjl]
  · rw [ite_eq_right hjl, dite_eq_right hjl]

/-- **Forward top-bordering theorem**: if `X` and `borderTopMatrix x₀ X` are both totally positive
(with `0 < m`), then there exists a unique strongly positive row `r` such that
`borderTopMatrix r (Matrix.cauchonOutput X)` is the $\Gamma$-scaffolding of
`borderTopMatrix x₀ X`, and `x₀` satisfies both the path-weight and minor-ratio bordering
equations. -/
theorem borderingTop_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {x₀ : Fin n → ℝ} (hm : 0 < m) (hX : X.IsTotallyPositive)
    (hX' : (borderTopMatrix x₀ X).IsTotallyPositive) :
    ∃! r : Fin n → ℝ,
      IsStronglyPositive r ∧
      borderTopMatrix r (Matrix.cauchonOutput X) = Matrix.cauchonOutput (borderTopMatrix x₀ X) ∧
      gammaScaffoldingMatrix (borderTopMatrix r (Matrix.cauchonOutput X)) =
        borderTopMatrix x₀ X ∧
      (∀ j, x₀ j = ∑ l : Fin n, if j ≤ l then
        gammaVertStartWeightSum hm (borderTopMatrix r (Matrix.cauchonOutput X)) j l * r l
        else 0) ∧
      (∀ j, x₀ j = borderingTopEntry X hm r j) := by
  let T := Matrix.cauchonOutput X
  let T' := Matrix.cauchonOutput (borderTopMatrix x₀ X)
  have hT : IsPositiveMatrix T := cauchonOutput_isPositiveMatrix hX
  have hT' : IsPositiveMatrix T' := cauchonOutput_isPositiveMatrix hX'
  have hXT : gammaScaffoldingMatrix T = X := gammaScaffoldingMatrix_cauchonOutput hX
  have hX'T' : gammaScaffoldingMatrix T' = borderTopMatrix x₀ X :=
    gammaScaffoldingMatrix_cauchonOutput hX'
  have hT'_eq : borderTopMatrix (T' 0) T = T' := (cauchonOutput_borderTopMatrix x₀ X).symm
  let r : Fin n → ℝ := T' 0
  have hr : IsStronglyPositive r := fun j ↦ hT' 0 j
  have hrow := fun j ↦ gammaScaffoldingMatrix_borderTopMatrix_zero_row hm hT hr j
  refine ⟨r, ⟨hr, hT'_eq, hT'_eq.symm ▸ hX'T', ?_, ?_⟩, ?_⟩
  · intro j
    have h0 := (hrow j).1
    rw [hT'_eq, hX'T', borderTopMatrix_zero] at h0
    simpa [T, r, hT'_eq] using h0
  · intro j
    have h0 := (hrow j).2
    rw [hT'_eq, hX'T', borderTopMatrix_zero, hXT] at h0
    exact h0
  · rintro r' ⟨hr', _, hscaff, _, _⟩
    have hpos' : IsPositiveMatrix (borderTopMatrix r' T) :=
      (isPositiveMatrix_borderTopMatrix_iff r' T).mpr ⟨hr', hT⟩
    have hcauch : borderTopMatrix r' T = T' := by
      rw [← cauchonOutput_gammaScaffoldingMatrix hpos', hscaff]
    ext j
    simpa [r] using congrArg (fun M : Matrix (Fin (m + 1)) (Fin n) ℝ ↦ M 0 j) hcauch

/-- **Converse top-bordering theorem**: for any totally positive matrix `X` (`0 < m`) and
strongly positive vector `r`, bordering `X` on the top by `borderingTopEntry X hm r` yields a
totally positive matrix whose Cauchon output is `borderTopMatrix r (Matrix.cauchonOutput X)`. -/
theorem isTotallyPositive_borderTopMatrix_of_stronglyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {r : Fin n → ℝ} (hm : 0 < m) (hX : X.IsTotallyPositive)
    (hr : IsStronglyPositive r) :
    (borderTopMatrix (borderingTopEntry X hm r) X).IsTotallyPositive ∧
      Matrix.cauchonOutput (borderTopMatrix (borderingTopEntry X hm r) X) =
        borderTopMatrix r (Matrix.cauchonOutput X) := by
  let T := Matrix.cauchonOutput X
  have hT : IsPositiveMatrix T := cauchonOutput_isPositiveMatrix hX
  have hXT : gammaScaffoldingMatrix T = X := gammaScaffoldingMatrix_cauchonOutput hX
  have hT' : IsPositiveMatrix (borderTopMatrix r T) :=
    (isPositiveMatrix_borderTopMatrix_iff r T).mpr ⟨hr, hT⟩
  have hscaff : gammaScaffoldingMatrix (borderTopMatrix r T) =
      borderTopMatrix (borderingTopEntry X hm r) X := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [borderTopMatrix_zero, (gammaScaffoldingMatrix_borderTopMatrix_zero_row hm hT hr j).2,
        hXT]
    | succ i =>
      rw [borderTopMatrix_succ, gammaScaffoldingMatrix_borderTopMatrix_succ, hXT]
  refine ⟨?_, ?_⟩
  · rw [← hscaff]
    exact gammaScaffoldingMatrix_isTotallyPositive hT'
  · rw [← hscaff]
    exact cauchonOutput_gammaScaffoldingMatrix hT'

/-- Top bordering restricts to a bijection between strongly positive vectors `r : Fin n → ℝ`
and top rows `x₀ : Fin n → ℝ` for which `borderTopMatrix x₀ X` is totally positive. -/
theorem borderingTop_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m)
    (hX : X.IsTotallyPositive) :
    Set.BijOn (borderingTopEntry X hm)
      {r : Fin n → ℝ | IsStronglyPositive r}
      {x₀ : Fin n → ℝ | (borderTopMatrix x₀ X).IsTotallyPositive} := by
  refine ⟨fun r hr ↦ (isTotallyPositive_borderTopMatrix_of_stronglyPositive hm hX hr).1, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have hc1 := (isTotallyPositive_borderTopMatrix_of_stronglyPositive hm hX hr₁).2
    have hc2 := (isTotallyPositive_borderTopMatrix_of_stronglyPositive hm hX hr₂).2
    rw [heq, hc2] at hc1
    ext j
    simpa using (congrArg (fun M : Matrix (Fin (m + 1)) (Fin n) ℝ ↦ M 0 j) hc1).symm
  · intro x₀ hx₀
    obtain ⟨r, ⟨hr, _, _, _, hx⟩, _⟩ := borderingTop_of_isTotallyPositive hm hX hx₀
    exact ⟨r, hr, (funext hx).symm⟩

/-- Characterization of totally positive top borderings of a totally positive matrix `X`. -/
theorem isTotallyPositive_borderTopMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hm : 0 < m) (hX : X.IsTotallyPositive) (x₀ : Fin n → ℝ) :
    (borderTopMatrix x₀ X).IsTotallyPositive ↔
      ∃ r : Fin n → ℝ, IsStronglyPositive r ∧ x₀ = borderingTopEntry X hm r := by
  constructor
  · intro hx₀
    obtain ⟨r, hr, h⟩ := (borderingTop_bijOn hm hX).surjOn hx₀
    exact ⟨r, hr, h.symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact (isTotallyPositive_borderTopMatrix_of_stronglyPositive hm hX hr).1

end TopBordering

/-! ### 3. Unlabeled `3 × 3` top-bordering example -/

section TopExample

/-- Unlabeled `3 × 3` top-bordering benchmark example: bordering `X = [[4, 2, 1], [1, 1, 1]]`
with `r = ![1, 2, 2]` above `T = [[2, 1, 1], [1, 1, 1]]` produces
`X' = [[15, 6, 2], [4, 2, 1], [1, 1, 1]]`, which is totally positive, and checks
`borderingTopEntry X (by decide) r 0 = 15`. -/
theorem borderingTop_example :
    let T : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2 | 0, _ => 1
      | _, _ => 1
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => 2 | 0, _ => 1
      | _, _ => 1
    let r : Fin 3 → ℝ := ![1, 2, 2]
    let T' : Matrix (Fin 3) (Fin 3) ℝ := borderTopMatrix r T
    let X' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 15 | 0, 1 => 6 | 0, _ => 2
      | 1, 0 => 4 | 1, 1 => 2 | 1, _ => 1
      | _, _ => 1
    gammaScaffoldingMatrix T = X ∧
      gammaScaffoldingMatrix T' = X' ∧
      X'.IsTotallyPositive ∧
      borderingTopEntry X (by decide) r 0 = 15 ∧
      borderingTopEntry X (by decide) r = ![15, 6, 2] := by
  intro T X r T' X'
  have hT_pos : IsPositiveMatrix T := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T]
  have hr_pos : IsStronglyPositive r := fun j ↦ by
    fin_cases j <;> simp [r]
  have hT'_pos : IsPositiveMatrix T' :=
    (isPositiveMatrix_borderTopMatrix_iff r T).mpr ⟨hr_pos, hT_pos⟩
  have hT'_val : ∀ a b : Fin 3, T' a b =
      match a.1, b.1 with
      | 0, 0 => 1 | 0, _ => 2
      | 1, 0 => 2 | _, _ => 1 := by
    intro a b
    fin_cases a
    · fin_cases b <;> simp [T', r]
    · change borderTopMatrix r T (Fin.succ 0) b = _
      rw [borderTopMatrix_succ]
      fin_cases b <;> simp [T]
    · change borderTopMatrix r T (Fin.succ 1) b = _
      rw [borderTopMatrix_succ]
      fin_cases b <;> simp [T]
  have hX'_eq : gammaScaffoldingMatrix T' = X' := by
    rw [gammaScaffoldingMatrix_finThree_formula hT'_pos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT'_val, X'] <;> norm_num
  have hX_eq : gammaScaffoldingMatrix T = X := by
    ext i j
    rw [← gammaScaffoldingMatrix_borderTopMatrix_succ r T i j, hX'_eq]
    fin_cases i <;> fin_cases j <;> simp [X, X']
  have hX'_tp : X'.IsTotallyPositive :=
    hX'_eq ▸ gammaScaffoldingMatrix_isTotallyPositive hT'_pos
  have htop_row : borderingTopEntry X (by decide) r = ![15, 6, 2] := by
    ext j
    have h0 := (gammaScaffoldingMatrix_borderTopMatrix_zero_row (by decide) hT_pos hr_pos j).2
    rw [hX_eq, hX'_eq] at h0
    rw [← h0]
    fin_cases j <;> simp [X']
  exact ⟨hX_eq, hX'_eq, hX'_tp, by simp [htop_row], htop_row⟩

end TopExample

/-! ### 4. Bottom bordering and $\reflectbox{L}$-scaffoldings -/

section BottomBordering

@[reducible] private def liftLVertex {m n : ℕ} : LVertex m n → LVertex (m + 1) n
  | .row i => .row i.castSucc
  | .grid i j => .grid i.castSucc j
  | .col j => .col j

private theorem liftLVertex_injective {m n : ℕ} :
    Function.Injective (liftLVertex (m := m) (n := n)) := by
  intro x y h
  cases x with
  | grid i₁ j₁ => cases y with
    | grid i₂ j₂ =>
      injection h with h1 h2
      exact congrArg₂ LVertex.grid (Fin.castSucc_inj.mp h1) h2
    | row _ => cases h
    | col _ => cases h
  | row i₁ => cases y with
    | grid _ _ => cases h
    | row i₂ =>
      injection h with h1
      exact congrArg LVertex.row (Fin.castSucc_inj.mp h1)
    | col _ => cases h
  | col j₁ => cases y with
    | grid _ _ => cases h
    | row _ => cases h
    | col j₂ => injection h with h1; exact congrArg LVertex.col h1

private theorem liftLAdj_iff {m n : ℕ} (u v : LVertex m n) :
    (lDigraph (m + 1) n).Adj (liftLVertex u) (liftLVertex v) ↔ (lDigraph m n).Adj u v := by
  cases u with
  | row i => cases v with
    | row _ | col _ => simp [liftLVertex]
    | grid i' j' => simp [liftLVertex]
  | grid i₁ j₁ => cases v with
    | row _ => simp [liftLVertex]
    | grid i₂ j₂ => simp [liftLVertex, Fin.castSucc_inj]
    | col j' => simp [liftLVertex]
  | col _ => cases v <;> simp [liftLVertex]

private def lIsBelowLast {m n : ℕ} : LVertex (m + 1) n → Prop
  | .row i => i.1 < m
  | .grid i _ => i.1 < m
  | .col _ => True

private theorem lIsBelowLast_liftLVertex {m n : ℕ} (v : LVertex m n) :
    lIsBelowLast (liftLVertex v) := by
  cases v with
  | row i => exact i.isLt
  | grid i _ => exact i.isLt
  | col _ => trivial

private theorem lIsBelowLast_of_adj {m n : ℕ} {x y : LVertex (m + 1) n}
    (hx : lIsBelowLast x) (hxy : (lDigraph (m + 1) n).Adj x y) : lIsBelowLast y := by
  cases x with
  | col _ => exact absurd hxy (not_lDigraph_adj_col _ _)
  | row i => cases y with
    | row _ => exact absurd hxy (not_lDigraph_adj_row _ _)
    | col _ => exact absurd hxy (not_lDigraph_adj_row_col _ _)
    | grid i' _ =>
      obtain ⟨rfl, _⟩ := (lDigraph_adj_row_grid i i' _).mp hxy
      exact hx
  | grid i₁ _ => cases y with
    | row _ => exact absurd hxy (not_lDigraph_adj_row _ _)
    | col _ => trivial
    | grid i₂ _ =>
      rcases (lDigraph_adj_grid_grid i₁ i₂ _ _).mp hxy with ⟨rfl, _⟩ | ⟨hi, _⟩
      · exact hx
      · change i₁.1 < m at hx; change i₂.1 < m; omega

private theorem lIsBelowLast_of_walk {m n : ℕ} {x y : LVertex (m + 1) n}
    (hx : lIsBelowLast x) (p : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom x y) :
    lIsBelowLast y := by
  induction p with
  | nil => exact hx
  | cons _ e ih => exact lIsBelowLast_of_adj ih e.down

private theorem lIsBelowLast_mem_vertices {m n : ℕ} {x y v : LVertex (m + 1) n}
    (hx : lIsBelowLast x) (p : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom x y)
    (hv : v ∈ p.vertices) : lIsBelowLast v := by
  obtain ⟨p₁, _, _⟩ := @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨_⟩ _ _ p v hv
  exact lIsBelowLast_of_walk hx p₁

private theorem exists_liftLVertex_of_lIsBelowLast {m n : ℕ} {w : LVertex (m + 1) n}
    (hw : lIsBelowLast w) : ∃ u : LVertex m n, liftLVertex u = w := by
  cases w with
  | row i => exact ⟨.row ⟨i.1, hw⟩, congrArg LVertex.row (Fin.ext rfl)⟩
  | grid i j => exact ⟨.grid ⟨i.1, hw⟩ j, congrArg (fun a ↦ LVertex.grid a j) (Fin.ext rfl)⟩
  | col j => exact ⟨.col j, rfl⟩

private def liftLWalk {m n : ℕ} :
    ∀ {x y : LVertex m n}, TauCeti.ArrowWalk (lDigraph m n).AdjHom x y →
      TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom (liftLVertex x) (liftLVertex y)
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _ => TauCeti.ArrowWalk.nil _
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ p e =>
    (liftLWalk p).cons ⟨(liftLAdj_iff _ _).mpr e.down⟩

private theorem vertices_liftLWalk {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    (liftLWalk p).vertices = p.vertices.map liftLVertex := by
  induction p with
  | nil => simp [liftLWalk]
  | cons p e ih =>
    rw [liftLWalk, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton, ih]

private theorem liftLWalk_injective {m n : ℕ} {x y : LVertex m n} :
    Function.Injective (liftLWalk (m := m) (n := n) (x := x) (y := y)) := by
  intro p₁ p₂ h
  have hv := congrArg TauCeti.ArrowWalk.vertices h
  rw [vertices_liftLWalk, vertices_liftLWalk] at hv
  exact TauCeti.ArrowWalk.vertices_injective
    ((List.map_injective_iff.mpr liftLVertex_injective) hv)

private theorem liftLWalk_surj {m n : ℕ} (x : LVertex m n) :
    ∀ {w : LVertex (m + 1) n}
      (q : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom (liftLVertex x) w),
      ∃ (y : LVertex m n) (hy : liftLVertex y = w)
        (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y),
        q = TauCeti.ArrowWalk.castTarget hy (liftLWalk p) := by
  intro w q
  induction q with
  | nil =>
    refine ⟨x, rfl, TauCeti.ArrowWalk.nil x, TauCeti.ArrowWalk.vertices_injective ?_⟩
    rw [TauCeti.ArrowWalk.vertices_castTarget, vertices_liftLWalk,
      TauCeti.ArrowWalk.vertices_nil]
    rfl
  | @cons z w q' e ih =>
    obtain ⟨z₀, rfl, p', rfl⟩ := ih
    have hw : lIsBelowLast w :=
      lIsBelowLast_of_adj (lIsBelowLast_liftLVertex z₀) e.down
    obtain ⟨w₀, rfl⟩ := exists_liftLVertex_of_lIsBelowLast hw
    refine ⟨w₀, rfl, p'.cons ⟨(liftLAdj_iff z₀ w₀).mp e.down⟩,
      TauCeti.ArrowWalk.vertices_injective ?_⟩
    rw [TauCeti.ArrowWalk.vertices_castTarget, vertices_liftLWalk]
    change TauCeti.ArrowWalk.vertices
        ((TauCeti.ArrowWalk.castTarget rfl (liftLWalk p')).cons e) =
      (TauCeti.ArrowWalk.vertices (p'.cons ⟨(liftLAdj_iff z₀ w₀).mp e.down⟩)).map liftLVertex
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_castTarget, vertices_liftLWalk,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton]

private theorem pathWeight_liftLWalk_borderBotMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    TauCeti.pathWeight (lEdgeWeight (borderBotMatrix T q)) (liftLWalk p) =
      TauCeti.pathWeight (lEdgeWeight T) p := by
  induction p with
  | nil => simp [liftLWalk]
  | @cons z w p' e ih =>
    rw [liftLWalk, TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih]
    congr 1
    cases z with
    | col _ => exact absurd e.down (not_lDigraph_adj_col _ _)
    | row _ => cases w with
      | row _ => exact absurd e.down (not_lDigraph_adj_row _ _)
      | col _ => exact absurd e.down (not_lDigraph_adj_row_col _ _)
      | grid _ _ => simp [liftLVertex]
    | grid i₁ j₁ => cases w with
      | row _ => exact absurd e.down (not_lDigraph_adj_row _ _)
      | col _ => simp [liftLVertex]
      | grid i₂ j₂ =>
        by_cases h : i₁ = i₂ <;> simp [liftLVertex, h, Fin.castSucc_inj]

private theorem lExists_first_step {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) (hxy : x ≠ y) :
    ∃ w : LVertex m n, (lDigraph m n).Adj x w ∧ w ∈ p.vertices := by
  let _ : _root_.Quiver (LVertex m n) := ⟨(lDigraph m n).AdjHom⟩
  induction p with
  | nil => exact absurd rfl hxy
  | @cons z w p' e ih =>
    by_cases hxz : x = z
    · subst hxz
      exact ⟨w, e.down, @_root_.Quiver.Path.end_mem_vertices _ ⟨_⟩ _ _ (p'.cons e)⟩
    · obtain ⟨w', hadj, hw'⟩ := ih hxz
      refine ⟨w', hadj, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hw'

/-- Normalized sum of path weights in `G^L_{m+1,n}(T')` over all walks starting at `(m, i)` whose
first step goes vertically up to `(m - 1, i)` and ending at column sink `col j`, divided by
`T' (Fin.last m) i`. -/
noncomputable def lVertStartWeightSum {m n : ℕ} (hm : 0 < m)
    (T' : Matrix (Fin (m + 1)) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ P ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic (m + 1) n)
      (.grid (Fin.last m) i) (.col j)).filter
      (fun P ↦ LVertex.grid (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) i ∈ P.vertices),
    (T' (Fin.last m) i)⁻¹ * TauCeti.pathWeight (lEdgeWeight T') P

theorem lVertStartWeightSum_def {m n : ℕ} (hm : 0 < m)
    (T' : Matrix (Fin (m + 1)) (Fin n) ℝ) (i j : Fin n) :
    lVertStartWeightSum hm T' i j =
      ∑ P ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic (m + 1) n)
          (.grid (Fin.last m) i) (.col j)).filter
          (fun P ↦ LVertex.grid (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) i ∈ P.vertices),
        (T' (Fin.last m) i)⁻¹ * TauCeti.pathWeight (lEdgeWeight T') P := rfl

private theorem eq_vert_step_of_grid_last_to_prev {m n : ℕ} (hm : 0 < m) (i : Fin n)
    (p : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom
      (.grid (Fin.last m) i)
      (.grid (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) i)) :
    p = (TauCeti.ArrowWalk.nil (LVertex.grid (Fin.last m) i)).cons
      ⟨(lDigraph_adj_grid_grid (Fin.last m)
        (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) i i).mpr
        (Or.inr ⟨by simp; omega, rfl⟩)⟩ := by
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let step : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom
      (.grid (Fin.last m) i) (.grid (Fin.castSucc i₀) i) :=
    (TauCeti.ArrowWalk.nil (LVertex.grid (Fin.last m) i)).cons
      ⟨(lDigraph_adj_grid_grid (Fin.last m) (Fin.castSucc i₀) i i).mpr
        (Or.inr ⟨by simp [i₀]; omega, rfl⟩)⟩
  apply lWalkToGamma_injective
  have hle : Fin.rev (Fin.last m) ≤ Fin.rev (Fin.castSucc i₀) := by
    rw [Fin.le_def, Fin.val_rev, Fin.val_rev]
    simp only [Fin.val_last, Fin.val_castSucc, i₀]
    omega
  rw [eq_gammaHorizWalk (Fin.rev i) hle (lWalkToGamma p),
    eq_gammaHorizWalk (Fin.rev i) hle (lWalkToGamma step)]

private theorem pathWeight_vert_step_borderBotMatrix {m n : ℕ} (hm : 0 < m)
    (T : Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ) (i : Fin n) :
    TauCeti.pathWeight (lEdgeWeight (borderBotMatrix T q))
      ((TauCeti.ArrowWalk.nil (LVertex.grid (Fin.last m) i)).cons
        ⟨(lDigraph_adj_grid_grid (Fin.last m)
          (Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) i i).mpr
          (Or.inr ⟨by simp; omega, rfl⟩)⟩) =
      q i * (T ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i)⁻¹ := by
  rw [TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul, lEdgeWeight_grid_grid]
  have hne : Fin.last m ≠ Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    omega
  rw [ite_eq_right hne, borderBotMatrix_last, borderBotMatrix_castSucc]

/-- On a bottom-bordered $\reflectbox{L}$-scaffolding `borderBotMatrix T q`
(`hq : IsStronglyPositive q`), `lVertStartWeightSum hm _ i j` equals
`lBoundedTotalWeight T ⟨m - 1, _⟩ j i / T ⟨m - 1, _⟩ i`. -/
theorem lVertStartWeightSum_borderBotMatrix {m n : ℕ} (hm : 0 < m)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {q : Fin n → ℝ}
    (hq : IsStronglyPositive q) (i j : Fin n) :
    lVertStartWeightSum hm (borderBotMatrix T q) i j =
      lBoundedTotalWeight T ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j i /
        T ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i := by
  let _ : _root_.Quiver (LVertex (m + 1) n) := ⟨(lDigraph (m + 1) n).AdjHom⟩
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let step : TauCeti.ArrowWalk (lDigraph (m + 1) n).AdjHom
      (.grid (Fin.last m) i) (.grid (Fin.castSucc i₀) i) :=
    (TauCeti.ArrowWalk.nil (LVertex.grid (Fin.last m) i)).cons
      ⟨(lDigraph_adj_grid_grid (Fin.last m) (Fin.castSucc i₀) i i).mpr
        (Or.inr ⟨by simp [i₀]; omega, rfl⟩)⟩
  rw [lVertStartWeightSum_def, lBoundedTotalWeight_eq_totalPathWeight, TauCeti.totalPathWeight_def,
    div_eq_mul_inv, Finset.sum_mul]
  refine (Finset.sum_bij (fun p _ ↦ step.comp (liftLWalk p)) ?_ ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ (liftLWalk p))
  · intro p₁ _ p₂ _ h
    exact liftLWalk_injective
      ((TauCeti.arrowWalk_comp_inj_of_isAcyclic (lQuiver_isAcyclic (m + 1) n) h).2)
  · intro P hP
    have hv : LVertex.grid (Fin.castSucc i₀) i ∈ P.vertices := (Finset.mem_filter.mp hP).2
    have hpre : TauCeti.splitPrefix P hv = step := eq_vert_step_of_grid_last_to_prev hm i _
    obtain ⟨y, hy, p, hp⟩ := liftLWalk_surj (.grid i₀ i) (TauCeti.splitSuffix P hv)
    have hy_eq : y = .col j := liftLVertex_injective hy
    subst hy_eq
    have hp' : TauCeti.splitSuffix P hv = liftLWalk p := by
      simpa [TauCeti.ArrowWalk.castTarget_rfl] using hp
    refine ⟨p, TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    rw [← hp', ← hpre, TauCeti.splitPrefix_comp_splitSuffix]
  · intro p _
    have hqi : q i ≠ 0 := (hq i).ne'
    have hTi : T i₀ i ≠ 0 := (hT i₀ i).ne'
    rw [TauCeti.pathWeight_comp, pathWeight_vert_step_borderBotMatrix hm T q i,
      pathWeight_liftLWalk_borderBotMatrix, borderBotMatrix_last]
    field_simp

/-- Determinant-ratio evaluation of `lVertStartWeightSum` for `i ≤ j` when `T` and `q` are
positive. -/
theorem lVertStartWeightSum_borderBotMatrix_eq_div_det {m n : ℕ} (hm : 0 < m)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {q : Fin n → ℝ}
    (hq : IsStronglyPositive q) {i j : Fin n} (hij : i ≤ j) :
    lVertStartWeightSum hm (borderBotMatrix T q) i j =
      (extPrefixSubmatrix (lScaffoldingMatrix T) (m - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
          le_rfl i.1 j hij).det /
        (prefixSubmatrix (lScaffoldingMatrix T) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i).det := by
  rw [lVertStartWeightSum_borderBotMatrix hm hT hq i j]
  exact lBoundedTotalWeight_div_eq_div_det hT ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j i hij

/-- Explicit linear formula for the `j`-th entry of the bottom bordering row `x_last` in terms of
prefix minor ratios of `X` and the bottom $\reflectbox{L}$-scaffolding row `q`. -/
noncomputable def borderingBotEntry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (q : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n,
    if hij : i ≤ j then
      ((extPrefixSubmatrix X (m - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ le_rfl i.1 j hij).det /
        (prefixSubmatrix X ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i).det) * q i
    else 0

theorem borderingBotEntry_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (q : Fin n → ℝ) (j : Fin n) :
    borderingBotEntry X hm q j = ∑ i : Fin n,
      if hij : i ≤ j then
        ((extPrefixSubmatrix X (m - 1) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ le_rfl i.1 j hij).det /
          (prefixSubmatrix X ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i).det) * q i
      else 0 := rfl

theorem borderingBotEntry_zero_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (j : Fin n) : borderingBotEntry X hm 0 j = 0 := by
  simp [borderingBotEntry_def]

theorem borderingBotEntry_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    borderingBotEntry X hm 0 = 0 := by
  ext j; exact borderingBotEntry_zero_apply X hm j

theorem borderingBotEntry_add_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (q₁ q₂ : Fin n → ℝ) (j : Fin n) :
    borderingBotEntry X hm (q₁ + q₂) j =
      borderingBotEntry X hm q₁ j + borderingBotEntry X hm q₂ j := by
  simp only [borderingBotEntry_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

theorem borderingBotEntry_add {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (q₁ q₂ : Fin n → ℝ) :
    borderingBotEntry X hm (q₁ + q₂) =
      borderingBotEntry X hm q₁ + borderingBotEntry X hm q₂ := by
  ext j; exact borderingBotEntry_add_apply X hm q₁ q₂ j

theorem borderingBotEntry_smul_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (c : ℝ) (q : Fin n → ℝ) (j : Fin n) :
    borderingBotEntry X hm (c • q) j = c * borderingBotEntry X hm q j := by
  simp only [borderingBotEntry_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

theorem borderingBotEntry_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (c : ℝ) (q : Fin n → ℝ) :
    borderingBotEntry X hm (c • q) = c • borderingBotEntry X hm q := by
  ext j; exact borderingBotEntry_smul_apply X hm c q j

/-- Rows `0, ..., m - 1` of `lScaffoldingMatrix (borderBotMatrix T q)` agree identically with
`lScaffoldingMatrix T`. -/
theorem lScaffoldingMatrix_borderBotMatrix_castSucc {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    lScaffoldingMatrix (borderBotMatrix T q) i.castSucc j = lScaffoldingMatrix T i j := by
  rw [lScaffoldingMatrix_apply, lScaffoldingMatrix_apply,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  symm
  refine Finset.sum_bij (fun p _ ↦ liftLWalk p) (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ liftLWalk_injective h) ?_ ?_
  · intro r _
    obtain ⟨y, hy, p, hp⟩ := liftLWalk_surj (.row i) r
    obtain rfl : y = .col j := liftLVertex_injective hy
    refine ⟨p, TauCeti.mem_arrowWalkFinset _ _, ?_⟩
    simpa [TauCeti.ArrowWalk.castTarget_rfl] using hp.symm
  · intro p _
    exact (pathWeight_liftLWalk_borderBotMatrix T q p).symm

/-- Row `Fin.last m` of `lScaffoldingMatrix (borderBotMatrix T q)` satisfies both the
vertical-start path expansion and the minor-ratio formula
`borderingBotEntry (lScaffoldingMatrix T) hm q j`. -/
theorem lScaffoldingMatrix_borderBotMatrix_last_row {m n : ℕ} (hm : 0 < m)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {q : Fin n → ℝ}
    (hq : IsStronglyPositive q) (j : Fin n) :
    lScaffoldingMatrix (borderBotMatrix T q) (Fin.last m) j =
        (∑ i : Fin n,
          if i ≤ j then lVertStartWeightSum hm (borderBotMatrix T q) i j * q i else 0) ∧
      lScaffoldingMatrix (borderBotMatrix T q) (Fin.last m) j =
        borderingBotEntry (lScaffoldingMatrix T) hm q j := by
  classical
  let _ : _root_.Quiver (LVertex (m + 1) n) := ⟨(lDigraph (m + 1) n).AdjHom⟩
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let T' := borderBotMatrix T q
  let s := TauCeti.arrowWalkFinset (lQuiver_isAcyclic (m + 1) n)
    (.row (Fin.last m)) (.col j)
  have hsplit : ∑ i : Fin n, ∑ p ∈ s.filter (fun p ↦ lFirstTurnCol p = i),
      TauCeti.pathWeight (lEdgeWeight T') p = lScaffoldingMatrix T' (Fin.last m) j := by
    rw [lScaffoldingMatrix_apply, TauCeti.totalPathWeight_def]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hterm : ∀ i : Fin n, ∑ p ∈ s.filter (fun p ↦ lFirstTurnCol p = i),
      TauCeti.pathWeight (lEdgeWeight T') p =
      if i ≤ j then lVertStartWeightSum hm T' i j * q i else 0 := by
    intro i
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, lVertStartWeightSum_def, Finset.sum_mul]
      have hrewrite :
          ∑ P ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic (m + 1) n)
              (.grid (Fin.last m) i) (.col j)).filter
              (fun P ↦ LVertex.grid (Fin.castSucc i₀) i ∈ P.vertices),
            ((T' (Fin.last m) i)⁻¹ * TauCeti.pathWeight (lEdgeWeight T') P) * q i =
          ∑ P ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic (m + 1) n)
              (.grid (Fin.last m) i) (.col j)).filter
              (fun P ↦ LVertex.grid (Fin.castSucc i₀) i ∈ P.vertices),
            TauCeti.pathWeight (lEdgeWeight T') P := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have hqi : q i ≠ 0 := (hq i).ne'
        simp only [T', borderBotMatrix_last]
        field_simp
      rw [hrewrite]
      refine (Finset.sum_bij (fun P _ ↦ (lRowToGrid (Fin.last m) i).comp P) ?_ ?_ ?_ ?_).symm
      · intro P hP
        have hv1 : LVertex.grid (Fin.castSucc i₀) i ∈ P.vertices :=
          (Finset.mem_filter.mp hP).2
        refine Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, ?_⟩
        let p := (lRowToGrid (Fin.last m) i).comp P
        have hle1 : i ≤ lFirstTurnCol p := by
          rw [le_lFirstTurnCol_iff_mem_vertices, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append]
          exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ P)
        have hle2 : lFirstTurnCol p ≤ i := by
          have hc := lFirstTurnCol_mem_vertices p
          rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hc
          rcases hc with hpre | hPmem
          · have hg : GammaVertex.grid (Fin.rev (lFirstTurnCol p)) (Fin.rev (Fin.last m)) ∈
                (lWalkToGamma (lRowToGrid (Fin.last m) i)).vertices := by
              rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map]
              exact ⟨_, List.dropLast_subset _ hpre, rfl⟩
            rw [lRowToGrid_def, lWalkToGamma_lCastWalk_gammaWalkToL] at hg
            have hrb := (gammaRowBound_mem_vertices
              (gammaGridToCol (Fin.rev i) (Fin.rev (Fin.last m))) hg).1
            simp only [gammaRowBound_grid, Fin.val_rev] at hrb
            exact Fin.le_def.mpr (by omega)
          · rw [← TauCeti.splitPrefix_comp_splitSuffix P hv1, TauCeti.ArrowWalk.vertices_comp,
              List.mem_append] at hPmem
            rcases hPmem with hPpre | hPsuf
            · have hpeq : TauCeti.splitPrefix P hv1 =
                  ((TauCeti.ArrowWalk.nil (LVertex.grid (Fin.last m) i)).cons
                    ⟨(lDigraph_adj_grid_grid (Fin.last m) (Fin.castSucc i₀) i i).mpr
                      (Or.inr ⟨by simp [i₀]; omega, rfl⟩)⟩) :=
                eq_vert_step_of_grid_last_to_prev hm i _
              have hmem_step := List.dropLast_subset _ hPpre
              rw [hpeq, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
                List.concat_eq_append, List.singleton_append, List.mem_cons,
                List.mem_singleton] at hmem_step
              rcases hmem_step with h0 | h1
              · exact (LVertex.grid.inj h0).2.le
              · have hrow := congrArg Fin.val (LVertex.grid.inj h1).1
                simp only [Fin.val_last, Fin.val_castSucc, i₀] at hrow
                omega
            · have hbelow := lIsBelowLast_mem_vertices
                (show lIsBelowLast (.grid (Fin.castSucc i₀) i) from i₀.isLt)
                (TauCeti.splitSuffix P hv1) hPsuf
              change m < m at hbelow
              omega
        exact le_antisymm hle2 hle1
      · intro P₁ _ P₂ _ h
        exact (TauCeti.arrowWalk_comp_inj_of_isAcyclic (lQuiver_isAcyclic (m + 1) n) h).2
      · intro p hp
        have hturn : lFirstTurnCol p = i := (Finset.mem_filter.mp hp).2
        have hv : LVertex.grid (Fin.last m) i ∈ p.vertices := by
          simpa [hturn] using lFirstTurnCol_mem_vertices p
        have hsp_pre : TauCeti.splitPrefix p hv = lRowToGrid (Fin.last m) i :=
          eq_lRowToGrid (Fin.last m) i _
        obtain ⟨w, hadj, hw⟩ := lExists_first_step (TauCeti.splitSuffix p hv) (by simp)
        have hwp : w ∈ p.vertices := by
          rw [← TauCeti.splitPrefix_comp_splitSuffix p hv, TauCeti.ArrowWalk.vertices_comp,
            List.mem_append]
          exact Or.inr hw
        have hw1 : w = .grid (Fin.castSucc i₀) i := by
          cases w with
          | row _ => exact absurd hadj (not_lDigraph_adj_row _ _)
          | col _ =>
            obtain ⟨hlast, _⟩ := (lDigraph_adj_grid_col (Fin.last m) i _).mp hadj
            simp only [Fin.val_last] at hlast
            omega
          | grid aw bw =>
            rcases (lDigraph_adj_grid_grid (Fin.last m) aw i bw).mp hadj with
                ⟨rfl, hbw⟩ | ⟨haw, rfl⟩
            · have hle : bw ≤ lFirstTurnCol p :=
                (le_lFirstTurnCol_iff_mem_vertices p).mpr hwp
              rw [hturn] at hle
              have hle' : bw.1 ≤ i.1 := hle
              omega
            · have ha_eq : aw = Fin.castSucc i₀ := by
                ext; simp only [Fin.val_last, Fin.val_castSucc, i₀] at haw ⊢; omega
              rw [ha_eq]
        refine ⟨TauCeti.splitSuffix p hv, Finset.mem_filter.mpr
          ⟨TauCeti.mem_arrowWalkFinset _ _, hw1 ▸ hw⟩, ?_⟩
        rw [← hsp_pre, TauCeti.splitPrefix_comp_splitSuffix]
      · intro P _
        rw [TauCeti.pathWeight_comp, pathWeight_lRowToGrid, one_mul]
    · rw [ite_eq_right hij, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
      intro p _ heq
      exact hij (heq ▸ lFirstTurnCol_le_col p)
  have h1 : lScaffoldingMatrix T' (Fin.last m) j =
      ∑ i : Fin n, if i ≤ j then lVertStartWeightSum hm T' i j * q i else 0 := by
    rw [← hsplit]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  refine ⟨h1, ?_⟩
  rw [h1, borderingBotEntry_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij, dite_eq_left hij,
      lVertStartWeightSum_borderBotMatrix_eq_div_det hm hT hq hij]
  · rw [ite_eq_right hij, dite_eq_right hij]

/-- **Forward bottom-bordering theorem**: if `X` and `borderBotMatrix X x_last` are both totally
positive (with `0 < m`), then there exists a unique strongly positive row `q` such that
`borderBotMatrix (lCauchonOutput X) q` is the $\reflectbox{L}$-scaffolding of
`borderBotMatrix X x_last`, and `x_last` satisfies both the path-weight and minor-ratio bordering
equations. -/
theorem borderingBot_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {x_last : Fin n → ℝ} (hm : 0 < m) (hX : X.IsTotallyPositive)
    (hX' : (borderBotMatrix X x_last).IsTotallyPositive) :
    ∃! q : Fin n → ℝ,
      IsStronglyPositive q ∧
      borderBotMatrix (lCauchonOutput X) q = lCauchonOutput (borderBotMatrix X x_last) ∧
      lScaffoldingMatrix (borderBotMatrix (lCauchonOutput X) q) = borderBotMatrix X x_last ∧
      (∀ j, x_last j = ∑ i : Fin n, if i ≤ j then
        lVertStartWeightSum hm (borderBotMatrix (lCauchonOutput X) q) i j * q i else 0) ∧
      (∀ j, x_last j = borderingBotEntry X hm q j) := by
  let T := lCauchonOutput X
  let T' := lCauchonOutput (borderBotMatrix X x_last)
  have hT : IsPositiveMatrix T := lCauchonOutput_isPositiveMatrix hX
  have hT' : IsPositiveMatrix T' := lCauchonOutput_isPositiveMatrix hX'
  have hXT : lScaffoldingMatrix T = X := lScaffoldingMatrix_lCauchonOutput hX
  have hX'T' : lScaffoldingMatrix T' = borderBotMatrix X x_last :=
    lScaffoldingMatrix_lCauchonOutput hX'
  have hT'_eq : borderBotMatrix T (T' (Fin.last m)) = T' :=
    (lCauchonOutput_borderBotMatrix X x_last).symm
  let q : Fin n → ℝ := T' (Fin.last m)
  have hq : IsStronglyPositive q := fun j ↦ hT' (Fin.last m) j
  have hrow := fun j ↦ lScaffoldingMatrix_borderBotMatrix_last_row hm hT hq j
  refine ⟨q, ⟨hq, hT'_eq, hT'_eq.symm ▸ hX'T', ?_, ?_⟩, ?_⟩
  · intro j
    have h0 := (hrow j).1
    rw [hT'_eq, hX'T', borderBotMatrix_last] at h0
    simpa [T, q, hT'_eq] using h0
  · intro j
    have h0 := (hrow j).2
    rw [hT'_eq, hX'T', borderBotMatrix_last, hXT] at h0
    exact h0
  · rintro q' ⟨hq', _, hscaff, _, _⟩
    have hpos' : IsPositiveMatrix (borderBotMatrix T q') :=
      (isPositiveMatrix_borderBotMatrix_iff T q').mpr ⟨hT, hq'⟩
    have hcauch : borderBotMatrix T q' = T' := by
      rw [← lCauchonOutput_lScaffoldingMatrix hpos', hscaff]
    ext j
    simpa [q] using congrArg (fun M : Matrix (Fin (m + 1)) (Fin n) ℝ ↦ M (Fin.last m) j) hcauch

/-- **Converse bottom-bordering theorem**: for any totally positive matrix `X` (`0 < m`) and
strongly positive vector `q`, bordering `X` on the bottom by `borderingBotEntry X hm q` yields a
totally positive matrix whose $\reflectbox{L}$-Cauchon output is
`borderBotMatrix (lCauchonOutput X) q`. -/
theorem isTotallyPositive_borderBotMatrix_of_stronglyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {q : Fin n → ℝ} (hm : 0 < m) (hX : X.IsTotallyPositive)
    (hq : IsStronglyPositive q) :
    (borderBotMatrix X (borderingBotEntry X hm q)).IsTotallyPositive ∧
      lCauchonOutput (borderBotMatrix X (borderingBotEntry X hm q)) =
        borderBotMatrix (lCauchonOutput X) q := by
  let T := lCauchonOutput X
  have hT : IsPositiveMatrix T := lCauchonOutput_isPositiveMatrix hX
  have hXT : lScaffoldingMatrix T = X := lScaffoldingMatrix_lCauchonOutput hX
  have hT' : IsPositiveMatrix (borderBotMatrix T q) :=
    (isPositiveMatrix_borderBotMatrix_iff T q).mpr ⟨hT, hq⟩
  have hscaff : lScaffoldingMatrix (borderBotMatrix T q) =
      borderBotMatrix X (borderingBotEntry X hm q) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      rw [borderBotMatrix_last, (lScaffoldingMatrix_borderBotMatrix_last_row hm hT hq j).2, hXT]
    | cast i =>
      rw [borderBotMatrix_castSucc, lScaffoldingMatrix_borderBotMatrix_castSucc, hXT]
  refine ⟨?_, ?_⟩
  · rw [← hscaff]
    exact lScaffoldingMatrix_isTotallyPositive hT'
  · rw [← hscaff]
    exact lCauchonOutput_lScaffoldingMatrix hT'

/-- Bottom bordering restricts to a bijection between strongly positive vectors `q : Fin n → ℝ`
and bottom rows `x_last : Fin n → ℝ` for which `borderBotMatrix X x_last` is totally positive. -/
theorem borderingBot_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m)
    (hX : X.IsTotallyPositive) :
    Set.BijOn (borderingBotEntry X hm)
      {q : Fin n → ℝ | IsStronglyPositive q}
      {x_last : Fin n → ℝ | (borderBotMatrix X x_last).IsTotallyPositive} := by
  refine ⟨fun q hq ↦ (isTotallyPositive_borderBotMatrix_of_stronglyPositive hm hX hq).1, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hc1 := (isTotallyPositive_borderBotMatrix_of_stronglyPositive hm hX hq₁).2
    have hc2 := (isTotallyPositive_borderBotMatrix_of_stronglyPositive hm hX hq₂).2
    rw [heq, hc2] at hc1
    ext j
    simpa using
      (congrArg (fun M : Matrix (Fin (m + 1)) (Fin n) ℝ ↦ M (Fin.last m) j) hc1).symm
  · intro x_last hx
    obtain ⟨q, ⟨hq, _, _, _, hxl⟩, _⟩ := borderingBot_of_isTotallyPositive hm hX hx
    exact ⟨q, hq, (funext hxl).symm⟩

/-- Characterization of totally positive bottom borderings of a totally positive matrix `X`. -/
theorem isTotallyPositive_borderBotMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hm : 0 < m) (hX : X.IsTotallyPositive) (x_last : Fin n → ℝ) :
    (borderBotMatrix X x_last).IsTotallyPositive ↔
      ∃ q : Fin n → ℝ, IsStronglyPositive q ∧ x_last = borderingBotEntry X hm q := by
  constructor
  · intro hx
    obtain ⟨q, hq, h⟩ := (borderingBot_bijOn hm hX).surjOn hx
    exact ⟨q, hq, h.symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact (isTotallyPositive_borderBotMatrix_of_stronglyPositive hm hX hq).1

end BottomBordering

end Papers.arxiv_2109_06369
