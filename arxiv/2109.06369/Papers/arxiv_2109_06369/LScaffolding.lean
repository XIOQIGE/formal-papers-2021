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

public import Papers.arxiv_2109_06369.GammaCauchon
import Papers.arxiv_2109_06369.GammaMinors

/-!
# L-Digraph, L-Cauchon Algorithm, and L-Minors (`arXiv:2109.06369v1`)

This module formalizes Section 3.4 ($\reflectbox{L}$-scaffoldings) of Karel Casteels,
*Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`): the direct
$\reflectbox{L}$-digraph $G^{\reflectbox{\SMALL L}}_{m,n}(T)$, its walk-reversal equivalence to
$G^\Gamma_{n,m}(T^\tau)$, the alternating turn-weight formula and 3 x 3 example, the direct
$\reflectbox{L}$-Cauchon deleting derivations algorithm and
bijection, and the $\reflectbox{L}$-analogues of LGV, total positivity,
contiguous prefix minor products, and minor ratios.

## Main declarations

* Direct $\reflectbox{L}$-digraph & scaffolding: `LVertex`, `lDigraph`, `lDigraph_isAcyclic`,
  `lEdgeWeight`, `lScaffoldingMatrix`, `lRowToGrid`, `lGridToCol`, `primaryLPath`,
  `pathWeight_primaryLPath`.
* Walk-reversal duality: `lVertexToGamma`, `gammaVertexToL`, `lWalkToGamma`, `gammaWalkToL`,
  `lWalkEquivGammaRev`, `pathWeight_lEdgeWeight_eq_gammaEdgeWeight`,
  `lScaffoldingMatrix_eq_antitranspose`.
* Turns & 3 x 3 example: `isLVertStep`, `lTripleTurn`, `lPathTurnSeq`, `lPathTurnWeight`,
  `lLTurnCount`, `lGammaTurnCount`, `lTurnWeightFormula_of_ne_zero`, `lTurnWeightFormula`,
  `lScaffoldingMatrix_finThree_formula`.
* Direct $\reflectbox{L}$-Cauchon algorithm & bijection: `lCauchonStep`, `lCauchonIdx`,
  `lCauchonAt_rowLt`, `lCauchonAt_colLt`, `lCauchonAt`, `lCauchonMatrix`, `lCauchonOutput`,
  `antitranspose_lCauchonOutput`, `lCauchonOutput_submatrix_castSucc`,
  `lCauchonAt_isPositiveMatrix`, `lCauchonMatrix_partialTP`, `lCauchonAt_lScaffoldingMatrix_eq_sum`,
  `lCauchonOutput_lScaffoldingMatrix`, `lScaffoldingMatrix_isTotallyPositive`,
  `lScaffoldingMatrix_lCauchonOutput`, `lScaffoldingMatrix_bijOn`,
  `isTotallyPositive_iff_exists_lScaffolding`, `lCauchonAt_example1X_step1`,
  `lCauchonOutput_example1X`, `example1X_lScaffolding_and_pathSum`.
* $\reflectbox{L}$-LGV & prefix minor ratios:
  `det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting`, `isTotallyPositive_lScaffoldingMatrix`,
  `eq_primaryLPathTuple_of_prefix`, `det_prefixSubmatrix_lScaffoldingMatrix`, `lFirstTurnCol`,
  `lBoundedTotalWeight`, `lBoundedTotalWeight_eq_totalPathWeight`,
  `det_extPrefixSubmatrix_lScaffoldingMatrix_of_ne_zero`, `lBoundedTotalWeight_div_eq_div_det`,
  `lScaffolding_entry_eq_div_det`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 3.4:
  - Digraph & turn-weight formula: `LVertex`, `lDigraph`, `lScaffoldingMatrix`,
    `lTurnWeightFormula`.
  - `\label{3x3Example2}`: `lScaffoldingMatrix_finThree_formula`.
  - $\reflectbox{L}$-Cauchon Algorithm & `\label{Leexample1}`: `lCauchonStep`, `lCauchonAt`,
    `lCauchonOutput`, `lCauchonAt_example1X_step1`, `lCauchonOutput_example1X`,
    `lScaffoldingMatrix_bijOn`.
  - $\reflectbox{L}$-analogues of `\label{lindstrom}`,
    `\label{LindstromCor2}`: `det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting`,
    `isTotallyPositive_lScaffoldingMatrix`, `lBoundedTotalWeight_div_eq_div_det`,
    `lScaffolding_entry_eq_div_det`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2109_06369
open scoped Matrix BigOperators

/-- Transport the endpoints of a directed walk along endpoint equalities. -/
def lCastWalk {V : Type*} {Q : V → V → Type*} {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : TauCeti.ArrowWalk Q x₁ y₁) : TauCeti.ArrowWalk Q x₂ y₂ := hx ▸ hy ▸ p
@[simp] theorem vertices_lCastWalk {V : Type*} {Q : V → V → Type*} {x₁ x₂ y₁ y₂ : V}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : TauCeti.ArrowWalk Q x₁ y₁) :
    (lCastWalk hx hy p).vertices = p.vertices := by subst hx hy; rfl
@[simp] theorem pathWeight_lCastWalk {V R : Type*} {Q : V → V → Type*} [Monoid R]
    (w : ∀ x y, Q x y → R) {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : TauCeti.ArrowWalk Q x₁ y₁) :
    TauCeti.pathWeight w (lCastWalk hx hy p) = TauCeti.pathWeight w p := by subst hx hy; rfl

/-! ### 1. The $\reflectbox{L}$-digraph and scaffolding matrix -/

section LGraph
/-- Vertices of the $\reflectbox{L}$-digraph `G^L_{m,n}(T)`: internal grid vertices `(i, j)`,
row sources `row i`, and column sinks `col j`. -/
inductive LVertex (m n : ℕ) : Type
  | grid (i : Fin m) (j : Fin n) | row (i : Fin m) | col (j : Fin n) deriving DecidableEq
/-- Canonical equivalence between `LVertex m n` and `(Fin m × Fin n) ⊕ Fin m ⊕ Fin n`. -/
def lVertexEquivSum (m n : ℕ) : LVertex m n ≃ (Fin m × Fin n) ⊕ Fin m ⊕ Fin n where
  toFun
    | .grid i j => Sum.inl (i, j) | .row i => Sum.inr (Sum.inl i) | .col j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (i, j) => .grid i j | Sum.inr (Sum.inl i) => .row i | Sum.inr (Sum.inr j) => .col j
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | _ | _ <;> rfl
instance instFintypeLVertex (m n : ℕ) : Fintype (LVertex m n) :=
  Fintype.ofEquiv _ (lVertexEquivSum m n).symm
/-- Adjacency predicate of the $\reflectbox{L}$-digraph `G^L_{m,n}`. -/
def lAdj (m n : ℕ) : LVertex m n → LVertex m n → Prop
  | .row i, .grid i' j' => i = i' ∧ j'.1 = 0
  | .grid i₁ j₁, .grid i₂ j₂ => (i₁ = i₂ ∧ j₁.1 + 1 = j₂.1) ∨ (i₂.1 + 1 = i₁.1 ∧ j₁ = j₂)
  | .grid i j, .col j' => i.1 = 0 ∧ j = j' | _, _ => False
/-- The $\reflectbox{L}$-digraph `G^L_{m,n}` on `LVertex m n`. -/
def lDigraph (m n : ℕ) : Digraph (LVertex m n) where Adj := lAdj m n
theorem lDigraph_def (m n : ℕ) : lDigraph m n = ⟨lAdj m n⟩ := rfl
@[simp, grind =] theorem lDigraph_adj_row_grid {m n : ℕ} (i i' : Fin m) (j' : Fin n) :
    (lDigraph m n).Adj (.row i) (.grid i' j') ↔ i = i' ∧ j'.1 = 0 := Iff.rfl
@[simp, grind =] theorem lDigraph_adj_grid_grid {m n : ℕ} (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (lDigraph m n).Adj (.grid i₁ j₁) (.grid i₂ j₂) ↔
      (i₁ = i₂ ∧ j₁.1 + 1 = j₂.1) ∨ (i₂.1 + 1 = i₁.1 ∧ j₁ = j₂) := Iff.rfl
@[simp, grind =] theorem lDigraph_adj_grid_col {m n : ℕ} (i : Fin m) (j j' : Fin n) :
    (lDigraph m n).Adj (.grid i j) (.col j') ↔ i.1 = 0 ∧ j = j' := Iff.rfl
@[simp] theorem not_lDigraph_adj_col {m n : ℕ} (j : Fin n) (y : LVertex m n) :
    ¬ (lDigraph m n).Adj (.col j) y := by cases y <;> simp [lDigraph, lAdj]
@[simp] theorem not_lDigraph_adj_row {m n : ℕ} (x : LVertex m n) (i : Fin m) :
    ¬ (lDigraph m n).Adj x (.row i) := by cases x <;> simp [lDigraph, lAdj]
@[simp] theorem not_lDigraph_adj_row_col {m n : ℕ} (i : Fin m) (j : Fin n) :
    ¬ (lDigraph m n).Adj (.row i) (.col j) := id
/-- Strict topological rank on `LVertex m n`. -/
def lRank {m n : ℕ} : LVertex m n → ℕ
  | .row i => m - 1 - i.1 | .grid i j => (m - 1 - i.1) + (j.1 + 1) | .col j => m + (j.1 + 1)
theorem lRank_lt_of_adj {m n : ℕ} {x y : LVertex m n}
    (h : (lDigraph m n).Adj x y) : lRank x < lRank y := by
  cases x with
  | row _ => cases y with | grid _ _ => obtain ⟨rfl, _⟩ := h; simp [lRank] | _ => cases h
  | grid i₁ _ => cases y with
    | grid _ _ => rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> (simp [lRank]; have := i₁.isLt; omega)
    | col _ => obtain ⟨_, rfl⟩ := h; simp [lRank]; omega | row _ => cases h
  | col _ => cases y <;> cases h
theorem lRank_lt_of_transGen {m n : ℕ} {x y : LVertex m n}
    (h : Relation.TransGen (lDigraph m n).Adj x y) : lRank x < lRank y := by
  induction h with
  | single hadj => exact lRank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (lRank_lt_of_adj hadj)
/-- The $\reflectbox{L}$-digraph `lDigraph m n` is acyclic. -/
theorem lDigraph_isAcyclic (m n : ℕ) : (lDigraph m n).IsAcyclic :=
  fun _ hv ↦ lt_irrefl _ (lRank_lt_of_transGen hv)
/-- Quiver-level acyclicity witness for `lDigraph m n`. -/
theorem lQuiver_isAcyclic (m n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (LVertex m n) ⟨(lDigraph m n).AdjHom⟩ :=
  Digraph.isAcyclic_iff_quiverIsAcyclic.mp (lDigraph_isAcyclic m n)
/-- Edge weight function on `lDigraph m n`: `(row i, grid i 0)` and horizontal edges carry `1`,
upward vertical edges `(grid i₁ j, grid i₂ j)` carry `T i₁ j * (T i₂ j)⁻¹`, and exit edges
`(grid 0 j, col j)` carry `T 0 j`. -/
noncomputable def lEdgeWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (x y : LVertex m n) (_ : (lDigraph m n).AdjHom x y) : ℝ := match x, y with
  | .row _, .grid _ _ => 1
  | .grid i₁ _, .grid i₂ j₂ => if i₁ = i₂ then 1 else T i₁ j₂ * (T i₂ j₂)⁻¹
  | .grid i j, .col _ => T i j | _, _ => 1
theorem lEdgeWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (x y : LVertex m n)
    (e : (lDigraph m n).AdjHom x y) : lEdgeWeight T x y e = match x, y with
      | .row _, .grid _ _ => 1
      | .grid i₁ _, .grid i₂ j₂ => if i₁ = i₂ then 1 else T i₁ j₂ * (T i₂ j₂)⁻¹
      | .grid i j, .col _ => T i j | _, _ => 1 := rfl
@[simp, grind =] theorem lEdgeWeight_row_grid {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i i' : Fin m) (j' : Fin n) (e : (lDigraph m n).AdjHom (.row i) (.grid i' j')) :
    lEdgeWeight T (.row i) (.grid i' j') e = 1 := rfl
@[simp, grind =] theorem lEdgeWeight_grid_grid {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (e : (lDigraph m n).AdjHom (.grid i₁ j₁) (.grid i₂ j₂)) :
    lEdgeWeight T (.grid i₁ j₁) (.grid i₂ j₂) e =
      if i₁ = i₂ then 1 else T i₁ j₂ * (T i₂ j₂)⁻¹ := rfl
@[simp, grind =] theorem lEdgeWeight_grid_col {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j j' : Fin n) (e : (lDigraph m n).AdjHom (.grid i j) (.col j')) :
    lEdgeWeight T (.grid i j) (.col j') e = T i j := rfl
theorem lEdgeWeight_pos {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    {x y : LVertex m n} (e : (lDigraph m n).AdjHom x y) : 0 < lEdgeWeight T x y e := by
  cases x <;> cases y <;> simp only [lEdgeWeight] <;> first
    | exact hT _ _ | (split_ifs; exacts [one_pos, mul_pos (hT _ _) (inv_pos.mpr (hT _ _))])
    | exact one_pos
theorem pathWeight_lEdgeWeight_pos {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    0 < TauCeti.pathWeight (lEdgeWeight T) p := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [TauCeti.pathWeight_cons]; exact mul_pos ih (lEdgeWeight_pos hT e)
/-- The $\reflectbox{L}$-scaffolding matrix `X^L(T)` of an `m × n` matrix `T`: entry `(i, j)` is
the total path weight from `row i` to `col j` in `lDigraph m n`. -/
noncomputable def lScaffoldingMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
  TauCeti.totalPathWeight (lQuiver_isAcyclic m n) (lEdgeWeight T) (.row i) (.col j)
theorem lScaffoldingMatrix_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    lScaffoldingMatrix T = Matrix.of fun i j ↦ TauCeti.totalPathWeight
      (lQuiver_isAcyclic m n) (lEdgeWeight T) (.row i) (.col j) := rfl
@[simp, grind =] theorem lScaffoldingMatrix_apply {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : lScaffoldingMatrix T i j = TauCeti.totalPathWeight
      (lQuiver_isAcyclic m n) (lEdgeWeight T) (.row i) (.col j) := rfl
theorem isPositiveMatrix_antitranspose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix (antitranspose A) ↔ IsPositiveMatrix A :=
  ⟨fun h i j ↦ by simpa [antitranspose_apply] using h (Fin.rev j) (Fin.rev i),
    fun h i j ↦ by simpa [antitranspose_apply] using h (Fin.rev j) (Fin.rev i)⟩
end LGraph
/-! ### 2. Walk-reversal duality and canonical $\reflectbox{L}$-paths -/
section WalkReversal
/-- Reducible anti-transpose vertex map `LVertex m n → GammaVertex n m`. -/
@[reducible] def lVertexToGamma {m n : ℕ} : LVertex m n → GammaVertex n m
  | .row i => .col (Fin.rev i) | .col j => .row (Fin.rev j)
  | .grid i j => .grid (Fin.rev j) (Fin.rev i)
/-- Reducible inverse anti-transpose vertex map `GammaVertex n m → LVertex m n`. -/
@[reducible] def gammaVertexToL {m n : ℕ} : GammaVertex n m → LVertex m n
  | .col i => .row (Fin.rev i) | .row j => .col (Fin.rev j)
  | .grid j i => .grid (Fin.rev i) (Fin.rev j)
@[simp] theorem gammaVertexToL_lVertexToGamma {m n : ℕ} (v : LVertex m n) :
    gammaVertexToL (lVertexToGamma v) = v := by cases v <;> simp
@[simp] theorem lVertexToGamma_gammaVertexToL {m n : ℕ} (v : GammaVertex n m) :
    lVertexToGamma (gammaVertexToL v) = v := by cases v <;> simp
theorem lVertexToGamma_injective {m n : ℕ} :
    Function.Injective (lVertexToGamma (m := m) (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg gammaVertexToL h
/-- Equivalence `LVertex m n ≃ GammaVertex n m`. -/
def lVertexEquivGamma (m n : ℕ) : LVertex m n ≃ GammaVertex n m where
  toFun := lVertexToGamma; invFun := gammaVertexToL
  left_inv := gammaVertexToL_lVertexToGamma; right_inv := lVertexToGamma_gammaVertexToL
/-- Edge reversal equivalence between `lDigraph m n` and `gammaDigraph n m`. -/
theorem lAdj_iff_gammaAdj_rev {m n : ℕ} (u v : LVertex m n) : (lDigraph m n).Adj u v ↔
      (gammaDigraph n m).Adj (lVertexToGamma v) (lVertexToGamma u) := by
  cases u with
  | row i => cases v with
    | row _ | col _ => simp
    | grid i' j' =>
      simp only [lDigraph_adj_row_grid, lVertexToGamma, gammaDigraph_adj_grid_col, Fin.rev_inj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by have := j'.isLt; simp [Fin.val_rev, h2]; omega, h1.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2.symm, by have := j'.isLt; simp [Fin.val_rev] at h1; omega⟩⟩
  | grid i₁ j₁ => cases v with
    | row _ => simp
    | col j' =>
      simp only [lDigraph_adj_grid_col, lVertexToGamma, gammaDigraph_adj_row_grid, Fin.rev_inj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, by have := i₁.isLt; simp [Fin.val_rev, h1]; omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by have := i₁.isLt; simp [Fin.val_rev] at h2; omega, h1.symm⟩⟩
    | grid i₂ j₂ =>
      simp only [lDigraph_adj_grid_grid, lVertexToGamma, gammaDigraph_adj_grid_grid, Fin.rev_inj]
      exact ⟨fun h ↦ h.elim (fun ⟨rfl, _⟩ ↦ Or.inr ⟨by simp [Fin.val_rev]; omega, rfl⟩)
          (fun ⟨_, rfl⟩ ↦ Or.inl ⟨rfl, by simp [Fin.val_rev]; omega⟩),
        fun h ↦ h.elim (fun ⟨hj, hi⟩ ↦ Or.inr ⟨by simp [Fin.val_rev] at hi; omega, hj.symm⟩)
          (fun ⟨hj, hi⟩ ↦ Or.inl ⟨hi.symm, by simp [Fin.val_rev] at hj; omega⟩)⟩
  | col _ => cases v <;> simp
theorem gammaAdj_iff_lAdj_rev {m n : ℕ} (u v : GammaVertex n m) : (gammaDigraph n m).Adj u v ↔
      (lDigraph m n).Adj (gammaVertexToL v) (gammaVertexToL u) := by
  simpa using (lAdj_iff_gammaAdj_rev (gammaVertexToL v) (gammaVertexToL u)).symm
/-- Reversing a walk in `lDigraph m n` yields a walk in `gammaDigraph n m`. -/
def lWalkToGamma {m n : ℕ} : ∀ {x y : LVertex m n},
    TauCeti.ArrowWalk (lDigraph m n).AdjHom x y →
      TauCeti.ArrowWalk (gammaDigraph n m).AdjHom (lVertexToGamma y) (lVertexToGamma x)
  | x, _, @Quiver.Path.nil _ ⟨_⟩ _ => TauCeti.ArrowWalk.nil (lVertexToGamma x)
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨(lAdj_iff_gammaAdj_rev _ _).mp e.down⟩).comp (lWalkToGamma p)
/-- Reversing a walk in `gammaDigraph n m` yields a walk in `lDigraph m n`. -/
def gammaWalkToL {m n : ℕ} : ∀ {x y : GammaVertex n m},
    TauCeti.ArrowWalk (gammaDigraph n m).AdjHom x y →
      TauCeti.ArrowWalk (lDigraph m n).AdjHom (gammaVertexToL y) (gammaVertexToL x)
  | x, _, @Quiver.Path.nil _ ⟨_⟩ _ => TauCeti.ArrowWalk.nil (gammaVertexToL x)
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ p e =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨(gammaAdj_iff_lAdj_rev _ _).mp e.down⟩).comp (gammaWalkToL p)
@[simp] theorem vertices_lWalkToGamma {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    (lWalkToGamma p).vertices = (p.vertices.map lVertexToGamma).reverse := by
  induction p with
  | nil => simp [lWalkToGamma]
  | @cons z w p' e ih =>
    rw [lWalkToGamma, TauCeti.ArrowWalk.vertices_comp, ih, TauCeti.ArrowWalk.vertices_cons]; simp
@[simp] theorem vertices_gammaWalkToL {m n : ℕ} {x y : GammaVertex n m}
    (q : TauCeti.ArrowWalk (gammaDigraph n m).AdjHom x y) :
    (gammaWalkToL q).vertices = (q.vertices.map gammaVertexToL).reverse := by
  induction q with
  | nil => simp [gammaWalkToL]
  | @cons z w q' e ih =>
    rw [gammaWalkToL, TauCeti.ArrowWalk.vertices_comp, ih, TauCeti.ArrowWalk.vertices_cons]; simp
theorem lWalkToGamma_injective {m n : ℕ} {x y : LVertex m n} :
    Function.Injective (lWalkToGamma (m := m) (n := n) (x := x) (y := y)) := by
  intro p₁ p₂ h; have hv := congrArg TauCeti.ArrowWalk.vertices h
  rw [vertices_lWalkToGamma, vertices_lWalkToGamma] at hv
  exact TauCeti.ArrowWalk.vertices_injective
    ((List.map_injective_iff.mpr lVertexToGamma_injective) (List.reverse_injective hv))
@[simp] theorem lWalkToGamma_lCastWalk_gammaWalkToL {m n : ℕ} {x y : LVertex m n}
    (q : TauCeti.ArrowWalk (gammaDigraph n m).AdjHom (lVertexToGamma y) (lVertexToGamma x)) :
    lWalkToGamma (lCastWalk (gammaVertexToL_lVertexToGamma x)
      (gammaVertexToL_lVertexToGamma y) (gammaWalkToL q)) = q := by
  apply TauCeti.ArrowWalk.vertices_injective; simp [Function.comp_def]
theorem lWalkToGamma_comp {m n : ℕ} {x y z : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y)
    (q : TauCeti.ArrowWalk (lDigraph m n).AdjHom y z) :
    lWalkToGamma (p.comp q) = (lWalkToGamma q).comp (lWalkToGamma p) := by
  apply TauCeti.ArrowWalk.vertices_injective
  have hq : (q.vertices.map lVertexToGamma).reverse = (lWalkToGamma q).vertices.dropLast ++
      [lVertexToGamma y] := (vertices_lWalkToGamma q).symm.trans
    (@_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph n m).AdjHom⟩ _ _ _).symm
  have hp : p.vertices.map lVertexToGamma = p.vertices.dropLast.map lVertexToGamma ++
      [lVertexToGamma y] := by rw [← List.map_singleton, ← List.map_append,
    @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(lDigraph m n).AdjHom⟩ _ _ p]
  rw [vertices_lWalkToGamma, TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_comp,
    vertices_lWalkToGamma, vertices_lWalkToGamma, List.map_append, List.reverse_append, hq, hp]
  simp [List.append_assoc]
/-- Walk-reversal bijection between `ArrowWalk (lDigraph m n).AdjHom x y` and
`ArrowWalk (gammaDigraph n m).AdjHom (lVertexToGamma y) (lVertexToGamma x)`. -/
def lWalkEquivGammaRev {m n : ℕ} (x y : LVertex m n) :
    TauCeti.ArrowWalk (lDigraph m n).AdjHom x y ≃
      TauCeti.ArrowWalk (gammaDigraph n m).AdjHom (lVertexToGamma y) (lVertexToGamma x) where
  toFun := lWalkToGamma
  invFun q := lCastWalk (gammaVertexToL_lVertexToGamma x) (gammaVertexToL_lVertexToGamma y)
    (gammaWalkToL q)
  left_inv p := by apply lWalkToGamma_injective; simp
  right_inv q := by simp
/-- Walk reversal preserves path weights unconditionally between `lEdgeWeight T` and
`gammaEdgeWeight (antitranspose T)`. -/
theorem pathWeight_lEdgeWeight_eq_gammaEdgeWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    {x y : LVertex m n} (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    TauCeti.pathWeight (lEdgeWeight T) p =
      TauCeti.pathWeight (gammaEdgeWeight (antitranspose T)) (lWalkToGamma p) := by
  induction p with
  | nil => simp [lWalkToGamma]
  | @cons z w p' e ih =>
    rw [TauCeti.pathWeight_cons, lWalkToGamma, TauCeti.pathWeight_comp, TauCeti.pathWeight_cons,
      TauCeti.pathWeight_nil, one_mul, ih, mul_comm]; congr 1; have hadj := e.down
    cases z with
    | row _ => cases w with
      | row _ => exact absurd hadj (not_lDigraph_adj_row _ _)
      | col _ => exact absurd hadj (not_lDigraph_adj_row_col _ _) | grid _ _ => rfl
    | col _ => exact absurd hadj (not_lDigraph_adj_col _ _)
    | grid i₁ j₁ => cases w with
      | row _ => exact absurd hadj (not_lDigraph_adj_row _ _)
      | col _ => simp [lEdgeWeight_grid_col, gammaEdgeWeight_row_grid, antitranspose_apply]
      | grid i₂ j₂ =>
        rcases (lDigraph_adj_grid_grid i₁ i₂ j₁ j₂).mp hadj with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
        · have hjne : Fin.rev j₂ ≠ Fin.rev j₁ := fun h ↦ by have := Fin.rev_inj.mp h; omega
          simp [lEdgeWeight_grid_grid, gammaEdgeWeight_grid_grid, hjne]
        · have hine : i₁ ≠ i₂ := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
          simp [lEdgeWeight_grid_grid, gammaEdgeWeight_grid_grid, hine, antitranspose_apply]
/-- The $\reflectbox{L}$-scaffolding matrix `lScaffoldingMatrix T` equals the anti-transpose of
the $\Gamma$-scaffolding matrix `gammaScaffoldingMatrix (antitranspose T)`. -/
theorem lScaffoldingMatrix_eq_antitranspose {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    lScaffoldingMatrix T = antitranspose (gammaScaffoldingMatrix (antitranspose T)) := by
  ext i j; rw [lScaffoldingMatrix_apply, antitranspose_apply, gammaScaffoldingMatrix_apply,
    TauCeti.totalPathWeight_def, TauCeti.totalPathWeight_def]
  exact Finset.sum_bij (fun p _ ↦ lWalkToGamma p) (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ lWalkToGamma_injective h)
    (fun q _ ↦ ⟨lCastWalk (by simp) (by simp) (gammaWalkToL q), TauCeti.mem_arrowWalkFinset _ _,
      @lWalkToGamma_lCastWalk_gammaWalkToL m n (.row i) (.col j) q⟩)
    (fun p _ ↦ pathWeight_lEdgeWeight_eq_gammaEdgeWeight T p)
theorem lRow_mem_vertices_iff {m n : ℕ} {i r : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    LVertex.row r ∈ p.vertices ↔ r = i := by
  have h1 : LVertex.row r ∈ p.vertices ↔ GammaVertex.col (Fin.rev r) ∈
      (lWalkToGamma p).vertices := by
    change LVertex.row r ∈ p.vertices ↔ lVertexToGamma (LVertex.row r) ∈ (lWalkToGamma p).vertices
    rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map_of_injective lVertexToGamma_injective]
  rw [h1, col_mem_vertices_iff (lWalkToGamma p), Fin.rev_inj]
theorem lCol_mem_vertices_iff {m n : ℕ} {i : Fin m} {j c : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    LVertex.col c ∈ p.vertices ↔ c = j := by
  have h1 : LVertex.col c ∈ p.vertices ↔ GammaVertex.row (Fin.rev c) ∈
      (lWalkToGamma p).vertices := by
    change LVertex.col c ∈ p.vertices ↔ lVertexToGamma (LVertex.col c) ∈ (lWalkToGamma p).vertices
    rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map_of_injective lVertexToGamma_injective]
  rw [h1, row_mem_vertices_iff (lWalkToGamma p), Fin.rev_inj]
theorem lGrid_bounds_of_mem_vertices {m n : ℕ} {i a : Fin m} {j b : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j))
    (hab : LVertex.grid a b ∈ p.vertices) : a ≤ i ∧ b ≤ j := by
  have h1 : GammaVertex.grid (Fin.rev b) (Fin.rev a) ∈ (lWalkToGamma p).vertices := by
    rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map]; exact ⟨.grid a b, hab, rfl⟩
  have hb := grid_bounds_of_mem_vertices (lWalkToGamma p) h1
  exact ⟨Fin.rev_le_rev.mp hb.2, Fin.rev_le_rev.mp hb.1⟩
/-- Canonical horizontal walk from `.row i` to `.grid i c`. -/
def lRowToGrid {m n : ℕ} (i : Fin m) (c : Fin n) :
    TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.grid i c) :=
  lCastWalk (by simp) (by simp) (gammaWalkToL (gammaGridToCol (Fin.rev c) (Fin.rev i)))
theorem lRowToGrid_def {m n : ℕ} (i : Fin m) (c : Fin n) : lRowToGrid i c =
    lCastWalk (by simp) (by simp) (gammaWalkToL (gammaGridToCol (Fin.rev c) (Fin.rev i))) := rfl
/-- Canonical vertical walk from `.grid a j` to `.col j`. -/
def lGridToCol {m n : ℕ} (a : Fin m) (j : Fin n) :
    TauCeti.ArrowWalk (lDigraph m n).AdjHom (.grid a j) (.col j) :=
  lCastWalk (by simp) (by simp) (gammaWalkToL (gammaRowToGrid (Fin.rev j) (Fin.rev a)))
/-- The primary $\reflectbox{L}$-path from `row i` to `col j`, turning once at `(i, j)`. -/
def primaryLPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j) :=
  (lRowToGrid i j).comp (lGridToCol i j)
theorem primaryLPath_def {m n : ℕ} (i : Fin m) (j : Fin n) :
    primaryLPath i j = (lRowToGrid i j).comp (lGridToCol i j) := rfl
theorem eq_lRowToGrid {m n : ℕ} (i : Fin m) (c : Fin n)
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.grid i c)) : p = lRowToGrid i c := by
  apply lWalkToGamma_injective; rw [eq_gammaGridToCol (Fin.rev c) (Fin.rev i) (lWalkToGamma p),
    lRowToGrid, lWalkToGamma_lCastWalk_gammaWalkToL]
theorem eq_lGridToCol {m n : ℕ} (a : Fin m) (j : Fin n)
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.grid a j) (.col j)) : p = lGridToCol a j := by
  apply lWalkToGamma_injective; rw [eq_gammaRowToGrid (Fin.rev j) (Fin.rev a) (lWalkToGamma p),
    lGridToCol, lWalkToGamma_lCastWalk_gammaWalkToL]
@[simp] theorem pathWeight_lRowToGrid {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (c : Fin n) : TauCeti.pathWeight (lEdgeWeight T) (lRowToGrid i c) = 1 := by
  rw [pathWeight_lEdgeWeight_eq_gammaEdgeWeight, lRowToGrid,
    lWalkToGamma_lCastWalk_gammaWalkToL, pathWeight_gammaGridToCol]
@[simp] theorem lWalkToGamma_primaryLPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    lWalkToGamma (primaryLPath i j) = primaryGammaPath (Fin.rev j) (Fin.rev i) := by
  rw [primaryLPath_def, lWalkToGamma_comp, lGridToCol, lRowToGrid,
    lWalkToGamma_lCastWalk_gammaWalkToL, lWalkToGamma_lCastWalk_gammaWalkToL, primaryGammaPath_def]
theorem pathWeight_primaryLPath_of_ne_zero {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : ∀ a b, T a b ≠ 0) (i : Fin m) (j : Fin n) :
    TauCeti.pathWeight (lEdgeWeight T) (primaryLPath i j) = T i j := by
  rw [pathWeight_lEdgeWeight_eq_gammaEdgeWeight, lWalkToGamma_primaryLPath,
    pathWeight_primaryGammaPath_of_ne_zero (fun a b ↦ by simpa [antitranspose_apply] using hT _ _),
    antitranspose_apply, Fin.rev_rev, Fin.rev_rev]
theorem pathWeight_primaryLPath {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) :
    TauCeti.pathWeight (lEdgeWeight T) (primaryLPath i j) = T i j :=
  pathWeight_primaryLPath_of_ne_zero (fun a b ↦ (hT a b).ne') i j
end WalkReversal
/-! ### 3. Turn weights and Example `\label{3x3Example2}` ($\reflectbox{L}$-version) -/
section LTurns
/-- Step direction helper on `LVertex m n`: `true` on vertical edges, `false` on horizontal. -/
def isLVertStep {m n : ℕ} : LVertex m n → LVertex m n → Bool
  | .grid i₁ _, .grid i₂ _ => i₁ != i₂ | _, .col _ => true | _, _ => false
/-- Turn classification of a triple `(u, v, w)` in `lDigraph m n`: `some (a, b, true)` at an
$\reflectbox{L}$-turn (horizontal → vertical), `some (a, b, false)` at a $\Gamma$-turn (vertical
→ horizontal), else `none`. -/
def lTripleTurn {m n : ℕ} : LVertex m n → LVertex m n → LVertex m n → Option (Fin m × Fin n × Bool)
  | .row _, .grid a b, .grid a' _ => if a != a' then some (a, b, true) else none
  | .row _, .grid a b, .col _ => some (a, b, true)
  | .grid i₁ _, .grid a b, .grid i₂ _ => if i₁ == a && i₂ != a then some (a, b, true)
    else if i₁ != a && i₂ == a then some (a, b, false) else none
  | .grid i₁ _, .grid a b, .col _ => if i₁ == a then some (a, b, true) else none
  | _, _, _ => none
/-- Sequence of $\reflectbox{L}$-turns (`true`) and $\Gamma$-turns (`false`) along a vertex list. -/
def lVerticesTurnSeq {m n : ℕ} : List (LVertex m n) → List (Fin m × Fin n × Bool)
  | u :: v :: w :: t => (lTripleTurn u v w).toList ++ lVerticesTurnSeq (v :: w :: t)
  | _ => []
/-- Turn sequence of a walk `p` in `lDigraph m n`. -/
def lPathTurnSeq {m n : ℕ} {x y : LVertex m n} (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    List (Fin m × Fin n × Bool) := lVerticesTurnSeq p.vertices
/-- Alternating turn-weight product `∏ T(L_k) / ∏ T(Γ_k)` along a walk `p` in `lDigraph m n`. -/
noncomputable def lPathTurnWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : ℝ :=
  ((lPathTurnSeq p).map fun t ↦ if t.2.2 then T t.1 t.2.1 else (T t.1 t.2.1)⁻¹).prod
/-- Number of $\reflectbox{L}$-turns along a walk `p` in `lDigraph m n`. -/
def lLTurnCount {m n : ℕ} {x y : LVertex m n} (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    ℕ := (lPathTurnSeq p).countP fun t ↦ t.2.2
/-- Number of $\Gamma$-turns along a walk `p` in `lDigraph m n`. -/
def lGammaTurnCount {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : ℕ := (lPathTurnSeq p).countP fun t ↦ !t.2.2
theorem lPathTurnSeq_def {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    lPathTurnSeq p = lVerticesTurnSeq p.vertices := rfl
theorem lPathTurnWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : lPathTurnWeight T p =
      ((lPathTurnSeq p).map fun t ↦ if t.2.2 then T t.1 t.2.1 else (T t.1 t.2.1)⁻¹).prod := rfl
private lemma lTripleTurn_adj_step {m n : ℕ} {u y : LVertex m n} {a : Fin m} {b : Fin n}
    (h1 : (lDigraph m n).Adj u (.grid a b)) (h2 : (lDigraph m n).Adj (.grid a b) y) :
    lTripleTurn u (.grid a b) y = if isLVertStep u (.grid a b) == isLVertStep (.grid a b) y
      then none else some (a, b, isLVertStep (.grid a b) y) := by
  cases u with
  | col _ => exact absurd h1 (not_lDigraph_adj_col _ _)
  | row _ => cases y with
    | row _ => exact absurd h2 (not_lDigraph_adj_row _ _) | col _ => rfl
    | grid a' _ => by_cases ha : a = a' <;> simp [lTripleTurn, isLVertStep, bne_iff_ne, ha]
  | grid i₁ _ => cases y with
    | row _ => exact absurd h2 (not_lDigraph_adj_row _ _)
    | col _ => by_cases hi : i₁ = a <;> simp [lTripleTurn, isLVertStep, hi]
    | grid i₂ _ =>
      by_cases hi : i₁ = a <;> by_cases ha : a = i₂
      · subst hi ha; simp [lTripleTurn, isLVertStep]
      · subst hi; simp [lTripleTurn, isLVertStep, bne_iff_ne, ha, Ne.symm ha]
      · subst ha; simp [lTripleTurn, isLVertStep, bne_iff_ne, hi]
      · simp [lTripleTurn, isLVertStep, beq_iff_eq, bne_iff_ne.mpr hi, bne_iff_ne.mpr ha, hi,
          Ne.symm ha]
private lemma isGammaVertStep_row_grid {m n : ℕ} (i a : Fin m) (b : Fin n) :
    isGammaVertStep (.row i) (.grid a b) = false := rfl
private lemma isGammaVertStep_grid_grid {m n : ℕ} (a₁ a₂ : Fin m) (b₁ b₂ : Fin n) :
    isGammaVertStep (.grid a₁ b₁) (.grid a₂ b₂) = (a₁ != a₂) := rfl
private lemma gammaTripleTurn_row_grid {m n : ℕ} (i a a' : Fin m) (b b' : Fin n) :
    gammaTripleTurn (.row i) (.grid a b) (.grid a' b') =
      if a != a' then some (a, b, true) else none := rfl
private lemma gammaTripleTurn_grid_grid {m n : ℕ} (i₁ a i₂ : Fin m) (j₁ b j₂ : Fin n) :
    gammaTripleTurn (.grid i₁ j₁) (.grid a b) (.grid i₂ j₂) = if i₁ == a && i₂ != a then
      some (a, b, true) else if i₁ != a && i₂ == a then some (a, b, false) else none := rfl
private lemma gammaTripleTurn_grid_col {m n : ℕ} (i₁ a : Fin m) (j₁ b j₂ : Fin n) :
    gammaTripleTurn (.grid i₁ j₁) (.grid a b) (.col j₂) =
      if i₁ == a then some (a, b, true) else none := rfl
private lemma isLVertStep_eq_not_isGammaVertStep {m n : ℕ} {u v : LVertex m n}
    (h : (lDigraph m n).Adj u v) :
    isLVertStep u v = !isGammaVertStep (lVertexToGamma v) (lVertexToGamma u) := by
  cases u with
  | col _ => exact absurd h (not_lDigraph_adj_col _ _)
  | row _ => cases v with
    | grid _ _ => rfl | row _ => exact absurd h (not_lDigraph_adj_row _ _)
    | col _ => exact absurd h (not_lDigraph_adj_row_col _ _)
  | grid i₁ j₁ => cases v with
    | row _ => exact absurd h (not_lDigraph_adj_row _ _) | col _ => rfl
    | grid i₂ j₂ =>
      rcases (lDigraph_adj_grid_grid i₁ i₂ j₁ j₂).mp h with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
      · have hjne : Fin.rev j₂ ≠ Fin.rev j₁ := fun h' ↦ by have := Fin.rev_inj.mp h'; omega
        simp [isLVertStep, isGammaVertStep_grid_grid, hjne]
      · have hine : i₁ ≠ i₂ := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
        simp [isLVertStep, isGammaVertStep_grid_grid, hine]
private lemma gammaTripleTurn_adj_step' {m n : ℕ} {u y : GammaVertex m n} {a : Fin m} {b : Fin n}
    (h₀ : (gammaDigraph m n).Adj u (.grid a b)) (h₁ : (gammaDigraph m n).Adj (.grid a b) y) :
    gammaTripleTurn u (.grid a b) y = if isGammaVertStep u (.grid a b) ==
      isGammaVertStep (.grid a b) y then none else some (a, b, isGammaVertStep (.grid a b) y) := by
  cases u with
  | col _ => exact absurd h₀ (not_gammaDigraph_adj_col _ _)
  | row _ => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _) | col _ => rfl
    | grid a' _ => by_cases ha : a = a' <;> simp [gammaTripleTurn_row_grid,
        isGammaVertStep_row_grid, isGammaVertStep_grid_grid, bne_iff_ne, ha]
  | grid i₁ _ => cases y with
    | row _ => exact absurd h₁ (not_gammaDigraph_adj_row _ _)
    | col _ => by_cases hi : i₁ = a <;> simp [gammaTripleTurn_grid_col,
        isGammaVertStep_grid_grid, bne_iff_ne, hi]
    | grid i₂ _ =>
      by_cases hi : i₁ = a <;> by_cases ha : a = i₂
      · subst hi ha; simp [gammaTripleTurn_grid_grid, isGammaVertStep_grid_grid]
      · subst hi; simp [gammaTripleTurn_grid_grid, isGammaVertStep_grid_grid,
          bne_iff_ne, ha, Ne.symm ha]
      · subst ha; simp [gammaTripleTurn_grid_grid, isGammaVertStep_grid_grid, bne_iff_ne, hi]
      · simp [gammaTripleTurn_grid_grid, isGammaVertStep_grid_grid, beq_iff_eq,
          bne_iff_ne.mpr hi, bne_iff_ne.mpr ha, hi, Ne.symm ha]
private lemma gammaTripleTurn_lVertexToGamma {m n : ℕ} {u v w : LVertex m n}
    (h1 : (lDigraph m n).Adj u v) (h2 : (lDigraph m n).Adj v w) :
    gammaTripleTurn (lVertexToGamma w) (lVertexToGamma v) (lVertexToGamma u) =
      (lTripleTurn u v w).map fun t ↦ (Fin.rev t.2.1, Fin.rev t.1, t.2.2) := by
  cases v with
  | row _ => exact absurd h1 (not_lDigraph_adj_row _ _)
  | col _ => exact absurd h2 (not_lDigraph_adj_col _ _)
  | grid a b =>
    rw [gammaTripleTurn_adj_step' ((lAdj_iff_gammaAdj_rev _ _).mp h2)
        ((lAdj_iff_gammaAdj_rev _ _).mp h1), lTripleTurn_adj_step h1 h2,
      isLVertStep_eq_not_isGammaVertStep h1, isLVertStep_eq_not_isGammaVertStep h2]
    cases isGammaVertStep (lVertexToGamma w) (GammaVertex.grid b.rev a.rev) <;>
      cases isGammaVertStep (GammaVertex.grid b.rev a.rev) (lVertexToGamma u) <;> rfl
private lemma gammaVerticesTurnSeq_append_three' {m n : ℕ} :
    ∀ (l : List (GammaVertex m n)) (u v w : GammaVertex m n),
      gammaVerticesTurnSeq (l ++ [u, v, w]) =
        gammaVerticesTurnSeq (l ++ [u, v]) ++ (gammaTripleTurn u v w).toList
  | [], _, _, _ | [_], _, _, _ | [_, _], _, _, _ => by simp [gammaVerticesTurnSeq]
  | _ :: y :: z :: t, u, v, w => by
    simp only [List.cons_append, gammaVerticesTurnSeq, List.append_assoc]
    exact congrArg _ (gammaVerticesTurnSeq_append_three' (y :: z :: t) u v w)
private lemma gammaVerticesTurnSeq_map_reverse {m n : ℕ} :
    ∀ (lv : List (LVertex m n)), lv.IsChain (lDigraph m n).Adj →
      gammaVerticesTurnSeq (lv.map lVertexToGamma).reverse =
        ((lVerticesTurnSeq lv).map fun t ↦ (Fin.rev t.2.1, Fin.rev t.1, t.2.2)).reverse
  | [], _ | [_], _ | [_, _], _ => by simp [lVerticesTurnSeq, gammaVerticesTurnSeq]
  | u :: v :: w :: t, hc => by
    rw [List.isChain_cons_cons] at hc; obtain ⟨huv, hc2⟩ := hc; rw [List.isChain_cons_cons] at hc2
    have ih := gammaVerticesTurnSeq_map_reverse (v :: w :: t) (List.isChain_cons_cons.mpr hc2)
    have hmap : ((u :: v :: w :: t).map lVertexToGamma).reverse = (t.map lVertexToGamma).reverse ++
        [lVertexToGamma w, lVertexToGamma v, lVertexToGamma u] := by simp [List.append_assoc]
    have hmap' : ((v :: w :: t).map lVertexToGamma).reverse = (t.map lVertexToGamma).reverse ++
        [lVertexToGamma w, lVertexToGamma v] := by simp [List.append_assoc]
    rw [hmap, gammaVerticesTurnSeq_append_three', ← hmap', ih, lVerticesTurnSeq, List.map_append,
      List.reverse_append, gammaTripleTurn_lVertexToGamma huv hc2.1]
    congr 1; cases lTripleTurn u v w <;> simp
/-- Reversing a walk maps its turn sequence `lPathTurnSeq p` to `gammaPathTurnSeq (lWalkToGamma p)`
in reverse order with swapped anti-transpose coordinates. -/
theorem gammaPathTurnSeq_lWalkToGamma {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : gammaPathTurnSeq (lWalkToGamma p) =
      ((lPathTurnSeq p).map fun t ↦ (Fin.rev t.2.1, Fin.rev t.1, t.2.2)).reverse := by
  rw [gammaPathTurnSeq_def, vertices_lWalkToGamma, lPathTurnSeq_def]
  exact gammaVerticesTurnSeq_map_reverse p.vertices (Digraph.isChain_vertices p)
theorem lPathTurnWeight_eq_gammaPathTurnWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    {x y : LVertex m n} (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) :
    lPathTurnWeight T p = gammaPathTurnWeight (antitranspose T) (lWalkToGamma p) := by
  rw [lPathTurnWeight_def, gammaPathTurnWeight_def, gammaPathTurnSeq_lWalkToGamma,
    ← List.map_reverse, List.map_map, List.map_reverse, List.prod_reverse]
  congr 1; exact List.map_congr_left fun t _ ↦ by dsimp; split_ifs <;> simp [antitranspose_apply]
/-- Alternating turn-weight formula `\mathrm{wt}(p) = \prod T(L_k) / \prod T(\Gamma_k)` in
`lDigraph m n` for any nonzero-entry matrix `T`. -/
theorem lTurnWeightFormula_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (hT : ∀ a b, T a b ≠ 0) {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    TauCeti.pathWeight (lEdgeWeight T) p = lPathTurnWeight T p := by
  rw [pathWeight_lEdgeWeight_eq_gammaEdgeWeight, lPathTurnWeight_eq_gammaPathTurnWeight]
  exact gammaTurnWeightFormula_of_ne_zero (antitranspose T)
    (fun a b ↦ by simpa [antitranspose_apply] using hT _ _) (lWalkToGamma p)
theorem lTurnWeightFormula {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    {i : Fin m} {j : Fin n} (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    TauCeti.pathWeight (lEdgeWeight T) p = lPathTurnWeight T p :=
  lTurnWeightFormula_of_ne_zero T (fun a b ↦ (hT a b).ne') p
theorem lLTurnCount_eq_gammaGammaTurnCount {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : lLTurnCount p =
      gammaGammaTurnCount (lWalkToGamma p) := by
  change lLTurnCount p = (gammaPathTurnSeq (lWalkToGamma p)).countP fun t ↦ t.2.2
  rw [lLTurnCount, gammaPathTurnSeq_lWalkToGamma, List.countP_reverse, List.countP_map]; rfl
theorem lGammaTurnCount_eq_gammaLTurnCount {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) : lGammaTurnCount p =
      gammaLTurnCount (lWalkToGamma p) := by
  change lGammaTurnCount p = (gammaPathTurnSeq (lWalkToGamma p)).countP fun t ↦ !t.2.2
  rw [lGammaTurnCount, gammaPathTurnSeq_lWalkToGamma, List.countP_reverse, List.countP_map]; rfl
theorem lLTurnCount_eq_gammaTurnCount_succ {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    lLTurnCount p = lGammaTurnCount p + 1 := by
  rw [lLTurnCount_eq_gammaGammaTurnCount, lGammaTurnCount_eq_gammaLTurnCount]
  exact gammaGammaTurnCount_eq_LTurnCount_succ (lWalkToGamma p)
theorem lLTurnCount_eq_one_iff {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    lLTurnCount p = 1 ↔ p = primaryLPath i j := by
  rw [lLTurnCount_eq_gammaGammaTurnCount, gammaGammaTurnCount_eq_one_iff,
    ← lWalkToGamma_primaryLPath]
  exact ⟨fun h ↦ lWalkToGamma_injective h, fun h ↦ h ▸ rfl⟩
/-- Explicit closed-form formula for the `3 × 3` $\reflectbox{L}$-scaffolding matrix `X^L(T)`. -/
theorem lScaffoldingMatrix_finThree_formula {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : IsPositiveMatrix T) : lScaffoldingMatrix T = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 2, 2 => T 2 2 + T 2 1 * (T 1 1)⁻¹ * T 1 2 + T 2 1 * (T 0 1)⁻¹ * T 0 2 +
          T 2 0 * (T 1 0)⁻¹ * T 1 2 + T 2 0 * (T 1 0)⁻¹ * T 1 1 * (T 0 1)⁻¹ * T 0 2 +
          T 2 0 * (T 0 0)⁻¹ * T 0 2
      | 2, 1 => T 2 1 + T 2 0 * (T 1 0)⁻¹ * T 1 1 + T 2 0 * (T 0 0)⁻¹ * T 0 1
      | 1, 2 => T 1 2 + T 1 1 * (T 0 1)⁻¹ * T 0 2 + T 1 0 * (T 0 0)⁻¹ * T 0 2
      | 1, 1 => T 1 1 + T 1 0 * (T 0 0)⁻¹ * T 0 1 | _, _ => T i j := by
  have hS : IsPositiveMatrix (antitranspose T) := (isPositiveMatrix_antitranspose_iff T).mpr hT
  have hpos : ∀ a b : Fin 3, T a b ≠ 0 := fun a b ↦ (hT a b).ne'
  have hrev0 : Fin.rev (0 : Fin 3) = 2 := rfl; have hrev1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have hrev2 : Fin.rev (2 : Fin 3) = 0 := rfl; have hv0 : (0 : Fin 3).1 = 0 := rfl
  have hv1 : (1 : Fin 3).1 = 1 := rfl; have hv2 : (2 : Fin 3).1 = 2 := rfl
  rw [lScaffoldingMatrix_eq_antitranspose]; ext i j
  rw [antitranspose_apply, gammaScaffoldingMatrix_finThree_formula hS]
  rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) i with rfl | rfl | rfl <;>
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) j with rfl | rfl | rfl <;>
    simp only [antitranspose_apply, Matrix.of_apply, Fin.isValue, hrev0, hrev1, hrev2,
      hv0, hv1, hv2]
  all_goals field_simp [hpos]
  ring
end LTurns
/-! ### 4. Direct $\reflectbox{L}$-Cauchon algorithm and bijection -/
section LCauchon
section LCauchonDefs
variable {m n : ℕ} {R : Type*} [Field R]
/-- Single deleting-derivations pivot step of the $\reflectbox{L}$-Cauchon algorithm at pivot
`(i, j)`: subtracts `A k j * (A i j)⁻¹ * A i l` from `(k, l)` when `i < k ∧ j < l`. -/
def lCauchonStep (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun k l ↦ if i < k ∧ j < l then A k l - A k j * (A i j)⁻¹ * A i l else A k l
theorem lCauchonStep_def (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    lCauchonStep i j A = Matrix.of fun k l ↦
      if i < k ∧ j < l then A k l - A k j * (A i j)⁻¹ * A i l else A k l := rfl
@[simp, grind =] theorem lCauchonStep_apply (i : Fin m) (j : Fin n)
    (A : Matrix (Fin m) (Fin n) R) (k : Fin m) (l : Fin n) : lCauchonStep i j A k l =
      if i < k ∧ j < l then A k l - A k j * (A i j)⁻¹ * A i l else A k l := rfl
theorem lCauchonStep_of_row_eq_last {i : Fin m} (hi : i.1 + 1 = m) (j : Fin n)
    (A : Matrix (Fin m) (Fin n) R) : lCauchonStep i j A = A := by
  ext k l; simp [show ¬ i < k from fun h ↦ by change i.1 < k.1 at h; omega]
theorem lCauchonStep_of_col_eq_last (i : Fin m) {j : Fin n} (hj : j.1 + 1 = n)
    (A : Matrix (Fin m) (Fin n) R) : lCauchonStep i j A = A := by
  ext k l; simp [show ¬ j < l from fun h ↦ by change j.1 < l.1 at h; omega]
/-- Column-major pivot step index `lCauchonIdx i j = j.1 * m + i.1` (`≺₀` order). -/
def lCauchonIdx {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ := j.1 * m + i.1
theorem lCauchonIdx_def {m n : ℕ} (i : Fin m) (j : Fin n) : lCauchonIdx i j = j.1 * m + i.1 := rfl
theorem lCauchonIdx_lt_mul {m n : ℕ} (i : Fin m) (j : Fin n) : lCauchonIdx i j < m * n := by
  have := i.2; have h1 : j.1 * m + m = (j.1 + 1) * m := by ring
  have h2 : (j.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m j.2
  rw [mul_comm m n]; dsimp [lCauchonIdx]; omega
theorem lCauchonIdx_eq_cauchonRevIdx {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.cauchonRevIdx (Fin.rev j) (Fin.rev i) = lCauchonIdx i j := by
  rw [Matrix.cauchonRevIdx_def, lCauchonIdx_def, Fin.val_rev, Fin.val_rev]
  have := i.2; have := j.2
  rw [show n - 1 - (n - (j.1 + 1)) = j.1 by omega, show m - 1 - (m - (i.1 + 1)) = i.1 by omega]
theorem lCauchonIdx_le_iff {m n : ℕ} (i k : Fin m) (j l : Fin n) :
    lCauchonIdx i j ≤ lCauchonIdx k l ↔ j.1 < l.1 ∨ (l.1 = j.1 ∧ i.1 ≤ k.1) := by
  rw [← lCauchonIdx_eq_cauchonRevIdx i j, ← lCauchonIdx_eq_cauchonRevIdx k l,
    Matrix.cauchonRevIdx_le_iff, Fin.val_rev, Fin.val_rev, Fin.val_rev, Fin.val_rev]
  have := i.2; have := k.2; have := j.2; have := l.2; omega
theorem lCauchonAt_rowLt {m n s : ℕ} (h : s < m * n) : s % m < m :=
  Nat.mod_lt s (Nat.pos_of_ne_zero (by rintro rfl; simp at h))
theorem lCauchonAt_colLt {m n s : ℕ} (h : s < m * n) : s / m < n :=
  Nat.div_lt_of_lt_mul (mul_comm m n ▸ h)
/-- State of the direct $\reflectbox{L}$-Cauchon algorithm on `X` after `s` steps. -/
def lCauchonAt (X : Matrix (Fin m) (Fin n) R) : ℕ → Matrix (Fin m) (Fin n) R
  | 0 => X
  | s + 1 => if h : s < m * n then
      lCauchonStep ⟨s % m, lCauchonAt_rowLt h⟩ ⟨s / m, lCauchonAt_colLt h⟩ (lCauchonAt X s)
    else lCauchonAt X s
@[simp] theorem lCauchonAt_zero (X : Matrix (Fin m) (Fin n) R) : lCauchonAt X 0 = X := rfl
theorem lCauchonAt_succ_of_lt (X : Matrix (Fin m) (Fin n) R) {s : ℕ} (h : s < m * n) :
    lCauchonAt X (s + 1) = lCauchonStep ⟨s % m, lCauchonAt_rowLt h⟩
      ⟨s / m, lCauchonAt_colLt h⟩ (lCauchonAt X s) := by rw [lCauchonAt]; split_ifs; rfl
theorem lCauchonAt_succ_of_ge (X : Matrix (Fin m) (Fin n) R) {s : ℕ} (h : m * n ≤ s) :
    lCauchonAt X (s + 1) = lCauchonAt X s := by
  rw [lCauchonAt]; split_ifs with hlt; exacts [absurd hlt (not_lt_of_ge h), rfl]
/-- Intermediate $\reflectbox{L}$-Cauchon matrix immediately before pivot `(i, j)`. -/
def lCauchonMatrix (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) R := lCauchonAt X (lCauchonIdx i j)
theorem lCauchonMatrix_def (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    lCauchonMatrix X i j = lCauchonAt X (lCauchonIdx i j) := rfl
/-- Final output matrix `lCauchonAt X (m * n)` of the $\reflectbox{L}$-Cauchon algorithm. -/
def lCauchonOutput (X : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R := lCauchonAt X (m * n)
theorem lCauchonOutput_def (X : Matrix (Fin m) (Fin n) R) :
    lCauchonOutput X = lCauchonAt X (m * n) := rfl
theorem antitranspose_lCauchonStep (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    antitranspose (lCauchonStep i j A) =
      Matrix.cauchonStep (Fin.rev j) (Fin.rev i) (antitranspose A) := by
  ext r c; rw [antitranspose_apply, lCauchonStep_apply, Matrix.cauchonStep_apply]
  have h1 : i < Fin.rev c ↔ c < Fin.rev i := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_rev, Fin.val_rev]; have := i.2; have := c.2; omega
  have h2 : j < Fin.rev r ↔ r < Fin.rev j := by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_rev, Fin.val_rev]; have := j.2; have := r.2; omega
  by_cases hc : i < Fin.rev c ∧ j < Fin.rev r
  · have hc' : r < Fin.rev j ∧ c < Fin.rev i := ⟨h2.mp hc.2, h1.mp hc.1⟩
    rw [ite_eq_left hc, ite_eq_left hc']; simp only [antitranspose_apply, Fin.rev_rev]; ring
  · have hc' : ¬ (r < Fin.rev j ∧ c < Fin.rev i) := fun h ↦ hc ⟨h1.mpr h.2, h2.mpr h.1⟩
    rw [ite_eq_right hc, ite_eq_right hc', antitranspose_apply]
theorem antitranspose_lCauchonAt (X : Matrix (Fin m) (Fin n) R) (s : ℕ) :
    antitranspose (lCauchonAt X s) = Matrix.cauchonAt (antitranspose X) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases hs : s < m * n
    · have hs' : s < n * m := by rwa [mul_comm]
      rw [lCauchonAt_succ_of_lt X hs, Matrix.cauchonAt_succ_of_lt _ hs',
        antitranspose_lCauchonStep, ih]
      congr 1 <;> exact Fin.ext (by simp [Fin.val_rev]; omega)
    · rw [lCauchonAt_succ_of_ge X (not_lt.mp hs),
        Matrix.cauchonAt_succ_of_ge _ (mul_comm m n ▸ not_lt.mp hs), ih]
theorem antitranspose_lCauchonMatrix (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    antitranspose (lCauchonMatrix X i j) =
      Matrix.cauchonMatrix (antitranspose X) (Fin.rev j) (Fin.rev i) := by
  rw [lCauchonMatrix_def, antitranspose_lCauchonAt, Matrix.cauchonMatrix_def,
    lCauchonIdx_eq_cauchonRevIdx]
/-- Anti-transpose conjugation identity:
`antitranspose (lCauchonOutput X) = Matrix.cauchonOutput (antitranspose X)`. -/
theorem antitranspose_lCauchonOutput (X : Matrix (Fin m) (Fin n) R) :
    antitranspose (lCauchonOutput X) = Matrix.cauchonOutput (antitranspose X) := by
  rw [lCauchonOutput_def, antitranspose_lCauchonAt, Matrix.cauchonOutput_def, mul_comm]
theorem lCauchonOutput_injective :
    Function.Injective (lCauchonOutput (m := m) (n := n) (R := R)) := by
  intro X₁ X₂ h; have h' := congrArg antitranspose h
  rw [antitranspose_lCauchonOutput, antitranspose_lCauchonOutput] at h'
  simpa using congrArg antitranspose (Matrix.cauchonOutput_injective h')
private lemma lCauchonStep_castSucc_submatrix (i : Fin m) (j : Fin n)
    (A : Matrix (Fin (m + 1)) (Fin n) R) : (lCauchonStep i.castSucc j A).submatrix Fin.castSucc id =
      lCauchonStep i j (A.submatrix Fin.castSucc id) := by
  ext k l; simp [Fin.castSucc_lt_castSucc_iff]
/-- Congruence of `lCauchonOutput` with dropping the bottom row (`Fin.castSucc`), used in
bottom-row bordering. -/
theorem lCauchonOutput_submatrix_castSucc (X' : Matrix (Fin (m + 1)) (Fin n) R) :
    (lCauchonOutput X').submatrix Fin.castSucc id =
      lCauchonOutput (X'.submatrix Fin.castSucc id) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext ⟨_, h⟩ _; omega
  · have hcol : ∀ c ≤ n, (lCauchonAt X' (c * (m + 1))).submatrix Fin.castSucc id =
        lCauchonAt (X'.submatrix Fin.castSucc id) (c * m) := by
      intro c hc; induction c with
      | zero => simp
      | succ c ihc =>
        have hlt_m : ∀ k ≤ m, c * (m + 1) + k < (m + 1) * n := fun k hk ↦ by
          have h1 := Nat.mul_le_mul_right (m + 1) hc
          rw [Nat.succ_mul] at h1; rw [mul_comm (m + 1) n]; omega
        have hmod_m : ∀ k ≤ m, (c * (m + 1) + k) % (m + 1) = k := fun k hk ↦ by
          rw [mul_comm c (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrow : ∀ r ≤ m, (lCauchonAt X' (c * (m + 1) + r)).submatrix Fin.castSucc id =
            lCauchonAt (X'.submatrix Fin.castSucc id) (c * m + r) := by
          intro r hr; induction r with
          | zero => simpa using ihc (Nat.le_of_lt hc)
          | succ r ihr =>
            have hlt1 := hlt_m r (Nat.le_of_lt hr)
            have hlt2 : c * m + r < m * n := by
              have h1 := Nat.mul_le_mul_right m hc
              rw [Nat.succ_mul] at h1; rw [mul_comm m n]; omega
            have hdiv1 : (c * (m + 1) + r) / (m + 1) = c := by rw [Nat.add_comm,
              Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hdiv2 : (c * m + r) / m = c := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]
            have hmod2 : (c * m + r) % m = r := by
              rw [mul_comm c m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            rw [← Nat.add_assoc, lCauchonAt_succ_of_lt X' hlt1, ← Nat.add_assoc,
              lCauchonAt_succ_of_lt _ hlt2, show (⟨_, lCauchonAt_rowLt hlt1⟩ : Fin (m + 1)) =
                (⟨_, lCauchonAt_rowLt hlt2⟩ : Fin m).castSucc from
                Fin.ext (by simp [hmod_m r (Nat.le_of_lt hr), hmod2]),
              show (⟨_, lCauchonAt_colLt hlt1⟩ : Fin n) = ⟨_, lCauchonAt_colLt hlt2⟩ from
                Fin.ext (by simp [hdiv1, hdiv2]),
              lCauchonStep_castSucc_submatrix, ihr (Nat.le_of_lt hr)]
        rw [show (c + 1) * (m + 1) = (c * (m + 1) + m) + 1 by ring,
          lCauchonAt_succ_of_lt X' (hlt_m m le_rfl),
          lCauchonStep_of_row_eq_last (by simp [hmod_m m le_rfl]), hrow m le_rfl,
          show (c + 1) * m = c * m + m by ring]
    rw [lCauchonOutput_def, lCauchonOutput_def, mul_comm m n, mul_comm (m + 1) n]
    exact hcol n le_rfl
end LCauchonDefs
section LCauchonTP
theorem lCauchonAt_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (s : ℕ) : IsPositiveMatrix (lCauchonAt X s) := by
  rw [← isPositiveMatrix_antitranspose_iff, antitranspose_lCauchonAt]
  exact cauchonAt_isPositiveMatrix (antitranspose_isTotallyPositive hX) s
theorem lCauchonMatrix_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n) :
    IsPositiveMatrix (lCauchonMatrix X i j) := lCauchonAt_isPositiveMatrix hX (lCauchonIdx i j)
theorem lCauchonOutput_isPositiveMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) : IsPositiveMatrix (lCauchonOutput X) :=
  lCauchonAt_isPositiveMatrix hX (m * n)
/-- Partial total positivity for the $\reflectbox{L}$-Cauchon algorithm: every minor of
`lCauchonMatrix X i j` using columns `> j`, or column `j` with rows `≥ i`, is strictly positive
when `X` is totally positive. -/
theorem lCauchonMatrix_partialTP {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n) {rows : Fin r → Fin m}
    {cols : Fin r → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hcond : ∀ a b, j.1 < (cols b).1 ∨ ((cols b).1 = j.1 ∧ i.1 ≤ (rows a).1)) :
    0 < ((lCauchonMatrix X i j).submatrix rows cols).det := by
  let rows' : Fin r → Fin n := Fin.rev ∘ cols ∘ Fin.rev
  let cols' : Fin r → Fin m := Fin.rev ∘ rows ∘ Fin.rev
  have hdet : ((lCauchonMatrix X i j).submatrix rows cols).det = ((Matrix.cauchonMatrix
      (antitranspose X) (Fin.rev j) (Fin.rev i)).submatrix rows' cols').det := by
    rw [← antitranspose_lCauchonMatrix, ← Matrix.det_transpose,
      ← Matrix.det_submatrix_equiv_self Fin.revPerm]
    congr 1; ext a b; simp [rows', cols', antitranspose_apply]
  rw [hdet]; refine cauchonMatrix_partialTP (antitranspose_isTotallyPositive hX)
    (Fin.rev j) (Fin.rev i) (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hcols (Fin.rev_lt_rev.mpr h)))
    (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hrows (Fin.rev_lt_rev.mpr h))) fun a b ↦ ?_
  rcases hcond (Fin.rev b) (Fin.rev a) with hlt | ⟨heq, hle⟩
  · left; simp only [rows', Function.comp_apply, Fin.val_rev]; have := j.2; omega
  · right; simp only [rows', cols', Function.comp_apply, Fin.val_rev]
    exact ⟨by have := j.2; omega, by have := i.2; omega⟩
/-- Index formulation of `lCauchonMatrix_partialTP` using `lCauchonIdx`. -/
theorem lCauchonMatrix_partialTP_idx {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n)
    {rows : Fin r → Fin m} {cols : Fin r → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) (hcond : ∀ a b, lCauchonIdx i j ≤ lCauchonIdx (rows a) (cols b)) :
    0 < ((lCauchonMatrix X i j).submatrix rows cols).det :=
  lCauchonMatrix_partialTP hX i j hrows hcols fun a b ↦ (lCauchonIdx_le_iff _ _ _ _).mp (hcond a b)
/-- Predicate asserting that every $\Gamma$-turn `(a, b, false)` of a walk `p` in `lDigraph m n`
has $\reflectbox{L}$-Cauchon index `≥ s`. -/
def hasAllLGammaTurnsGe {m n : ℕ} (s : ℕ) {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row k) (.col l)) : Prop :=
  ∀ t ∈ lPathTurnSeq p, t.2.2 = false → s ≤ lCauchonIdx t.1 t.2.1
theorem hasAllLGammaTurnsGe_def {m n : ℕ} (s : ℕ) {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row k) (.col l)) : hasAllLGammaTurnsGe s p ↔
      ∀ t ∈ lPathTurnSeq p, t.2.2 = false → s ≤ lCauchonIdx t.1 t.2.1 := Iff.rfl
instance instDecidablePredHasAllLGammaTurnsGe {m n : ℕ} (s : ℕ) (k : Fin m) (l : Fin n) :
    DecidablePred (hasAllLGammaTurnsGe (m := m) (n := n) s (k := k) (l := l)) := fun p ↦
  inferInstanceAs (Decidable (∀ t ∈ lPathTurnSeq p, t.2.2 = false → s ≤ lCauchonIdx t.1 t.2.1))
private lemma hasAllLTurnsGe_lWalkToGamma_iff {m n : ℕ} (s : ℕ) {k : Fin m} {l : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row k) (.col l)) :
    hasAllLTurnsGe s (lWalkToGamma p) ↔ hasAllLGammaTurnsGe s p := by
  rw [hasAllLTurnsGe_def, hasAllLGammaTurnsGe_def, gammaPathTurnSeq_lWalkToGamma]
  simp only [List.mem_reverse, List.mem_map]; constructor
  · intro h t ht htf; simpa [lCauchonIdx_eq_cauchonRevIdx] using h _ ⟨t, ht, rfl⟩ htf
  · rintro h _ ⟨t, ht, rfl⟩ htf; simpa [lCauchonIdx_eq_cauchonRevIdx] using h t ht htf
/-- Path-deletion formula for the $\reflectbox{L}$-Cauchon algorithm on `lScaffoldingMatrix T`:
after `s` steps, entry `(k, l)` equals the sum of path weights over walks `row k → col l` whose
$\Gamma$-turns all have index `lCauchonIdx ≥ s`. -/
theorem lCauchonAt_lScaffoldingMatrix_eq_sum {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (s : ℕ) (k : Fin m) (l : Fin n) :
    lCauchonAt (lScaffoldingMatrix T) s k l =
      ∑ p ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.row k) (.col l)).filter
          (hasAllLGammaTurnsGe s), TauCeti.pathWeight (lEdgeWeight T) p := by
  classical
  have hS : IsPositiveMatrix (antitranspose T) := (isPositiveMatrix_antitranspose_iff T).mpr hT
  have h1 : lCauchonAt (lScaffoldingMatrix T) s k l =
      Matrix.cauchonAt (gammaScaffoldingMatrix (antitranspose T)) s (Fin.rev l) (Fin.rev k) := by
    rw [lScaffoldingMatrix_eq_antitranspose, ← antitranspose_antitranspose (lCauchonAt _ s),
      antitranspose_lCauchonAt, antitranspose_antitranspose, antitranspose_apply]
  rw [h1, cauchonAt_gammaScaffoldingMatrix_eq_sum hS s (Fin.rev l) (Fin.rev k)]
  refine (Finset.sum_bij (fun p _ ↦ lWalkToGamma p)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _,
      (hasAllLTurnsGe_lWalkToGamma_iff s p).mpr (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ lWalkToGamma_injective h)
    (fun q hq ↦ ⟨lCastWalk (by simp) (by simp) (gammaWalkToL q),
      Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _,
        (hasAllLTurnsGe_lWalkToGamma_iff s _).mp (by simpa using (Finset.mem_filter.mp hq).2)⟩,
      lWalkToGamma_lCastWalk_gammaWalkToL q⟩)
    (fun p _ ↦ pathWeight_lEdgeWeight_eq_gammaEdgeWeight T p)).symm
/-- Applying the direct $\reflectbox{L}$-Cauchon algorithm to `lScaffoldingMatrix T` recovers `T`
for every entrywise positive matrix `T`. -/
theorem lCauchonOutput_lScaffoldingMatrix {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) : lCauchonOutput (lScaffoldingMatrix T) = T := by
  rw [← antitranspose_antitranspose (lCauchonOutput _), antitranspose_lCauchonOutput,
    lScaffoldingMatrix_eq_antitranspose, antitranspose_antitranspose,
    cauchonOutput_gammaScaffoldingMatrix ((isPositiveMatrix_antitranspose_iff T).mpr hT),
    antitranspose_antitranspose]
/-- If `T` is entrywise strictly positive, then `lScaffoldingMatrix T` is totally positive. -/
theorem lScaffoldingMatrix_isTotallyPositive {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) : (lScaffoldingMatrix T).IsTotallyPositive := by
  rw [lScaffoldingMatrix_eq_antitranspose, isTotallyPositive_antitranspose_iff]
  exact gammaScaffoldingMatrix_isTotallyPositive ((isPositiveMatrix_antitranspose_iff T).mpr hT)
/-- For every totally positive matrix `X`, `lCauchonOutput X` is the $\reflectbox{L}$-scaffolding
of `X`. -/
theorem lScaffoldingMatrix_lCauchonOutput {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) : lScaffoldingMatrix (lCauchonOutput X) = X := by
  rw [lScaffoldingMatrix_eq_antitranspose, antitranspose_lCauchonOutput,
    gammaScaffoldingMatrix_cauchonOutput (antitranspose_isTotallyPositive hX),
    antitranspose_antitranspose]
theorem lScaffolding_eq_lCauchonOutput_of_eq {m n : ℕ} {X T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (hXT : lScaffoldingMatrix T = X) : T = lCauchonOutput X := by
  rw [← hXT, lCauchonOutput_lScaffoldingMatrix hT]
/-- `lScaffoldingMatrix` restricts to a bijection from entrywise strictly positive `m × n` real
matrices onto totally positive `m × n` real matrices. -/
theorem lScaffoldingMatrix_bijOn (m n : ℕ) : Set.BijOn (lScaffoldingMatrix (m := m) (n := n))
      {T : Matrix (Fin m) (Fin n) ℝ | IsPositiveMatrix T}
      {X : Matrix (Fin m) (Fin n) ℝ | X.IsTotallyPositive} :=
  ⟨fun _ hT ↦ lScaffoldingMatrix_isTotallyPositive hT, fun _ hT₁ _ hT₂ h ↦ by
    rw [← lCauchonOutput_lScaffoldingMatrix hT₁, h, lCauchonOutput_lScaffoldingMatrix hT₂],
    fun X hX ↦ ⟨lCauchonOutput X, lCauchonOutput_isPositiveMatrix hX,
      lScaffoldingMatrix_lCauchonOutput hX⟩⟩
/-- A real `m × n` matrix `X` is totally positive if and only if it is the
$\reflectbox{L}$-scaffolding matrix of some entrywise positive matrix `T`. -/
theorem isTotallyPositive_iff_exists_lScaffolding {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    X.IsTotallyPositive ↔ ∃ T, IsPositiveMatrix T ∧ lScaffoldingMatrix T = X :=
  ⟨fun hX ↦ ⟨lCauchonOutput X, lCauchonOutput_isPositiveMatrix hX,
      lScaffoldingMatrix_lCauchonOutput hX⟩,
    fun ⟨_, hT, hXT⟩ ↦ hXT ▸ lScaffoldingMatrix_isTotallyPositive hT⟩
private lemma example1X_apply (i : Fin 2) (j : Fin 3) : example1X i j = match i.1, j.1 with
    | 0, 0 => 8 | 0, 1 => 7 / 2 | 0, _ => 1 | _, 0 => 1 | _, 1 => 1 / 2 | _, _ => 1 := rfl
/-- First nontrivial intermediate matrix `X^{(2,1)}` in the $\reflectbox{L}$-Cauchon algorithm on
`example1X`. -/
theorem lCauchonAt_example1X_step1 : lCauchonAt example1X 1 = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (8 : ℝ) | 0, 1 => 7 / 2 | 0, _ => 1
      | _, 0 => 1 | _, 1 => 1 / 16 | _, _ => 7 / 8 := by
  rw [lCauchonAt_succ_of_lt example1X (by decide), lCauchonAt_zero]
  ext i j; rw [lCauchonStep_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [example1X_apply] <;> norm_num
/-- Final $\reflectbox{L}$-scaffolding `T` produced by the $\reflectbox{L}$-Cauchon algorithm on
`example1X`. -/
theorem lCauchonOutput_example1X : lCauchonOutput example1X = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (8 : ℝ) | 0, 1 => 7 / 2 | 0, _ => 1
      | _, 0 => 1 | _, 1 => 1 / 16 | _, _ => 6 / 7 := by
  have h2 : lCauchonAt example1X 2 = lCauchonAt example1X 1 := by
    rw [lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide)]
  have h3 : lCauchonAt example1X 3 = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => (8 : ℝ) | 0, 1 => 7 / 2 | 0, _ => 1
      | _, 0 => 1 | _, 1 => 1 / 16 | _, _ => 6 / 7 := by
    rw [lCauchonAt_succ_of_lt example1X (by decide), h2, lCauchonAt_example1X_step1]
    ext i j; rw [lCauchonStep_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp; norm_num
  rw [lCauchonOutput_def, show (2 * 3 : ℕ) = 5 + 1 from rfl,
    lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide),
    lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_col_eq_last _ (by decide),
    lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide)]
  exact h3
/-- Recovery and path-sum check (`row 1 → col 2`) on `example1X`:
`lScaffoldingMatrix (lCauchonOutput example1X) = example1X` and
`6/7 + (1/16) * (7/2)⁻¹ * 1 + 1 * 8⁻¹ * 1 = 1 = example1X 1 2`. -/
theorem example1X_lScaffolding_and_pathSum :
    lScaffoldingMatrix (lCauchonOutput example1X) = example1X ∧
      (6 / 7 : ℝ) + (1 / 16) * (7 / 2)⁻¹ * 1 + 1 * 8⁻¹ * 1 = 1 ∧ (1 : ℝ) = example1X 1 2 :=
  ⟨lScaffoldingMatrix_lCauchonOutput example1X_isTotallyPositive,
    by norm_num, by simp [example1X_apply]⟩
end LCauchonTP
end LCauchon
/-! ### 5. $\reflectbox{L}$-LGV, total positivity, and prefix minor ratios -/
section LMinors
/-- Any two walks `row i₁ → col j₁` and `row i₂ → col j₂` in `lDigraph m n` with `i₁ < i₂` and
`j₂ < j₁` must share a vertex. -/
theorem lWalk_intersect_of_lt {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂)
    (hj : j₂ < j₁) (p₁ : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i₁) (.col j₁))
    (p₂ : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i₂) (.col j₂)) :
    ¬ TauCeti.AreVertexDisjoint p₁ p₂ := by
  intro hdisj; refine gammaWalk_intersect_of_lt (Fin.rev_lt_rev.mpr hj) (Fin.rev_lt_rev.mpr hi)
    (lWalkToGamma p₁) (lWalkToGamma p₂) ?_
  rw [TauCeti.areVertexDisjoint_iff]; intro w hw₁ hw₂
  rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map] at hw₁ hw₂
  obtain ⟨u₁, hu₁, rfl⟩ := hw₁; obtain ⟨u₂, hu₂, hu_eq⟩ := hw₂
  exact TauCeti.areVertexDisjoint_iff.mp hdisj u₁ hu₁ ((lVertexToGamma_injective hu_eq) ▸ hu₂)
/-- No non-intersecting path tuple in `lDigraph m n` connects strictly increasing row sources
`rows` to permuted strictly increasing column sinks `cols ∘ σ` for `σ ≠ 1`. -/
theorem lDigraph_no_crossing {m n k : ℕ} {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (lDigraph m n).AdjHom (LVertex.row ∘ rows) (LVertex.col ∘ cols) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hnon; let rows' := Fin.rev ∘ cols ∘ Fin.rev; let cols' := Fin.rev ∘ rows ∘ Fin.rev
  let σ' : Equiv.Perm (Fin k) := Fin.revPerm.trans (σ.symm.trans Fin.revPerm)
  have hσ' : σ' ≠ 1 := fun h ↦ hσ (Equiv.ext fun x ↦ by
    have hx := Fin.rev_inj.mp (congrFun (congrArg DFunLike.coe h) (Fin.rev x))
    simp only [Fin.revPerm_apply, Fin.rev_rev] at hx; simpa using (congrArg σ hx).symm)
  let Q : TauCeti.PathTuple (gammaDigraph n m).AdjHom (GammaVertex.row ∘ rows')
      (GammaVertex.col ∘ cols') σ' := fun a ↦
    lCastWalk (by simp [rows']) (by simp [cols', σ']) (lWalkToGamma (P (σ.symm (Fin.rev a))))
  refine gammaDigraph_no_crossing (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hcols (Fin.rev_lt_rev.mpr h)))
    (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hrows (Fin.rev_lt_rev.mpr h))) hσ' Q ?_
  rw [TauCeti.isNonIntersecting_iff]; intro a b hab; rw [TauCeti.areVertexDisjoint_iff]
  intro w hwa hwb
  simp only [Q, vertices_lCastWalk, vertices_lWalkToGamma,
    List.mem_reverse, List.mem_map] at hwa hwb
  obtain ⟨u, hua, rfl⟩ := hwa; obtain ⟨v, hvb, huv⟩ := hwb
  exact TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hnon
    (fun h ↦ hab (Fin.rev_inj.mp (σ.symm.injective h)))) u hua
    ((lVertexToGamma_injective huv) ▸ hvb)
theorem pathTupleWeight_lEdgeWeight_pos {m n k : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {A B : Fin k → LVertex m n} {σ : Equiv.Perm (Fin k)}
    (P : TauCeti.PathTuple (lDigraph m n).AdjHom A B σ) :
    0 < TauCeti.pathTupleWeight (lEdgeWeight T) P := by
  rw [TauCeti.pathTupleWeight_def]; exact Finset.prod_pos fun a _ ↦ pathWeight_lEdgeWeight_pos hT _
/-- Lindström–Gessel–Viennot minor formula for `lScaffoldingMatrix T`. -/
theorem det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting {m n k : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((lScaffoldingMatrix T).submatrix rows cols).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset (lQuiver_isAcyclic m n)
          (LVertex.row ∘ rows) (LVertex.col ∘ cols) 1,
        TauCeti.pathTupleWeight (lEdgeWeight T) P := by
  rw [show (lScaffoldingMatrix T).submatrix rows cols = Matrix.of fun i j : Fin k ↦
      TauCeti.totalPathWeight (lQuiver_isAcyclic m n) (lEdgeWeight T)
        ((LVertex.row ∘ rows) i) ((LVertex.col ∘ cols) j) from by ext i j; simp]
  exact TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id (lQuiver_isAcyclic m n)
    (lEdgeWeight T) (LVertex.row ∘ rows) (LVertex.col ∘ cols)
    (fun _ hσ P ↦ lDigraph_no_crossing hrows hcols hσ P)
/-- Subset minor formulation of the LGV formula on `lScaffoldingMatrix T`. -/
theorem det_finset_lScaffoldingMatrix_eq_sum_nonIntersecting {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) :
    ((lScaffoldingMatrix T).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset (lQuiver_isAcyclic m n)
          (LVertex.row ∘ I.orderEmbOfFin rfl) (LVertex.col ∘ J.orderEmbOfFin hIJ.symm) 1,
        TauCeti.pathTupleWeight (lEdgeWeight T) P :=
  det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting T
    (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono
/-- The primary $\reflectbox{L}$-path tuple from `row ∘ rows` to `col ∘ cols`. -/
def primaryLPathTuple {m n k : ℕ} (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    TauCeti.PathTuple (lDigraph m n).AdjHom (LVertex.row ∘ rows) (LVertex.col ∘ cols) 1 :=
  fun a ↦ primaryLPath (rows a) (cols a)
theorem primaryLPathTuple_def {m n k : ℕ} (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    primaryLPathTuple rows cols = fun a ↦ primaryLPath (rows a) (cols a) := rfl
@[simp, grind =] theorem primaryLPathTuple_apply {m n k : ℕ} (rows : Fin k → Fin m)
    (cols : Fin k → Fin n) (a : Fin k) :
    primaryLPathTuple rows cols a = primaryLPath (rows a) (cols a) := rfl
theorem mem_vertices_primaryLPath_iff {m n : ℕ} {i : Fin m} {j : Fin n} {v : LVertex m n} :
    v ∈ (primaryLPath i j).vertices ↔ v = .row i ∨ v = .col j ∨
      ∃ a b, v = .grid a b ∧ ((a = i ∧ b ≤ j) ∨ (a ≤ i ∧ b = j)) := by
  have h1 : v ∈ (primaryLPath i j).vertices ↔
      lVertexToGamma v ∈ (primaryGammaPath (Fin.rev j) (Fin.rev i)).vertices := by
    rw [← lWalkToGamma_primaryLPath, vertices_lWalkToGamma, List.mem_reverse,
      List.mem_map_of_injective lVertexToGamma_injective]
  rw [h1, mem_vertices_primaryGammaPath_iff]; constructor
  · rintro (h | h | ⟨b', a', h, hb'⟩)
    · exact Or.inr (Or.inl (lVertexToGamma_injective (by simpa using h)))
    · exact Or.inl (lVertexToGamma_injective (by simpa using h))
    · refine Or.inr (Or.inr ⟨Fin.rev a', Fin.rev b',
        lVertexToGamma_injective (by simp [h, Fin.rev_rev]), ?_⟩)
      rcases hb' with ⟨rfl, ha⟩ | ⟨hb, rfl⟩
      · exact Or.inr ⟨by simpa using Fin.rev_le_rev.mpr ha, by simp⟩
      · exact Or.inl ⟨by simp, by simpa using Fin.rev_le_rev.mpr hb⟩
  · rintro (rfl | rfl | ⟨a, b, rfl, ⟨rfl, hbj⟩ | ⟨hai, rfl⟩⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨Fin.rev b, Fin.rev a, rfl, Or.inr ⟨Fin.rev_le_rev.mpr hbj, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨Fin.rev b, Fin.rev a, rfl, Or.inl ⟨rfl, Fin.rev_le_rev.mpr hai⟩⟩)
@[simp, grind =] theorem grid_mem_vertices_primaryLPath_iff {m n : ℕ} {i a : Fin m} {j b : Fin n} :
    LVertex.grid a b ∈ (primaryLPath i j).vertices ↔ (a = i ∧ b ≤ j) ∨ (a ≤ i ∧ b = j) := by
  rw [mem_vertices_primaryLPath_iff]; simp only [reduceCtorEq, LVertex.grid.injEq, false_or]
  exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h, fun h ↦ ⟨a, b, ⟨rfl, rfl⟩, h⟩⟩
theorem isNonIntersecting_primaryLPathTuple {m n k : ℕ} {rows : Fin k → Fin m}
    {cols : Fin k → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    TauCeti.IsNonIntersecting (primaryLPathTuple rows cols) := by
  rw [TauCeti.isNonIntersecting_iff_forall_lt]; intro u v huv; rw [TauCeti.areVertexDisjoint_iff]
  intro w hwu hwv; have hi := hrows huv; have hj := hcols huv
  cases w with
  | row r => exact hi.ne (((lRow_mem_vertices_iff _).mp hwu).symm.trans
      ((lRow_mem_vertices_iff _).mp hwv))
  | col c => exact hj.ne (((lCol_mem_vertices_iff _).mp hwu).symm.trans
      ((lCol_mem_vertices_iff _).mp hwv))
  | grid a b =>
    have h1 := lGrid_bounds_of_mem_vertices (primaryLPath (rows u) (cols u)) hwu
    rcases grid_mem_vertices_primaryLPath_iff.mp hwv with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hi.not_ge h1.1
    · exact hj.not_ge h1.2
theorem det_submatrix_lScaffoldingMatrix_pos {m n k : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((lScaffoldingMatrix T).submatrix rows cols).det := by
  rw [det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting T hrows hcols]
  exact Finset.sum_pos (fun P _ ↦ pathTupleWeight_lEdgeWeight_pos hT P)
    ⟨primaryLPathTuple rows cols, (TauCeti.mem_nonIntersectingFinset (lQuiver_isAcyclic m n)).mpr
      (isNonIntersecting_primaryLPathTuple hrows hcols)⟩
/-- Total positivity of the direct $\reflectbox{L}$-scaffolding matrix `lScaffoldingMatrix T` for
entrywise positive `T`. -/
theorem isTotallyPositive_lScaffoldingMatrix {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) : (lScaffoldingMatrix T).IsTotallyPositive :=
  lScaffoldingMatrix_isTotallyPositive hT
/-- Determinant of the `min p q × min p q` upper-left prefix block
`A[{p - min p q .. p - 1}, {q - min p q .. q - 1}]`. -/
def prevPrefixDet {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n) : R :=
  (A.submatrix (fun a : Fin (min p q) ↦ ⟨p - min p q + a.1, by omega⟩)
    (fun b : Fin (min p q) ↦ ⟨q - min p q + b.1, by omega⟩)).det
theorem prevPrefixDet_def {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n) : prevPrefixDet A p q hp hq =
      (A.submatrix (fun a : Fin (min p q) ↦ ⟨p - min p q + a.1, by omega⟩)
        (fun b : Fin (min p q) ↦ ⟨q - min p q + b.1, by omega⟩)).det := rfl
theorem prevPrefixDet_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyPositive)
    (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n) : 0 < prevPrefixDet A p q hp hq :=
  hA (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; omega)) (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; omega))

private lemma eq_primaryLPathTuple_of_prefix_coords {m n : ℕ} (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n)
    {P : TauCeti.PathTuple (lDigraph m n).AdjHom
      (LVertex.row ∘ (fun a : Fin (min p q) ↦ ⟨p - min p q + a.1, by omega⟩))
      (LVertex.col ∘ (fun b : Fin (min p q) ↦ ⟨q - min p q + b.1, by omega⟩)) 1}
    (hP : TauCeti.IsNonIntersecting P) :
    P = primaryLPathTuple (fun a : Fin (min p q) ↦ ⟨p - min p q + a.1, by omega⟩)
      (fun b : Fin (min p q) ↦ ⟨q - min p q + b.1, by omega⟩) := by
  have hsz : min (n - (n - q)) (m - (m - p)) = min p q := by omega
  have hsr_val : ∀ k : Fin (min (n - (n - q)) (m - (m - p))),
      (suffixRow n m (n - q) (m - p) k).1 = n - q + k.1 := fun _ ↦ rfl
  have hsc_val : ∀ k : Fin (min (n - (n - q)) (m - (m - p))),
      (suffixCol n m (n - q) (m - p) k).1 = m - p + k.1 := fun _ ↦ rfl
  let Q : TauCeti.PathTuple (gammaDigraph n m).AdjHom (GammaVertex.row ∘ suffixRow n m (n - q)
      (m - p)) (GammaVertex.col ∘ suffixCol n m (n - q) (m - p)) 1 := fun a ↦
    lCastWalk (congrArg GammaVertex.row (Fin.ext (by simp [hsr_val, Fin.val_rev]; omega)))
      (congrArg GammaVertex.col (Fin.ext (by simp [hsc_val, Fin.val_rev]; omega)))
      (lWalkToGamma (P (Fin.rev (Fin.cast hsz a))))
  have hQ : TauCeti.IsNonIntersecting Q := by
    rw [TauCeti.isNonIntersecting_iff]; intro a b hab
    have hne : Fin.rev (Fin.cast hsz a) ≠ Fin.rev (Fin.cast hsz b) := fun h ↦
      hab (Fin.ext (by have h1 := congrArg Fin.val (Fin.rev_inj.mp h); simpa using h1))
    rw [TauCeti.areVertexDisjoint_iff]; intro w hwa hwb
    simp only [Q, vertices_lCastWalk, vertices_lWalkToGamma,
      List.mem_reverse, List.mem_map] at hwa hwb
    obtain ⟨u, hua, rfl⟩ := hwa; obtain ⟨v, hvb, huv⟩ := hwb
    exact TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff.mp hP hne) u hua
      ((lVertexToGamma_injective huv) ▸ hvb)
  have hQ_eq := eq_primaryGammaPathTuple_of_suffix (n - q) (m - p) hQ
  funext x; have hQa := congrFun hQ_eq (Fin.cast hsz.symm (Fin.rev x))
  have hpx : x = (Fin.cast hsz (Fin.cast hsz.symm x.rev)).rev := by ext; simp
  have hsr : suffixRow n m (n - q) (m - p) (Fin.cast hsz.symm x.rev) =
      Fin.rev ⟨q - min p q + x.1, by omega⟩ := Fin.ext (by simp [hsr_val, Fin.val_rev]; omega)
  have hsc : suffixCol n m (n - q) (m - p) (Fin.cast hsz.symm x.rev) =
      Fin.rev ⟨p - min p q + x.1, by omega⟩ := Fin.ext (by simp [hsc_val, Fin.val_rev]; omega)
  apply lWalkToGamma_injective; apply TauCeti.ArrowWalk.vertices_injective
  have hQ_ver := congrArg TauCeti.ArrowWalk.vertices hQa
  simp only [Q, vertices_lCastWalk] at hQ_ver
  calc (lWalkToGamma (P x)).vertices = (lWalkToGamma (P (Fin.cast hsz (Fin.cast hsz.symm
          x.rev)).rev)).vertices := congrArg (fun a ↦ (lWalkToGamma (P a)).vertices) hpx
    _ = (primaryGammaPath (suffixRow n m (n - q) (m - p) (Fin.cast hsz.symm x.rev))
          (suffixCol n m (n - q) (m - p) (Fin.cast hsz.symm x.rev))).vertices := hQ_ver
    _ = (lWalkToGamma (primaryLPath ⟨p - min p q + x.1, by omega⟩
          ⟨q - min p q + x.1, by omega⟩)).vertices := by rw [hsr, hsc, lWalkToGamma_primaryLPath]
/-- Uniqueness of the non-intersecting path system on contiguous prefix submatrices
`prefixSubmatrix`. -/
theorem eq_primaryLPathTuple_of_prefix {m n : ℕ} (i : Fin m) (j : Fin n)
    {P : TauCeti.PathTuple (lDigraph m n).AdjHom
      (LVertex.row ∘ prefixRow i j.1) (LVertex.col ∘ prefixCol i.1 j) 1}
    (hP : TauCeti.IsNonIntersecting P) :
    P = primaryLPathTuple (prefixRow i j.1) (prefixCol i.1 j) :=
  eq_primaryLPathTuple_of_prefix_coords (i.1 + 1) (j.1 + 1) i.isLt j.isLt hP
theorem nonIntersectingFinset_prefix_coords_eq_singleton {m n : ℕ} (p q : ℕ) (hp : p ≤ m)
    (hq : q ≤ n) : TauCeti.nonIntersectingFinset (lQuiver_isAcyclic m n)
        (LVertex.row ∘ (fun a : Fin (min p q) ↦ ⟨p - min p q + a.1, by omega⟩))
        (LVertex.col ∘ (fun b : Fin (min p q) ↦ ⟨q - min p q + b.1, by omega⟩)) 1 =
      (let f : Fin (min p q) → Fin m := fun a ↦ ⟨p - min p q + a.1, by omega⟩
       let g : Fin (min p q) → Fin n := fun b ↦ ⟨q - min p q + b.1, by omega⟩
       ({primaryLPathTuple f g} : Finset _)) := by
  ext P; rw [Finset.mem_singleton, TauCeti.mem_nonIntersectingFinset]
  exact ⟨eq_primaryLPathTuple_of_prefix_coords p q hp hq, fun h ↦
    h ▸ isNonIntersecting_primaryLPathTuple (fun _ _ hab ↦ Fin.lt_def.mpr (by dsimp; omega))
      (fun _ _ hab ↦ Fin.lt_def.mpr (by dsimp; omega))⟩
theorem prevPrefixDet_lScaffoldingMatrix_of_ne_zero {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ a b, T a b ≠ 0) (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n) :
    prevPrefixDet (lScaffoldingMatrix T) p q hp hq =
      ∏ a : Fin (min p q), T ⟨p - min p q + a.1, by omega⟩ ⟨q - min p q + a.1, by omega⟩ := by
  rw [prevPrefixDet_def, det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting T
      (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; omega)) (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; omega)),
    nonIntersectingFinset_prefix_coords_eq_singleton p q hp hq, Finset.sum_singleton,
    TauCeti.pathTupleWeight_def]
  exact Finset.prod_congr rfl fun a _ ↦ pathWeight_primaryLPath_of_ne_zero hT _ _
/-- Product formula for contiguous prefix minors of `lScaffoldingMatrix T` when all entries of
`T` are nonzero. -/
theorem det_prefixSubmatrix_lScaffoldingMatrix_of_ne_zero {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ a b, T a b ≠ 0) (i : Fin m) (j : Fin n) :
    (prefixSubmatrix (lScaffoldingMatrix T) i j).det =
      ∏ a : Fin (min (i.1 + 1) (j.1 + 1)), T (prefixRow i j.1 a) (prefixCol i.1 j a) :=
  prevPrefixDet_lScaffoldingMatrix_of_ne_zero hT (i.1 + 1) (j.1 + 1) i.isLt j.isLt
/-- Product formula for contiguous prefix minors of `lScaffoldingMatrix T` for any positive `T`. -/
theorem det_prefixSubmatrix_lScaffoldingMatrix {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) :
    (prefixSubmatrix (lScaffoldingMatrix T) i j).det =
      ∏ a : Fin (min (i.1 + 1) (j.1 + 1)), T (prefixRow i j.1 a) (prefixCol i.1 j a) :=
  det_prefixSubmatrix_lScaffoldingMatrix_of_ne_zero (fun a b ↦ (hT a b).ne') i j
theorem grid_first_col_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    LVertex.grid i ⟨0, j.pos⟩ ∈ p.vertices := by
  have hmem := grid_last_row_mem_vertices (lWalkToGamma p)
  rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map] at hmem; obtain ⟨v, hv, hveq⟩ := hmem
  have hv' : v = LVertex.grid i ⟨0, j.pos⟩ := by
    apply lVertexToGamma_injective; rw [hveq]
    simp only [lVertexToGamma, GammaVertex.grid.injEq, and_true]; ext; simp [Fin.val_rev]
  exact hv' ▸ hv
theorem grid_first_row_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    LVertex.grid ⟨0, i.pos⟩ j ∈ p.vertices := by
  have hmem := grid_last_col_mem_vertices (lWalkToGamma p)
  rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map] at hmem; obtain ⟨v, hv, hveq⟩ := hmem
  have hv' : v = LVertex.grid ⟨0, i.pos⟩ j := by
    apply lVertexToGamma_injective; rw [hveq]
    simp only [lVertexToGamma, GammaVertex.grid.injEq, true_and]; ext; simp [Fin.val_rev]
  exact hv' ▸ hv
/-- Column index of the first $\reflectbox{L}$-turn of a walk `p : row i → col j` in
`lDigraph m n` (maximum `c : Fin n` with `.grid i c ∈ p.vertices`). -/
def lFirstTurnCol {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) : Fin n :=
  (Finset.univ.filter (fun c : Fin n ↦ LVertex.grid i c ∈ p.vertices)).max'
    ⟨⟨0, j.pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, grid_first_col_mem_vertices p⟩⟩
theorem lFirstTurnCol_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    LVertex.grid i (lFirstTurnCol p) ∈ p.vertices :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter (fun c : Fin n ↦ LVertex.grid i c ∈ p.vertices))
    ⟨⟨0, j.pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, grid_first_col_mem_vertices p⟩⟩)).2
theorem lFirstTurnCol_le_col {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) : lFirstTurnCol p ≤ j :=
  (lGrid_bounds_of_mem_vertices p (lFirstTurnCol_mem_vertices p)).2
theorem le_lFirstTurnCol_iff_mem_vertices {m n : ℕ} {i : Fin m} {j l : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    l ≤ lFirstTurnCol p ↔ LVertex.grid i l ∈ p.vertices := by
  refine ⟨fun hle ↦ ?_, fun hl ↦ Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)⟩
  have hc₀ := lFirstTurnCol_mem_vertices p
  have hmem : LVertex.grid i l ∈ (TauCeti.splitPrefix p hc₀).vertices := by
    rw [eq_lRowToGrid i (lFirstTurnCol p) (TauCeti.splitPrefix p hc₀)]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact @_root_.Quiver.Path.end_mem_vertices _ ⟨_⟩ _ _ _
    · have hmem_p : LVertex.grid i l ∈ (primaryLPath i (lFirstTurnCol p)).vertices :=
        grid_mem_vertices_primaryLPath_iff.mpr (Or.inl ⟨rfl, hle⟩)
      rw [primaryLPath_def, TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hmem_p
      refine hmem_p.elim (fun h ↦ List.dropLast_subset _ h) fun h ↦ False.elim ?_
      have hg : GammaVertex.grid (Fin.rev l) (Fin.rev i) ∈
          (lWalkToGamma (lGridToCol i (lFirstTurnCol p))).vertices := by
        rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map]; exact ⟨_, h, rfl⟩
      rw [lGridToCol, lWalkToGamma_lCastWalk_gammaWalkToL] at hg
      have hb := gammaRowBound_mem_vertices
        (gammaRowToGrid (Fin.rev (lFirstTurnCol p)) (Fin.rev i)) hg
      simp only [gammaRowBound_grid, Fin.val_rev] at hb
      have : l.1 < (lFirstTurnCol p).1 := hlt; omega
  have hend := @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨_⟩ _ _ (TauCeti.splitPrefix p hc₀)
  change (TauCeti.splitPrefix p hc₀).vertices.dropLast ++ [LVertex.grid i (lFirstTurnCol p)] =
    (TauCeti.splitPrefix p hc₀).vertices at hend
  rw [← hend, List.mem_append, List.mem_singleton] at hmem
  rw [← TauCeti.splitPrefix_comp_splitSuffix p hc₀, TauCeti.ArrowWalk.vertices_comp,
    List.mem_append]
  exact hmem.elim Or.inl fun h ↦
    by rw [h]; exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ _)
@[simp] theorem lFirstTurnCol_primaryLPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    lFirstTurnCol (primaryLPath i j) = j := by
  refine le_antisymm (lFirstTurnCol_le_col _) ?_
  rw [le_lFirstTurnCol_iff_mem_vertices, primaryLPath_def, TauCeti.ArrowWalk.vertices_comp,
    List.mem_append]
  exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ (lGridToCol i j))
/-- Partial $\reflectbox{L}$-scaffolding sum over walks `row i → col j` whose first
$\reflectbox{L}$-turn occurs at column `≥ l`. -/
noncomputable def lBoundedTotalWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) : ℝ :=
  ∑ p ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.row i) (.col j)).filter
      (fun p ↦ l ≤ lFirstTurnCol p), TauCeti.pathWeight (lEdgeWeight T) p
theorem lBoundedTotalWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) : lBoundedTotalWeight T i j l =
      ∑ p ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.row i) (.col j)).filter
          (fun p ↦ l ≤ lFirstTurnCol p), TauCeti.pathWeight (lEdgeWeight T) p := rfl
theorem lBoundedTotalWeight_eq_totalPathWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) : lBoundedTotalWeight T i j l = TauCeti.totalPathWeight
      (lQuiver_isAcyclic m n) (lEdgeWeight T) (.grid i l) (.col j) := by
  let _ : _root_.Quiver (LVertex m n) := ⟨(lDigraph m n).AdjHom⟩
  rw [lBoundedTotalWeight_def, TauCeti.totalPathWeight_def]
  refine (Finset.sum_bij (fun q _ ↦ (lRowToGrid i l).comp q)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, by
      rw [le_lFirstTurnCol_iff_mem_vertices, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ q)⟩)
    (fun _ _ _ _ h ↦ (TauCeti.arrowWalk_comp_inj_of_isAcyclic (lQuiver_isAcyclic m n) h).2)
    (fun p hp ↦ by
      have hv := (le_lFirstTurnCol_iff_mem_vertices p).mp (Finset.mem_filter.mp hp).2
      exact ⟨TauCeti.splitSuffix p hv, TauCeti.mem_arrowWalkFinset _ _, by
        rw [← eq_lRowToGrid i l (TauCeti.splitPrefix p hv), TauCeti.splitPrefix_comp_splitSuffix]⟩)
    (fun q _ ↦ by rw [TauCeti.pathWeight_comp, pathWeight_lRowToGrid, one_mul])).symm
theorem lBoundedTotalWeight_self_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hT : ∀ a b, T a b ≠ 0) : lBoundedTotalWeight T i j j = T i j := by
  rw [lBoundedTotalWeight_eq_totalPathWeight, TauCeti.totalPathWeight_def, show
    TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.grid i j) (.col j) = {lGridToCol i j} from
      Finset.ext fun p ↦ by simp [eq_lGridToCol i j p], Finset.sum_singleton,
    show TauCeti.pathWeight (lEdgeWeight T) (lGridToCol i j) =
      TauCeti.pathWeight (lEdgeWeight T) (primaryLPath i j) by
      rw [primaryLPath_def, TauCeti.pathWeight_comp, pathWeight_lRowToGrid, one_mul],
    pathWeight_primaryLPath_of_ne_zero hT]
theorem lBoundedTotalWeight_self {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) : lBoundedTotalWeight T i j j = T i j :=
  lBoundedTotalWeight_self_of_ne_zero T i j (fun a b ↦ (hT a b).ne')
private lemma exists_adj_mem_of_ne_L {m n : ℕ} {x y : LVertex m n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom x y) (hxy : x ≠ y) :
    ∃ w : LVertex m n, (lDigraph m n).Adj x w ∧ w ∈ p.vertices := by
  let _ : _root_.Quiver (LVertex m n) := ⟨(lDigraph m n).AdjHom⟩
  induction p with
  | nil => exact absurd rfl hxy
  | @cons z w p' e ih =>
    by_cases hxz : x = z
    · subst hxz; exact ⟨w, e.down, @_root_.Quiver.Path.end_mem_vertices _ ⟨_⟩ _ _ (p'.cons e)⟩
    · obtain ⟨w', hadj, hw'⟩ := ih hxz; refine ⟨w', hadj, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hw'
private lemma grid_mem_vertices_of_ge_lFirstTurnCol {m n : ℕ} {i x : Fin m} {j l y : Fin n}
    (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j))
    (hl : l ≤ lFirstTurnCol p) (hxy : LVertex.grid x y ∈ p.vertices) : x = i ∨ l ≤ y := by
  have hmil := (le_lFirstTurnCol_iff_mem_vertices p).mp hl
  have hmem : LVertex.grid x y ∈ (TauCeti.splitPrefix p hmil).vertices ∨
      LVertex.grid x y ∈ (TauCeti.splitSuffix p hmil).vertices := by
    rw [← TauCeti.splitPrefix_comp_splitSuffix p hmil, TauCeti.ArrowWalk.vertices_comp,
      List.mem_append] at hxy; exact hxy.elim (fun h ↦ Or.inl (List.dropLast_subset _ h)) Or.inr
  rcases hmem with hpre | hsuf
  · have hg : GammaVertex.grid (Fin.rev y) (Fin.rev x) ∈ (lWalkToGamma
        (TauCeti.splitPrefix p hmil)).vertices := by
      rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map]; exact ⟨_, hpre, rfl⟩
    have hb := gammaColBound_mem_vertices (lWalkToGamma (TauCeti.splitPrefix p hmil)) hg
    simp only [gammaColBound_grid, gammaColBound_col] at hb
    exact Or.inl (Fin.rev_inj.mp (Fin.ext (by omega)))
  · have hg : GammaVertex.grid (Fin.rev y) (Fin.rev x) ∈ (lWalkToGamma
        (TauCeti.splitSuffix p hmil)).vertices := by
      rw [vertices_lWalkToGamma, List.mem_reverse, List.mem_map]; exact ⟨_, hsuf, rfl⟩
    have hb := gammaRowBound_mem_vertices (lWalkToGamma (TauCeti.splitSuffix p hmil)) hg
    simp only [gammaRowBound_grid, gammaRowBound_row] at hb
    exact Or.inr (Fin.rev_le_rev.mp (Fin.le_def.mpr hb.2))
/-- Characterization of walks blocked by the upper-left primary path system: for `l ≤ j`,
`p : row i → col j` is vertex-disjoint from all `primaryLPath (i - min i l + a) (l - min i l + a)`
iff `l ≤ lFirstTurnCol p`. -/
theorem areVertexDisjoint_primary_prefix_iff_firstTurnCol_ge {m n : ℕ} (i : Fin m) {j l : Fin n}
    (hle : l ≤ j) (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
    (∀ a : Fin (min i.1 l.1), TauCeti.AreVertexDisjoint p
        (primaryLPath ⟨i.1 - min i.1 l.1 + a.1, by omega⟩
          ⟨l.1 - min i.1 l.1 + a.1, by omega⟩)) ↔ l ≤ lFirstTurnCol p := by
  constructor
  · intro hdisj
    by_cases hl0 : l.1 = 0
    · exact Fin.le_def.mpr (by omega)
    by_cases hi0 : i.1 = 0
    · exact hle.trans ((le_lFirstTurnCol_iff_mem_vertices p).mpr (by
        have := grid_first_row_mem_vertices p
        rwa [show (⟨0, i.pos⟩ : Fin m) = i from Fin.ext hi0.symm] at this))
    let a₀ : Fin (min i.1 l.1) := ⟨min i.1 l.1 - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    by_contra hlt; have hlt' : lFirstTurnCol p < l := not_le.mp hlt
    let c₀ := lFirstTurnCol p; have hc₀ := lFirstTurnCol_mem_vertices p
    obtain ⟨w, hadj, hw⟩ := exists_adj_mem_of_ne_L (TauCeti.splitSuffix p hc₀) (by simp)
    have hwp : w ∈ p.vertices := by
      rw [← TauCeti.splitPrefix_comp_splitSuffix p hc₀, TauCeti.ArrowWalk.vertices_comp,
        List.mem_append]; exact Or.inr hw
    cases w with
    | row _ => exact absurd hadj (not_lDigraph_adj_row _ _)
    | col _ => exact hi0 ((lDigraph_adj_grid_col i c₀ _).mp hadj).1
    | grid aw bw =>
      rcases (lDigraph_adj_grid_grid i aw c₀ bw).mp hadj with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
      · have : bw.1 ≤ c₀.1 := Finset.le_max' _ bw
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩); omega
      · exact TauCeti.areVertexDisjoint_iff.mp (hdisj a₀) _ hwp (by
          rw [grid_mem_vertices_primaryLPath_iff]; left; refine ⟨Fin.ext (by dsimp [a₀]; omega),
            Fin.le_def.mpr ?_⟩; have : c₀.1 < l.1 := hlt'; dsimp [a₀]; omega)
  · intro hge a; rw [TauCeti.areVertexDisjoint_iff]; intro w hwp hwa; cases w with
    | row r =>
      obtain rfl := (lRow_mem_vertices_iff p).mp hwp
      rcases mem_vertices_primaryLPath_iff.mp hwa with h2 | h2 | ⟨_, _, h2, _⟩
      · have := congrArg Fin.val (LVertex.row.inj h2); dsimp at this; omega
      · cases h2
      · cases h2
    | col c =>
      have hcj := (lCol_mem_vertices_iff p).mp hwp; subst c
      rcases mem_vertices_primaryLPath_iff.mp hwa with h2 | h2 | ⟨_, _, h2, _⟩
      · cases h2
      · have := congrArg Fin.val (LVertex.col.inj h2)
        have hlj : l.1 ≤ j.1 := hle; dsimp at this; omega
      · cases h2
    | grid x y =>
      have h2 := lGrid_bounds_of_mem_vertices (primaryLPath ⟨i.1 - min i.1 l.1 + a.1, by omega⟩
        ⟨l.1 - min i.1 l.1 + a.1, by omega⟩) hwa
      rcases grid_mem_vertices_of_ge_lFirstTurnCol p hge hwp with rfl | hly
      · exact (Nat.not_lt_of_ge h2.1) (by dsimp; omega)
      · exact (Nat.not_lt_of_ge h2.2) (by dsimp; have : l.1 ≤ y.1 := hly; omega)

/-- Product formula for the determinant of the extended prefix submatrix
`extPrefixSubmatrix (lScaffoldingMatrix T) i.1 i le_rfl l.1 j hle` when `l ≤ j` and `T` has
nonzero entries. -/
theorem det_extPrefixSubmatrix_lScaffoldingMatrix_of_ne_zero {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ a b, T a b ≠ 0) (i : Fin m) {j l : Fin n}
    (hle : l ≤ j) : (extPrefixSubmatrix (lScaffoldingMatrix T) i.1 i le_rfl l.1 j hle).det =
      lBoundedTotalWeight T i j l *
        prevPrefixDet (lScaffoldingMatrix T) i.1 l.1 i.isLt.le l.isLt.le := by
  classical
  let rows := extPrefixRow i.1 l.1 i le_rfl; let cols := extPrefixCol i.1 l.1 j hle
  let rows₀ : Fin (min i.1 l.1) → Fin m :=
    fun a ↦ ⟨i.1 - min i.1 l.1 + a.1, by have := i.2; have := a.2; omega⟩
  let cols₀ : Fin (min i.1 l.1) → Fin n :=
    fun b ↦ ⟨l.1 - min i.1 l.1 + b.1, by have := l.2; have := b.2; omega⟩
  rw [extPrefixSubmatrix_def, det_submatrix_lScaffoldingMatrix_eq_sum_nonIntersecting T
      (strictMono_extPrefixRow i.1 l.1 i le_rfl) (strictMono_extPrefixCol i.1 l.1 j hle)]
  let mkTuple (p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j)) :
      TauCeti.PathTuple (lDigraph m n).AdjHom (LVertex.row ∘ rows) (LVertex.col ∘ cols) 1 :=
    fun a ↦ if ha : a.1 < min i.1 l.1 then
        lCastWalk (congrArg LVertex.row (extPrefixRow_of_lt i.1 l.1 i le_rfl ha).symm)
          (congrArg LVertex.col (extPrefixCol_of_lt i.1 l.1 j hle ha).symm)
          (primaryLPath (rows₀ ⟨a.1, ha⟩) (cols₀ ⟨a.1, ha⟩))
      else have ha_lt := a.2
        have halast : a = Fin.last (min i.1 l.1) := Fin.ext (by change a.1 = min i.1 l.1; omega)
        lCastWalk (congrArg LVertex.row (halast ▸ (extPrefixRow_last i.1 l.1 i le_rfl).symm))
          (congrArg LVertex.col (halast ▸ (extPrefixCol_last i.1 l.1 j hle).symm)) p
  have hmk_ver_lt : ∀ p (a : Fin (min i.1 l.1 + 1)) (ha : a.1 < min i.1 l.1), (mkTuple p a).vertices
      = (primaryLPath (rows₀ ⟨a.1, ha⟩) (cols₀ ⟨a.1, ha⟩)).vertices :=
    fun _ _ ha ↦ by dsimp only [mkTuple]; rw [dite_eq_left ha, vertices_lCastWalk]
  have hmk_ver_last : ∀ p, (mkTuple p (Fin.last (min i.1 l.1))).vertices = p.vertices :=
    fun _ ↦ by dsimp only [mkTuple]; rw [dite_eq_right (by simp), vertices_lCastWalk]
  have hmk_mem : ∀ p ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.row i) (.col j)).filter
        (fun p ↦ l ≤ lFirstTurnCol p), mkTuple p ∈ TauCeti.nonIntersectingFinset
        (lQuiver_isAcyclic m n) (LVertex.row ∘ rows) (LVertex.col ∘ cols) 1 := by
    intro p hp; rw [TauCeti.mem_nonIntersectingFinset, TauCeti.isNonIntersecting_iff_forall_lt]
    intro u v huv; rw [TauCeti.areVertexDisjoint_iff]; intro w hwu hwv
    have hdisj_p := (areVertexDisjoint_primary_prefix_iff_firstTurnCol_ge i hle
      p).mpr (Finset.mem_filter.mp hp).2
    have hdisj_prim := isNonIntersecting_primaryLPathTuple (rows := rows₀) (cols := cols₀)
      (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [rows₀]; omega))
      (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [cols₀]; omega))
    by_cases hv : v.1 < min i.1 l.1
    · have hu : u.1 < min i.1 l.1 := (Fin.lt_def.mp huv).trans hv
      rw [hmk_ver_lt p u hu] at hwu; rw [hmk_ver_lt p v hv] at hwv
      exact TauCeti.areVertexDisjoint_iff.mp (TauCeti.isNonIntersecting_iff_forall_lt.mp hdisj_prim
        (show (⟨u.1, hu⟩ : Fin (min i.1 l.1)) < ⟨v.1, hv⟩ from huv)) w hwu hwv
    · have hv_lt := v.2
      have hvlast : v = Fin.last (min i.1 l.1) := Fin.ext (by change v.1 = min i.1 l.1; omega)
      subst hvlast; have hu : u.1 < min i.1 l.1 := Fin.lt_def.mp huv
      rw [hmk_ver_lt p u hu] at hwu; rw [hmk_ver_last p] at hwv
      exact TauCeti.areVertexDisjoint_iff.mp (hdisj_p ⟨u.1, hu⟩).symm w hwu hwv
  have hmk_surj : ∀ P ∈ TauCeti.nonIntersectingFinset (lQuiver_isAcyclic m n)
      (LVertex.row ∘ rows) (LVertex.col ∘ cols) 1, ∃ p, ∃ (_ : p ∈ (TauCeti.arrowWalkFinset
        (lQuiver_isAcyclic m n) (.row i) (.col j)).filter (fun p ↦ l ≤ lFirstTurnCol p)),
        mkTuple p = P := by
    intro P hP; have hnon := (TauCeti.mem_nonIntersectingFinset (lQuiver_isAcyclic m n)).mp hP
    let Phead : TauCeti.PathTuple (lDigraph m n).AdjHom
        (LVertex.row ∘ rows₀) (LVertex.col ∘ cols₀) 1 := fun a ↦
      lCastWalk (congrArg LVertex.row (extPrefixRow_of_lt i.1 l.1 i le_rfl a.2))
        (congrArg LVertex.col (extPrefixCol_of_lt i.1 l.1 j hle a.2)) (P a.castSucc)
    have hPhead_ver : ∀ a : Fin (min i.1 l.1), (Phead a).vertices = (P a.castSucc).vertices :=
      fun _ ↦ vertices_lCastWalk _ _ _
    have hhead_eq := eq_primaryLPathTuple_of_prefix_coords i.1 l.1 i.isLt.le l.isLt.le (P := Phead)
      (by rw [TauCeti.isNonIntersecting_iff]; intro a b hab; rw [TauCeti.areVertexDisjoint_iff]
          intro w hwa hwb; rw [hPhead_ver] at hwa hwb; exact TauCeti.areVertexDisjoint_iff.mp
            (TauCeti.isNonIntersecting_iff.mp hnon ((Fin.castSucc_injective _).ne hab)) w hwa hwb)
    let p : TauCeti.ArrowWalk (lDigraph m n).AdjHom (.row i) (.col j) :=
      lCastWalk (congrArg LVertex.row (extPrefixRow_last i.1 l.1 i le_rfl))
        (congrArg LVertex.col (extPrefixCol_last i.1 l.1 j hle)) (P (Fin.last (min i.1 l.1)))
    have hp_ver : p.vertices = (P (Fin.last (min i.1 l.1))).vertices := vertices_lCastWalk _ _ _
    refine ⟨p, Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _,
      (areVertexDisjoint_primary_prefix_iff_firstTurnCol_ge i hle p).mp fun a ↦ by
        have ha_ver : (P a.castSucc).vertices = (primaryLPath (rows₀ a) (cols₀ a)).vertices :=
          (hPhead_ver a).symm.trans (congrArg TauCeti.ArrowWalk.vertices (congrFun hhead_eq a))
        rw [TauCeti.areVertexDisjoint_iff]; intro w hwp hwa
        rw [hp_ver] at hwp; rw [← ha_ver] at hwa; exact TauCeti.areVertexDisjoint_iff.mp
          (TauCeti.isNonIntersecting_iff.mp hnon (Fin.castSucc_lt_last a).ne') w hwp hwa⟩, ?_⟩
    funext x; apply TauCeti.ArrowWalk.vertices_injective; by_cases hx : x.1 < min i.1 l.1
    · exact (hmk_ver_lt p x hx).trans ((hPhead_ver ⟨x.1, hx⟩).symm.trans
        (congrArg TauCeti.ArrowWalk.vertices (congrFun hhead_eq ⟨x.1, hx⟩))).symm
    · have hx_lt := x.2; have hxlast : x = Fin.last (min i.1 l.1) :=
        Fin.ext (by change x.1 = min i.1 l.1; omega)
      subst hxlast; exact (hmk_ver_last p).trans hp_ver
  have hmk_wt : ∀ p ∈ (TauCeti.arrowWalkFinset (lQuiver_isAcyclic m n) (.row i) (.col j)).filter
      (fun p ↦ l ≤ lFirstTurnCol p), TauCeti.pathWeight (lEdgeWeight T) p *
        prevPrefixDet (lScaffoldingMatrix T) i.1 l.1 i.isLt.le l.isLt.le =
        TauCeti.pathTupleWeight (lEdgeWeight T) (mkTuple p) := by
    intro p _; rw [TauCeti.pathTupleWeight_def, ← Finset.prod_erase_mul Finset.univ _
        (Finset.mem_univ (Fin.last (min i.1 l.1))), show TauCeti.pathWeight (lEdgeWeight T)
        (mkTuple p (Fin.last (min i.1 l.1))) = TauCeti.pathWeight (lEdgeWeight T) p by
      dsimp only [mkTuple]; rw [dite_eq_right (by simp), pathWeight_lCastWalk], mul_comm]
    congr 1; rw [prevPrefixDet_lScaffoldingMatrix_of_ne_zero hT i.1 l.1 i.isLt.le l.isLt.le]
    refine Finset.prod_bij (fun (a : Fin (min i.1 l.1)) _ ↦ a.castSucc)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last a).ne, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) (fun x hx ↦ ⟨⟨x.1, Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp x.2) (Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1)⟩, Finset.mem_univ _,
        Fin.ext rfl⟩) fun a _ ↦ by
      dsimp only [mkTuple]; rw [dite_eq_left (show a.castSucc.1 < min i.1 l.1 from a.2),
        pathWeight_lCastWalk, pathWeight_primaryLPath_of_ne_zero hT]; rfl
  rw [lBoundedTotalWeight_def, Finset.sum_mul]
  refine (Finset.sum_bij (fun p _ ↦ mkTuple p) hmk_mem (fun _ _ _ _ h ↦ ?_) hmk_surj hmk_wt).symm
  have hlast := congrArg TauCeti.ArrowWalk.vertices (congrFun h (Fin.last (min i.1 l.1)))
  rw [hmk_ver_last, hmk_ver_last] at hlast; exact TauCeti.ArrowWalk.vertices_injective hlast
private lemma prefixSubmatrix_det_eq_mul_prevPrefixDet {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (l : Fin n) :
    (prefixSubmatrix (lScaffoldingMatrix T) i l).det =
      T i l * prevPrefixDet (lScaffoldingMatrix T) i.1 l.1 i.isLt.le l.isLt.le := by
  rw [← extPrefixSubmatrix_eq_prefixSubmatrix,
    det_extPrefixSubmatrix_lScaffoldingMatrix_of_ne_zero (fun a b ↦ (hT a b).ne') i le_rfl,
    lBoundedTotalWeight_self hT]
/-- Bounded partial path-weight minor ratio for an entrywise positive matrix `T` and `l ≤ j`:
`lBoundedTotalWeight T i j l / T i l = det X[{..i-1, i}, {..l-1, j}] / det X[{..i}, {..l}]`. -/
theorem lBoundedTotalWeight_div_eq_div_det {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j l : Fin n) (hle : l ≤ j) :
    lBoundedTotalWeight T i j l / T i l =
      (extPrefixSubmatrix (lScaffoldingMatrix T) i.1 i le_rfl l.1 j hle).det /
        (prefixSubmatrix (lScaffoldingMatrix T) i l).det := by
  rw [det_extPrefixSubmatrix_lScaffoldingMatrix_of_ne_zero (fun a b ↦ (hT a b).ne') i hle,
    prefixSubmatrix_det_eq_mul_prevPrefixDet hT i l, mul_div_mul_right _ _
      (prevPrefixDet_pos (isTotallyPositive_lScaffoldingMatrix hT) i.1 l.1 i.isLt.le l.isLt.le).ne']
/-- Scaffolding entry minor ratio: each entry `T i j` of a positive matrix `T` is recovered from
contiguous prefix minors of `X = lScaffoldingMatrix T` via
`T i j = det X[{..i}, {..j}] / det X[{..i-1}, {..j-1}]`. -/
theorem lScaffolding_entry_eq_div_det {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) : T i j =
      (prefixSubmatrix (lScaffoldingMatrix T) i j).det /
        prevPrefixDet (lScaffoldingMatrix T) i.1 j.1 i.isLt.le j.isLt.le := by
  rw [prefixSubmatrix_det_eq_mul_prevPrefixDet hT i j, mul_div_cancel_right₀ _
    (prevPrefixDet_pos (isTotallyPositive_lScaffoldingMatrix hT) i.1 j.1 i.isLt.le j.isLt.le).ne']
end LMinors
end Papers.arxiv_2109_06369
