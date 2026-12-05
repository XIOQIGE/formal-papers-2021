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

public import PaperLib.Combinatorics.Network.GesselViennot
public import Papers.arxiv_2109_06369.Preliminaries

/-!
# $\Gamma$-Digraph and Scaffolding Matrix $X(T)$ (`arXiv:2109.06369v1`)

This module formalizes the combinatorial $\Gamma$-graph setup of Section 3.1 (vertex set, acyclic
digraph $G^\Gamma_{m,n}$, edge weights, scaffolding matrix $X(T)$, primary paths, row/column walk
uniqueness, first-turn column, and bounded partial path-weight recurrences) from Karel Casteels,
*Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`).

## Main declarations

* `GammaVertex`, `gammaDigraph`, `gammaDigraph_isAcyclic`, `gammaEdgeWeight`,
  `gammaScaffoldingMatrix`, `primaryGammaPath`, `primaryGammaPath_def`,
  `pathWeight_primaryGammaPath`.
* Row/column walk uniqueness: `eq_gammaHorizWalk`, `eq_gammaRowToGrid`, `eq_gammaVertWalk`,
  `eq_gammaGridToCol`.
* First-turn column & bounded sums: `gammaFirstTurnCol`, `gammaBoundedTotalWeight`,
  `gammaBoundedTotalWeight_rec`, `gammaScaffoldingMatrix_last_col`,
  `gammaScaffoldingMatrix_last_row`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 3. The $\Gamma$-digraph, scaffolding matrix $X(T)$, and path weights -/

section GammaGraph

/-- Vertices of the $\Gamma$-digraph `G^Γ_{m,n}(T)`: internal grid vertices `(i, j)`, row
sources `row i`, and column sinks `col j`. -/
inductive GammaVertex (m n : ℕ) : Type
  | grid (i : Fin m) (j : Fin n) | row (i : Fin m) | col (j : Fin n)
  deriving DecidableEq

/-- Canonical equivalence between `GammaVertex m n` and `(Fin m × Fin n) ⊕ Fin m ⊕ Fin n`. -/
def gammaVertexEquivSum (m n : ℕ) : GammaVertex m n ≃ (Fin m × Fin n) ⊕ Fin m ⊕ Fin n where
  toFun
    | .grid i j => Sum.inl (i, j) | .row i => Sum.inr (Sum.inl i) | .col j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (i, j) => .grid i j | Sum.inr (Sum.inl i) => .row i | Sum.inr (Sum.inr j) => .col j
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | _ | _ <;> rfl

instance instFintypeGammaVertex (m n : ℕ) : Fintype (GammaVertex m n) :=
  Fintype.ofEquiv _ (gammaVertexEquivSum m n).symm

/-- Adjacency predicate of the $\Gamma$-digraph `G^Γ_{m,n}`. -/
def gammaAdj (m n : ℕ) : GammaVertex m n → GammaVertex m n → Prop
  | .row i, .grid i' j' => i = i' ∧ j'.1 + 1 = n
  | .grid i₁ j₁, .grid i₂ j₂ => (i₁ = i₂ ∧ j₂.1 + 1 = j₁.1) ∨ (i₁.1 + 1 = i₂.1 ∧ j₁ = j₂)
  | .grid i j, .col j' => i.1 + 1 = m ∧ j = j'
  | _, _ => False

/-- The $\Gamma$-digraph `G^Γ_{m,n}` on `GammaVertex m n`. -/
def gammaDigraph (m n : ℕ) : Digraph (GammaVertex m n) where Adj := gammaAdj m n

theorem gammaDigraph_def (m n : ℕ) : gammaDigraph m n = ⟨gammaAdj m n⟩ := rfl
@[simp, grind =] theorem gammaDigraph_adj_row_grid {m n : ℕ} (i i' : Fin m) (j' : Fin n) :
    (gammaDigraph m n).Adj (.row i) (.grid i' j') ↔ i = i' ∧ j'.1 + 1 = n := Iff.rfl
@[simp, grind =] theorem gammaDigraph_adj_grid_grid {m n : ℕ} (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (gammaDigraph m n).Adj (.grid i₁ j₁) (.grid i₂ j₂) ↔
      (i₁ = i₂ ∧ j₂.1 + 1 = j₁.1) ∨ (i₁.1 + 1 = i₂.1 ∧ j₁ = j₂) := Iff.rfl
@[simp, grind =] theorem gammaDigraph_adj_grid_col {m n : ℕ} (i : Fin m) (j j' : Fin n) :
    (gammaDigraph m n).Adj (.grid i j) (.col j') ↔ i.1 + 1 = m ∧ j = j' := Iff.rfl
@[simp] theorem not_gammaDigraph_adj_col {m n : ℕ} (j : Fin n) (y : GammaVertex m n) :
    ¬ (gammaDigraph m n).Adj (.col j) y := by cases y <;> simp [gammaDigraph, gammaAdj]
@[simp] theorem not_gammaDigraph_adj_row {m n : ℕ} (x : GammaVertex m n) (i : Fin m) :
    ¬ (gammaDigraph m n).Adj x (.row i) := by cases x <;> simp [gammaDigraph, gammaAdj]
@[simp] theorem not_gammaDigraph_adj_row_col {m n : ℕ} (i : Fin m) (j : Fin n) :
    ¬ (gammaDigraph m n).Adj (.row i) (.col j) := id

/-- Strict topological rank on `GammaVertex m n`. -/
def gammaRank {m n : ℕ} : GammaVertex m n → ℕ
  | .row i => i.1 | .grid i j => i.1 + (n - j.1) | .col j => m + (n - j.1)

@[simp, grind =] theorem gammaRank_row {m n : ℕ} (i : Fin m) :
    gammaRank (.row i : GammaVertex m n) = i.1 := rfl
@[simp, grind =] theorem gammaRank_grid {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaRank (.grid i j) = i.1 + (n - j.1) := rfl
@[simp, grind =] theorem gammaRank_col {m n : ℕ} (j : Fin n) :
    gammaRank (.col j : GammaVertex m n) = m + (n - j.1) := rfl

theorem gammaRank_lt_of_adj {m n : ℕ} {x y : GammaVertex m n}
    (h : (gammaDigraph m n).Adj x y) : gammaRank x < gammaRank y := by
  cases x with
  | row _ => cases y with | grid _ _ => obtain ⟨rfl, _⟩ := h; simp | _ => cases h
  | grid _ _ => cases y with
    | grid _ _ => rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> (simp; omega)
    | col _ => obtain ⟨_, rfl⟩ := h; simp
    | row _ => cases h
  | col _ => cases y <;> cases h

theorem gammaRank_lt_of_transGen {m n : ℕ} {x y : GammaVertex m n}
    (h : Relation.TransGen (gammaDigraph m n).Adj x y) : gammaRank x < gammaRank y := by
  induction h with
  | single hadj => exact gammaRank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (gammaRank_lt_of_adj hadj)

/-- The $\Gamma$-digraph `gammaDigraph m n` is acyclic. -/
theorem gammaDigraph_isAcyclic (m n : ℕ) : (gammaDigraph m n).IsAcyclic :=
  fun _ hv ↦ lt_irrefl _ (gammaRank_lt_of_transGen hv)

/-- Quiver-level acyclicity witness for `gammaDigraph m n`. -/
theorem gammaQuiver_isAcyclic (m n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (GammaVertex m n) ⟨(gammaDigraph m n).AdjHom⟩ :=
  Digraph.isAcyclic_iff_quiverIsAcyclic.mp (gammaDigraph_isAcyclic m n)

/-- Edge weight function on `gammaDigraph m n`: `(row i, grid i (n - 1))` carries
`T i (n - 1)`, horizontal edges `(grid i j₁, grid i j₂)` carry `T i j₂ * (T i j₁)⁻¹`, and
vertical edges carry `1`. -/
noncomputable def gammaEdgeWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (x y : GammaVertex m n) (_ : (gammaDigraph m n).AdjHom x y) : ℝ :=
  match x, y with
  | .row _, .grid i' j' => T i' j'
  | .grid i₁ j₁, .grid i₂ j₂ => if i₁ = i₂ then T i₂ j₂ * (T i₁ j₁)⁻¹ else 1
  | .grid _ _, .col _ => 1
  | _, _ => 1

theorem gammaEdgeWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (x y : GammaVertex m n)
    (e : (gammaDigraph m n).AdjHom x y) : gammaEdgeWeight T x y e = match x, y with
      | .row _, .grid i' j' => T i' j'
      | .grid i₁ j₁, .grid i₂ j₂ => if i₁ = i₂ then T i₂ j₂ * (T i₁ j₁)⁻¹ else 1
      | .grid _ _, .col _ => 1 | _, _ => 1 := rfl

theorem gammaEdgeWeight_apply {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (x y : GammaVertex m n)
    (e : (gammaDigraph m n).AdjHom x y) : gammaEdgeWeight T x y e = match x, y with
      | .row _, .grid i' j' => T i' j'
      | .grid i₁ j₁, .grid i₂ j₂ => if i₁ = i₂ then T i₂ j₂ * (T i₁ j₁)⁻¹ else 1
      | .grid _ _, .col _ => 1 | _, _ => 1 := rfl

@[simp, grind =] theorem gammaEdgeWeight_row_grid {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i i' : Fin m) (j' : Fin n) (e : (gammaDigraph m n).AdjHom (.row i) (.grid i' j')) :
    gammaEdgeWeight T (.row i) (.grid i' j') e = T i' j' := rfl

@[simp, grind =] theorem gammaEdgeWeight_grid_grid {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n)
    (e : (gammaDigraph m n).AdjHom (.grid i₁ j₁) (.grid i₂ j₂)) :
    gammaEdgeWeight T (.grid i₁ j₁) (.grid i₂ j₂) e =
      if i₁ = i₂ then T i₂ j₂ * (T i₁ j₁)⁻¹ else 1 := rfl

@[simp, grind =] theorem gammaEdgeWeight_grid_col {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j j' : Fin n) (e : (gammaDigraph m n).AdjHom (.grid i j) (.col j')) :
    gammaEdgeWeight T (.grid i j) (.col j') e = 1 := rfl

theorem gammaEdgeWeight_pos {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T)
    {x y : GammaVertex m n} (e : (gammaDigraph m n).AdjHom x y) :
    0 < gammaEdgeWeight T x y e := by
  cases x <;> cases y <;> simp only [gammaEdgeWeight]
  all_goals first
    | exact one_pos | exact hT _ _
    | (split_ifs; exacts [mul_pos (hT _ _) (inv_pos.mpr (hT _ _)), one_pos])

theorem pathWeight_gammaEdgeWeight_pos {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    0 < TauCeti.pathWeight (gammaEdgeWeight T) p := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [TauCeti.pathWeight_cons]; exact mul_pos ih (gammaEdgeWeight_pos hT e)

/-- The $\Gamma$-scaffolding matrix `X(T)` of an `m × n` matrix `T`: `X(T) i j` is the total
path weight from `row i` to `col j` in `gammaDigraph m n`. -/
noncomputable def gammaScaffoldingMatrix {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ TauCeti.totalPathWeight
    (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (gammaDigraph_isAcyclic m n))
    (gammaEdgeWeight T) (.row i) (.col j)

theorem gammaScaffoldingMatrix_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) :
    gammaScaffoldingMatrix T = Matrix.of fun i j ↦ TauCeti.totalPathWeight
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (gammaDigraph_isAcyclic m n))
      (gammaEdgeWeight T) (.row i) (.col j) := rfl

@[simp, grind =] theorem gammaScaffoldingMatrix_apply {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : gammaScaffoldingMatrix T i j = TauCeti.totalPathWeight
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (gammaDigraph_isAcyclic m n))
      (gammaEdgeWeight T) (.row i) (.col j) := rfl

private theorem subsingleton_gammaAdjHom (m n : ℕ) (x y : GammaVertex m n) :
    Subsingleton ((gammaDigraph m n).AdjHom x y) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Row coordinate bound along walks in `gammaDigraph m n` (`col j` takes `m`). -/
def gammaRowBound {m n : ℕ} : GammaVertex m n → ℕ
  | .row i => i.1 | .grid i _ => i.1 | .col _ => m

/-- Column coordinate bound along walks in `gammaDigraph m n` (`row i` takes `n`). -/
def gammaColBound {m n : ℕ} : GammaVertex m n → ℕ
  | .row _ => n | .grid _ j => j.1 | .col j => j.1

@[simp] theorem gammaRowBound_row {m n : ℕ} (i : Fin m) :
    gammaRowBound (.row i : GammaVertex m n) = i.1 := rfl
@[simp] theorem gammaRowBound_grid {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaRowBound (.grid i j) = i.1 := rfl
@[simp] theorem gammaRowBound_col {m n : ℕ} (j : Fin n) :
    gammaRowBound (.col j : GammaVertex m n) = m := rfl
@[simp] theorem gammaColBound_row {m n : ℕ} (i : Fin m) :
    gammaColBound (.row i : GammaVertex m n) = n := rfl
@[simp] theorem gammaColBound_grid {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaColBound (.grid i j) = j.1 := rfl
@[simp] theorem gammaColBound_col {m n : ℕ} (j : Fin n) :
    gammaColBound (.col j : GammaVertex m n) = j.1 := rfl

theorem gammaRowBound_le_of_adj {m n : ℕ} {x y : GammaVertex m n}
    (h : (gammaDigraph m n).Adj x y) : gammaRowBound x ≤ gammaRowBound y := by
  cases x with
  | row _ => cases y with | grid _ _ => obtain ⟨rfl, _⟩ := h; exact le_rfl | _ => cases h
  | grid _ _ => cases y with
    | grid _ _ => rcases h with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [exact le_rfl; (simp; omega)]
    | col _ => simp | row _ => cases h
  | col _ => cases y <;> cases h

theorem gammaColBound_le_of_adj {m n : ℕ} {x y : GammaVertex m n}
    (h : (gammaDigraph m n).Adj x y) : gammaColBound y ≤ gammaColBound x := by
  cases x with
  | row _ => cases y with | grid _ _ => simp | _ => cases h
  | grid _ _ => cases y with
    | grid _ _ => rcases h with ⟨_, _⟩ | ⟨_, rfl⟩ <;> [(simp; omega); exact le_rfl]
    | col _ => obtain ⟨_, rfl⟩ := h; exact le_rfl | row _ => cases h
  | col _ => cases y <;> cases h

theorem gammaRowBound_le_of_walk {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : gammaRowBound x ≤ gammaRowBound y := by
  induction p with
  | nil => exact le_rfl | cons _ e ih => exact ih.trans (gammaRowBound_le_of_adj e.down)

theorem gammaColBound_le_of_walk {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : gammaColBound y ≤ gammaColBound x := by
  induction p with
  | nil => exact le_rfl | cons _ e ih => exact (gammaColBound_le_of_adj e.down).trans ih

theorem gammaRowBound_mem_vertices {m n : ℕ} {x y v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) (hv : v ∈ p.vertices) :
    gammaRowBound x ≤ gammaRowBound v ∧ gammaRowBound v ≤ gammaRowBound y := by
  obtain ⟨p₁, p₂, _⟩ := @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨_⟩ _ _ p v hv
  exact ⟨gammaRowBound_le_of_walk p₁, gammaRowBound_le_of_walk p₂⟩

theorem gammaColBound_mem_vertices {m n : ℕ} {x y v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) (hv : v ∈ p.vertices) :
    gammaColBound y ≤ gammaColBound v ∧ gammaColBound v ≤ gammaColBound x := by
  obtain ⟨p₁, p₂, _⟩ := @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨_⟩ _ _ p v hv
  exact ⟨gammaColBound_le_of_walk p₂, gammaColBound_le_of_walk p₁⟩

private theorem list_pairwise_of_isChain {α : Type*} (r : α → α → Prop)
    (htrans : ∀ ⦃a b c⦄, r a b → r b c → r a c) : ∀ {l : List α}, l.IsChain r → l.Pairwise r
  | [], _ => .nil | [x], _ => List.pairwise_singleton r x
  | _ :: _ :: _, hc => by
    rw [List.isChain_cons_cons] at hc; have hp := list_pairwise_of_isChain r htrans hc.2
    exact List.Pairwise.cons (fun c hc' ↦ (List.mem_cons.mp hc').elim (fun h ↦ h ▸ hc.1)
      fun hc'' ↦ htrans hc.1 (List.rel_of_pairwise_cons hp hc'')) hp

theorem pairwise_gammaRowBound_vertices {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    p.vertices.Pairwise (fun u v ↦ gammaRowBound u ≤ gammaRowBound v) :=
  list_pairwise_of_isChain (fun u v ↦ gammaRowBound u ≤ gammaRowBound v) (fun _ _ _ ↦ le_trans)
    ((Digraph.isChain_vertices p).imp fun _ _ h ↦ gammaRowBound_le_of_adj h)

theorem pairwise_gammaColBound_vertices {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) :
    p.vertices.Pairwise (fun u v ↦ gammaColBound v ≤ gammaColBound u) :=
  list_pairwise_of_isChain (fun u v ↦ gammaColBound v ≤ gammaColBound u)
    (fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁)
    ((Digraph.isChain_vertices p).imp fun _ _ h ↦ gammaColBound_le_of_adj h)

theorem mem_vertices_row_iff {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) (r : Fin m) :
    GammaVertex.row r ∈ p.vertices ↔ x = GammaVertex.row r := by
  induction p with
  | nil => simp [eq_comm]
  | cons _ e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, ih]
    exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (h' ▸ e.down) (not_gammaDigraph_adj_row _ r), Or.inl⟩

theorem mem_vertices_col_iff {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) (c : Fin n) :
    GammaVertex.col c ∈ p.vertices ↔ y = GammaVertex.col c := by
  induction p with
  | nil => simp [eq_comm]
  | @cons _ w _ e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, ih]
    exact ⟨fun h ↦ h.elim (fun h' ↦ absurd (h'.symm ▸ e.down) (not_gammaDigraph_adj_col c w))
      Eq.symm, fun h ↦ Or.inr h.symm⟩

theorem grid_bounds_of_mem_vertices {m n : ℕ} {i a : Fin m} {j b : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
    (hab : GammaVertex.grid a b ∈ p.vertices) : i ≤ a ∧ j ≤ b :=
  ⟨(gammaRowBound_mem_vertices p hab).1, (gammaColBound_mem_vertices p hab).1⟩

theorem row_mem_vertices_iff {m n : ℕ} {i r : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.row r ∈ p.vertices ↔ r = i := (mem_vertices_row_iff p r).trans (by simp [eq_comm])

theorem col_mem_vertices_iff {m n : ℕ} {i : Fin m} {j c : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.col c ∈ p.vertices ↔ c = j := (mem_vertices_col_iff p c).trans (by simp [eq_comm])

theorem grid_last_col_mem_vertices_of_row_ne {m n : ℕ} {i : Fin m} {y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) y) (hy : y ≠ .row i) (hn : 0 < n) :
    GammaVertex.grid i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ p.vertices := by
  induction p with
  | nil => exact absurd rfl hy
  | @cons z w p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    by_cases hz : z = .row i
    · subst hz; cases w with
      | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
      | grid i' j' => obtain ⟨rfl, _⟩ := (gammaDigraph_adj_row_grid i i' j').mp e.down
                      exact Or.inr (by congr 1; ext; dsimp; omega)
    · exact Or.inl (ih hz)

theorem grid_last_col_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.grid i ⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ ∈ p.vertices :=
  grid_last_col_mem_vertices_of_row_ne p (by simp) j.pos

theorem grid_last_row_mem_vertices_of_ne_col {m n : ℕ} {x : GammaVertex m n} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x (.col j)) (hx : x ≠ .col j) (hm : 0 < m) :
    GammaVertex.grid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j ∈ p.vertices := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  cases p with
  | nil => exact absurd rfl hx
  | @cons z _ p' e =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    cases z with
    | row _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
    | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
    | grid a b =>
      obtain ⟨_, rfl⟩ := (gammaDigraph_adj_grid_col a b j).mp e.down
      exact Or.inl (by
        rw [show GammaVertex.grid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ b = GammaVertex.grid a b from
          congrArg (fun x ↦ GammaVertex.grid x b) (Fin.ext (by dsimp; omega))]
        exact _root_.Quiver.Path.end_mem_vertices p')

theorem grid_last_row_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.grid ⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩ j ∈ p.vertices :=
  grid_last_row_mem_vertices_of_ne_col p (by simp) i.pos

theorem isEmpty_gammaWalk_grid_same_row {m n : ℕ} (i : Fin m) {b a : Fin n} (hba : b < a) :
    IsEmpty (TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i b) (.grid i a)) :=
  ⟨fun p ↦ not_le_of_gt hba (by simpa using gammaColBound_le_of_walk p)⟩

theorem isEmpty_gammaWalk_grid_col_of_lt {m n : ℕ} (i : Fin m) {b j : Fin n} (hbj : b < j) :
    IsEmpty (TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i b) (.col j)) :=
  ⟨fun p ↦ not_le_of_gt hbj (by simpa using gammaColBound_le_of_walk p)⟩

/-- Helper constructing the `d`-step horizontal walk along row `i` ending at `b - d`. -/
def gammaHorizAux {m n : ℕ} (i : Fin m) (b : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ b.1),
      TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i b) (.grid i ⟨b.1 - d, by omega⟩)
  | 0, _ => TauCeti.ArrowWalk.nil (GammaVertex.grid i b)
  | d + 1, hd => (gammaHorizAux i b d (Nat.le_of_succ_le hd)).cons
      ⟨(gammaDigraph_adj_grid_grid i i ⟨b.1 - d, by omega⟩ ⟨b.1 - (d + 1), by omega⟩).mpr
        (Or.inl ⟨rfl, by dsimp; omega⟩)⟩

/-- Horizontal walk along row `i` from `.grid i b` to `.grid i a` for `a ≤ b`. -/
def gammaHorizWalk {m n : ℕ} (i : Fin m) {b a : Fin n} (hab : a ≤ b) :
    TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i b) (.grid i a) :=
  TauCeti.ArrowWalk.castTarget
    (congrArg (GammaVertex.grid i) (Fin.ext (by dsimp; have : a.1 ≤ b.1 := hab; omega)))
    (gammaHorizAux i b (b.1 - a.1) (Nat.sub_le b.1 a.1))

private theorem grid_mem_vertices_gammaHorizAux {m n : ℕ} (i : Fin m) (b : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ b.1) (k : ℕ) (hkd : k ≤ d),
      GammaVertex.grid i ⟨b.1 - k, by omega⟩ ∈ (gammaHorizAux i b d hd).vertices
  | 0, _, k, hkd => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkd; simp [gammaHorizAux]
  | d + 1, hd, k, hkd => by
    let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
    rw [gammaHorizAux, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    exact (Nat.eq_or_lt_of_le hkd).elim (fun h ↦ Or.inr (by subst h; rfl))
      fun h ↦ Or.inl (grid_mem_vertices_gammaHorizAux i b d _ k (Nat.le_of_lt_succ h))

theorem grid_mem_vertices_gammaHorizWalk {m n : ℕ} (i : Fin m) {b a c : Fin n}
    (hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b) :
    GammaVertex.grid i c ∈ (gammaHorizWalk i hab).vertices := by
  rw [gammaHorizWalk, TauCeti.ArrowWalk.vertices_castTarget]
  have hmem := grid_mem_vertices_gammaHorizAux i b (b.1 - a.1) (Nat.sub_le b.1 a.1) (b.1 - c.1)
    (Nat.sub_le_sub_left hac b.1)
  rwa [show (⟨b.1 - (b.1 - c.1), by omega⟩ : Fin n) = c from
    Fin.ext (by dsimp; have : c.1 ≤ b.1 := hcb; omega)] at hmem

/-- Helper constructing the `d`-step vertical walk along column `j` ending at `a + d`. -/
def gammaVertAux {m n : ℕ} (j : Fin n) (a : Fin m) :
    ∀ (d : ℕ) (hd : a.1 + d < m),
      TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.grid ⟨a.1 + d, hd⟩ j)
  | 0, _ => TauCeti.ArrowWalk.nil (GammaVertex.grid a j)
  | d + 1, hd => (gammaVertAux j a d (by omega)).cons
      ⟨(gammaDigraph_adj_grid_grid ⟨a.1 + d, by omega⟩ ⟨a.1 + (d + 1), hd⟩ j j).mpr
        (Or.inr ⟨by dsimp; omega, rfl⟩)⟩

/-- Vertical walk along column `j` from `.grid a j` to `.grid b j` for `a ≤ b`. -/
def gammaVertWalk {m n : ℕ} (j : Fin n) {a b : Fin m} (hab : a ≤ b) :
    TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.grid b j) :=
  TauCeti.ArrowWalk.castTarget
    (congrArg (fun x ↦ GammaVertex.grid x j)
      (Fin.ext (by dsimp; have : a.1 ≤ b.1 := hab; omega)))
    (gammaVertAux j a (b.1 - a.1) (by have : a.1 ≤ b.1 := hab; omega))

/-- Canonical horizontal walk from `.row i` to `.grid i c`. -/
def gammaRowToGrid {m n : ℕ} (i : Fin m) (c : Fin n) :
    TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.grid i c) :=
  let cMax : Fin n := ⟨n - 1, Nat.sub_lt c.pos zero_lt_one⟩
  ((TauCeti.ArrowWalk.nil (.row i)).cons
    ⟨(gammaDigraph_adj_row_grid i i cMax).mpr ⟨rfl, Nat.sub_add_cancel c.pos⟩⟩).comp
    (gammaHorizWalk i (Fin.le_def.mpr (by change c.1 ≤ n - 1; omega)))

theorem grid_mem_vertices_gammaRowToGrid {m n : ℕ} (i : Fin m) {c l : Fin n} (hcl : c ≤ l) :
    GammaVertex.grid i l ∈ (gammaRowToGrid i c).vertices := by
  rw [gammaRowToGrid, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  exact Or.inr (grid_mem_vertices_gammaHorizWalk i _ hcl
    (Fin.le_def.mpr (by change l.1 ≤ n - 1; omega)))

/-- Canonical vertical walk from `.grid a j` to `.col j`. -/
def gammaGridToCol {m n : ℕ} (a : Fin m) (j : Fin n) :
    TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.col j) :=
  let aMax : Fin m := ⟨m - 1, Nat.sub_lt a.pos zero_lt_one⟩
  (gammaVertWalk j (Fin.le_def.mpr (by change a.1 ≤ m - 1; omega))).cons
    ⟨(gammaDigraph_adj_grid_col aMax j j).mpr ⟨Nat.sub_add_cancel a.pos, rfl⟩⟩

/-- The primary $\Gamma$-path from `row i` to `col j`, turning once at `(i, j)`. -/
def primaryGammaPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j) :=
  (gammaRowToGrid i j).comp (gammaGridToCol i j)

theorem primaryGammaPath_def {m n : ℕ} (i : Fin m) (j : Fin n) :
    primaryGammaPath i j = (gammaRowToGrid i j).comp (gammaGridToCol i j) := rfl

theorem pathWeight_gammaHorizWalk_of_lt {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    {b a : Fin n} (hab : a < b) (hT : ∀ c : Fin n, a < c → c ≤ b → T i c ≠ 0) :
    TauCeti.pathWeight (gammaEdgeWeight T) (gammaHorizWalk i hab.le) = T i a * (T i b)⁻¹ := by
  have hind : ∀ (d : ℕ) (hd : d ≤ b.1), 0 < d →
      (∀ c : Fin n, ⟨b.1 - d, by omega⟩ < c → c ≤ b → T i c ≠ 0) →
      TauCeti.pathWeight (gammaEdgeWeight T) (gammaHorizAux i b d hd) =
        T i ⟨b.1 - d, by omega⟩ * (T i b)⁻¹ := by
    intro d hd hd0 hTd; induction d with
    | zero => omega
    | succ d ih =>
      rw [gammaHorizAux, TauCeti.pathWeight_cons, gammaEdgeWeight_grid_grid, ite_eq_left rfl]
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · simp [gammaHorizAux]
      · have hs : (⟨b.1 - (d + 1), by omega⟩ : Fin n) < ⟨b.1 - d, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        rw [ih _ hdpos (fun c hc₁ hc₂ ↦ hTd c (lt_trans hs hc₁) hc₂)]
        field_simp [hTd _ hs (Fin.le_def.mpr (by change b.1 - d ≤ b.1; omega))]
  have heq : (⟨b.1 - (b.1 - a.1), by omega⟩ : Fin n) = a :=
    Fin.ext (by dsimp; have : a.1 < b.1 := hab; omega)
  rw [gammaHorizWalk, TauCeti.pathWeight_castTarget]
  exact (hind (b.1 - a.1) (Nat.sub_le b.1 a.1) (by have : a.1 < b.1 := hab; omega)
    (fun c hc₁ hc₂ ↦ hT c (heq ▸ hc₁) hc₂)).trans (by rw [heq])

theorem pathWeight_gammaRowToGrid_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (c : Fin n) (hT : ∀ b : Fin n, c < b → T i b ≠ 0) :
    TauCeti.pathWeight (gammaEdgeWeight T) (gammaRowToGrid i c) = T i c := by
  let cMax : Fin n := ⟨n - 1, Nat.sub_lt c.pos zero_lt_one⟩
  have hc : c ≤ cMax := Fin.le_def.mpr (by change c.1 ≤ n - 1; omega)
  rw [gammaRowToGrid, TauCeti.pathWeight_comp, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil,
    one_mul, gammaEdgeWeight_row_grid]
  rcases eq_or_lt_of_le hc with heq | hlt
  · have haux : ∀ d (hd : d ≤ cMax.1), d = 0 →
        TauCeti.pathWeight (gammaEdgeWeight T) (gammaHorizAux i cMax d hd) = 1 := by
      rintro _ _ rfl; simp [gammaHorizAux]
    change T i cMax * TauCeti.pathWeight (gammaEdgeWeight T) (gammaHorizWalk i hc) = T i c
    rw [gammaHorizWalk, TauCeti.pathWeight_castTarget, haux _ _ (by rw [heq]; simp), mul_one, heq]
  · change T i cMax * TauCeti.pathWeight (gammaEdgeWeight T) (gammaHorizWalk i hc) = T i c
    rw [pathWeight_gammaHorizWalk_of_lt T i hlt (fun b hb _ ↦ hT b hb)]
    field_simp [hT cMax hlt]

theorem pathWeight_of_same_col {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (a : Fin m) (j : Fin n) :
    ∀ {y : GammaVertex m n} (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) y),
      gammaColBound y = j.1 → TauCeti.pathWeight (gammaEdgeWeight T) p = 1 := by
  intro y p hy; induction p with
  | nil => simp
  | @cons z w p' e ih =>
    have hcz : gammaColBound z = j.1 := by
      have := gammaColBound_le_of_walk p'; have := gammaColBound_le_of_adj e.down
      simp only [gammaColBound_grid] at *; omega
    rw [TauCeti.pathWeight_cons, ih hcz, one_mul]
    cases z with
    | row _ => simp at hcz; omega
    | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
    | grid iz jz => cases w with
      | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
      | col _ => exact gammaEdgeWeight_grid_col T iz jz _ e
      | grid iw jw =>
        simp only [gammaColBound_grid] at hcz hy
        have hne : iz ≠ iw := by
          rcases (gammaDigraph_adj_grid_grid iz iw jz jw).mp e.down with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · exact Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
        rw [gammaEdgeWeight_grid_grid, ite_eq_right hne]

@[simp] theorem pathWeight_gammaVertWalk {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    {a b : Fin m} (hab : a ≤ b) :
    TauCeti.pathWeight (gammaEdgeWeight T) (gammaVertWalk j hab) = 1 :=
  pathWeight_of_same_col T a j (gammaVertWalk j hab) rfl

theorem pathWeight_gammaGridToCol {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (a : Fin m)
    (j : Fin n) : TauCeti.pathWeight (gammaEdgeWeight T) (gammaGridToCol a j) = 1 :=
  pathWeight_of_same_col T a j (gammaGridToCol a j) rfl

@[simp] theorem pathWeight_of_grid_col {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ) (a : Fin m)
    (j : Fin n) (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.col j)) :
    TauCeti.pathWeight (gammaEdgeWeight T) p = 1 := pathWeight_of_same_col T a j p rfl

theorem pathWeight_primaryGammaPath_of_ne_zero {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : ∀ a b, T a b ≠ 0) (i : Fin m) (j : Fin n) :
    TauCeti.pathWeight (gammaEdgeWeight T) (primaryGammaPath i j) = T i j := by
  rw [primaryGammaPath, TauCeti.pathWeight_comp,
    pathWeight_gammaRowToGrid_of_ne_zero T i j (fun b _ ↦ hT i b),
    pathWeight_gammaGridToCol, mul_one]

theorem pathWeight_primaryGammaPath {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) :
    TauCeti.pathWeight (gammaEdgeWeight T) (primaryGammaPath i j) = T i j :=
  pathWeight_primaryGammaPath_of_ne_zero (fun a b ↦ (hT a b).ne') i j

theorem gammaScaffoldingMatrix_pos {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) : IsPositiveMatrix (gammaScaffoldingMatrix T) := fun i j ↦ by
  rw [gammaScaffoldingMatrix_apply, TauCeti.totalPathWeight_def]
  exact Finset.sum_pos' (fun p _ ↦ (pathWeight_gammaEdgeWeight_pos hT p).le)
    ⟨primaryGammaPath i j, TauCeti.mem_arrowWalkFinset _ _,
      pathWeight_gammaEdgeWeight_pos hT (primaryGammaPath i j)⟩

private theorem arrowWalk_unique_of_backUnique {V : Type*} (Q : V → V → Type*)
    [∀ x y, Subsingleton (Q x y)] (hacyc : @TauCeti.Quiver.IsAcyclic V ⟨Q⟩) (x : V)
    (P : V → Prop) (hP : ∀ {z y}, P y → Nonempty (TauCeti.ArrowWalk Q x z) → Q z y →
      P z ∧ ∀ z', Nonempty (TauCeti.ArrowWalk Q x z') → Q z' y → z' = z) :
    ∀ {y : V}, P y → ∀ p q : TauCeti.ArrowWalk Q x y, p = q := by
  let _ : _root_.Quiver V := ⟨Q⟩
  intro y hy p; induction p with
  | nil => intro q; exact (@TauCeti.Quiver.IsAcyclic.eq_nil _ ⟨_⟩ hacyc _ q).symm
  | @cons zp _ p' ep ih =>
    intro q; cases q with
    | nil =>
      have hlen := congrArg Quiver.Path.length (@TauCeti.Quiver.IsAcyclic.eq_nil _ ⟨_⟩ hacyc _
        (p'.cons ep))
      simp at hlen
    | @cons zq _ q' eq =>
      obtain ⟨hPz, huniq⟩ := hP hy ⟨p'⟩ ep; obtain rfl : zq = zp := huniq zq ⟨q'⟩ eq
      obtain rfl : p' = q' := ih hPz q'; obtain rfl : ep = eq := Subsingleton.elim ep eq; rfl

private theorem gammaWalk_row_unique {m n : ℕ} (i : Fin m) {x : GammaVertex m n}
    (hx : gammaRowBound x = i.1) {c : Fin n}
    (p q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x (.grid i c)) : p = q := by
  let _ := subsingleton_gammaAdjHom m n
  have hstep : ∀ {z : GammaVertex m n} {cy : Fin n},
      TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x z → (gammaDigraph m n).Adj z (.grid i cy) →
      gammaRowBound z = i.1 ∧ ((cy.1 + 1 = n ∧ z = .row i) ∨
        (cy.1 + 1 < n ∧ ∃ h : cy.1 + 1 < n, z = .grid i ⟨cy.1 + 1, h⟩)) := by
    intro z cy r hadj
    have hrb := gammaRowBound_le_of_walk r; have hrz := gammaRowBound_le_of_adj hadj
    have hz : gammaRowBound z = i.1 := by simp only [gammaRowBound_grid] at hrz; omega
    refine ⟨hz, ?_⟩
    cases z with
    | row iz => obtain ⟨hiz, hcy⟩ := (gammaDigraph_adj_row_grid iz i cy).mp hadj
                exact Or.inl ⟨hcy, congrArg GammaVertex.row hiz⟩
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | grid iz jz =>
      have hiz : iz = i := Fin.ext (by simpa using hz); subst iz
      rcases (gammaDigraph_adj_grid_grid i i jz cy).mp hadj with ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inr ⟨by omega, by omega, congrArg (GammaVertex.grid i) (Fin.ext (by dsimp; omega))⟩
      · omega
  refine arrowWalk_unique_of_backUnique _ (gammaQuiver_isAcyclic m n) x
    (fun v ↦ gammaRowBound v = i.1) (fun {z y} hy ⟨r⟩ e ↦ ?_) rfl p q
  cases y with
  | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
  | col _ => simp at hy; have := i.isLt; omega
  | grid iy cy =>
    have hiy : iy = i := Fin.ext hy; subst iy
    obtain ⟨hz, hfz⟩ := hstep r e.down; refine ⟨hz, fun z' ⟨r'⟩ e' ↦ ?_⟩
    obtain ⟨_, hfz'⟩ := hstep r' e'.down
    rcases hfz with ⟨hc, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hfz' with ⟨hc', rfl⟩ | ⟨_, _, rfl⟩ <;>
      first | rfl | omega

theorem eq_gammaHorizWalk {m n : ℕ} (i : Fin m) {b a : Fin n} (hab : a ≤ b)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid i b) (.grid i a)) :
    p = gammaHorizWalk i hab := gammaWalk_row_unique i rfl p (gammaHorizWalk i hab)

theorem eq_gammaRowToGrid {m n : ℕ} (i : Fin m) (c : Fin n)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.grid i c)) :
    p = gammaRowToGrid i c := gammaWalk_row_unique i rfl p (gammaRowToGrid i c)

theorem pathWeight_of_row_grid_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (c : Fin n) (hT : ∀ b : Fin n, c < b → T i b ≠ 0)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.grid i c)) :
    TauCeti.pathWeight (gammaEdgeWeight T) p = T i c := by
  rw [eq_gammaRowToGrid i c p]; exact pathWeight_gammaRowToGrid_of_ne_zero T i c hT

private theorem gammaWalk_col_unique {m n : ℕ} {x y : GammaVertex m n} {j : Fin n}
    (hx : gammaColBound x = j.1) (hy : gammaColBound y = j.1)
    (p q : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) : p = q := by
  let _ := subsingleton_gammaAdjHom m n
  have hcol : ∀ {z cw : GammaVertex m n} (hm : 0 < m), gammaColBound z = j.1 → cw = .col j →
      (gammaDigraph m n).Adj z cw → z = .grid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j := by
    intro z _ hm hz hcw hadj; subst hcw; cases z with
    | row _ => exact absurd hadj (not_gammaDigraph_adj_row_col _ _)
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | grid iz jz => obtain ⟨_, _⟩ := (gammaDigraph_adj_grid_col iz jz j).mp hadj; subst jz
                    congr 1; exact Fin.ext (by dsimp; omega)
  have hgrd : ∀ {z : GammaVertex m n} {aw : Fin m}, gammaColBound z = j.1 →
      (gammaDigraph m n).Adj z (.grid aw j) →
      ∃ h : aw.1 - 1 < m, z = .grid ⟨aw.1 - 1, h⟩ j := by
    intro z aw hz hadj; cases z with
    | row _ => simp at hz; have := j.isLt; omega
    | col _ => exact absurd hadj (not_gammaDigraph_adj_col _ _)
    | grid iz jz =>
      have hjz : jz = j := Fin.ext hz; subst jz
      rcases (gammaDigraph_adj_grid_grid iz aw j j).mp hadj with ⟨_, _⟩ | ⟨_, _⟩
      · omega
      · exact ⟨by omega, congrArg (fun a ↦ GammaVertex.grid a j) (Fin.ext (by dsimp; omega))⟩
  refine arrowWalk_unique_of_backUnique _ (gammaQuiver_isAcyclic m n) x
    (fun v ↦ gammaColBound v = j.1) (fun {z w} hw ⟨r⟩ e ↦ ?_) hy p q
  have hz : gammaColBound z = j.1 := by
    have := gammaColBound_le_of_walk r; have := gammaColBound_le_of_adj e.down; omega
  refine ⟨hz, fun z' ⟨r'⟩ e' ↦ ?_⟩
  have hz' : gammaColBound z' = j.1 := by
    have := gammaColBound_le_of_walk r'; have := gammaColBound_le_of_adj e'.down; omega
  cases w with
  | row _ => exact absurd e.down (not_gammaDigraph_adj_row _ _)
  | col cw =>
    have hm : 0 < m := by
      cases z with
      | row _ => exact absurd e.down (not_gammaDigraph_adj_row_col _ _)
      | col _ => exact absurd e.down (not_gammaDigraph_adj_col _ _)
      | grid iz _ => exact iz.pos
    have hcw : cw = j := Fin.ext hw; subst cw; rw [hcol hm hz rfl e.down, hcol hm hz' rfl e'.down]
  | grid aw cw =>
    have hcw : cw = j := Fin.ext hw; subst cw
    obtain ⟨_, rfl⟩ := hgrd hz e.down; obtain ⟨_, rfl⟩ := hgrd hz' e'.down; rfl

theorem eq_gammaVertWalk {m n : ℕ} (j : Fin n) {a b : Fin m} (hab : a ≤ b)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.grid b j)) :
    p = gammaVertWalk j hab := gammaWalk_col_unique rfl rfl p (gammaVertWalk j hab)

theorem eq_gammaGridToCol {m n : ℕ} (a : Fin m) (j : Fin n)
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.grid a j) (.col j)) :
    p = gammaGridToCol a j := gammaWalk_col_unique rfl rfl p (gammaGridToCol a j)

/-- Column index of the first $\Gamma$-turn of a walk `p : row i → col j` (minimum `c` with
`.grid i c ∈ p.vertices`). -/
def gammaFirstTurnCol {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) : Fin n :=
  (Finset.univ.filter (fun c : Fin n ↦ GammaVertex.grid i c ∈ p.vertices)).min'
    ⟨⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, grid_last_col_mem_vertices p⟩⟩

theorem gammaFirstTurnCol_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.grid i (gammaFirstTurnCol p) ∈ p.vertices :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun c : Fin n ↦ GammaVertex.grid i c ∈ p.vertices))
    ⟨⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, grid_last_col_mem_vertices p⟩⟩)).2

theorem le_gammaFirstTurnCol {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    j ≤ gammaFirstTurnCol p := (grid_bounds_of_mem_vertices p (gammaFirstTurnCol_mem_vertices p)).2

theorem gammaFirstTurnCol_le_iff_mem_vertices {m n : ℕ} {i : Fin m} {j l : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    gammaFirstTurnCol p ≤ l ↔ GammaVertex.grid i l ∈ p.vertices := by
  refine ⟨fun hle ↦ ?_, fun hl ↦ Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)⟩
  have hc₀ := gammaFirstTurnCol_mem_vertices p
  have hmem : GammaVertex.grid i l ∈ (TauCeti.splitPrefix p hc₀).vertices := by
    rw [eq_gammaRowToGrid i (gammaFirstTurnCol p) (TauCeti.splitPrefix p hc₀)]
    exact grid_mem_vertices_gammaRowToGrid i hle
  rw [← TauCeti.splitPrefix_comp_splitSuffix p hc₀, TauCeti.ArrowWalk.vertices_comp,
    List.mem_append]
  have hend := @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨_⟩ _ _ (TauCeti.splitPrefix p hc₀)
  change (TauCeti.splitPrefix p hc₀).vertices.dropLast ++
    [GammaVertex.grid i (gammaFirstTurnCol p)] = (TauCeti.splitPrefix p hc₀).vertices at hend
  rw [← hend, List.mem_append, List.mem_singleton] at hmem
  exact hmem.elim Or.inl fun h ↦ by
    rw [h]; exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ _)

@[simp] theorem gammaFirstTurnCol_primaryGammaPath {m n : ℕ} (i : Fin m) (j : Fin n) :
    gammaFirstTurnCol (primaryGammaPath i j) = j := by
  refine le_antisymm ?_ (le_gammaFirstTurnCol _)
  rw [gammaFirstTurnCol_le_iff_mem_vertices, primaryGammaPath, TauCeti.ArrowWalk.vertices_comp,
    List.mem_append]
  exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ (gammaGridToCol i j))

/-- Partial scaffolding sum `(X^{(l)}(T))_{i,j}` over walks `row i → col j` whose first
$\Gamma$-turn occurs at column `≤ l`. -/
noncomputable def gammaBoundedTotalWeight {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) : ℝ :=
  ∑ p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row i) (.col j)).filter
      (fun p ↦ gammaFirstTurnCol p ≤ l), TauCeti.pathWeight (gammaEdgeWeight T) p

theorem gammaBoundedTotalWeight_def {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) : gammaBoundedTotalWeight T i j l =
      ∑ p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row i) (.col j)).filter
          (fun p ↦ gammaFirstTurnCol p ≤ l), TauCeti.pathWeight (gammaEdgeWeight T) p := rfl

theorem gammaBoundedTotalWeight_of_val_succ {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) (hl : l.1 + 1 = n) :
    gammaBoundedTotalWeight T i j l = gammaScaffoldingMatrix T i j := by
  rw [gammaBoundedTotalWeight_def, gammaScaffoldingMatrix_apply, TauCeti.totalPathWeight_def,
    Finset.filter_eq_self.mpr]
  exact fun p _ ↦ Fin.le_def.mpr (by have := (gammaFirstTurnCol p).isLt; omega)

theorem gammaBoundedTotalWeight_last {m n : ℕ} (T : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (i : Fin m) (j : Fin (n + 1)) :
    gammaBoundedTotalWeight T i j (Fin.last n) = gammaScaffoldingMatrix T i j :=
  gammaBoundedTotalWeight_of_val_succ T i j (Fin.last n) rfl

theorem gammaBoundedTotalWeight_lt {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) {j l : Fin n} (hlj : l < j) : gammaBoundedTotalWeight T i j l = 0 := by
  rw [gammaBoundedTotalWeight_def, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  exact fun p _ hle ↦ hlj.not_ge (le_trans (le_gammaFirstTurnCol p) hle)

theorem gammaBoundedTotalWeight_eq_mul_totalPathWeight_of_ne_zero {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j l : Fin n)
    (hT : ∀ b : Fin n, l < b → T i b ≠ 0) :
    gammaBoundedTotalWeight T i j l =
      T i l * TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
        (gammaEdgeWeight T) (.grid i l) (.col j) := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  rw [gammaBoundedTotalWeight_def, TauCeti.totalPathWeight_def, Finset.mul_sum]
  refine (Finset.sum_bij (fun q _ ↦ (gammaRowToGrid i l).comp q)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _, by
      rw [gammaFirstTurnCol_le_iff_mem_vertices, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact Or.inr (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ q)⟩)
    (fun _ _ _ _ h ↦ (TauCeti.arrowWalk_comp_inj_of_isAcyclic (gammaQuiver_isAcyclic m n) h).2)
    (fun p hp ↦ by
      have hv := (gammaFirstTurnCol_le_iff_mem_vertices p).mp (Finset.mem_filter.mp hp).2
      refine ⟨TauCeti.splitSuffix p hv, TauCeti.mem_arrowWalkFinset _ _, ?_⟩
      rw [← eq_gammaRowToGrid i l (TauCeti.splitPrefix p hv), TauCeti.splitPrefix_comp_splitSuffix])
    (fun q _ ↦ by
      rw [TauCeti.pathWeight_comp, pathWeight_gammaRowToGrid_of_ne_zero T i l hT])).symm

theorem gammaBoundedTotalWeight_eq_mul_totalPathWeight {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) (i : Fin m) (j l : Fin n) :
    gammaBoundedTotalWeight T i j l = T i l * TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
      (gammaEdgeWeight T) (.grid i l) (.col j) :=
  gammaBoundedTotalWeight_eq_mul_totalPathWeight_of_ne_zero T i j l (fun b _ ↦ (hT i b).ne')

theorem totalPathWeight_grid_self_col {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
      (gammaEdgeWeight T) (.grid i j) (.col j) = 1 := by
  rw [TauCeti.totalPathWeight_def]
  have hsub : TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.grid i j) (.col j) =
      {gammaGridToCol i j} := by
    ext p; simp only [TauCeti.mem_arrowWalkFinset, Finset.mem_singleton, true_iff]
    exact eq_gammaGridToCol i j p
  rw [hsub, Finset.sum_singleton, pathWeight_gammaGridToCol]

theorem gammaBoundedTotalWeight_self_of_ne_zero {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hT : ∀ b : Fin n, j < b → T i b ≠ 0) :
    gammaBoundedTotalWeight T i j j = T i j := by
  rw [gammaBoundedTotalWeight_eq_mul_totalPathWeight_of_ne_zero T i j j hT,
    totalPathWeight_grid_self_col, mul_one]

theorem gammaBoundedTotalWeight_self {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) :
    gammaBoundedTotalWeight T i j j = T i j :=
  gammaBoundedTotalWeight_self_of_ne_zero T i j (fun b _ ↦ (hT i b).ne')

private theorem totalPathWeight_eq_sum_adj_of_ne {V : Type*} [Fintype V]
    (D : Digraph V) [∀ x y, Decidable (D.Adj x y)]
    (hacyc : @TauCeti.Quiver.IsAcyclic V ⟨D.AdjHom⟩)
    (w : ∀ x y, D.AdjHom x y → ℝ) {s t : V} (hst : s ≠ t) :
    TauCeti.totalPathWeight hacyc w s t =
      ∑ y : V, if h : D.Adj s y then w s y ⟨h⟩ * TauCeti.totalPathWeight hacyc w y t else 0 := by
  classical
  let _ : _root_.Quiver V := ⟨D.AdjHom⟩
  have hsub : ∀ x y, Subsingleton (D.AdjHom x y) := fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  have hrhs : (∑ y : V, if h : D.Adj s y then
        w s y ⟨h⟩ * TauCeti.totalPathWeight hacyc w y t else 0) =
      ∑ a ∈ (Finset.univ.filter fun y : V ↦ D.Adj s y).attach.sigma
        (fun y ↦ TauCeti.arrowWalkFinset hacyc y.1 t),
        w s a.1.1 ⟨(Finset.mem_filter.mp a.1.2).2⟩ * TauCeti.pathWeight w a.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V ↦ D.Adj s y),
      Finset.sum_eq_zero (fun y hy ↦ dite_eq_right (Finset.mem_filter.mp hy).2), add_zero,
      ← Finset.sum_attach (Finset.univ.filter fun y : V ↦ D.Adj s y)]
    conv_rhs => rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dite_eq_left (Finset.mem_filter.mp y.2).2, TauCeti.totalPathWeight_def, Finset.mul_sum]
  rw [TauCeti.totalPathWeight_def, hrhs]
  refine (Finset.sum_bij
    (fun a _ ↦ ((TauCeti.ArrowWalk.nil s).cons ⟨(Finset.mem_filter.mp a.1.2).2⟩).comp a.2)
    (fun _ _ ↦ TauCeti.mem_arrowWalkFinset _ _) ?_ ?_ ?_).symm
  · rintro ⟨⟨y₁, _⟩, q₁⟩ _ ⟨⟨y₂, _⟩, q₂⟩ _ h
    have hv := congrArg (fun p ↦ p.vertices.tail) h
    have hcons : ∀ {y : V} (e : D.AdjHom s y) (q : TauCeti.ArrowWalk D.AdjHom y t),
        (((TauCeti.ArrowWalk.nil s).cons e).comp q).vertices.tail = q.vertices :=
      fun e q ↦ by rw [TauCeti.ArrowWalk.vertices_comp]; simp
    rw [hcons, hcons] at hv
    have hy : y₁ = y₂ := by
      have h1 := @_root_.Quiver.Path.vertices_head? _ ⟨_⟩ y₁ t q₁
      have h2 := @_root_.Quiver.Path.vertices_head? _ ⟨_⟩ y₂ t q₂
      change q₁.vertices.head? = some y₁ at h1; change q₂.vertices.head? = some y₂ at h2
      rw [hv, h2] at h1; exact Option.some.inj h1.symm
    subst hy; congr 1; exact TauCeti.ArrowWalk.vertices_injective hv
  · intro p _
    suffices hs : ∀ {t' : V} (p : TauCeti.ArrowWalk D.AdjHom s t'), s ≠ t' →
        ∃ (y : V) (h : D.Adj s y) (q : TauCeti.ArrowWalk D.AdjHom y t'),
          ((TauCeti.ArrowWalk.nil s).cons ⟨h⟩).comp q = p by
      obtain ⟨y, hy, q, rfl⟩ := hs p hst
      exact ⟨⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩, q⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, TauCeti.mem_arrowWalkFinset _ _⟩, rfl⟩
    intro t' p; induction p with
    | nil => intro hne; exact absurd rfl hne
    | @cons u _ p' e' ih =>
      intro _; by_cases hsu : s = u
      · subst hsu; rw [@TauCeti.Quiver.IsAcyclic.eq_nil _ ⟨_⟩ hacyc _ p']
        exact ⟨_, e'.down, TauCeti.ArrowWalk.nil _, rfl⟩
      · obtain ⟨y, hy, q₀, hq₀⟩ := ih hsu; exact ⟨y, hy, q₀.cons e', by rw [← hq₀]; rfl⟩
  · rintro ⟨⟨_, _⟩, _⟩ _; rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_cons,
      TauCeti.pathWeight_nil, one_mul]

private instance instDecidableGammaAdj (m n : ℕ) (x y : GammaVertex m n) :
    Decidable ((gammaDigraph m n).Adj x y) := by
  cases x <;> cases y <;> simp only [gammaDigraph, gammaAdj] <;> infer_instance

theorem totalPathWeight_gammaGrid_col_eq {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j l : Fin n) :
    TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
        (gammaEdgeWeight T) (.grid i l) (.col j) =
      (if hl : 0 < l.1 then
        T i ⟨l.1 - 1, by omega⟩ * (T i l)⁻¹ *
          TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
            (gammaEdgeWeight T) (.grid i ⟨l.1 - 1, by omega⟩) (.col j)
      else 0) +
      (if hi : i.1 + 1 < m then
        TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
          (gammaEdgeWeight T) (.grid ⟨i.1 + 1, hi⟩ l) (.col j)
      else if l = j then 1 else 0) := by
  classical
  rw [totalPathWeight_eq_sum_adj_of_ne (gammaDigraph m n) (gammaQuiver_isAcyclic m n)
    (gammaEdgeWeight T) (by simp)]
  let yV : GammaVertex m n := if hi : i.1 + 1 < m then .grid ⟨i.1 + 1, hi⟩ l else .col l
  have hyV : (gammaDigraph m n).Adj (.grid i l) yV := by
    dsimp [yV]; split_ifs with hi
    · exact (gammaDigraph_adj_grid_grid i ⟨i.1 + 1, hi⟩ l l).mpr (Or.inr ⟨rfl, rfl⟩)
    · exact (gammaDigraph_adj_grid_col i l l).mpr ⟨by omega, rfl⟩
  have hyVval : gammaEdgeWeight T (.grid i l) yV ⟨hyV⟩ *
      TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n) (gammaEdgeWeight T) yV (.col j) =
      if hi : i.1 + 1 < m then TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n)
        (gammaEdgeWeight T) (.grid ⟨i.1 + 1, hi⟩ l) (.col j)
      else if l = j then 1 else 0 := by
    by_cases hi : i.1 + 1 < m
    · rw [dite_eq_left hi]; revert hyV; dsimp only [yV]; rw [dite_eq_left hi]; intro hyV
      rw [gammaEdgeWeight_grid_grid,
        ite_eq_right (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))), one_mul]
    · rw [dite_eq_right hi]; revert hyV; dsimp only [yV]; rw [dite_eq_right hi]; intro hyV
      rw [gammaEdgeWeight_grid_col, one_mul]
      by_cases hlj : l = j
      · subst hlj; rw [ite_eq_left rfl, TauCeti.totalPathWeight_self]
      · rw [ite_eq_right hlj, TauCeti.totalPathWeight_eq_zero_of_isEmpty]
        exact ⟨fun p ↦ hlj (GammaVertex.col.inj ((mem_vertices_col_iff p l).mp
          (@_root_.Quiver.Path.start_mem_vertices _ ⟨_⟩ _ _ p)).symm)⟩
  have hadj_only : ∀ y : GammaVertex m n, (gammaDigraph m n).Adj (.grid i l) y →
      y = yV ∨ (∃ hl : 0 < l.1, y = .grid i ⟨l.1 - 1, by omega⟩) := fun y hadj ↦ by
    cases y with
    | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _)
    | col c => obtain ⟨_, rfl⟩ := (gammaDigraph_adj_grid_col i l c).mp hadj
               exact Or.inl (by dsimp [yV]; rw [dite_eq_right (by omega)])
    | grid iz jz =>
      rcases (gammaDigraph_adj_grid_grid i iz l jz).mp hadj with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inr ⟨by omega, congrArg (GammaVertex.grid i) (Fin.ext (by dsimp; omega))⟩
      · exact Or.inl (by dsimp [yV]; rw [dite_eq_left (by omega)]
                         exact congrArg (fun x ↦ GammaVertex.grid x l) (Fin.ext (by dsimp; omega)))
  by_cases hl : 0 < l.1
  · let yH : GammaVertex m n := .grid i ⟨l.1 - 1, by omega⟩
    have hne : yV ≠ yH := fun h ↦ by
      dsimp [yV, yH] at h; split_ifs at h
      · have := congrArg (fun x ↦ gammaRowBound x) h; simp at this
    have hyH : (gammaDigraph m n).Adj (.grid i l) yH :=
      (gammaDigraph_adj_grid_grid i i l ⟨l.1 - 1, by omega⟩).mpr (Or.inl ⟨rfl, by dsimp; omega⟩)
    rw [dite_eq_left hl, ← Finset.add_sum_erase _ _ (Finset.mem_univ yV),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ yH⟩),
      Finset.sum_eq_zero, add_zero, dite_eq_left hyV, dite_eq_left hyH, hyVval, add_comm]
    · rw [show gammaEdgeWeight T (.grid i l) yH ⟨hyH⟩ =
          T i ⟨l.1 - 1, by omega⟩ * (T i l)⁻¹ from by
        dsimp only [yH]; rw [gammaEdgeWeight_grid_grid, ite_eq_left rfl]]
    · intro y hy; rw [Finset.mem_erase, Finset.mem_erase] at hy; rw [dite_eq_right]; intro hadj
      rcases hadj_only y hadj with h1 | ⟨_, h2⟩ <;> [exact hy.2.1 h1; exact hy.1 h2]
  · rw [dite_eq_right hl, zero_add, Finset.sum_eq_single yV, dite_eq_left hyV, hyVval]
    · intro y _ hyne; rw [dite_eq_right]; intro hadj
      rcases hadj_only y hadj with h1 | ⟨hl', _⟩ <;> [exact hyne h1; exact hl hl']
    · intro h; exact absurd (Finset.mem_univ yV) h

theorem gammaBoundedTotalWeight_rec {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j l : Fin n) :
    gammaBoundedTotalWeight T i j l =
      (if hl : 0 < l.1 then gammaBoundedTotalWeight T i j ⟨l.1 - 1, by omega⟩ else 0) +
      (if hi : i.1 + 1 < m then
        T i l * (T ⟨i.1 + 1, hi⟩ l)⁻¹ * gammaBoundedTotalWeight T ⟨i.1 + 1, hi⟩ j l
      else if l = j then T i j else 0) := by
  rw [gammaBoundedTotalWeight_eq_mul_totalPathWeight hT, totalPathWeight_gammaGrid_col_eq, mul_add]
  congr 1
  · split_ifs with hl
    · rw [gammaBoundedTotalWeight_eq_mul_totalPathWeight hT]; field_simp [(hT i l).ne']
    · simp
  · split_ifs with hi hlj
    · rw [gammaBoundedTotalWeight_eq_mul_totalPathWeight hT]; field_simp [(hT _ _).ne']
    · subst hlj; simp
    · simp

theorem gammaScaffoldingMatrix_last_col {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) (hj : j.1 + 1 = n) :
    gammaScaffoldingMatrix T i j = T i j := by
  rw [← gammaBoundedTotalWeight_of_val_succ T i j j hj, gammaBoundedTotalWeight_self hT]

theorem gammaScaffoldingMatrix_last_row {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (hi : i.1 + 1 = m) (j : Fin n) :
    gammaScaffoldingMatrix T i j = T i j := by
  have hind : ∀ (k : ℕ) (hk : k < n),
      gammaBoundedTotalWeight T i j ⟨k, hk⟩ = if j.1 ≤ k then T i j else 0 := by
    intro k; induction k with
    | zero => intro hk; rw [gammaBoundedTotalWeight_rec hT, dite_eq_right (Nat.lt_irrefl 0),
        dite_eq_right (by omega), zero_add]; split_ifs <;> simp_all [Fin.ext_iff]
    | succ k ih =>
      intro hk; rw [gammaBoundedTotalWeight_rec hT, dite_eq_left (Nat.succ_pos k),
        dite_eq_right (by omega), show (⟨(↑(⟨k + 1, hk⟩ : Fin n)) - 1, _⟩ : Fin n) =
          ⟨k, Nat.lt_of_succ_lt hk⟩ from Fin.ext (by simp), ih (Nat.lt_of_succ_lt hk)]
      split_ifs <;> simp_all [Fin.ext_iff]; all_goals omega
  have hj := j.isLt
  have hlast : (⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [← gammaBoundedTotalWeight_of_val_succ T i j _ hlast, hind _ _, ite_eq_left (by omega)]

end GammaGraph

end Papers.arxiv_2109_06369
