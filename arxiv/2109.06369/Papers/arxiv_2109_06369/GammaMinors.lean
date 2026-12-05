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

public import Papers.arxiv_2109_06369.GammaDigraph
import Papers.arxiv_2109_06369.GammaTurns

/-!
# Minors of $\Gamma$-Scaffolding Matrices (`arXiv:2109.06369v1`)

This module formalizes Section 3.2 of Karel Casteels, *Scaffoldings of Totally Positive Matrices and
Line Insertion* (`arXiv:2109.06369v1`): non-crossing of $\Gamma$-digraph path systems, the
Lindström–Gessel–Viennot minor expansion for `X(T)`, explicit `3 × 3` minor examples, total
positivity of `X(T)`, contiguous suffix minor uniqueness and factorization, and the minor quotient
formulas for bounded partial path sums and individual scaffolding entries `t_{ij}`.

## Main declarations

* Non-crossing & LGV minor formula: `gammaWalk_intersect_of_lt`, `gammaDigraph_no_crossing`,
  `pathTupleWeight_gammaEdgeWeight_pos`,
  `det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting`,
  `det_finset_gammaScaffoldingMatrix_eq_sum_nonIntersecting`,
  `gammaScaffoldingMatrix_finThree_det_submatrix_01_01`,
  `gammaScaffoldingMatrix_finThree_det_submatrix_01_02`, `gammaScaffoldingMatrix_finThree_det`.
* Primary path systems & total positivity: `primaryGammaPathTuple`,
  `isNonIntersecting_primaryGammaPathTuple`, `det_submatrix_gammaScaffoldingMatrix_pos`,
  `isTotallyPositive_gammaScaffoldingMatrix`.
* Contiguous suffix minors & bounded sums: `eq_primaryGammaPathTuple_of_suffix`,
  `det_suffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero`,
  `det_suffixSubmatrix_gammaScaffoldingMatrix`,
  `areVertexDisjoint_primary_suffix_iff_firstTurnCol_le`,
  `gammaBoundedTotalWeight_eq_div_det`, `gammaScaffolding_entry_eq_div_det`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 3.2:
  - `\label{lindstrom}`: `gammaWalk_intersect_of_lt`, `gammaDigraph_no_crossing`,
    `det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting`,
    `det_finset_gammaScaffoldingMatrix_eq_sum_nonIntersecting`.
  - 3 × 3 minor example: `gammaScaffoldingMatrix_finThree_det_submatrix_01_01`,
    `gammaScaffoldingMatrix_finThree_det_submatrix_01_02`, `gammaScaffoldingMatrix_finThree_det`.
  - `\label{LindstromCor1}`: `primaryGammaPathTuple`, `isNonIntersecting_primaryGammaPathTuple`,
    `isTotallyPositive_gammaScaffoldingMatrix`.
  - Contiguous suffix minor formula: `eq_primaryGammaPathTuple_of_suffix`,
    `det_suffixSubmatrix_gammaScaffoldingMatrix`.
  - `\label{LindstromCor2}` and `t_{ij}` minor ratio:
    `areVertexDisjoint_primary_suffix_iff_firstTurnCol_le`,
    `gammaBoundedTotalWeight_eq_div_det`, `gammaScaffolding_entry_eq_div_det`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Non-crossing path systems and the LGV minor formula -/

section NonCrossingAndLGV

private theorem gammaRank_succ_of_adj {m n : ℕ} {x y : GammaVertex m n}
    (h : (gammaDigraph m n).Adj x y) : gammaRank y = gammaRank x + 1 := by
  cases x with
  | row i =>
    cases y with
    | row _ => exact absurd h (not_gammaDigraph_adj_row _ _)
    | col _ => exact absurd h (not_gammaDigraph_adj_row_col _ _)
    | grid i' j' =>
      obtain ⟨rfl, hj'⟩ := (gammaDigraph_adj_row_grid i i' j').mp h
      simp only [gammaRank_row, gammaRank_grid]; omega
  | grid i₁ j₁ =>
    cases y with
    | row _ => exact absurd h (not_gammaDigraph_adj_row _ _)
    | col j' =>
      obtain ⟨hi, rfl⟩ := (gammaDigraph_adj_grid_col i₁ j₁ j').mp h
      simp only [gammaRank_grid, gammaRank_col]; omega
    | grid i₂ j₂ =>
      rcases (gammaDigraph_adj_grid_grid i₁ i₂ j₁ j₂).mp h with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
      · simp only [gammaRank_grid]; omega
      · simp only [gammaRank_grid]; omega
  | col j => exact absurd h (not_gammaDigraph_adj_col j y)

private theorem gammaRowBound_step_of_adj {m n : ℕ} {x y : GammaVertex m n}
    (h : (gammaDigraph m n).Adj x y) : gammaRowBound y ≤ gammaRowBound x + 1 := by
  cases x with
  | row i =>
    cases y with
    | row _ => exact absurd h (not_gammaDigraph_adj_row _ _)
    | col _ => exact absurd h (not_gammaDigraph_adj_row_col _ _)
    | grid i' j' =>
      obtain ⟨rfl, _⟩ := (gammaDigraph_adj_row_grid i i' j').mp h
      simp only [gammaRowBound_row, gammaRowBound_grid]; omega
  | grid i₁ j₁ =>
    cases y with
    | row _ => exact absurd h (not_gammaDigraph_adj_row _ _)
    | col j' =>
      obtain ⟨hi, _⟩ := (gammaDigraph_adj_grid_col i₁ j₁ j').mp h
      simp only [gammaRowBound_grid, gammaRowBound_col]; omega
    | grid i₂ j₂ =>
      rcases (gammaDigraph_adj_grid_grid i₁ i₂ j₁ j₂).mp h with ⟨rfl, _⟩ | ⟨hi, _⟩
      · simp only [gammaRowBound_grid]; omega
      · simp only [gammaRowBound_grid]; omega
  | col j => exact absurd h (not_gammaDigraph_adj_col j y)

private theorem gammaRank_mem_vertices {m n : ℕ} {x y v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) (hv : v ∈ p.vertices) :
    gammaRank x ≤ gammaRank v ∧ gammaRank v ≤ gammaRank y := by
  revert v
  induction p with
  | nil =>
    intro v hv
    have hveq : v = x := by simpa using hv
    subst hveq; exact ⟨le_rfl, le_rfl⟩
  | @cons z w p' e ih =>
    intro v hv
    let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
    have hstep := gammaRank_succ_of_adj e.down
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv' | rfl
    · obtain ⟨h1, h2⟩ := ih hv'; exact ⟨h1, h2.trans (by omega)⟩
    · have hx : gammaRank x ≤ gammaRank z :=
        (ih (@_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ p')).1
      exact ⟨hx.trans (by omega), le_rfl⟩

private theorem exists_mem_vertices_gammaRank {m n : ℕ} {x y : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y) {r : ℕ}
    (hr₁ : gammaRank x ≤ r) (hr₂ : r ≤ gammaRank y) :
    ∃ v ∈ p.vertices, gammaRank v = r := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  induction p with
  | nil => exact ⟨x, by simp, le_antisymm hr₁ hr₂⟩
  | @cons z w p' e ih =>
    have hstep := gammaRank_succ_of_adj e.down
    rcases eq_or_lt_of_le hr₂ with rfl | hlt
    · exact ⟨w, @_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
        (TauCeti.ArrowWalk.cons p' e), rfl⟩
    · obtain ⟨v, hv, hvr⟩ := ih (by omega)
      refine ⟨v, ?_, hvr⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hv

private theorem eq_of_gammaRank_eq_mem_vertices {m n : ℕ} {x y u v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y)
    (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) (hrank : gammaRank u = gammaRank v) : u = v := by
  induction p with
  | nil =>
    have hu' : u = x := by simpa using hu
    have hv' : v = x := by simpa using hv
    exact hu'.trans hv'.symm
  | @cons z w p' e ih =>
    have hstep := gammaRank_succ_of_adj e.down
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu hv
    rcases hu with hu' | rfl <;> rcases hv with hv' | rfl
    · exact ih hu' hv'
    · have hle := (gammaRank_mem_vertices p' hu').2; omega
    · have hle := (gammaRank_mem_vertices p' hv').2; omega
    · rfl

private theorem gammaRowBound_le_of_gammaRank_le {m n : ℕ} {x y u v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y)
    (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) (hrank : gammaRank u ≤ gammaRank v) :
    gammaRowBound u ≤ gammaRowBound v := by
  induction p with
  | nil =>
    have hu' : u = x := by simpa using hu
    have hv' : v = x := by simpa using hv
    rw [hu', hv']
  | @cons z w p' e ih =>
    have hstep := gammaRank_succ_of_adj e.down
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu hv
    rcases hu with hu' | rfl <;> rcases hv with hv' | rfl
    · exact ih hu' hv'
    · exact (gammaRowBound_mem_vertices p' hu').2.trans (gammaRowBound_le_of_adj e.down)
    · have hle := (gammaRank_mem_vertices p' hv').2; omega
    · exact le_rfl

private theorem gammaRowBound_step_of_gammaRank_succ {m n : ℕ} {x y u v : GammaVertex m n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom x y)
    (hu : u ∈ p.vertices) (hv : v ∈ p.vertices) (hrank : gammaRank v = gammaRank u + 1) :
    gammaRowBound v ≤ gammaRowBound u + 1 := by
  let _ : _root_.Quiver (GammaVertex m n) := ⟨(gammaDigraph m n).AdjHom⟩
  induction p with
  | nil =>
    have hu' : u = x := by simpa using hu
    have hv' : v = x := by simpa using hv
    rw [hu', hv'] at hrank; omega
  | @cons z w p' e ih =>
    have hstep := gammaRank_succ_of_adj e.down
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu hv
    rcases hu with hu' | rfl <;> rcases hv with hv' | rfl
    · exact ih hu' hv'
    · have hzmem : z ∈ p'.vertices :=
        @_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _ p'
      have huz : u = z := eq_of_gammaRank_eq_mem_vertices p' hu' hzmem (by omega)
      subst huz; exact gammaRowBound_step_of_adj e.down
    · have hle := (gammaRank_mem_vertices p' hv').2; omega
    · omega

private theorem perm_eq_one_of_strictMono {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hid_le : ∀ (f : Fin k → Fin k), StrictMono f → ∀ x : Fin k, x ≤ f x := by
    intro f hf x
    obtain ⟨n, hn⟩ := x
    induction n with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ n ih =>
      have h1 := ih (Nat.lt_of_succ_lt hn)
      have hlt := hf (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from
        Fin.lt_def.mpr (Nat.lt_succ_self n))
      exact Fin.le_def.mpr (by
        have h1' : n ≤ (f ⟨n, Nat.lt_of_succ_lt hn⟩).1 := h1
        have hlt' : (f ⟨n, Nat.lt_of_succ_lt hn⟩).1 < (f ⟨n + 1, hn⟩).1 := hlt
        change n + 1 ≤ (f ⟨n + 1, hn⟩).1; omega)
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra h
    exact (not_le_of_gt hab) (by simpa using hσ.monotone (not_lt.mp h))
  ext x
  exact le_antisymm (by simpa using hid_le σ.symm hsymm (σ x)) (hid_le σ hσ x)

/-- Any two walks `row i₁ → col j₁` and `row i₂ → col j₂` in `gammaDigraph m n` with `i₁ < i₂` and
`j₂ < j₁` must share a vertex (i.e., are not vertex-disjoint). -/
theorem gammaWalk_intersect_of_lt {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (hi : i₁ < i₂) (hj : j₂ < j₁)
    (p₁ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i₁) (.col j₁))
    (p₂ : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i₂) (.col j₂)) :
    ¬ TauCeti.AreVertexDisjoint p₁ p₂ := by
  intro hdisj
  let r_lo : ℕ := i₂.1 + 1
  let r_hi : ℕ := (m - 1) + (n - j₁.1)
  have hi₁₂ : i₁.1 < i₂.1 := hi
  have hj₂₁ : j₂.1 < j₁.1 := hj
  have hr_lo_hi : r_lo ≤ r_hi := by dsimp [r_lo, r_hi]; omega
  have hgrid_of_rank : ∀ {i : Fin m} {j : Fin n}
      (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
      {v : GammaVertex m n} (hv : v ∈ p.vertices),
      i.1 < gammaRank v → gammaRank v < m + (n - j.1) →
      ∃ a b, v = GammaVertex.grid a b := by
    intro i j p v hv hlo hhi
    cases v with
    | row r =>
      obtain rfl := (row_mem_vertices_iff p).mp hv
      simp only [gammaRank_row] at hlo; omega
    | col c =>
      obtain rfl := (col_mem_vertices_iff p).mp hv
      simp only [gammaRank_col] at hhi; omega
    | grid a b => exact ⟨a, b, rfl⟩
  have hne_rowBound : ∀ {r : ℕ} (hr₁ : r_lo ≤ r) (hr₂ : r ≤ r_hi)
      {u v : GammaVertex m n} (hu : u ∈ p₁.vertices) (hv : v ∈ p₂.vertices)
      (hru : gammaRank u = r) (hrv : gammaRank v = r),
      gammaRowBound u ≠ gammaRowBound v := by
    intro r hr₁ hr₂ u v hu hv hru hrv hrow
    obtain ⟨a₁, b₁, rfl⟩ := hgrid_of_rank p₁ hu (by dsimp [r_lo] at hr₁; omega)
      (by dsimp [r_hi] at hr₂; omega)
    obtain ⟨a₂, b₂, rfl⟩ := hgrid_of_rank p₂ hv (by dsimp [r_lo] at hr₁; omega)
      (by dsimp [r_hi] at hr₂; omega)
    simp only [gammaRowBound_grid, gammaRank_grid] at hrow hru hrv
    have ha : a₁ = a₂ := Fin.ext hrow
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst ha; subst hb
    exact TauCeti.areVertexDisjoint_iff.mp hdisj (.grid a₁ b₁) hu hv
  have hstep : ∀ (d : ℕ), r_lo + d ≤ r_hi →
      ∀ {u v : GammaVertex m n}, u ∈ p₁.vertices → v ∈ p₂.vertices →
      gammaRank u = r_lo + d → gammaRank v = r_lo + d →
      gammaRowBound u < gammaRowBound v := by
    intro d
    induction d with
    | zero =>
      intro hd u v hu hv hru hrv
      have hne := hne_rowBound le_rfl hd hu hv hru hrv
      obtain ⟨a₁, b₁, rfl⟩ := hgrid_of_rank p₁ hu (by dsimp [r_lo] at hru; omega)
        (by dsimp [r_hi, r_lo] at hd hru; omega)
      obtain ⟨a₂, b₂, rfl⟩ := hgrid_of_rank p₂ hv (by dsimp [r_lo] at hrv; omega)
        (by dsimp [r_hi, r_lo] at hd hrv; omega)
      have h2 := grid_bounds_of_mem_vertices p₂ hv
      simp only [gammaRank_grid] at hru hrv
      simp only [gammaRowBound_grid] at hne ⊢
      have ha₂ : i₂.1 ≤ a₂.1 := h2.1
      have ha₁ : a₁.1 ≤ i₂.1 := by dsimp [r_lo] at hru; omega
      omega
    | succ d ih =>
      intro hd u v hu hv hru hrv
      have hne := hne_rowBound (by omega) hd hu hv hru hrv
      obtain ⟨u', hu', hru'⟩ := exists_mem_vertices_gammaRank p₁ (r := r_lo + d)
        (by simp only [gammaRank_row]; dsimp [r_lo]; omega)
        (by simp only [gammaRank_col]; dsimp [r_lo, r_hi] at hd; omega)
      obtain ⟨v', hv', hrv'⟩ := exists_mem_vertices_gammaRank p₂ (r := r_lo + d)
        (by simp only [gammaRank_row]; dsimp [r_lo]; omega)
        (by simp only [gammaRank_col]; dsimp [r_lo, r_hi] at hd; omega)
      have hlt' := ih (by omega) hu' hv' hru' hrv'
      have hu_step := gammaRowBound_step_of_gammaRank_succ p₁ hu' hu (by omega)
      have hv_step := gammaRowBound_le_of_gammaRank_le p₂ hv' hv (by omega)
      omega
  obtain ⟨u, hu, hru⟩ := exists_mem_vertices_gammaRank p₁ (r := r_hi)
    (by simp only [gammaRank_row]; dsimp [r_lo, r_hi] at hr_lo_hi ⊢; omega)
    (by simp only [gammaRank_col]; dsimp [r_hi]; omega)
  obtain ⟨v, hv, hrv⟩ := exists_mem_vertices_gammaRank p₂ (r := r_hi)
    (by simp only [gammaRank_row]; dsimp [r_lo, r_hi] at hr_lo_hi ⊢; omega)
    (by simp only [gammaRank_col]; dsimp [r_hi]; omega)
  have hlt := hstep (r_hi - r_lo) (by omega) hu hv (by omega) (by omega)
  obtain ⟨a₁, b₁, rfl⟩ := hgrid_of_rank p₁ hu (by dsimp [r_lo] at hr_lo_hi; omega)
    (by omega)
  obtain ⟨a₂, b₂, rfl⟩ := hgrid_of_rank p₂ hv (by dsimp [r_lo] at hr_lo_hi; omega)
    (by omega)
  have h1 := grid_bounds_of_mem_vertices p₁ hu
  simp only [gammaRank_grid] at hru
  simp only [gammaRowBound_grid] at hlt
  have hj₁b : j₁.1 ≤ b₁.1 := h1.2
  have ha₁ : m - 1 ≤ a₁.1 := by dsimp [r_hi] at hru; omega
  omega

/-- No non-intersecting path tuple in `gammaDigraph m n` connects strictly increasing row sources
`rows` to permuted strictly increasing column sinks `cols ∘ σ` for any `σ ≠ 1`. -/
theorem gammaDigraph_no_crossing {m n k : ℕ} {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (gammaDigraph m n).AdjHom
      (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  have hnot : ¬ StrictMono σ := fun hmono ↦ hσ (perm_eq_one_of_strictMono hmono)
  simp only [StrictMono, not_forall, not_lt] at hnot
  obtain ⟨u, v, huv, hle⟩ := hnot
  have hlt : σ v < σ u := lt_of_le_of_ne hle (σ.injective.ne huv.ne')
  intro hnon
  exact gammaWalk_intersect_of_lt (hrows huv) (hcols hlt) (P u) (P v)
    (TauCeti.isNonIntersecting_iff.mp hnon huv.ne)

/-- Every path tuple weight `TauCeti.pathTupleWeight (gammaEdgeWeight T) P` is strictly positive
when `T` is entrywise positive. -/
theorem pathTupleWeight_gammaEdgeWeight_pos {m n k : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {A B : Fin k → GammaVertex m n} {σ : Equiv.Perm (Fin k)}
    (P : TauCeti.PathTuple (gammaDigraph m n).AdjHom A B σ) :
    0 < TauCeti.pathTupleWeight (gammaEdgeWeight T) P := by
  rw [TauCeti.pathTupleWeight_def]
  exact Finset.prod_pos fun a _ ↦ pathWeight_gammaEdgeWeight_pos hT (P a)

/-- Lindström–Gessel–Viennot minor formula for the $\Gamma$-scaffolding matrix: for any strictly
increasing row selection `rows : Fin k → Fin m` and column selection `cols : Fin k → Fin n`, the
minor `det ((gammaScaffoldingMatrix T).submatrix rows cols)` equals the sum of path-tuple weights
over all non-intersecting `k`-tuples of paths from `row ∘ rows` to `col ∘ cols`. -/
theorem det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting {m n k : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((gammaScaffoldingMatrix T).submatrix rows cols).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset (gammaQuiver_isAcyclic m n)
          (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols) 1,
        TauCeti.pathTupleWeight (gammaEdgeWeight T) P := by
  have hsub : (gammaScaffoldingMatrix T).submatrix rows cols = Matrix.of fun i j : Fin k ↦
      TauCeti.totalPathWeight (gammaQuiver_isAcyclic m n) (gammaEdgeWeight T)
        ((GammaVertex.row ∘ rows) i) ((GammaVertex.col ∘ cols) j) := by
    ext i j; simp [gammaScaffoldingMatrix_apply]
  rw [hsub]
  exact TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id (gammaQuiver_isAcyclic m n)
    (gammaEdgeWeight T) (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols)
    (fun _ hσ P ↦ gammaDigraph_no_crossing hrows hcols hσ P)

/-- Subset minor formulation of the Lindström–Gessel–Viennot formula on `gammaScaffoldingMatrix T`
for finite row and column index subsets `I : Finset (Fin m)` and `J : Finset (Fin n)` of equal
cardinality `hIJ : I.card = J.card`. -/
theorem det_finset_gammaScaffoldingMatrix_eq_sum_nonIntersecting {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) :
    ((gammaScaffoldingMatrix T).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset (gammaQuiver_isAcyclic m n)
          (GammaVertex.row ∘ I.orderEmbOfFin rfl)
          (GammaVertex.col ∘ J.orderEmbOfFin hIJ.symm) 1,
        TauCeti.pathTupleWeight (gammaEdgeWeight T) P :=
  det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting T
    (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono

/-- Explicit evaluation of the top-left `2 × 2` minor of `gammaScaffoldingMatrix T` for any
positive `3 × 3` matrix `T`. -/
theorem gammaScaffoldingMatrix_finThree_det_submatrix_01_01 {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : IsPositiveMatrix T) :
    ((gammaScaffoldingMatrix T).submatrix ![0, 1] ![0, 1]).det =
      T 0 0 * T 1 1 + T 0 0 * T 1 2 * (T 2 2)⁻¹ * T 2 1 +
        T 0 1 * (T 1 1)⁻¹ * T 1 0 * T 1 2 * (T 2 2)⁻¹ * T 2 1 := by
  have h11 := (hT 1 1).ne'
  have h12 := (hT 1 2).ne'
  have h21 := (hT 2 1).ne'
  have h22 := (hT 2 2).ne'
  rw [gammaScaffoldingMatrix_finThree_formula hT, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp
  simp only [inv_eq_one_div]
  field_simp [h11, h12, h21, h22]
  ring

/-- Explicit evaluation of the `2 × 2` minor `X[{0, 1}, {0, 2}]` of `gammaScaffoldingMatrix T` for
any positive `3 × 3` matrix `T`. -/
theorem gammaScaffoldingMatrix_finThree_det_submatrix_01_02 {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : IsPositiveMatrix T) :
    ((gammaScaffoldingMatrix T).submatrix ![0, 1] ![0, 2]).det =
      T 0 0 * T 1 2 + T 0 1 * (T 1 1)⁻¹ * T 1 0 * T 1 2 +
        T 0 1 * (T 2 1)⁻¹ * T 2 0 * T 1 2 := by
  have h11 := (hT 1 1).ne'
  have h12 := (hT 1 2).ne'
  have h21 := (hT 2 1).ne'
  have h22 := (hT 2 2).ne'
  rw [gammaScaffoldingMatrix_finThree_formula hT, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp
  simp only [inv_eq_one_div]
  field_simp [h11, h12, h21, h22]
  ring

/-- Determinant of the `3 × 3` $\Gamma$-scaffolding matrix `gammaScaffoldingMatrix T` equals the
product of the diagonal entries `T 0 0 * T 1 1 * T 2 2`. -/
theorem gammaScaffoldingMatrix_finThree_det {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : IsPositiveMatrix T) :
    (gammaScaffoldingMatrix T).det = T 0 0 * T 1 1 * T 2 2 := by
  have h11 := (hT 1 1).ne'
  have h12 := (hT 1 2).ne'
  have h21 := (hT 2 1).ne'
  have h22 := (hT 2 2).ne'
  rw [gammaScaffoldingMatrix_finThree_formula hT, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  dsimp
  simp only [inv_eq_one_div]
  field_simp [h11, h12, h21, h22]
  ring

end NonCrossingAndLGV

/-! ### 2. Primary path systems and total positivity of `X(T)` -/

section PrimaryPathsAndTP

/-- Every grid vertex `(a, j)` with `i ≤ a` lies on the vertical walk `gammaGridToCol i j`. -/
theorem grid_mem_vertices_gammaGridToCol {m n : ℕ} {i a : Fin m} (j : Fin n) (hia : i ≤ a) :
    GammaVertex.grid a j ∈ (gammaGridToCol i j).vertices := by
  have hi_le : gammaRank (GammaVertex.grid i j) ≤ a.1 + (n - j.1) := by
    simp only [gammaRank_grid]; have : i.1 ≤ a.1 := hia; omega
  have hle_col : a.1 + (n - j.1) ≤ gammaRank (GammaVertex.col j : GammaVertex m n) := by
    simp only [gammaRank_col]; omega
  obtain ⟨v, hv, hrv⟩ := exists_mem_vertices_gammaRank (gammaGridToCol i j) hi_le hle_col
  have hcb := gammaColBound_mem_vertices (gammaGridToCol i j) hv
  cases v with
  | row _ =>
    simp only [gammaColBound_row, gammaColBound_grid] at hcb
    have := j.isLt; omega
  | col _ =>
    simp only [gammaColBound_col, gammaColBound_grid, gammaRank_col] at hcb hrv
    have ha := a.isLt
    omega
  | grid a' b' =>
    simp only [gammaColBound_grid, gammaColBound_col, gammaRank_grid] at hcb hrv
    have ha' : a' = a := Fin.ext (by omega)
    have hb' : b' = j := Fin.ext (by omega)
    subst ha'; subst hb'; exact hv

/-- Vertex membership characterization for the primary path `primaryGammaPath i j`. -/
theorem mem_vertices_primaryGammaPath_iff {m n : ℕ} {i : Fin m} {j : Fin n}
    {v : GammaVertex m n} :
    v ∈ (primaryGammaPath i j).vertices ↔
      v = .row i ∨ v = .col j ∨
        ∃ a b, v = .grid a b ∧ ((a = i ∧ j ≤ b) ∨ (i ≤ a ∧ b = j)) := by
  constructor
  · intro hv
    rw [primaryGammaPath_def, TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hv
    have hv' : v ∈ (gammaRowToGrid i j).vertices ∨ v ∈ (gammaGridToCol i j).vertices := by
      rcases hv with hv1 | hv2
      · exact Or.inl (List.dropLast_subset _ hv1)
      · exact Or.inr hv2
    rcases hv' with hrow | hcol
    · cases v with
      | row r =>
        obtain rfl := GammaVertex.row.inj ((mem_vertices_row_iff (gammaRowToGrid i j) r).mp hrow)
        exact Or.inl rfl
      | col c =>
        have hrb := (gammaRowBound_mem_vertices (gammaRowToGrid i j) hrow).2
        simp only [gammaRowBound_col, gammaRowBound_grid] at hrb
        have := i.isLt; omega
      | grid a b =>
        have hrb := gammaRowBound_mem_vertices (gammaRowToGrid i j) hrow
        have hcb := (gammaColBound_mem_vertices (gammaRowToGrid i j) hrow).1
        simp only [gammaRowBound_row, gammaRowBound_grid, gammaColBound_grid] at hrb hcb
        refine Or.inr (Or.inr ⟨a, b, rfl, Or.inl ⟨Fin.ext (by omega), hcb⟩⟩)
    · cases v with
      | row r =>
        have hcb := (gammaColBound_mem_vertices (gammaGridToCol i j) hcol).2
        simp only [gammaColBound_row, gammaColBound_grid] at hcb
        have := j.isLt; omega
      | col c =>
        obtain rfl := GammaVertex.col.inj ((mem_vertices_col_iff (gammaGridToCol i j) c).mp hcol)
        exact Or.inr (Or.inl rfl)
      | grid a b =>
        have hrb := (gammaRowBound_mem_vertices (gammaGridToCol i j) hcol).1
        have hcb := gammaColBound_mem_vertices (gammaGridToCol i j) hcol
        simp only [gammaRowBound_grid, gammaColBound_grid, gammaColBound_col] at hrb hcb
        refine Or.inr (Or.inr ⟨a, b, rfl, Or.inr ⟨hrb, Fin.ext (by omega)⟩⟩)
  · rintro (rfl | rfl | ⟨a, b, rfl, ⟨ha, hjb⟩ | ⟨hia, hb⟩⟩)
    · exact @_root_.Quiver.Path.start_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
        (primaryGammaPath i j)
    · exact @_root_.Quiver.Path.end_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
        (primaryGammaPath i j)
    · rw [ha, primaryGammaPath_def, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      have hmem := grid_mem_vertices_gammaRowToGrid i hjb
      have hend := @_root_.Quiver.Path.dropLast_append_end_eq _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
        (gammaRowToGrid i j)
      change (gammaRowToGrid i j).vertices.dropLast ++ [GammaVertex.grid i j] =
        (gammaRowToGrid i j).vertices at hend
      rw [← hend, List.mem_append, List.mem_singleton] at hmem
      exact hmem.elim Or.inl fun h ↦ Or.inr (by
        rw [h]
        exact @_root_.Quiver.Path.start_mem_vertices _ ⟨(gammaDigraph m n).AdjHom⟩ _ _
          (gammaGridToCol i j))
    · rw [hb, primaryGammaPath_def, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact Or.inr (grid_mem_vertices_gammaGridToCol j hia)

@[simp, grind =]
theorem grid_mem_vertices_primaryGammaPath_iff {m n : ℕ} {i a : Fin m} {j b : Fin n} :
    GammaVertex.grid a b ∈ (primaryGammaPath i j).vertices ↔
      (a = i ∧ j ≤ b) ∨ (i ≤ a ∧ b = j) := by
  rw [mem_vertices_primaryGammaPath_iff]
  simp only [reduceCtorEq, GammaVertex.grid.injEq, false_or]
  constructor
  · rintro ⟨a', b', ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨a, b, ⟨rfl, rfl⟩, h⟩

/-- The primary path tuple from `row ∘ rows` to `col ∘ cols`, assigning `primaryGammaPath` to
each index `a : Fin k`. -/
def primaryGammaPathTuple {m n k : ℕ} (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    TauCeti.PathTuple (gammaDigraph m n).AdjHom (GammaVertex.row ∘ rows)
      (GammaVertex.col ∘ cols) 1 :=
  fun a ↦ primaryGammaPath (rows a) (cols a)

theorem primaryGammaPathTuple_def {m n k : ℕ} (rows : Fin k → Fin m) (cols : Fin k → Fin n) :
    primaryGammaPathTuple rows cols = fun a ↦ primaryGammaPath (rows a) (cols a) := rfl

@[simp, grind =]
theorem primaryGammaPathTuple_apply {m n k : ℕ} (rows : Fin k → Fin m) (cols : Fin k → Fin n)
    (a : Fin k) :
    primaryGammaPathTuple rows cols a = primaryGammaPath (rows a) (cols a) := rfl

/-- For strictly increasing row and column index maps, the primary path tuple is
non-intersecting. -/
theorem isNonIntersecting_primaryGammaPathTuple {m n k : ℕ} {rows : Fin k → Fin m}
    {cols : Fin k → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    TauCeti.IsNonIntersecting (primaryGammaPathTuple rows cols) := by
  rw [TauCeti.isNonIntersecting_iff_forall_lt]
  intro u v huv
  rw [TauCeti.areVertexDisjoint_iff]
  intro w hwu hwv
  have hi : rows u < rows v := hrows huv
  have hj : cols u < cols v := hcols huv
  cases w with
  | row r =>
    have h1 := (row_mem_vertices_iff (primaryGammaPath (rows u) (cols u))).mp hwu
    have h2 := (row_mem_vertices_iff (primaryGammaPath (rows v) (cols v))).mp hwv
    exact hi.ne (h1.symm.trans h2)
  | col c =>
    have h1 := (col_mem_vertices_iff (primaryGammaPath (rows u) (cols u))).mp hwu
    have h2 := (col_mem_vertices_iff (primaryGammaPath (rows v) (cols v))).mp hwv
    exact hj.ne (h1.symm.trans h2)
  | grid a b =>
    have h1 := grid_mem_vertices_primaryGammaPath_iff.mp hwu
    have h2 := grid_bounds_of_mem_vertices (primaryGammaPath (rows v) (cols v)) hwv
    rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hi.not_ge h2.1
    · exact hj.not_ge h2.2

/-- Every minor `(gammaScaffoldingMatrix T).submatrix rows cols` with strictly increasing `rows` and
`cols` is strictly positive whenever `T` is entrywise positive. -/
theorem det_submatrix_gammaScaffoldingMatrix_pos {m n k : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((gammaScaffoldingMatrix T).submatrix rows cols).det := by
  rw [det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting T hrows hcols]
  exact Finset.sum_pos (fun P _ ↦ pathTupleWeight_gammaEdgeWeight_pos hT P)
    ⟨primaryGammaPathTuple rows cols,
      (TauCeti.mem_nonIntersectingFinset (gammaQuiver_isAcyclic m n)).mpr
        (isNonIntersecting_primaryGammaPathTuple hrows hcols)⟩

/-- For any entrywise positive matrix `T`, its $\Gamma$-scaffolding matrix
`gammaScaffoldingMatrix T` is totally positive. -/
theorem isTotallyPositive_gammaScaffoldingMatrix {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) : (gammaScaffoldingMatrix T).IsTotallyPositive := by
  rw [Matrix.isTotallyPositive_def]
  exact fun _ _ _ hrows hcols ↦ det_submatrix_gammaScaffoldingMatrix_pos hT hrows hcols

end PrimaryPathsAndTP

/-! ### 3. Contiguous suffix minors, blocked paths, and `\label{LindstromCor2}` -/

section SuffixMinorsAndBlockedPaths

private theorem suffixRow_val (m n i j : ℕ) (a : Fin (min (m - i) (n - j))) :
    (suffixRow m n i j a).1 = i + a.1 := rfl

private theorem suffixCol_val (m n i j : ℕ) (b : Fin (min (m - i) (n - j))) :
    (suffixCol m n i j b).1 = j + b.1 := rfl

private theorem eq_primaryGammaPath_of_grid_mem {m n : ℕ} {i : Fin m} {j : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
    (hij : GammaVertex.grid i j ∈ p.vertices) : p = primaryGammaPath i j := by
  rw [← TauCeti.splitPrefix_comp_splitSuffix p hij,
    eq_gammaRowToGrid i j (TauCeti.splitPrefix p hij),
    eq_gammaGridToCol i j (TauCeti.splitSuffix p hij), primaryGammaPath_def]

private theorem exists_adj_mem_of_ne {V : Type*} (D : Digraph V) {x y : V}
    (p : TauCeti.ArrowWalk D.AdjHom x y) (hxy : x ≠ y) :
    ∃ w : V, D.Adj x w ∧ w ∈ p.vertices := by
  let _ : _root_.Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil => exact absurd rfl hxy
  | @cons z w p' e ih =>
    by_cases hxz : x = z
    · subst hxz
      exact ⟨w, e.down,
        @_root_.Quiver.Path.end_mem_vertices _ ⟨D.AdjHom⟩ _ _ (p'.cons e)⟩
    · obtain ⟨w', hadj, hw'⟩ := ih hxz
      refine ⟨w', hadj, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hw'

/-- If `i.1 + 1 < m`, every walk `p : row i → col j` visits `.grid ⟨i.1 + 1, hi⟩` immediately
after its first $\Gamma$-turn at column `gammaFirstTurnCol p`. -/
theorem grid_succ_firstTurnCol_mem_vertices {m n : ℕ} {i : Fin m} {j : Fin n}
    (hi : i.1 + 1 < m) (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    GammaVertex.grid ⟨i.1 + 1, hi⟩ (gammaFirstTurnCol p) ∈ p.vertices := by
  have hc₀ := gammaFirstTurnCol_mem_vertices p
  let s := TauCeti.splitSuffix p hc₀
  have hne : GammaVertex.grid i (gammaFirstTurnCol p) ≠ .col j := by simp
  obtain ⟨w, hadj, hw⟩ := exists_adj_mem_of_ne (gammaDigraph m n) s hne
  have hwp : w ∈ p.vertices := by
    rw [← TauCeti.splitPrefix_comp_splitSuffix p hc₀, TauCeti.ArrowWalk.vertices_comp,
      List.mem_append]
    exact Or.inr hw
  cases w with
  | row _ => exact absurd hadj (not_gammaDigraph_adj_row _ _)
  | col _ =>
    obtain ⟨him, _⟩ := (gammaDigraph_adj_grid_col i (gammaFirstTurnCol p) _).mp hadj
    omega
  | grid a b =>
    rcases (gammaDigraph_adj_grid_grid i a (gammaFirstTurnCol p) b).mp hadj with
        ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · have hle : gammaFirstTurnCol p ≤ b :=
        Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩)
      have hle' : (gammaFirstTurnCol p).1 ≤ b.1 := hle
      omega
    · rwa [show (⟨i.1 + 1, hi⟩ : Fin m) = a from Fin.ext (by dsimp; omega)]

/-- The primary path system is the unique non-intersecting path tuple between contiguous suffix
rows `suffixRow m n i j` and contiguous suffix columns `suffixCol m n i j`. -/
theorem eq_primaryGammaPathTuple_of_suffix {m n : ℕ} (i j : ℕ)
    {P : TauCeti.PathTuple (gammaDigraph m n).AdjHom
      (GammaVertex.row ∘ suffixRow m n i j) (GammaVertex.col ∘ suffixCol m n i j) 1}
    (hP : TauCeti.IsNonIntersecting P) :
    P = primaryGammaPathTuple (suffixRow m n i j) (suffixCol m n i j) := by
  funext a
  let k := min (m - i) (n - j)
  have hrec : ∀ (d : ℕ) (a : Fin k), k - 1 - a.1 = d →
      P a = primaryGammaPath (suffixRow m n i j a) (suffixCol m n i j a) := by
    intro d
    induction d with
    | zero =>
      intro a hd
      have hak : a.1 + 1 = k := by omega
      apply eq_primaryGammaPath_of_grid_mem
      by_cases hmn : m - i ≤ n - j
      · have hmem := grid_last_row_mem_vertices (P a)
        rwa [show (⟨m - 1, Nat.sub_lt (suffixRow m n i j a).pos zero_lt_one⟩ : Fin m) =
            suffixRow m n i j a from Fin.ext (by
          change m - 1 = (suffixRow m n i j a).1
          rw [suffixRow_val]; dsimp [k] at hak; omega)] at hmem
      · have hmem := grid_last_col_mem_vertices (P a)
        rwa [show (⟨n - 1, Nat.sub_lt (suffixCol m n i j a).pos zero_lt_one⟩ : Fin n) =
            suffixCol m n i j a from Fin.ext (by
          change n - 1 = (suffixCol m n i j a).1
          rw [suffixCol_val]; dsimp [k] at hak; omega)] at hmem
    | succ d ih =>
      intro a hd
      have hak : a.1 + 1 < k := by omega
      let a' : Fin k := ⟨a.1 + 1, hak⟩
      have hPa' : P a' = primaryGammaPath (suffixRow m n i j a') (suffixCol m n i j a') :=
        ih a' (by dsimp [a']; omega)
      have hi' : (suffixRow m n i j a).1 + 1 < m := by
        rw [suffixRow_val]; dsimp [k] at hak; omega
      have hsucc := grid_succ_firstTurnCol_mem_vertices hi' (P a)
      have hrow_eq : (⟨(suffixRow m n i j a).1 + 1, hi'⟩ : Fin m) = suffixRow m n i j a' :=
        Fin.ext (by
          change (suffixRow m n i j a).1 + 1 = (suffixRow m n i j a').1
          rw [suffixRow_val, suffixRow_val]; rfl)
      rw [hrow_eq] at hsucc
      have hc_le : gammaFirstTurnCol (P a) ≤ suffixCol m n i j a := by
        by_contra hlt
        have hle' : suffixCol m n i j a' ≤ gammaFirstTurnCol (P a) := by
          have hlt' : (suffixCol m n i j a).1 < (gammaFirstTurnCol (P a)).1 := not_le.mp hlt
          rw [suffixCol_val] at hlt'
          have ha' : a'.1 = a.1 + 1 := rfl
          exact Fin.le_def.mpr (by rw [suffixCol_val, ha']; omega)
        have hmem0 : GammaVertex.grid (suffixRow m n i j a') (gammaFirstTurnCol (P a)) ∈
            (primaryGammaPath (suffixRow m n i j a') (suffixCol m n i j a')).vertices := by
          rw [grid_mem_vertices_primaryGammaPath_iff]; exact Or.inl ⟨rfl, hle'⟩
        have hmem' : GammaVertex.grid (suffixRow m n i j a') (gammaFirstTurnCol (P a)) ∈
            (P a').vertices := by
          simpa only [hPa', Function.comp_apply, Equiv.Perm.one_apply] using hmem0
        have hne : a ≠ a' := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [a']; omega))
        exact TauCeti.areVertexDisjoint_iff.mp
          (TauCeti.isNonIntersecting_iff.mp hP hne) _ hsucc hmem'
      have hceq : gammaFirstTurnCol (P a) = suffixCol m n i j a :=
        le_antisymm hc_le (le_gammaFirstTurnCol (P a))
      have hmem := gammaFirstTurnCol_mem_vertices (P a)
      rw [hceq] at hmem
      exact eq_primaryGammaPath_of_grid_mem (P a) hmem
  exact hrec (k - 1 - a.1) a rfl

/-- The singleton characterization of `nonIntersectingFinset` on contiguous suffix submatrices. -/
theorem nonIntersectingFinset_suffix_eq_singleton {m n : ℕ} (i j : ℕ) :
    TauCeti.nonIntersectingFinset (gammaQuiver_isAcyclic m n)
        (GammaVertex.row ∘ suffixRow m n i j) (GammaVertex.col ∘ suffixCol m n i j) 1 =
      {primaryGammaPathTuple (suffixRow m n i j) (suffixCol m n i j)} := by
  ext P
  rw [Finset.mem_singleton, TauCeti.mem_nonIntersectingFinset]
  exact ⟨eq_primaryGammaPathTuple_of_suffix i j, fun h ↦
    h ▸ isNonIntersecting_primaryGammaPathTuple
      (strictMono_suffixRow m n i j) (strictMono_suffixCol m n i j)⟩

/-- Explicit product formula for contiguous suffix minors of `gammaScaffoldingMatrix T` when all
entries of `T` are nonzero. -/
theorem det_suffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ a b, T a b ≠ 0) (i j : ℕ) :
    (suffixSubmatrix (gammaScaffoldingMatrix T) i j).det =
      ∏ a : Fin (min (m - i) (n - j)), T ⟨i + a.1, by omega⟩ ⟨j + a.1, by omega⟩ := by
  rw [suffixSubmatrix_def,
    det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting T
      (strictMono_suffixRow m n i j) (strictMono_suffixCol m n i j),
    nonIntersectingFinset_suffix_eq_singleton, Finset.sum_singleton, TauCeti.pathTupleWeight_def]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  exact pathWeight_primaryGammaPath_of_ne_zero hT (suffixRow m n i j a) (suffixCol m n i j a)

/-- Explicit product formula for contiguous suffix minors of `gammaScaffoldingMatrix T` for any
entrywise positive matrix `T`. -/
theorem det_suffixSubmatrix_gammaScaffoldingMatrix {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i j : ℕ) :
    (suffixSubmatrix (gammaScaffoldingMatrix T) i j).det =
      ∏ a : Fin (min (m - i) (n - j)), T ⟨i + a.1, by omega⟩ ⟨j + a.1, by omega⟩ :=
  det_suffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero (fun a b ↦ (hT a b).ne') i j

private theorem grid_mem_vertices_of_firstTurnCol_le {m n : ℕ} {i x : Fin m} {j l y : Fin n}
    (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j))
    (hl : gammaFirstTurnCol p ≤ l) (hxy : GammaVertex.grid x y ∈ p.vertices) :
    x = i ∨ y ≤ l := by
  have hmil : GammaVertex.grid i l ∈ p.vertices :=
    (gammaFirstTurnCol_le_iff_mem_vertices p).mp hl
  have hcomp : p = (TauCeti.splitPrefix p hmil).comp (TauCeti.splitSuffix p hmil) :=
    (TauCeti.splitPrefix_comp_splitSuffix p hmil).symm
  have hmem : GammaVertex.grid x y ∈ (TauCeti.splitPrefix p hmil).vertices ∨
      GammaVertex.grid x y ∈ (TauCeti.splitSuffix p hmil).vertices := by
    rw [hcomp, TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hxy
    exact hxy.elim (fun h ↦ Or.inl (List.dropLast_subset _ h)) Or.inr
  rcases hmem with hpre | hsuf
  · have hrb := gammaRowBound_mem_vertices (TauCeti.splitPrefix p hmil) hpre
    simp only [gammaRowBound_row, gammaRowBound_grid] at hrb
    exact Or.inl (Fin.ext (by omega))
  · have hcb := gammaColBound_mem_vertices (TauCeti.splitSuffix p hmil) hsuf
    simp only [gammaColBound_grid, gammaColBound_col] at hcb
    exact Or.inr (Fin.le_def.mpr hcb.2)

/-- Characterization of walks blocked by the shifted primary path system: for `j ≤ l`, a walk
`p : row i → col j` is vertex-disjoint from `primaryGammaPath (i + 1 + a) (l + 1 + a)` for every
`a < min (m - (i + 1)) (n - (l + 1))` if and only if its first turn occurs at column `≤ l`. -/
theorem areVertexDisjoint_primary_suffix_iff_firstTurnCol_le {m n : ℕ} (i : Fin m) {j l : Fin n}
    (hle : j ≤ l) (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
    (∀ a : Fin (min (m - (i.1 + 1)) (n - (l.1 + 1))),
      TauCeti.AreVertexDisjoint p
        (primaryGammaPath ⟨i.1 + 1 + a.1, by omega⟩ ⟨l.1 + 1 + a.1, by omega⟩)) ↔
      gammaFirstTurnCol p ≤ l := by
  constructor
  · intro hdisj
    by_cases hln : l.1 + 1 = n
    · exact Fin.le_def.mpr (by have := (gammaFirstTurnCol p).isLt; omega)
    · by_cases him : i.1 + 1 = m
      · have hlast := grid_last_row_mem_vertices p
        have hgi : GammaVertex.grid i j ∈ p.vertices := by
          rwa [show (⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩ : Fin m) = i from
            Fin.ext (by dsimp; omega)] at hlast
        exact ((gammaFirstTurnCol_le_iff_mem_vertices p).mpr hgi).trans hle
      · have hkpos : 0 < min (m - (i.1 + 1)) (n - (l.1 + 1)) := by omega
        have ha0 := hdisj ⟨0, hkpos⟩
        have hsucc := grid_succ_firstTurnCol_mem_vertices (by omega : i.1 + 1 < m) p
        by_contra hlt
        have hlt' : l < gammaFirstTurnCol p := not_le.mp hlt
        have hl1 : (⟨l.1 + 1 + 0, by omega⟩ : Fin n) ≤ gammaFirstTurnCol p :=
          Fin.le_def.mpr (by
            change l.1 + 1 + 0 ≤ (gammaFirstTurnCol p).1
            have : l.1 < (gammaFirstTurnCol p).1 := hlt'
            omega)
        have hmem' : GammaVertex.grid (⟨i.1 + 1, by omega⟩ : Fin m) (gammaFirstTurnCol p) ∈
            (primaryGammaPath (⟨i.1 + 1 + 0, by omega⟩ : Fin m)
              (⟨l.1 + 1 + 0, by omega⟩ : Fin n)).vertices := by
          rw [grid_mem_vertices_primaryGammaPath_iff]
          exact Or.inl ⟨Fin.ext rfl, hl1⟩
        exact TauCeti.areVertexDisjoint_iff.mp ha0 _ hsucc hmem'
  · intro hle' a
    rw [TauCeti.areVertexDisjoint_iff]
    intro w hwp hwa
    cases w with
    | row r =>
      obtain rfl := (row_mem_vertices_iff p).mp hwp
      rcases mem_vertices_primaryGammaPath_iff.mp hwa with h2 | h2 | ⟨_, _, h2, _⟩
      · have := congrArg Fin.val (GammaVertex.row.inj h2)
        dsimp at this; omega
      · cases h2
      · cases h2
    | col c =>
      have hcj := (col_mem_vertices_iff p).mp hwp
      subst c
      rcases mem_vertices_primaryGammaPath_iff.mp hwa with h2 | h2 | ⟨_, _, h2, _⟩
      · cases h2
      · have := congrArg Fin.val (GammaVertex.col.inj h2)
        have hjl : j.1 ≤ l.1 := hle
        dsimp at this; omega
      · cases h2
    | grid x y =>
      have h1 := grid_mem_vertices_of_firstTurnCol_le p hle' hwp
      have h2 := grid_bounds_of_mem_vertices
        (primaryGammaPath ⟨i.1 + 1 + a.1, by omega⟩ ⟨l.1 + 1 + a.1, by omega⟩) hwa
      rcases h1 with rfl | hyl
      · exact (Nat.not_lt_of_ge h2.1) (by dsimp; omega)
      · exact (Nat.not_lt_of_ge h2.2) (by dsimp; have : y.1 ≤ l.1 := hyl; omega)

/-- Product formula for the determinant of the extended suffix submatrix
`extSuffixSubmatrix (gammaScaffoldingMatrix T) i (i + 1) j (l + 1)` when `j ≤ l` and `T` has
nonzero entries. -/
theorem det_extSuffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ a b, T a b ≠ 0) (i : Fin m) {j l : Fin n}
    (hle : j ≤ l) :
    (extSuffixSubmatrix (gammaScaffoldingMatrix T) i (i.1 + 1) j (l.1 + 1)
        (Nat.lt_succ_self _) (Nat.lt_succ_of_le hle)).det =
      gammaBoundedTotalWeight T i j l *
        (suffixSubmatrix (gammaScaffoldingMatrix T) (i.1 + 1) (l.1 + 1)).det := by
  classical
  let k := min (m - (i.1 + 1)) (n - (l.1 + 1))
  let rows := extSuffixRow n i (i.1 + 1) (l.1 + 1)
  let cols := extSuffixCol m (i.1 + 1) j (l.1 + 1)
  rw [extSuffixSubmatrix_def,
    det_submatrix_gammaScaffoldingMatrix_eq_sum_nonIntersecting T
      (strictMono_extSuffixRow n (by omega : i.1 < i.1 + 1) (l.1 + 1))
      (strictMono_extSuffixCol m (i.1 + 1) (Nat.lt_succ_of_le hle))]
  let mkTuple (p : TauCeti.ArrowWalk (gammaDigraph m n).AdjHom (.row i) (.col j)) :
      TauCeti.PathTuple (gammaDigraph m n).AdjHom
        (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols) 1
    | ⟨0, _⟩ => p
    | ⟨a + 1, ha⟩ =>
      primaryGammaPath ⟨(i.1 + 1) + a, by omega⟩ ⟨(l.1 + 1) + a, by omega⟩
  have hmk_mem : ∀ p ∈
      (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row i) (.col j)).filter
        (fun p ↦ gammaFirstTurnCol p ≤ l),
      mkTuple p ∈ TauCeti.nonIntersectingFinset (gammaQuiver_isAcyclic m n)
        (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols) 1 := by
    intro p hp
    have hle' := (Finset.mem_filter.mp hp).2
    rw [TauCeti.mem_nonIntersectingFinset, TauCeti.isNonIntersecting_iff_forall_lt]
    intro u v huv
    have hdisj_p := (areVertexDisjoint_primary_suffix_iff_firstTurnCol_le i hle p).mpr hle'
    have hdisj_prim := isNonIntersecting_primaryGammaPathTuple
      (strictMono_suffixRow m n (i.1 + 1) (l.1 + 1))
      (strictMono_suffixCol m n (i.1 + 1) (l.1 + 1))
    rcases u with ⟨_ | a, ha⟩ <;> rcases v with ⟨_ | b, hb⟩
    · exact absurd huv (lt_irrefl _)
    · exact hdisj_p ⟨b, by omega⟩
    · exact absurd (Fin.lt_def.mp huv) (by dsimp; omega)
    · have hab : (⟨a, by dsimp [k]; omega⟩ : Fin k) < ⟨b, by dsimp [k]; omega⟩ :=
        Fin.lt_def.mpr (by dsimp; have : a + 1 < b + 1 := huv; omega)
      exact TauCeti.isNonIntersecting_iff_forall_lt.mp hdisj_prim hab
  have hmk_surj : ∀ P ∈ TauCeti.nonIntersectingFinset (gammaQuiver_isAcyclic m n)
      (GammaVertex.row ∘ rows) (GammaVertex.col ∘ cols) 1,
      ∃ p, ∃ (_ : p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n)
        (.row i) (.col j)).filter (fun p ↦ gammaFirstTurnCol p ≤ l)), mkTuple p = P := by
    intro P hP
    have hnon := (TauCeti.mem_nonIntersectingFinset (gammaQuiver_isAcyclic m n)).mp hP
    let Ptail : TauCeti.PathTuple (gammaDigraph m n).AdjHom
        (GammaVertex.row ∘ suffixRow m n (i.1 + 1) (l.1 + 1))
        (GammaVertex.col ∘ suffixCol m n (i.1 + 1) (l.1 + 1)) 1 :=
      fun a ↦ P ⟨a.1 + 1, by omega⟩
    have htail_non : TauCeti.IsNonIntersecting Ptail := by
      rw [TauCeti.isNonIntersecting_iff]
      intro a b hab
      exact TauCeti.isNonIntersecting_iff.mp hnon
        (Fin.ne_of_val_ne (by dsimp; exact Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hab)))
    have htail_eq := eq_primaryGammaPathTuple_of_suffix (i.1 + 1) (l.1 + 1) htail_non
    let p := P ⟨0, by omega⟩
    have hp_disj : ∀ a : Fin k, TauCeti.AreVertexDisjoint p
        (primaryGammaPath ⟨i.1 + 1 + a.1, by omega⟩ ⟨l.1 + 1 + a.1, by omega⟩) := by
      intro a
      have ha_eq : P ⟨a.1 + 1, by dsimp [k] at a; omega⟩ =
          primaryGammaPath ⟨i.1 + 1 + a.1, by omega⟩ ⟨l.1 + 1 + a.1, by omega⟩ :=
        congrFun htail_eq a
      rw [← ha_eq]
      exact TauCeti.isNonIntersecting_iff.mp hnon
        (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)))
    refine ⟨p, Finset.mem_filter.mpr ⟨TauCeti.mem_arrowWalkFinset _ _,
      (areVertexDisjoint_primary_suffix_iff_firstTurnCol_le i hle p).mp hp_disj⟩, ?_⟩
    funext x
    rcases x with ⟨_ | a, ha⟩
    · rfl
    · exact (congrFun htail_eq ⟨a, by omega⟩).symm
  have hmk_wt : ∀ p ∈ (TauCeti.arrowWalkFinset (gammaQuiver_isAcyclic m n) (.row i) (.col j)).filter
      (fun p ↦ gammaFirstTurnCol p ≤ l),
      TauCeti.pathWeight (gammaEdgeWeight T) p *
          (suffixSubmatrix (gammaScaffoldingMatrix T) (i.1 + 1) (l.1 + 1)).det =
        TauCeti.pathTupleWeight (gammaEdgeWeight T) (mkTuple p) := by
    intro p _
    rw [TauCeti.pathTupleWeight_def,
      ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ (⟨0, Nat.add_pos_left zero_lt_one k⟩ : Fin (1 + k)))]
    congr 1
    rw [det_suffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero hT (i.1 + 1) (l.1 + 1)]
    refine Finset.prod_bij (fun (a : Fin k) _ ↦ (⟨a.1 + 1, by dsimp [k]; omega⟩ : Fin (1 + k)))
      (fun a _ ↦ Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero a.1), Finset.mem_univ _⟩)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx ↦ ⟨⟨x.1 - 1, by
          have hx0 : x ≠ ⟨0, Nat.add_pos_left zero_lt_one k⟩ := (Finset.mem_erase.mp hx).1
          have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
          dsimp [k]; omega⟩, Finset.mem_univ _, Fin.ext (by
          have hx0 : x ≠ ⟨0, Nat.add_pos_left zero_lt_one k⟩ := (Finset.mem_erase.mp hx).1
          have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
          dsimp; omega)⟩)
      (fun a _ ↦ ?_)
    exact (pathWeight_primaryGammaPath_of_ne_zero hT
      ⟨(i.1 + 1) + a.1, by omega⟩ ⟨(l.1 + 1) + a.1, by omega⟩).symm
  rw [gammaBoundedTotalWeight_def, Finset.sum_mul]
  exact (Finset.sum_bij (fun p _ ↦ mkTuple p) hmk_mem
    (fun _ _ _ _ h ↦ congrFun h ⟨0, Nat.add_pos_left zero_lt_one k⟩) hmk_surj hmk_wt).symm

/-- Bounded partial path-weight minor ratio: for an entrywise positive matrix `T` and columns
`j ≤ l`, the partial sum `gammaBoundedTotalWeight T i j l` equals the determinant ratio
`det X[{i, i+1..}, {j, l+1..}] / det X[{i+1..}, {l+1..}]`. -/
theorem gammaBoundedTotalWeight_eq_div_det {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j l : Fin n) (hle : j ≤ l) :
    gammaBoundedTotalWeight T i j l =
      (extSuffixSubmatrix (gammaScaffoldingMatrix T) i (i.1 + 1) j (l.1 + 1)
          (Nat.lt_succ_self _) (Nat.lt_succ_of_le hle)).det /
        (suffixSubmatrix (gammaScaffoldingMatrix T) (i.1 + 1) (l.1 + 1)).det := by
  have hdet_pos : 0 < (suffixSubmatrix (gammaScaffoldingMatrix T) (i.1 + 1) (l.1 + 1)).det :=
    det_suffixSubmatrix_pos (isTotallyPositive_gammaScaffoldingMatrix hT) (i.1 + 1) (l.1 + 1)
  rw [det_extSuffixSubmatrix_gammaScaffoldingMatrix_of_ne_zero (fun a b ↦ (hT a b).ne') i hle,
    mul_div_cancel_right₀ _ hdet_pos.ne']

/-- Scaffolding entry minor ratio: each entry `T i j` of a positive matrix `T` is recovered from
contiguous suffix minors of `X = gammaScaffoldingMatrix T` via
`T i j = det X[{i..}, {j..}] / det X[{i+1..}, {j+1..}]`. -/
theorem gammaScaffolding_entry_eq_div_det {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) (i : Fin m) (j : Fin n) :
    T i j = (suffixSubmatrix (gammaScaffoldingMatrix T) i.1 j.1).det /
      (suffixSubmatrix (gammaScaffoldingMatrix T) (i.1 + 1) (j.1 + 1)).det := by
  rw [← gammaBoundedTotalWeight_self hT i j, gammaBoundedTotalWeight_eq_div_det hT i j j le_rfl,
    extSuffixSubmatrix_eq_suffixSubmatrix]

end SuffixMinorsAndBlockedPaths

end Papers.arxiv_2109_06369
