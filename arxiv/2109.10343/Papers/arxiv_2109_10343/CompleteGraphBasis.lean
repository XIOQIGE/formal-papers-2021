module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.AcyclicGraphHomology

/-!
# Triangle `ℤ`-Basis for the First Simplicial Homology of Complete Graphs

This module constructs an explicit triangle `ℤ`-basis for `ker ∂₀` and for the first simplicial
homology `H₁(K_n; ℤ)` of the complete graph `⊤ : SimpleGraph (Fin n)`.

For `TriangleIdx n = { (i, j) // i < j ∧ j + 1 < n }`, the elementary triangles
`[i, j] + [j, j + 1] + [j + 1, i]` are shown to be `ℤ`-linearly independent via the edge-gap
invariant and to span `ker ∂₀` by reduction to the acyclic spanning path `pathGraph n`.

## Main declarations

* `Papers.arxiv_2109_10343.TriangleIdx`,
  `Papers.arxiv_2109_10343.completeGraphTriangleList`,
  `Papers.arxiv_2109_10343.completeGraphTriangleCycle`: elementary triangle generators in `K_n`.
* `Papers.arxiv_2109_10343.linearIndependent_completeGraphTriangleCycle`,
  `Papers.arxiv_2109_10343.span_completeGraphTriangleCycle_eq_ker`,
  `Papers.arxiv_2109_10343.span_completeGraphTriangleCycle_eq_top`: linear independence and
  spanning of `ker ∂₀`.
* `Papers.arxiv_2109_10343.completeGraphTriangleCycleBasis`,
  `Papers.arxiv_2109_10343.completeGraphTriangleHomologyBasis`: explicit `ℤ`-bases of `ker ∂₀`
  and `H₁(K_n; ℤ)`.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 3 (line 164): `TriangleIdx`, `completeGraphTriangleList`,
    `completeGraphTriangleCycle`, `completeGraphTriangleCycleBasis`,
    `completeGraphTriangleHomologyBasis`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### Triangle `ℤ`-Basis of `H₁(K_n)` -/

section CompleteGraphTriangleBasis

/-- Index type for the fundamental triangle basis `B = { [i, j] + [j, j + 1] + [j + 1, i] }` of
`H₁(K_n; ℤ)` on `Fin n`, consisting of pairs `(i, j)` with `i < j` and `j + 1 < n`. -/
abbrev TriangleIdx (n : ℕ) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ p.2.1 + 1 < n }

/-- The `3`-element vertex cycle `[i, j, j + 1]` in `Fin n` indexed by `p : TriangleIdx n`. -/
def completeGraphTriangleList {n : ℕ} (p : TriangleIdx n) : List (Fin n) :=
  [p.1.1, p.1.2, ⟨p.1.2.1 + 1, p.2.2⟩]

/-- Definitional unfolding of `completeGraphTriangleList`. -/
lemma completeGraphTriangleList_def {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleList p = [p.1.1, p.1.2, ⟨p.1.2.1 + 1, p.2.2⟩] := by
  rfl

/-- Every triangle vertex list `completeGraphTriangleList p` is nonempty. -/
lemma completeGraphTriangleList_ne_nil {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleList p ≠ [] := by
  simp [completeGraphTriangleList_def]

/-- The head of `completeGraphTriangleList p` is `p.1.1`. -/
lemma completeGraphTriangleList_head {n : ℕ} (p : TriangleIdx n) :
    (completeGraphTriangleList p).head (completeGraphTriangleList_ne_nil p) = p.1.1 := by
  rfl

/-- The last vertex of `completeGraphTriangleList p` is `⟨p.1.2.1 + 1, p.2.2⟩`. -/
lemma completeGraphTriangleList_getLast {n : ℕ} (p : TriangleIdx n) :
    (completeGraphTriangleList p).getLast (completeGraphTriangleList_ne_nil p) =
      ⟨p.1.2.1 + 1, p.2.2⟩ := by
  rfl

/-- The vertex list `completeGraphTriangleList p` has no duplicate vertices. -/
theorem completeGraphTriangleList_nodup {n : ℕ} (p : TriangleIdx n) :
    (completeGraphTriangleList p).Nodup := by
  have hlt12 : p.1.1 < p.1.2 := p.2.1
  have hlt23 : p.1.2 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hne12 : p.1.1 ≠ p.1.2 := hlt12.ne
  have hne13 : p.1.1 ≠ ⟨p.1.2.1 + 1, p.2.2⟩ := (hlt12.trans hlt23).ne
  have hne23 : p.1.2 ≠ ⟨p.1.2.1 + 1, p.2.2⟩ := hlt23.ne
  simp [completeGraphTriangleList_def, hne12, hne13, hne23]

/-- Consecutive vertices of `completeGraphTriangleList p` are adjacent in the complete graph `⊤`. -/
theorem completeGraphTriangleList_isChain {n : ℕ} (p : TriangleIdx n) :
    (completeGraphTriangleList p).IsChain (⊤ : SimpleGraph (Fin n)).Adj := by
  have hlt12 : p.1.1 < p.1.2 := p.2.1
  have hlt23 : p.1.2 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  simp [completeGraphTriangleList_def, hlt12.ne, hlt23.ne]

/-- The last vertex of `completeGraphTriangleList p` is adjacent to its head in `⊤`. -/
theorem completeGraphTriangleList_close {n : ℕ} (p : TriangleIdx n) :
    (⊤ : SimpleGraph (Fin n)).Adj
      ((completeGraphTriangleList p).getLast (completeGraphTriangleList_ne_nil p))
      ((completeGraphTriangleList p).head (completeGraphTriangleList_ne_nil p)) := by
  have hlt13 : p.1.1 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) :=
    p.2.1.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  rw [completeGraphTriangleList_getLast, completeGraphTriangleList_head]
  exact hlt13.ne'

/-- The elementary triangle `1`-cycle `[i, j] + [j, j + 1] + [j + 1, i]` in `K_n` indexed by
`p : TriangleIdx n`. -/
noncomputable def completeGraphTriangleCycle {n : ℕ} (p : TriangleIdx n) :
    OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1 :=
  cycleChain (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList p)
    (completeGraphTriangleList_ne_nil p) (completeGraphTriangleList_isChain p)
    (completeGraphTriangleList_close p)

/-- Definitional equation expressing `completeGraphTriangleCycle p` as a `cycleChain`. -/
lemma completeGraphTriangleCycle_def {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleCycle p =
      cycleChain (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList p)
        (completeGraphTriangleList_ne_nil p) (completeGraphTriangleList_isChain p)
        (completeGraphTriangleList_close p) := by
  rfl

/-- Explicit oriented-edge expansion `[i, j] + [j, j + 1] - [i, j + 1]` of
`completeGraphTriangleCycle p`. -/
theorem completeGraphTriangleCycle_eq {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleCycle p =
      orientedEdgeChain (⊤ : SimpleGraph (Fin n))
          (show (⊤ : SimpleGraph (Fin n)).Adj p.1.1 p.1.2 from p.2.1.ne) +
        orientedEdgeChain (⊤ : SimpleGraph (Fin n))
          (show (⊤ : SimpleGraph (Fin n)).Adj p.1.2 ⟨p.1.2.1 + 1, p.2.2⟩
            from (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)).ne) +
        orientedEdgeChain (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p) := by
  rw [completeGraphTriangleCycle_def, cycleChain_def]
  simp_rw [completeGraphTriangleList_def, listPathChain_cons_cons, listPathChain_singleton,
    add_zero]

/-- Each triangle generator `completeGraphTriangleCycle p` is a `1`-cycle (`∂₀ = 0`). -/
@[simp]
theorem boundary_completeGraphTriangleCycle {n : ℕ} (p : TriangleIdx n) :
    OrderedSimplicialChain.boundary ℤ 0 (completeGraphTriangleCycle p) = 0 :=
  boundary_cycleChain (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList p)
    (completeGraphTriangleList_ne_nil p) (completeGraphTriangleList_isChain p)
    (completeGraphTriangleList_close p)

private def cellGap {n : ℕ}
    (c : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1) : ℕ :=
  (c.vertexEmbedding 1).1 - (c.vertexEmbedding 0).1

private lemma one_le_cellGap {n : ℕ}
    (c : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1) : 1 ≤ cellGap c := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 := c.strictMono_vertexEmbedding (by decide)
  change (c.vertexEmbedding 0).1 < (c.vertexEmbedding 1).1 at hlt
  rw [cellGap]
  omega

private lemma cell_val_eq_pair {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (c : K.RealizationCell 1) : c.1.1 = {c.vertexEmbedding 0, c.vertexEmbedding 1} := by
  rw [← c.image_vertexEmbedding]
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp
  · intro hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩

private lemma vertexEmbedding_eq_of_val_eq_pair {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (c : K.RealizationCell 1) {a b : ι} (hab : a < b)
    (hval : c.1.1 = {a, b}) : c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b := by
  have h0_mem : c.vertexEmbedding 0 = a ∨ c.vertexEmbedding 0 = b := by
    have hm := c.vertexEmbedding_mem 0
    rw [hval, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
  have h1_mem : c.vertexEmbedding 1 = a ∨ c.vertexEmbedding 1 = b := by
    have hm := c.vertexEmbedding_mem 1
    rw [hval, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 := c.strictMono_vertexEmbedding (by decide)
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · exfalso; rw [h0, h1] at hlt; exact (lt_irrefl _) hlt
  · exact ⟨h0, h1⟩
  · exfalso; rw [h0, h1] at hlt; exact hab.asymm hlt
  · exfalso; rw [h0, h1] at hlt; exact (lt_irrefl _) hlt

private lemma vertexEmbedding_edgeCell_of_lt {n : ℕ} {a b : Fin n} (hab : a < b)
    (hadj : (⊤ : SimpleGraph (Fin n)).Adj a b) :
    (graphEdgeCell (⊤ : SimpleGraph (Fin n)) hadj).vertexEmbedding 0 = a ∧
      (graphEdgeCell (⊤ : SimpleGraph (Fin n)) hadj).vertexEmbedding 1 = b :=
  vertexEmbedding_eq_of_val_eq_pair _ hab (graphEdgeCell_val _ hadj)

private lemma cellGap_edgeCell_of_lt {n : ℕ} {a b : Fin n} (hab : a < b)
    (hadj : (⊤ : SimpleGraph (Fin n)).Adj a b) :
    cellGap (graphEdgeCell (⊤ : SimpleGraph (Fin n)) hadj) = b.1 - a.1 := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_edgeCell_of_lt hab hadj
  rw [cellGap, h0, h1]

private lemma cell_eq_edgeCell_vertexEmbedding {n : ℕ}
    (c : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1) :
    c = graphEdgeCell (⊤ : SimpleGraph (Fin n))
      (show (⊤ : SimpleGraph (Fin n)).Adj (c.vertexEmbedding 0) (c.vertexEmbedding 1) from
        (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne) :=
  RealizationCell.ext (by rw [graphEdgeCell_val, cell_val_eq_pair])

private def triangleLongGap {n : ℕ} (p : TriangleIdx n) : ℕ :=
  p.1.2.1 + 1 - p.1.1.1

private lemma two_le_triangleLongGap {n : ℕ} (p : TriangleIdx n) : 2 ≤ triangleLongGap p := by
  have hlt : p.1.1.1 < p.1.2.1 := p.2.1
  rw [triangleLongGap]; omega

private lemma triangleLongEdge_eq_of_eq {n : ℕ} {p q : TriangleIdx n}
    (h : graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p) =
      graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close q)) : p = q := by
  rw [graphEdgeCell_eq_iff, completeGraphTriangleList_getLast, completeGraphTriangleList_head,
    completeGraphTriangleList_getLast, completeGraphTriangleList_head] at h
  have hp1 : p.1.1 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) :=
    p.2.1.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hq1 : q.1.1 < (⟨q.1.2.1 + 1, q.2.2⟩ : Fin n) :=
    q.2.1.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have h2 : p.1.2 = q.1.2 := Fin.ext (by
      have hv := congrArg Fin.val hl; change p.1.2.1 + 1 = q.1.2.1 + 1 at hv; omega)
    exact Subtype.ext (Prod.ext hr h2)
  · exfalso
    have hlt_pq : p.1.1 < p.1.1 := by
      calc p.1.1 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) := hp1
        _ = q.1.1 := hl
        _ < (⟨q.1.2.1 + 1, q.2.2⟩ : Fin n) := hq1
        _ = p.1.1 := hr.symm
    exact (lt_irrefl _) hlt_pq

private lemma cellGap_triangleLongEdge {n : ℕ} (p : TriangleIdx n) :
    cellGap (graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p)) =
      triangleLongGap p := by
  rw [← graphEdgeCell_symm]
  have hlt : p.1.1 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) :=
    p.2.1.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj p.1.1 ⟨p.1.2.1 + 1, p.2.2⟩ := hlt.ne
  have heq : graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p).symm =
      graphEdgeCell (⊤ : SimpleGraph (Fin n)) hadj :=
    RealizationCell.ext (by
      rw [graphEdgeCell_val, graphEdgeCell_val, completeGraphTriangleList_getLast,
        completeGraphTriangleList_head])
  rw [heq, cellGap_edgeCell_of_lt hlt hadj]; rfl

private lemma completeGraphTriangleCycle_short_edges_ne {n : ℕ} (p : TriangleIdx n)
    {e : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1}
    (hle : triangleLongGap p ≤ cellGap e) :
    graphEdgeCell (⊤ : SimpleGraph (Fin n)) (show (⊤ : SimpleGraph (Fin n)).Adj p.1.1 p.1.2
        from p.2.1.ne) ≠ e ∧
      graphEdgeCell (⊤ : SimpleGraph (Fin n))
        (show (⊤ : SimpleGraph (Fin n)).Adj p.1.2 ⟨p.1.2.1 + 1, p.2.2⟩
          from (Fin.lt_def.mpr (Nat.lt_succ_self p.1.2.1)).ne) ≠ e := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hg := congrArg cellGap heq
    rw [cellGap_edgeCell_of_lt p.2.1] at hg
    have hp_gap : p.1.2.1 - p.1.1.1 < triangleLongGap p := by
      have : p.1.1.1 < p.1.2.1 := p.2.1
      rw [triangleLongGap]; omega
    omega
  · have hlt23 : p.1.2 < (⟨p.1.2.1 + 1, p.2.2⟩ : Fin n) :=
      Fin.lt_def.mpr (Nat.lt_succ_self p.1.2.1)
    have hg := congrArg cellGap heq
    rw [cellGap_edgeCell_of_lt hlt23] at hg
    change p.1.2.1 + 1 - p.1.2.1 = cellGap e at hg
    have hp2 := two_le_triangleLongGap p
    omega

private lemma completeGraphTriangleCycle_apply_of_triangleLongGap_le {n : ℕ} (p : TriangleIdx n)
    {e : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1}
    (hle : triangleLongGap p ≤ cellGap e)
    (hne : graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p) ≠ e) :
    completeGraphTriangleCycle p e = 0 := by
  obtain ⟨h1, h2⟩ := completeGraphTriangleCycle_short_edges_ne p hle
  rw [completeGraphTriangleCycle_eq]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [orientedEdgeChain_apply_of_ne _ _ h1.symm,
    orientedEdgeChain_apply_of_ne _ _ h2.symm,
    orientedEdgeChain_apply_of_ne _ _ hne.symm]
  rfl

private lemma completeGraphTriangleCycle_apply_longEdge_of_le {n : ℕ} {p q : TriangleIdx n}
    (hle : triangleLongGap p ≤ triangleLongGap q) (hne : p ≠ q) :
    completeGraphTriangleCycle p
      (graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close q)) = 0 :=
  completeGraphTriangleCycle_apply_of_triangleLongGap_le p
    (by rw [cellGap_triangleLongEdge]; exact hle)
    (fun heq ↦ hne (triangleLongEdge_eq_of_eq heq))

private lemma completeGraphTriangleCycle_apply_longEdge_self {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleCycle p
      (graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p)) = -1 := by
  obtain ⟨h1, h2⟩ := completeGraphTriangleCycle_short_edges_ne p
    (by rw [cellGap_triangleLongEdge p])
  rw [completeGraphTriangleCycle_eq]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [orientedEdgeChain_apply_of_ne _ _ h1.symm,
    orientedEdgeChain_apply_of_ne _ _ h2.symm,
    orientedEdgeChain_apply_self]
  have hnot : ¬ (completeGraphTriangleList p).getLast (completeGraphTriangleList_ne_nil p) <
      (completeGraphTriangleList p).head (completeGraphTriangleList_ne_nil p) := by
    rw [completeGraphTriangleList_getLast, completeGraphTriangleList_head, not_lt]
    exact (p.2.1.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le
  simp [hnot]

/-- The triangle cycles `completeGraphTriangleCycle` on `Fin n` are `ℤ`-linearly independent. -/
theorem linearIndependent_completeGraphTriangleCycle (n : ℕ) :
    LinearIndependent ℤ (completeGraphTriangleCycle (n := n)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  push Not at hne
  let t := s.filter fun p ↦ g p ≠ 0
  have ht_ne : t.Nonempty := by
    obtain ⟨p, hp, hgp⟩ := hne
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hgp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := t.exists_max_image triangleLongGap ht_ne
  let e₀ := graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p₀)
  have hval := congrArg (fun f : OrderedSimplicialChain
      (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1 ↦ f e₀) hg
  rw [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single p₀] at hval
  · rw [Finsupp.smul_apply, smul_eq_mul, completeGraphTriangleCycle_apply_longEdge_self] at hval
    have hgp₀ : g p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
    have hg0 : g p₀ = 0 := by omega
    exact hgp₀ hg0
  · intro p hp hne_p
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp_t : p ∈ t
    · rw [completeGraphTriangleCycle_apply_longEdge_of_le (hp₀_max p hp_t) hne_p, mul_zero]
    · have hgp : g p = 0 := by
        by_contra hgp_ne; exact hp_t (Finset.mem_filter.mpr ⟨hp, hgp_ne⟩)
      rw [hgp, zero_mul]
  · intro habs
    exact absurd (Finset.mem_filter.mp hp₀_mem).1 habs

private def liftPathCell {n : ℕ}
    (c : (graphSimplicialComplex (SimpleGraph.pathGraph n)).RealizationCell 1) :
    (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1 :=
  ⟨⟨c.1.1, by
    rw [mem_graphSimplicialComplex_iff]
    have hc := mem_graphSimplicialComplex_iff.mp c.1.2
    exact ⟨hc.1, hc.2.1.mono le_top, hc.2.2⟩⟩, c.2⟩

private lemma vertexEmbedding_liftPathCell {n : ℕ}
    (c : (graphSimplicialComplex (SimpleGraph.pathGraph n)).RealizationCell 1) :
    ⇑(liftPathCell c).vertexEmbedding = ⇑c.vertexEmbedding := by
  have hp := vertexEmbedding_eq_of_val_eq_pair (liftPathCell c)
    (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)) (cell_val_eq_pair c)
  funext i
  fin_cases i
  · exact hp.1
  · exact hp.2

private lemma face_liftPathCell {n : ℕ}
    (c : (graphSimplicialComplex (SimpleGraph.pathGraph n)).RealizationCell 1) (j : Fin 2) :
    ((liftPathCell c).face j).1.1 = (c.face j).1.1 := by
  rw [RealizationCell.face_val, RealizationCell.face_val, vertexEmbedding_liftPathCell]
  rfl

private lemma boundary_mapDomain_liftPathCell {n : ℕ}
    (z : OrderedSimplicialChain (graphSimplicialComplex (SimpleGraph.pathGraph n)) ℤ 1) :
    OrderedSimplicialChain.boundary ℤ 0 (z.mapDomain liftPathCell) =
      (OrderedSimplicialChain.boundary ℤ 0 z).mapDomain (fun d ↦
        RealizationCell.vertex (graphSimplicialComplex (⊤ : SimpleGraph (Fin n)))
          (d.vertexEmbedding 0)) := by
  classical
  conv_lhs => rw [← z.sum_single]
  conv_rhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [OrderedSimplicialChain.boundary_single, OrderedSimplicialChain.boundary_single,
    Finsupp.mapDomain_finsetSum, Finset.sum_congr rfl]
  intro j _
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
  congr 2
  apply RealizationCell.ext
  rw [RealizationCell.vertex_val, face_liftPathCell]
  have hfv := congrArg (fun d ↦ d.1.1) (c.face j).eq_vertex
  rw [RealizationCell.vertex_val] at hfv
  exact hfv

private lemma eq_zero_of_cellGap_le_one {n : ℕ}
    (z : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1)
    (hz : OrderedSimplicialChain.boundary ℤ 0 z = 0)
    (hgap : ∀ c ∈ z.support, cellGap c ≤ 1) : z = 0 := by
  classical
  have hpath_mem : ∀ c ∈ z.support, c.1.1 ∈ graphSimplicialComplex (SimpleGraph.pathGraph n) := by
    intro c hc
    have hc1 := one_le_cellGap c
    have hc2 := hgap c hc
    have hgap1 : (c.vertexEmbedding 1).1 = (c.vertexEmbedding 0).1 + 1 := by
      have hlt : (c.vertexEmbedding 0).1 < (c.vertexEmbedding 1).1 :=
        c.strictMono_vertexEmbedding (by decide)
      rw [cellGap] at hc2
      omega
    have hadj : (SimpleGraph.pathGraph n).Adj (c.vertexEmbedding 0) (c.vertexEmbedding 1) :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl hgap1.symm)
    rw [cell_val_eq_pair c]
    exact pair_mem_graphSimplicialComplex_of_adj hadj
  let z' : OrderedSimplicialChain (graphSimplicialComplex (SimpleGraph.pathGraph n)) ℤ 1 :=
    z.sum fun c a ↦ if h : c.1.1 ∈ graphSimplicialComplex (SimpleGraph.pathGraph n) then
      Finsupp.single ⟨⟨c.1.1, h⟩, c.2⟩ a else 0
  have hmap : z'.mapDomain liftPathCell = z := by
    dsimp only [z', Finsupp.sum]
    rw [Finsupp.mapDomain_finsetSum]
    conv_rhs => rw [← z.sum_single]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hm := hpath_mem c hc
    simp only [hm, ↓reduceDIte, Finsupp.mapDomain_single]
    rfl
  have hb_map : (OrderedSimplicialChain.boundary ℤ 0 z').mapDomain (fun d ↦
      RealizationCell.vertex (graphSimplicialComplex (⊤ : SimpleGraph (Fin n)))
        (d.vertexEmbedding 0)) = 0 := by
    rw [← boundary_mapDomain_liftPathCell, hmap, hz]
  have hinj : Function.Injective (fun d :
      (graphSimplicialComplex (SimpleGraph.pathGraph n)).RealizationCell 0 ↦
      RealizationCell.vertex (graphSimplicialComplex (⊤ : SimpleGraph (Fin n)))
        (d.vertexEmbedding 0)) := by
    intro d₁ d₂ heq
    have hv : d₁.vertexEmbedding 0 = d₂.vertexEmbedding 0 := by
      simpa only [RealizationCell.vertex_val, Finset.singleton_inj] using
        congrArg (fun d ↦ d.1.1) heq
    rw [d₁.eq_vertex, d₂.eq_vertex, hv]
  have hb' : OrderedSimplicialChain.boundary ℤ 0 z' = 0 :=
    Finsupp.mapDomain_injective hinj (hb_map.trans Finsupp.mapDomain_zero.symm)
  have hz' : z' = 0 := by
    have hker := ker_boundary_zero_eq_bot_of_isAcyclic (SimpleGraph.isAcyclic_pathGraph n)
    rw [Submodule.eq_bot_iff] at hker
    exact hker z' hb'
  rw [← hmap, hz', Finsupp.mapDomain_zero]

private lemma cellGap_le_of_filter_empty {n m : ℕ}
    {z : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1}
    (hgap : ∀ c ∈ z.support, cellGap c ≤ m + 2)
    (hempty : z.support.filter (fun c ↦ cellGap c = m + 2) = ∅) :
    ∀ c ∈ z.support, cellGap c ≤ m + 1 := by
  intro c hc
  have hle := hgap c hc
  have hne : cellGap c ≠ m + 2 := fun heq ↦ by
    have hm : c ∈ z.support.filter fun c ↦ cellGap c = m + 2 := Finset.mem_filter.mpr ⟨hc, heq⟩
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  omega

private lemma triangleCycle_reduce_step {n m : ℕ}
    {z : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1}
    (hz : OrderedSimplicialChain.boundary ℤ 0 z = 0)
    (hgap : ∀ c ∈ z.support, cellGap c ≤ m + 2)
    {c₀ : (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).RealizationCell 1}
    (hc₀_filt : c₀ ∈ z.support.filter fun c ↦ cellGap c = m + 2) :
    ∃ (p : TriangleIdx n)
      (z₁ : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1),
      OrderedSimplicialChain.boundary ℤ 0 z₁ = 0 ∧
      (∀ c ∈ z₁.support, cellGap c ≤ m + 2) ∧
      (z₁.support.filter fun c ↦ cellGap c = m + 2).card + 1 ≤
        (z.support.filter fun c ↦ cellGap c = m + 2).card ∧
      z = z₁ - z c₀ • completeGraphTriangleCycle p := by
  classical
  obtain ⟨hc₀_supp, hc₀_gap⟩ := Finset.mem_filter.mp hc₀_filt
  let i := c₀.vertexEmbedding 0
  let k' := c₀.vertexEmbedding 1
  have hik : i.1 + 1 < k'.1 := by
    have hlt : i.1 < k'.1 := c₀.strictMono_vertexEmbedding (by decide)
    change k'.1 - i.1 = m + 2 at hc₀_gap
    omega
  have hjn : k'.1 - 1 + 1 < n := by
    have hk_lt : k'.1 < n := k'.2
    omega
  let j : Fin n := ⟨k'.1 - 1, by omega⟩
  have hj_val : j.1 = k'.1 - 1 := rfl
  have hij : i < j := Fin.mk_lt_mk.mpr (by change i.1 < k'.1 - 1; omega)
  let p : TriangleIdx n := ⟨(i, j), hij, hjn⟩
  have hj_succ : (⟨j.1 + 1, p.2.2⟩ : Fin n) = k' :=
    Fin.ext (by change j.1 + 1 = k'.1; rw [hj_val]; omega)
  have hlong_eq : graphEdgeCell (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList_close p) =
      c₀ := by
    apply RealizationCell.ext
    have hcongr := congrArg (fun c ↦ c.1.1) (cell_eq_edgeCell_vertexEmbedding c₀)
    rw [graphEdgeCell_val] at hcongr
    rw [graphEdgeCell_val, hcongr, completeGraphTriangleList_getLast,
      completeGraphTriangleList_head, hj_succ, Finset.pair_comm]
  let z₁ : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1 :=
    z + z c₀ • completeGraphTriangleCycle p
  have hz₁ : OrderedSimplicialChain.boundary ℤ 0 z₁ = 0 := by
    rw [map_add, hz, zero_add, map_smul, boundary_completeGraphTriangleCycle, smul_zero]
  have htri_zero : ∀ c, cellGap c ≥ m + 2 → c ≠ c₀ → completeGraphTriangleCycle p c = 0 := by
    intro c hcg hne_c
    refine completeGraphTriangleCycle_apply_of_triangleLongGap_le p ?_
      (fun heq ↦ hne_c (heq.symm.trans hlong_eq))
    rw [← cellGap_triangleLongEdge p, hlong_eq, hc₀_gap]
    exact hcg
  have hz₁_c₀ : z₁ c₀ = 0 := by
    dsimp only [z₁]
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, ← hlong_eq,
      completeGraphTriangleCycle_apply_longEdge_self]
    ring
  have hgap₁ : ∀ c ∈ z₁.support, cellGap c ≤ m + 2 := by
    intro c hc
    rw [Finsupp.mem_support_iff] at hc
    by_contra hgt
    push Not at hgt
    have hne_c : c ≠ c₀ := by rintro rfl; exact hc hz₁_c₀
    have h0 := htri_zero c (by omega) hne_c
    have hz_c : z c = 0 := by
      by_contra hzc_ne
      have hle := hgap c (Finsupp.mem_support_iff.mpr hzc_ne)
      omega
    apply hc
    dsimp only [z₁]
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, hz_c, h0, mul_zero,
      add_zero]
  have hfilt_sub : (z₁.support.filter fun c ↦ cellGap c = m + 2) ⊆
      (z.support.filter fun c ↦ cellGap c = m + 2).erase c₀ := by
    intro c hc
    obtain ⟨hc_supp, hc_gap⟩ := Finset.mem_filter.mp hc
    have hne_c : c ≠ c₀ := by rintro rfl; exact (Finsupp.mem_support_iff.mp hc_supp) hz₁_c₀
    have h0 := htri_zero c (by omega) hne_c
    have hzc_ne : z c ≠ 0 := fun hzc ↦ by
      apply Finsupp.mem_support_iff.mp hc_supp
      dsimp only [z₁]
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, hzc, h0, mul_zero,
        add_zero]
    exact Finset.mem_erase.mpr
      ⟨hne_c, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hzc_ne, hc_gap⟩⟩
  have hcard : (z₁.support.filter fun c ↦ cellGap c = m + 2).card + 1 ≤
      (z.support.filter fun c ↦ cellGap c = m + 2).card := by
    have hle := Finset.card_le_card hfilt_sub
    rw [Finset.card_erase_of_mem hc₀_filt] at hle
    have hpos : 0 < (z.support.filter fun c ↦ cellGap c = m + 2).card :=
      Finset.card_pos.mpr ⟨c₀, hc₀_filt⟩
    omega
  exact ⟨p, z₁, hz₁, hgap₁, hcard, by dsimp only [z₁]; abel⟩

private lemma mem_span_triangleCycle_of_cellGap_le {n : ℕ} :
    ∀ k : ℕ, ∀ z : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1,
      OrderedSimplicialChain.boundary ℤ 0 z = 0 →
      (∀ c ∈ z.support, cellGap c ≤ k) →
      z ∈ Submodule.span ℤ (Set.range (completeGraphTriangleCycle (n := n))) := by
  classical
  intro k
  induction k with
  | zero =>
    intro z hz hgap
    rw [eq_zero_of_cellGap_le_one z hz fun c hc ↦ (hgap c hc).trans (by decide)]
    exact Submodule.zero_mem _
  | succ m ih_k =>
    rcases m with _ | m'
    · intro z hz hgap
      rw [eq_zero_of_cellGap_le_one z hz hgap]
      exact Submodule.zero_mem _
    · suffices hcount : ∀ r : ℕ,
          ∀ z : OrderedSimplicialChain (graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 1,
            OrderedSimplicialChain.boundary ℤ 0 z = 0 →
            (∀ c ∈ z.support, cellGap c ≤ m' + 2) →
            (z.support.filter fun c ↦ cellGap c = m' + 2).card ≤ r →
            z ∈ Submodule.span ℤ (Set.range (completeGraphTriangleCycle (n := n))) from
        fun z hz hgap ↦ hcount _ z hz hgap le_rfl
      intro r
      induction r with
      | zero =>
        intro z hz hgap hr
        exact ih_k z hz (cellGap_le_of_filter_empty hgap (Finset.card_eq_zero.mp (by omega)))
      | succ r' ih_r =>
        intro z hz hgap hr
        by_cases hfilt : (z.support.filter fun c ↦ cellGap c = m' + 2).Nonempty
        · obtain ⟨c₀, hc₀_filt⟩ := hfilt
          obtain ⟨p, z₁, hz₁, hgap₁, hcard, hsub⟩ := triangleCycle_reduce_step hz hgap hc₀_filt
          rw [hsub]
          exact Submodule.sub_mem _ (ih_r z₁ hz₁ hgap₁ (by omega))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
        · rw [Finset.not_nonempty_iff_eq_empty] at hfilt
          exact ih_k z hz (cellGap_le_of_filter_empty hgap hfilt)

/-- The triangle cycles `completeGraphTriangleCycle` span the `1`-cycle module `ker ∂₀` of `K_n`. -/
theorem span_completeGraphTriangleCycle_eq_ker (n : ℕ) :
    Submodule.span ℤ (Set.range (completeGraphTriangleCycle (n := n))) =
      LinearMap.ker (OrderedSimplicialChain.boundary
        (K := graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 0) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact boundary_completeGraphTriangleCycle p
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    exact mem_span_triangleCycle_of_cellGap_le n z hz fun c _ ↦ by
      rw [cellGap]
      have hlt : (c.vertexEmbedding 1).1 < n := (c.vertexEmbedding 1).2
      omega

/-- The triangle cycles `completeGraphTriangleCycle` span the entire `1`-cycle module `ker ∂₀`
of `K_n` over `ℤ`. -/
theorem span_completeGraphTriangleCycle_eq_top (n : ℕ) :
    Submodule.span ℤ
      (Set.range fun p : TriangleIdx n ↦
        (⟨completeGraphTriangleCycle p, boundary_completeGraphTriangleCycle p⟩ :
          LinearMap.ker (OrderedSimplicialChain.boundary
            (K := graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 0))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ _
  have hz_span : z ∈ Submodule.span ℤ (Set.range (completeGraphTriangleCycle (n := n))) := by
    rw [span_completeGraphTriangleCycle_eq_ker]
    exact hz
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_span ⊢
  obtain ⟨c, hc⟩ := hz_span
  refine ⟨c, Subtype.ext ?_⟩
  simpa [Finsupp.sum] using hc

/-- The triangle `ℤ`-basis of the `1`-cycle module `ker ∂₀` of `K_n`. -/
noncomputable def completeGraphTriangleCycleBasis (n : ℕ) :
    Module.Basis (TriangleIdx n) ℤ
      (LinearMap.ker (OrderedSimplicialChain.boundary
        (K := graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 0)) :=
  Module.Basis.mk
    (v := fun p : TriangleIdx n ↦
      ⟨completeGraphTriangleCycle p, boundary_completeGraphTriangleCycle p⟩)
    (by
      refine LinearIndependent.of_comp (OrderedSimplicialChain.boundary
        (K := graphSimplicialComplex (⊤ : SimpleGraph (Fin n))) ℤ 0).ker.subtype ?_
      exact linearIndependent_completeGraphTriangleCycle n)
    (span_completeGraphTriangleCycle_eq_top n).ge

/-- Evaluation of `completeGraphTriangleCycleBasis n` at `p : TriangleIdx n`. -/
@[simp]
theorem completeGraphTriangleCycleBasis_apply {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleCycleBasis n p =
      ⟨completeGraphTriangleCycle p, boundary_completeGraphTriangleCycle p⟩ :=
  Module.Basis.mk_apply _ _ p

/-- The triangle `ℤ`-basis `B = { [i, j] + [j, j + 1] + [j + 1, i] }` of `H₁(K_n; ℤ)`. -/
noncomputable def completeGraphTriangleHomologyBasis (n : ℕ) :
    Module.Basis (TriangleIdx n) ℤ
      ((graphSimplicialComplex (⊤ : SimpleGraph (Fin n))).SimplicialHomology ℤ 1) :=
  (completeGraphTriangleCycleBasis n).map
    (simplicialHomologyOneEquivKer (⊤ : SimpleGraph (Fin n))).symm

/-- Evaluation of `completeGraphTriangleHomologyBasis n` at `p : TriangleIdx n` equals the
homology class of `completeGraphTriangleList p`. -/
@[simp]
theorem completeGraphTriangleHomologyBasis_apply {n : ℕ} (p : TriangleIdx n) :
    completeGraphTriangleHomologyBasis n p =
      cycleHomologyClass (⊤ : SimpleGraph (Fin n)) (completeGraphTriangleList p)
        (completeGraphTriangleList_ne_nil p) (completeGraphTriangleList_isChain p)
        (completeGraphTriangleList_close p) := by
  rw [completeGraphTriangleHomologyBasis, Module.Basis.map_apply,
    completeGraphTriangleCycleBasis_apply, cycleHomologyClass_def]
  exact congrArg (simplicialHomologyOneEquivKer (⊤ : SimpleGraph (Fin n))).symm
    (Subtype.ext (completeGraphTriangleCycle_def p))

end CompleteGraphTriangleBasis

end

end Papers.arxiv_2109_10343
