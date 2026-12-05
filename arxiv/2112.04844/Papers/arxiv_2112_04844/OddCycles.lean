module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Papers.arxiv_2112_04844.ConcreteGraphs

import Mathlib.Tactic.FinCases

/-!
# Non-Adjacent Odd Cycles and Induced Subgraph Characterizations

Formalizes the graph-theoretic core of Section 2 (`\label{cycle}`, `\label{2n}`, `\label{G3G4G5}`,
and Figure 2 `\label{g2}`) of Chu–Lu (`arXiv:2112.04844`): cycle adjacency, chordless odd cycle
extraction, reduction of non-adjacent odd cycles in `\alpha(G) \le 2` graphs to non-adjacent
triangles, and equivalence with induced subgraphs isomorphic to `\mathbb{G}_3`, `\mathbb{G}_4`,
or `\mathbb{G}_5`.

## Main declarations

* `Papers.«arxiv-2112.04844».AreAdjacentCycles`,
  `Papers.«arxiv-2112.04844».HasNonAdjacentOddCycles`: cycle adjacency and existence of two
  non-adjacent odd cycles.
* `Papers.«arxiv-2112.04844».exists_induced_odd_cycle_subset`: every odd cycle contains an induced
  (chordless) odd cycle on a subset of its vertices.
* `Papers.«arxiv-2112.04844».exists_nonAdjacent_triangles_of_indepNum_le_two`: when
  `\alpha(G) \le 2` and `G` has two non-adjacent odd cycles, `G` contains two vertex-disjoint
  triangles with no edges between them.
* `Papers.«arxiv-2112.04844».hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5`: a finite
  connected graph `G` with `\alpha(G) \le 2` has two non-adjacent odd cycles if and only if it
  contains an induced subgraph isomorphic to `\mathbb{G}_3`, `\mathbb{G}_4`, or `\mathbb{G}_5`.

## Source correspondence

`main.tex` (`arXiv:2112.04844`):
* Section 2 (`\label{cycle}`, `\label{2n}`): `AreAdjacentCycles`, `HasNonAdjacentOddCycles`,
  `exists_induced_odd_cycle_subset`, `exists_nonAdjacent_triangles_of_indepNum_le_two`.
* Example (`\label{G3G4G5}`) and Figure 2 (`\label{g2}`):
  `hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open SimpleGraph

section NonAdjacentOddCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Two closed walks `c₁` and `c₂` in `G` are adjacent if they share a vertex or there is an edge
of `G` between a vertex of `c₁` and a vertex of `c₂`. -/
def AreAdjacentCycles {u₁ u₂ : V} (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) : Prop :=
  ∃ v ∈ c₁.support, ∃ w ∈ c₂.support, v = w ∨ G.Adj v w

/-- Definitional expansion of `AreAdjacentCycles`. -/
lemma areAdjacentCycles_def {u₁ u₂ : V} (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) :
    AreAdjacentCycles c₁ c₂ = (∃ v ∈ c₁.support, ∃ w ∈ c₂.support, v = w ∨ G.Adj v w) := rfl

@[simp, grind =] lemma areAdjacentCycles_iff {u₁ u₂ : V} (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂) :
    AreAdjacentCycles c₁ c₂ ↔ ∃ v ∈ c₁.support, ∃ w ∈ c₂.support, v = w ∨ G.Adj v w := Iff.rfl

/-- A graph `G` has non-adjacent odd cycles if there exist two odd simple cycles in `G` that are
vertex-disjoint and have no edge between them. -/
def HasNonAdjacentOddCycles (G : SimpleGraph V) : Prop :=
  ∃ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
    c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧ ¬ AreAdjacentCycles c₁ c₂

/-- Definitional expansion of `HasNonAdjacentOddCycles`. -/
lemma hasNonAdjacentOddCycles_def (G : SimpleGraph V) :
    HasNonAdjacentOddCycles G =
      (∃ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
        c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧
          ¬ AreAdjacentCycles c₁ c₂) := rfl

@[simp, grind =] lemma hasNonAdjacentOddCycles_iff (G : SimpleGraph V) :
    HasNonAdjacentOddCycles G ↔
      ∃ (u₁ : V) (c₁ : G.Walk u₁ u₁) (u₂ : V) (c₂ : G.Walk u₂ u₂),
        c₁.IsCycle ∧ Odd c₁.length ∧ c₂.IsCycle ∧ Odd c₂.length ∧ ¬ AreAdjacentCycles c₁ c₂ :=
  Iff.rfl

/-- Every odd simple cycle `c` in `G` contains a chordless (induced) odd simple cycle `c'` of
length at most `c.length` whose support is contained in `c.support`. -/
theorem exists_induced_odd_cycle_subset {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hodd : Odd c.length) :
    ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ Odd c'.length ∧ c'.IsChordless ∧
      c'.length ≤ c.length ∧ ∀ x ∈ c'.support, x ∈ c.support := by
  classical
  suffices ∀ n, ∀ {u : V} (c : G.Walk u u), c.length = n → c.IsCycle → Odd c.length →
      ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ Odd c'.length ∧ c'.IsChordless ∧
        c'.length ≤ c.length ∧ ∀ x ∈ c'.support, x ∈ c.support from this c.length c rfl hc hodd
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u c hlen hc hodd
    by_cases hcl : c.IsChordless
    · exact ⟨u, c, hc, hodd, hcl, le_rfl, fun _ hx ↦ hx⟩
    · rw [Walk.isChordless_iff_forall_mem_edges] at hcl; push Not at hcl
      obtain ⟨x, y, hx, hy, hxy, hnotmem⟩ := hcl
      let r := c.rotate x hx
      have hlen_r : r.length = n := (c.length_rotate x hx).trans hlen
      have hy_r : y ∈ r.support := (c.mem_support_rotate_iff x hx).mpr hy
      let p₁ : G.Walk x y := r.takeUntil y hy_r; let p₂ : G.Walk y x := r.dropUntil y hy_r
      have hsum_p : p₁.length + p₂.length = n := by
        rw [← Walk.length_append, r.take_spec hy_r, hlen_r]
      have hnotmem_r : s(x, y) ∉ r.edges :=
        fun hm ↦ hnotmem ((c.rotate_edges x hx).perm.mem_iff.mp hm)
      have hge2 {a b : V} (q : G.Walk a b) (hne : a ≠ b) (hsub : q.IsSubwalk r)
          (hno : s(a, b) ∉ r.edges) : 2 ≤ q.length := by
        by_contra hlt
        have h1 : q.length = 1 := by
          have : q.length ≠ 0 := fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0); omega
        cases q with
        | nil => simp at h1
        | cons _ q' => cases q' with
          | nil => exact hno (hsub.edges_subset (by simp))
          | cons _ _ => simp at h1
      have hp₁_ge2 := hge2 p₁ hxy.ne (r.isSubwalk_takeUntil hy_r) hnotmem_r
      have hp₂_ge2 := hge2 p₂ hxy.ne.symm (r.isSubwalk_dropUntil hy_r) (Sym2.eq_swap ▸ hnotmem_r)
      let w₁ : G.Walk x x := p₁.concat hxy.symm; let w₂ : G.Walk x x := Walk.cons hxy p₂
      have hw₁_len : w₁.length = p₁.length + 1 := Walk.length_concat p₁ hxy.symm
      have hw₂_len : w₂.length = p₂.length + 1 := Walk.length_cons hxy p₂
      have hrec (w : G.Walk x x) (hlt : w.length < n) (hw_odd : Odd w.length)
          (hsub : ∀ z ∈ w.support, z ∈ c.support) :
          ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ Odd c'.length ∧ c'.IsChordless ∧
            c'.length ≤ c.length ∧ ∀ z ∈ c'.support, z ∈ c.support := by
        obtain ⟨v₀, c₀, hc₀, hodd₀, hle₀, hsupp₀⟩ := w.exists_isCycle_odd_length_le hw_odd
        obtain ⟨v, c', hc', hodd', hcl', hle', hsupp'⟩ :=
          ih c₀.length (by omega) c₀ rfl hc₀ hodd₀
        exact ⟨v, c', hc', hodd', hcl', (by omega : c'.length ≤ c.length),
          fun z hz ↦ hsub z (hsupp₀ z (hsupp' z hz))⟩
      have hodd_or : Odd w₁.length ∨ Odd w₂.length := by
        by_contra! hneven
        obtain ⟨k, hk⟩ := hlen ▸ hodd
        exact (Nat.not_even_iff_odd.mpr ⟨k + 1, by omega⟩)
          ((by omega : w₁.length + w₂.length = n + 2) ▸ hneven.1.add hneven.2)
      have hsupp_r (z : V) (hz : z ∈ r.support) : z ∈ c.support :=
        (c.mem_support_rotate_iff x hx).mp hz
      rcases hodd_or with hodd₁ | hodd₂
      · refine hrec w₁ (by omega) hodd₁ fun z hz ↦ ?_
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (fun h ↦ hsupp_r z (r.support_takeUntil_subset_support hy_r h)) (· ▸ hx)
      · refine hrec w₂ (by omega) hodd₂ fun z hz ↦ ?_
        rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (· ▸ hx) (fun h ↦ hsupp_r z (r.support_dropUntil_subset_support hy_r h))

private lemma not_adj_of_indepNum_le_two [Finite V] (hα : G.indepNum ≤ 2) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn1 : ¬ G.Adj a b) (hn2 : ¬ G.Adj a c)
    (hn3 : ¬ G.Adj b c) : False := by
  classical
  have hind : G.IsIndepSet ({a, b, c} : Finset V) := fun x hx y hy hxy ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact (hxy rfl).elim
      | exact hn1 | exact fun h ↦ hn1 h.symm | exact hn2 | exact fun h ↦ hn2 h.symm
      | exact hn3 | exact fun h ↦ hn3 h.symm
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
  have := hind.card_le_indepNum; omega

private lemma isChordless_cycle_not_adj_step {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (h1 : i + 1 < j) (h2 : ¬ (i = 0 ∧ j + 1 = c.length)) :
    ¬ G.Adj (c.getVert i) (c.getVert j) := by
  intro hadj
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
    (hcl.mem_edges (c.getVert_mem_support i) (c.getVert_mem_support j) hadj)
  have step (a b : ℕ) (ha : a < c.length) (hb : b < c.length)
      (hka : c.getVert k = c.getVert a) (hkb : c.getVert (k + 1) = c.getVert b) :
      a + 1 = b ∨ (a + 1 = c.length ∧ b = 0) := by
    have heq1 : k = a := hc.getVert_injOn' (by simp; omega) (by simp; omega) hka; subst heq1
    by_cases hlast : k + 1 = c.length
    · exact .inr ⟨hlast, (hc.getVert_injOn' (by simp) (by simp; omega)
        (c.getVert_zero.trans <| c.getVert_length.symm.trans <|
          (congrArg c.getVert hlast).symm.trans hkb)).symm⟩
    · exact .inl (hc.getVert_injOn' (by simp; omega) (by simp; omega) hkb)
  rcases Sym2.eq_iff.mp heq with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
  · rcases step i j hi hj hki hkj with h | ⟨h, _⟩ <;> omega
  · rcases step j i hj hi hkj hki with h | ⟨h, h0⟩ <;> omega

private lemma triangle_of_chordless_cycle_nonAdjacent [Finite V] (hα : G.indepNum ≤ 2)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless)
    {w : V} (hw : ∀ v ∈ c.support, v ≠ w ∧ ¬ G.Adj v w) :
    ∃ a b d : V, a ∈ c.support ∧ b ∈ c.support ∧ d ∈ c.support ∧
      G.Adj a b ∧ G.Adj b d ∧ G.Adj a d := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  by_cases hlen3 : c.length = 3
  · refine ⟨c.getVert 0, c.getVert 1, c.getVert 2, c.getVert_mem_support 0,
      c.getVert_mem_support 1, c.getVert_mem_support 2,
      c.adj_getVert_succ (by omega), c.adj_getVert_succ (by omega), ?_⟩
    have h23 := c.adj_getVert_succ (i := 2) (by omega)
    rw [show c.getVert 3 = c.getVert 0 by rw [← hlen3, c.getVert_length, c.getVert_zero]] at h23
    exact h23.symm
  · have hne02 : c.getVert 0 ≠ c.getVert 2 :=
      fun heq ↦ absurd (hc.getVert_injOn' (by simp) (by simp; omega) heq) (by decide)
    have h0w := hw _ (c.getVert_mem_support 0); have h2w := hw _ (c.getVert_mem_support 2)
    exact (not_adj_of_indepNum_le_two hα hne02 h0w.1 h2w.1
      (isChordless_cycle_not_adj_step hc hcl (by omega) (by omega) (by omega) (by omega))
      h0w.2 h2w.2).elim

/-- If `G` is a finite graph with `α(G) ≤ 2` containing two non-adjacent odd cycles, then `G`
contains two vertex-disjoint triangles with no edges between them. -/
theorem exists_nonAdjacent_triangles_of_indepNum_le_two [Finite V]
    (hα : G.indepNum ≤ 2) (hnc : HasNonAdjacentOddCycles G) :
    ∃ a₁ b₁ c₁ a₂ b₂ c₂ : V,
      G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj a₁ c₁ ∧ G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj a₂ c₂ ∧
      ∀ x ∈ ({a₁, b₁, c₁} : Set V), ∀ y ∈ ({a₂, b₂, c₂} : Set V), x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨u₁, c₁, u₂, c₂, hc₁, hodd₁, hc₂, hodd₂, hnadj⟩ := hnc
  obtain ⟨v₁, d₁, hd₁, _, hcl₁, _, hsub₁⟩ := exists_induced_odd_cycle_subset hc₁ hodd₁
  obtain ⟨v₂, d₂, hd₂, _, hcl₂, _, hsub₂⟩ := exists_induced_odd_cycle_subset hc₂ hodd₂
  have hdisj : ∀ x ∈ d₁.support, ∀ y ∈ d₂.support, x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy ↦
    by_contra fun h ↦ by push Not at h; exact hnadj ⟨x, hsub₁ x hx, y, hsub₂ y hy, by tauto⟩
  obtain ⟨a₁, b₁, c₁', ha₁, hb₁, hc₁', hab₁, hbc₁, hac₁⟩ :=
    triangle_of_chordless_cycle_nonAdjacent hα hd₁ hcl₁ fun x hx ↦
      hdisj x hx v₂ d₂.start_mem_support
  obtain ⟨a₂, b₂, c₂', ha₂, hb₂, hc₂', hab₂, hbc₂, hac₂⟩ :=
    triangle_of_chordless_cycle_nonAdjacent hα hd₂ hcl₂ fun y hy ↦
      ⟨(hdisj v₁ d₁.start_mem_support y hy).1.symm,
        fun h ↦ (hdisj v₁ d₁.start_mem_support y hy).2 h.symm⟩
  exact ⟨a₁, b₁, c₁', a₂, b₂, c₂', hab₁, hbc₁, hac₁, hab₂, hbc₂, hac₂, fun x hx y hy ↦
    hdisj x (by rcases hx with rfl | rfl | rfl <;> assumption)
      y (by rcases hy with rfl | rfl | rfl <;> assumption)⟩

private lemma adj_all_of_not_adj_triangle [Finite V] (hα : G.indepNum ≤ 2)
    {a₁ b₁ c₁ a₂ b₂ c₂ z : V}
    (hdisj : ∀ x ∈ ({a₁, b₁, c₁} : Set V), ∀ y ∈ ({a₂, b₂, c₂} : Set V), x ≠ y ∧ ¬ G.Adj x y)
    (hz₁ : z ∉ ({a₁, b₁, c₁} : Set V)) (hz₂ : z ∉ ({a₂, b₂, c₂} : Set V)) :
    (G.Adj z a₁ ∧ G.Adj z b₁ ∧ G.Adj z c₁) ∨ (G.Adj z a₂ ∧ G.Adj z b₂ ∧ G.Adj z c₂) := by
  by_contra h; push Not at h
  obtain ⟨x, hx, hzx⟩ : ∃ x ∈ ({a₁, b₁, c₁} : Set V), ¬ G.Adj z x := by_contra fun h1 ↦ by
    push Not at h1; exact h.1 (h1 a₁ (by simp)) (h1 b₁ (by simp)) (h1 c₁ (by simp))
  obtain ⟨y, hy, hzy⟩ : ∃ y ∈ ({a₂, b₂, c₂} : Set V), ¬ G.Adj z y := by_contra fun h2 ↦ by
    push Not at h2; exact h.2 (h2 a₂ (by simp)) (h2 b₂ (by simp)) (h2 c₂ (by simp))
  exact not_adj_of_indepNum_le_two (a := z) (b := x) (c := y) hα
    (fun heq ↦ hz₁ (heq ▸ hx)) (fun heq ↦ hz₂ (heq ▸ hy))
    (hdisj x hx y hy).1 hzx hzy (hdisj x hx y hy).2

private def embeddingOfUpper {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (g : Fin n → V) (hne : ∀ i j : Fin n, i.val < j.val → g i ≠ g j)
    (hupper : ∀ i j : Fin n, i.val < j.val → (G.Adj (g i) (g j) ↔ H.Adj i j)) : H ↪g G where
  toFun := g
  inj' := fun i j hij ↦ by
    rcases lt_trichotomy i.val j.val with h | h | h <;>
      first | exact (hne i j h hij).elim | exact Fin.ext h | exact (hne j i h hij.symm).elim
  map_rel_iff' {i j} := by
    change G.Adj (g i) (g j) ↔ H.Adj i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hupper i j hlt
    · have hij : i = j := Fin.ext heq; subst hij
      exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (H.loopless.irrefl _ h).elim⟩
    · rw [adj_comm, H.adj_comm]; exact hupper j i hgt

private lemma exists_embedding_G3_G4_G5_of_bridge {a₁ b₁ c₁ a₂ b₂ c₂ z : V}
    (ht₁ : G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj a₁ c₁)
    (ht₂ : G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj a₂ c₂)
    (hdisj : ∀ x ∈ ({a₁, b₁, c₁} : Set V), ∀ y ∈ ({a₂, b₂, c₂} : Set V), x ≠ y ∧ ¬ G.Adj x y)
    (hz₁ : z ∉ ({a₁, b₁, c₁} : Set V)) (hz₂ : z ∉ ({a₂, b₂, c₂} : Set V))
    (hza₂ : G.Adj z a₂) (hzb₂ : G.Adj z b₂) (hzc₂ : G.Adj z c₂) (hzc₁ : G.Adj z c₁) :
    Nonempty (graphG3 ↪g G) ∨ Nonempty (graphG4 ↪g G) ∨ Nonempty (graphG5 ↪g G) := by
  classical
  have hcase (x₀ x₁ x₂ : V) (hperm : ({x₀, x₁, x₂} : Set V) = {a₁, b₁, c₁})
      (ht : G.Adj x₀ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₀ x₂) (hz2 : G.Adj z x₂)
      (h01 : (¬ G.Adj z x₀ ∧ ¬ G.Adj z x₁) ∨ (¬ G.Adj z x₀ ∧ G.Adj z x₁) ∨
        (G.Adj z x₀ ∧ G.Adj z x₁)) :
      Nonempty (graphG3 ↪g G) ∨ Nonempty (graphG4 ↪g G) ∨ Nonempty (graphG5 ↪g G) := by
    let g : Fin 7 → V := fun i ↦ match i with
      | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => a₂ | 4 => b₂ | 5 => c₂ | 6 => z
    have hd : ∀ x ∈ ({x₀, x₁, x₂} : Set V), ∀ y ∈ ({a₂, b₂, c₂} : Set V), x ≠ y ∧ ¬ G.Adj x y :=
      fun x hx y hy ↦ hdisj x (hperm ▸ hx) y hy
    have hzx : ∀ x ∈ ({x₀, x₁, x₂} : Set V), x ≠ z := fun x hx heq ↦ hz₁ (hperm ▸ (heq ▸ hx))
    have hne : ∀ i j : Fin 7, i.val < j.val → g i ≠ g j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [g]
      all_goals
        first
        | exact absurd hij (by decide) | exact ht.1.ne | exact ht.2.1.ne
        | exact ht.2.2.ne | exact ht₂.1.ne | exact ht₂.2.1.ne | exact ht₂.2.2.ne
        | (refine (hd _ ?_ _ ?_).1 <;> (simp; done))
        | (refine hzx _ ?_; simp; done)
        | (intro h; exact hz₂ (by simp [h]))
    have check {H : SimpleGraph (Fin 7)}
        (hH : ∀ i j : Fin 7, i.val < j.val →
          (H.Adj i j ↔ ((i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ j.val < 6) ∨
            (2 ≤ i.val ∧ j.val = 6) ∨ (i = 0 ∧ j = 6 ∧ G.Adj z x₀) ∨
            (i = 1 ∧ j = 6 ∧ G.Adj z x₁)))) : H ↪g G :=
      embeddingOfUpper g hne fun i j hij ↦ by
        rw [hH i j hij]
        have hno (x : V) (hx : x ∈ ({x₀, x₁, x₂} : Set V)) (y : V)
            (hy : y ∈ ({a₂, b₂, c₂} : Set V)) : ¬ G.Adj x y := (hd x hx y hy).2
        fin_cases i <;> fin_cases j <;> dsimp [g]
        all_goals
          first
          | exact absurd hij (by decide)
          | exact ⟨fun _ ↦ by simp, fun _ ↦ ht.1⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ ht.2.2⟩
          | exact ⟨fun _ ↦ by simp, fun _ ↦ ht.2.1⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ ht₂.1⟩
          | exact ⟨fun _ ↦ by simp, fun _ ↦ ht₂.2.2⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ ht₂.2.1⟩
          | exact ⟨fun _ ↦ by simp, fun _ ↦ hz2.symm⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ hza₂.symm⟩
          | exact ⟨fun _ ↦ by simp, fun _ ↦ hzb₂.symm⟩
          | exact ⟨fun _ ↦ by simp, fun _ ↦ hzc₂.symm⟩
          | (simp [adj_comm]; done)
          | exact ⟨fun h ↦ (hno _ (by simp) _ (by simp) h).elim, by simp⟩
    rcases h01 with ⟨hn0, hn1⟩ | ⟨hn0, ha1⟩ | ⟨ha0, ha1⟩
    · refine .inl ⟨check fun i j hij ↦ ?_⟩
      simp only [hn0, hn1, and_false, or_false]; revert i j hij; decide
    · refine .inr <| .inl ⟨check fun i j hij ↦ ?_⟩
      simp only [hn0, ha1, and_false, and_true]; revert i j hij; decide
    · refine .inr <| .inr ⟨check fun i j hij ↦ ?_⟩
      simp only [ha0, ha1, and_true]; revert i j hij; decide
  by_cases ha : G.Adj z a₁ <;> by_cases hb : G.Adj z b₁
  · exact hcase a₁ b₁ c₁ rfl ht₁ hzc₁ (.inr <| .inr ⟨ha, hb⟩)
  · exact hcase b₁ a₁ c₁ (by ext; simp; tauto) ⟨ht₁.1.symm, ht₁.2.2, ht₁.2.1⟩ hzc₁
      (.inr <| .inl ⟨hb, ha⟩)
  · exact hcase a₁ b₁ c₁ rfl ht₁ hzc₁ (.inr <| .inl ⟨ha, hb⟩)
  · exact hcase a₁ b₁ c₁ rfl ht₁ hzc₁ (.inl ⟨ha, hb⟩)

private lemma exists_embedding_G3_G4_G5_of_walk [Finite V] (hα : G.indepNum ≤ 2) :
    ∀ k : ℕ, ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : V},
      G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj a₁ c₁ → G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj a₂ c₂ →
      (∀ x ∈ ({a₁, b₁, c₁} : Set V), ∀ y ∈ ({a₂, b₂, c₂} : Set V), x ≠ y ∧ ¬ G.Adj x y) →
      ∀ (p : G.Walk c₁ a₂), p.length = k →
      Nonempty (graphG3 ↪g G) ∨ Nonempty (graphG4 ↪g G) ∨ Nonempty (graphG5 ↪g G) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a₁ b₁ c₁ a₂ b₂ c₂ ht₁ ht₂ hdisj p hlen
    have hdisj_sym :
        ∀ x ∈ ({a₂, b₂, c₂} : Set V), ∀ y ∈ ({a₁, b₁, c₁} : Set V), x ≠ y ∧ ¬ G.Adj x y :=
      fun x hx y hy ↦ ⟨(hdisj y hy x hx).1.symm, fun h ↦ (hdisj y hy x hx).2 h.symm⟩
    have hc₁a₂ := hdisj c₁ (by simp) a₂ (by simp)
    cases p with
    | nil => exact (hc₁a₂.1 rfl).elim
    | @cons _ z _ hcz q => cases q with
      | nil => exact (hc₁a₂.2 hcz).elim
      | @cons _ w _ hzw r =>
        by_cases hz₁ : z ∈ ({a₁, b₁, c₁} : Set V)
        · have hsub : (Walk.cons hzw r).length < k := by simp [← hlen]
          rcases hz₁ with rfl | rfl | rfl
          · exact ih _ hsub ⟨ht₁.2.1, ht₁.2.2.symm, ht₁.1.symm⟩ ht₂
              (fun x hx y hy ↦ hdisj x (by rcases hx with rfl | rfl | rfl <;> simp) y hy)
              (Walk.cons hzw r) rfl
          · exact ih _ hsub ⟨ht₁.2.2, ht₁.2.1.symm, ht₁.1⟩ ht₂
              (fun x hx y hy ↦ hdisj x (by rcases hx with rfl | rfl | rfl <;> simp) y hy)
              (Walk.cons hzw r) rfl
          · exact ih _ hsub ht₁ ht₂ hdisj (Walk.cons hzw r) rfl
        · have hz₂ : z ∉ ({a₂, b₂, c₂} : Set V) := fun hm ↦ (hdisj c₁ (by simp) z hm).2 hcz
          rcases adj_all_of_not_adj_triangle hα hdisj hz₁ hz₂ with
              ⟨hza₁, hzb₁, hzc₁⟩ | ⟨hza₂, hzb₂, hzc₂⟩
          · by_cases hza_any : ∃ y ∈ ({a₂, b₂, c₂} : Set V), G.Adj z y
            · obtain ⟨y, hy, hzy⟩ := hza_any; rcases hy with rfl | rfl | rfl
              · exact exists_embedding_G3_G4_G5_of_bridge ⟨ht₂.2.1, ht₂.2.2.symm, ht₂.1.symm⟩ ht₁
                  (fun x hx y hy ↦ hdisj_sym x (by rcases hx with rfl | rfl | rfl <;> simp) y hy)
                  (fun h ↦ hz₂ (by rcases h with rfl | rfl | rfl <;> simp)) hz₁ hza₁ hzb₁ hzc₁ hzy
              · exact exists_embedding_G3_G4_G5_of_bridge ⟨ht₂.2.2, ht₂.2.1.symm, ht₂.1⟩ ht₁
                  (fun x hx y hy ↦ hdisj_sym x (by rcases hx with rfl | rfl | rfl <;> simp) y hy)
                  (fun h ↦ hz₂ (by rcases h with rfl | rfl | rfl <;> simp)) hz₁ hza₁ hzb₁ hzc₁ hzy
              · exact exists_embedding_G3_G4_G5_of_bridge ht₂ ht₁ hdisj_sym hz₂ hz₁
                  hza₁ hzb₁ hzc₁ hzy
            · push Not at hza_any
              refine ih _ (by simp [← hlen]) ⟨ht₁.1, hzb₁.symm, hza₁.symm⟩ ht₂ ?_
                (Walk.cons hzw r) rfl
              intro x hx y hy
              rcases hx with rfl | rfl | rfl
              · exact hdisj x (by simp) y hy
              · exact hdisj x (by simp) y hy
              · exact ⟨fun h ↦ hz₂ (h ▸ hy), hza_any y hy⟩
          · exact exists_embedding_G3_G4_G5_of_bridge ht₁ ht₂ hdisj hz₁ hz₂
              hza₂ hzb₂ hzc₂ hcz.symm

private lemma triangle_walk_isCycle {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle :=
  ⟨⟨by simp [hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm], by simp⟩,
    by simp [hbc.ne, hca.ne, hab.ne.symm]⟩

private lemma hasNonAdjacentOddCycles_of_embedding_fin7 {H : SimpleGraph (Fin 7)}
    (f : H ↪g G) (ht₁ : H.Adj 0 1 ∧ H.Adj 1 2 ∧ H.Adj 0 2)
    (ht₂ : H.Adj 3 4 ∧ H.Adj 4 5 ∧ H.Adj 3 5)
    (hdisj : ∀ i : Fin 7, i.val < 3 → ∀ j : Fin 7, 3 ≤ j.val → j.val < 6 → ¬ H.Adj i j) :
    HasNonAdjacentOddCycles G := by
  have h01 := f.map_rel_iff.mpr ht₁.1; have h12 := f.map_rel_iff.mpr ht₁.2.1
  have h20 := (f.map_rel_iff.mpr ht₁.2.2).symm
  have h34 := f.map_rel_iff.mpr ht₂.1; have h45 := f.map_rel_iff.mpr ht₂.2.1
  have h53 := (f.map_rel_iff.mpr ht₂.2.2).symm
  refine ⟨f 0, Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)),
          f 3, Walk.cons h34 (Walk.cons h45 (Walk.cons h53 Walk.nil)),
          triangle_walk_isCycle h01 h12 h20, ⟨1, rfl⟩,
          triangle_walk_isCycle h34 h45 h53, ⟨1, rfl⟩, ?_⟩
  rintro ⟨v, hv, w, hw, rfl | hadj⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hv hw
    rcases hv with h1 | h1 | h1 | h1 <;> rcases hw with h2 | h2 | h2 | h2
    all_goals exact absurd (f.injective (h1.symm.trans h2)) (by decide)
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hv hw
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
    all_goals exact hdisj _ (by decide) _ (by decide) (by decide) (f.map_rel_iff.mp hadj)

/-- A finite connected simple graph `G` with `α(G) ≤ 2` contains two non-adjacent odd cycles if
and only if it contains an induced subgraph isomorphic to `\mathbb{G}_3`, `\mathbb{G}_4`, or
`\mathbb{G}_5`. -/
theorem hasNonAdjacentOddCycles_iff_exists_embedding_G3_G4_G5 [Finite V]
    (hconn : G.Connected) (hα : G.indepNum ≤ 2) :
    HasNonAdjacentOddCycles G ↔
      Nonempty (graphG3 ↪g G) ∨ Nonempty (graphG4 ↪g G) ∨ Nonempty (graphG5 ↪g G) := by
  constructor
  · intro hnc
    obtain ⟨a₁, b₁, c₁, a₂, b₂, c₂, hab₁, hbc₁, hac₁, hab₂, hbc₂, hac₂, hdisj⟩ :=
      exists_nonAdjacent_triangles_of_indepNum_le_two hα hnc
    obtain ⟨p⟩ := hconn c₁ a₂
    exact exists_embedding_G3_G4_G5_of_walk hα p.length
      ⟨hab₁, hbc₁, hac₁⟩ ⟨hab₂, hbc₂, hac₂⟩ hdisj p rfl
  · rintro (h | h | h)
    · obtain ⟨f⟩ := h
      exact hasNonAdjacentOddCycles_of_embedding_fin7 f (by decide) (by decide) (by decide)
    · obtain ⟨f⟩ := h
      exact hasNonAdjacentOddCycles_of_embedding_fin7 f (by decide) (by decide) (by decide)
    · obtain ⟨f⟩ := h
      exact hasNonAdjacentOddCycles_of_embedding_fin7 f (by decide) (by decide) (by decide)

end NonAdjacentOddCycles

end Papers.arxiv_2112_04844
