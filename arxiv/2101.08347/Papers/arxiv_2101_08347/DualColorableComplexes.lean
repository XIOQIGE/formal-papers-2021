module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.PlanarComplexes

import Mathlib.Tactic.IntervalCases

/-!
# Generalized Tilings with Height Functions: Planar 2-Dual-Colorable Complexes

Formalizes the general planar 2-dual-colorable length-`k` cycle complex and Thurston's
2-coloring orientation from Section 4.1 of Olivier Bodini and Matthieu Latapy,
*"Generalized Tilings with Height Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1,
2003), `potential1.tex:803-847`:

- `DualColoredCycle`: elementary undirected cycles with ambient counterclockwise order and
  black/white coloring.
- `TwoColorableCellComplex`: `k`-regular (`3 ≤ k`) planar 2-dual-colorable cell complexes
  (`inter_edges_subsingleton`, `edge_card_le_two`, `two_colorable`,
  `planar_orientation_compatible`).
- `TwoColorableCellComplex.thurstonDigraph`, `TwoColorableCellComplex.toPolycell`,
  `TwoColorableCellComplex.toPolycell_isKRegular`,
  `TwoColorableCellComplex.card_toPolycell_tile_eq_two_and_uniqueTileEdge`.
- `dominoDualCycle`, `dominoCellComplex`, `dominoCellComplex_thurstonEdges_eq`: instantiation on
  arbitrary finite domino square sets `S : Finset (ℤ × ℤ)`.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-- An elementary undirected cycle in a planar 2-dual-colorable cell complex, carrying its
ambient counterclockwise cyclic vertex order `verts` and black/white coloring `isBlack`
(`potential1.tex:805-844`). -/
@[ext]
structure DualColoredCycle (V : Type*) where
  /-- Vertices of the cycle in ambient counterclockwise cyclic order. -/
  verts : List V
  /-- The cycle is nonempty. -/
  nonempty : verts ≠ []
  /-- The cycle is elementary (no repeated vertices). -/
  nodup : verts.Nodup
  /-- `true` for a black face (counterclockwise orientation), `false` for a white face (clockwise
  orientation in Thurston's convention). -/
  isBlack : Bool

namespace DualColoredCycle

variable {V : Type*}

/-- Length of the cycle. -/
abbrev length (c : DualColoredCycle V) : ℕ := c.verts.length

/-- Directed arcs of `c` in its ambient counterclockwise traversal. -/
def ambientArcList (c : DualColoredCycle V) : List (V × V) :=
  List.ofFn fun i : Fin c.verts.length ↦
    (c.verts[i],
      c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr c.nonempty)))

/-- Finite set of ambient counterclockwise arcs of `c`. -/
def ambientArcs [DecidableEq V] (c : DualColoredCycle V) : Finset (V × V) :=
  c.ambientArcList.toFinset

/-- Finite set of undirected edges `s(u, v) : Sym2 V` of `c`. -/
def undirectedEdges [DecidableEq V] (c : DualColoredCycle V) : Finset (Sym2 V) :=
  c.ambientArcs.image fun e ↦ s(e.1, e.2)

/-- Definitional unfolding of `c.undirectedEdges`. -/
lemma undirectedEdges_def [DecidableEq V] (c : DualColoredCycle V) :
    c.undirectedEdges = c.ambientArcs.image fun e ↦ s(e.1, e.2) := by rfl

/-- Directed arcs of `c` under Thurston's 2-coloring convention: black cells keep the ambient
counterclockwise direction, while white cells reverse every arc (`potential1.tex:836-842`). -/
def thurstonArcs [DecidableEq V] (c : DualColoredCycle V) : Finset (V × V) :=
  if c.isBlack then c.ambientArcs else c.ambientArcs.image Prod.swap

/-- Membership in `c.ambientArcs`. -/
lemma mem_ambientArcs_iff [DecidableEq V] (c : DualColoredCycle V) {e : V × V} :
    e ∈ c.ambientArcs ↔ ∃ i : Fin c.verts.length,
      e = (c.verts[i],
        c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr c.nonempty))) :=
  by
  simp only [ambientArcs, List.mem_toFinset, ambientArcList, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Membership in `c.thurstonArcs`. -/
lemma mem_thurstonArcs_iff [DecidableEq V] (c : DualColoredCycle V) {u v : V} :
    (u, v) ∈ c.thurstonArcs ↔
      (if c.isBlack then (u, v) else (v, u)) ∈ c.ambientArcs := by
  by_cases hb : c.isBlack <;> simp [thurstonArcs, hb, mem_image]

/-- Every edge of `c.thurstonArcs` projects to an undirected edge in `c.undirectedEdges`. -/
lemma sym2_mem_undirectedEdges_of_mem_thurstonArcs [DecidableEq V] (c : DualColoredCycle V)
    {u v : V} (h : (u, v) ∈ c.thurstonArcs) : s(u, v) ∈ c.undirectedEdges := by
  rw [mem_thurstonArcs_iff] at h
  rw [undirectedEdges, mem_image]
  by_cases hb : c.isBlack
  · simp only [hb, ↓reduceIte] at h
    exact ⟨(u, v), h, rfl⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(v, u), h, Sym2.eq_swap⟩

/-- In a cycle of length `≥ 3`, `c.ambientArcs` contains no opposite pair `(u, v)` and `(v, u)`. -/
lemma not_reverse_mem_ambientArcs [DecidableEq V] (c : DualColoredCycle V)
    (hk : 3 ≤ c.verts.length) {u v : V} (huv : (u, v) ∈ c.ambientArcs) :
    (v, u) ∉ c.ambientArcs := by
  intro hvu
  obtain ⟨i, hi⟩ := c.mem_ambientArcs_iff.mp huv
  obtain ⟨j, hj⟩ := c.mem_ambientArcs_iff.mp hvu
  have h1 : c.verts[i] =
      c.verts[(j.1 + 1) % c.verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr c.nonempty)) :=
    (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hj)
  have h2 : c.verts[j] =
      c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr c.nonempty)) :=
    (congrArg Prod.fst hj).symm.trans (congrArg Prod.snd hi)
  have hi_eq := (List.Nodup.getElem_inj_iff c.nodup).mp h1
  have hj_eq := (List.Nodup.getElem_inj_iff c.nodup).mp h2
  have hmod : i.1 = ((i.1 + 1) % c.verts.length + 1) % c.verts.length := by
    rw [← hj_eq, hi_eq]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + 1 + 1 = i.1 + 2 by omega] at hmod
  by_cases hlt : i.1 + 2 < c.verts.length
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hi_lt : i.1 < c.verts.length := i.2
    rw [show i.1 + 2 = (i.1 + 2 - c.verts.length) + c.verts.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
    omega

end DualColoredCycle

/-- Decidable equality on `DualColoredCycle V`. -/
scoped instance instDecidableEqDualColoredCycle {V : Type*} [DecidableEq V] :
    DecidableEq (DualColoredCycle V) := fun c₁ c₂ ↦
  decidable_of_iff (c₁.verts = c₂.verts ∧ c₁.isBlack = c₂.isBlack)
    ⟨fun ⟨h1, h2⟩ ↦ DualColoredCycle.ext h1 h2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- A planar 2-dual-colorable length-`k` cycle complex (`potential1.tex:805-844`): elementary
`k`-cycles (`k ≥ 3`), any two sharing at most one undirected edge, every undirected edge shared by
at most two cells, proper 2-coloring of adjacent cells, and planar ambient orientation consistency
(adjacent faces traverse shared edges oppositely in the ambient counterclockwise plane). -/
structure TwoColorableCellComplex (V : Type*) [DecidableEq V] (k : ℕ) where
  /-- Every cell has length `k ≥ 3`. -/
  three_le_k : 3 ≤ k
  /-- Finite set of 2-colored elementary cycles. -/
  cells : Finset (DualColoredCycle V)
  /-- Every cell has length `k`. -/
  length_eq : ∀ c ∈ cells, c.verts.length = k
  /-- Any two distinct cells share at most one undirected edge (`potential1.tex:807-809`). -/
  inter_edges_subsingleton : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ →
    (c₁.undirectedEdges ∩ c₂.undirectedEdges).card ≤ 1
  /-- Each undirected edge belongs to at most two cells (`potential1.tex:813-815`). -/
  edge_card_le_two : ∀ e : Sym2 V, (cells.filter fun c ↦ e ∈ c.undirectedEdges).card ≤ 2
  /-- Adjacent distinct cells have opposite colors (`potential1.tex:816-819`). -/
  two_colorable : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ →
    ∀ e ∈ c₁.undirectedEdges, e ∈ c₂.undirectedEdges → c₁.isBlack ≠ c₂.isBlack
  /-- Planar ambient orientation consistency: distinct faces cannot traverse a shared edge in the
  same ambient counterclockwise direction. -/
  planar_orientation_compatible : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ →
    ∀ u v : V, (u, v) ∈ c₁.ambientArcs → (u, v) ∈ c₂.ambientArcs → False

namespace TwoColorableCellComplex

private lemma reverse_arc_iff {V : Type*} (L : List V) (hn : 0 < L.length) (u v : V) :
    (∃ i : Fin L.reverse.length,
      (u, v) = (L.reverse[i],
        L.reverse[(i.1 + 1) % L.reverse.length]'(Nat.mod_lt _ (by simp [hn])))) ↔
    (∃ j : Fin L.length,
      (v, u) = (L[j], L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hn))) := by
  have hlen : L.reverse.length = L.length := List.length_reverse
  constructor
  · rintro ⟨⟨i, hi⟩, heq⟩
    have hi' : i < L.length := hlen ▸ hi
    let j : ℕ := L.length - 1 - (i + 1) % L.length
    have hjlt : j < L.length := by omega
    have hjmod : (j + 1) % L.length = L.length - 1 - i := by
      dsimp [j]
      by_cases hlast : i + 1 = L.length
      · have hm : (i + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        rw [hm, Nat.sub_zero, Nat.sub_add_cancel hn, Nat.mod_self]; omega
      · have hlt : i + 1 < L.length := by omega
        rw [Nat.mod_eq_of_lt hlt, show L.length - 1 - (i + 1) + 1 = L.length - 1 - i by omega,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨j, hjlt⟩, Prod.ext ?_ ?_⟩
    · have h2 := congrArg Prod.snd heq
      dsimp only at h2
      rw [List.getElem_reverse] at h2
      refine h2.trans ?_
      simp only [Fin.getElem_fin]; congr 1; simp only [j, hlen]
    · have h1 := congrArg Prod.fst heq
      dsimp only at h1
      simp only [Fin.getElem_fin, List.getElem_reverse] at h1 ⊢
      refine h1.trans ?_
      congr 1; exact hjmod.symm
  · rintro ⟨⟨j, hj⟩, heq⟩
    let i : ℕ := L.length - 1 - (j + 1) % L.length
    have hilt : i < L.reverse.length := by rw [hlen]; omega
    have himod : (i + 1) % L.reverse.length = L.length - 1 - j := by
      have h1 : (i + 1) % L.reverse.length = (i + 1) % L.length := by rw [hlen]
      rw [h1]
      dsimp [i]
      by_cases hlast : j + 1 = L.length
      · have hm : (j + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        rw [hm, Nat.sub_zero, Nat.sub_add_cancel hn, Nat.mod_self]; omega
      · have hlt : j + 1 < L.length := by omega
        rw [Nat.mod_eq_of_lt hlt, show L.length - 1 - (j + 1) + 1 = L.length - 1 - j by omega,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨i, hilt⟩, Prod.ext ?_ ?_⟩
    · have h2 := congrArg Prod.snd heq
      dsimp only at h2
      simp only [Fin.getElem_fin, List.getElem_reverse] at h2 ⊢
      refine h2.trans ?_
      congr 1; dsimp only [i]; have hlt := Nat.mod_lt (j + 1) hn; omega
    · have h1 := congrArg Prod.fst heq
      dsimp only at h1
      simp only [Fin.getElem_fin, List.getElem_reverse] at h1 ⊢
      refine h1.trans ?_
      congr 1; rw [himod]; omega

private lemma exists_fin_arc_congr {V : Type*} {L₁ L₂ : List V} (h : L₁ = L₂)
    (hn₁ : 0 < L₁.length) (hn₂ : 0 < L₂.length) (e : V × V) :
    (∃ i : Fin L₁.length,
      e = (L₁[i], L₁[(i.1 + 1) % L₁.length]'(Nat.mod_lt _ hn₁))) ↔
    (∃ i : Fin L₂.length,
      e = (L₂[i], L₂[(i.1 + 1) % L₂.length]'(Nat.mod_lt _ hn₂))) := by
  subst h; rfl

private lemma thurstonVerts_nodup {V : Type*} (c : DualColoredCycle V) :
    (if c.isBlack then c.verts else c.verts.reverse).Nodup := by
  by_cases hb : c.isBlack <;> simp [hb, List.nodup_reverse, c.nodup]

private lemma thurstonVerts_nonempty {V : Type*} (c : DualColoredCycle V) :
    (if c.isBlack then c.verts else c.verts.reverse) ≠ [] := by
  by_cases hb : c.isBlack <;> simp [hb, c.nonempty]

variable {V : Type*} [DecidableEq V] {k : ℕ} (X : TwoColorableCellComplex V k)

/-- Thurston's directed graph orientation on `X`: black faces orient edges counterclockwise and
white faces orient edges clockwise (`potential1.tex:836-842`). -/
def thurstonDigraph : Digraph V where
  Adj u v := ∃ c ∈ X.cells, (u, v) ∈ c.thurstonArcs

/-- Adjacency in `X.thurstonDigraph`. -/
@[simp] lemma thurstonDigraph_adj (u v : V) :
    X.thurstonDigraph.Adj u v ↔ ∃ c ∈ X.cells, (u, v) ∈ c.thurstonArcs := by rfl

/-- Thurston's orientation defines an oriented (asymmetric, loopless) digraph. -/
theorem thurstonDigraph_isOriented : X.thurstonDigraph.IsOriented := by
  intro u v huv hvu
  obtain ⟨c₁, hc₁, h1⟩ := (X.thurstonDigraph_adj u v).mp huv
  obtain ⟨c₂, hc₂, h2⟩ := (X.thurstonDigraph_adj v u).mp hvu
  by_cases heq : c₁ = c₂
  · subst heq
    have hk : 3 ≤ c₁.verts.length := (X.length_eq c₁ hc₁).symm ▸ X.three_le_k
    rw [DualColoredCycle.mem_thurstonArcs_iff] at h1 h2
    by_cases hb : c₁.isBlack <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h1 h2
    · exact c₁.not_reverse_mem_ambientArcs hk h1 h2
    · exact c₁.not_reverse_mem_ambientArcs hk h2 h1
  · have hcol := X.two_colorable c₁ hc₁ c₂ hc₂ heq s(u, v)
      (c₁.sym2_mem_undirectedEdges_of_mem_thurstonArcs h1)
      (by rw [Sym2.eq_swap]; exact c₂.sym2_mem_undirectedEdges_of_mem_thurstonArcs h2)
    rw [DualColoredCycle.mem_thurstonArcs_iff] at h1 h2
    cases hb1 : c₁.isBlack <;> cases hb2 : c₂.isBlack
    · rw [hb1, hb2] at hcol; exact absurd rfl hcol
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact X.planar_orientation_compatible c₁ hc₁ c₂ hc₂ heq v u h1 h2
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact X.planar_orientation_compatible c₁ hc₁ c₂ hc₂ heq u v h1 h2
    · rw [hb1, hb2] at hcol; exact absurd rfl hcol

/-- Lift a 2-colored cycle `c ∈ X.cells` to a `DirectedCircuit X.thurstonDigraph`. -/
def thurstonCell {c : DualColoredCycle V} (hc : c ∈ X.cells) :
    DirectedCircuit X.thurstonDigraph where
  verts := if c.isBlack then c.verts else c.verts.reverse
  nonempty := thurstonVerts_nonempty c
  nodup := thurstonVerts_nodup c
  adj_next := by
    intro ⟨i, hi⟩
    rw [X.thurstonDigraph_adj]
    refine ⟨c, hc, ?_⟩
    rw [DualColoredCycle.mem_thurstonArcs_iff]
    by_cases hb : c.isBlack
    · simp only [hb, ↓reduceIte] at hi ⊢
      exact c.mem_ambientArcs_iff.mpr ⟨⟨i, hi⟩, rfl⟩
    · have hb' : c.isBlack = false := Bool.eq_false_iff.mpr hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hi ⊢
      rw [c.mem_ambientArcs_iff]
      exact (reverse_arc_iff c.verts (List.length_pos_iff.mpr c.nonempty) _ _).mp ⟨⟨i, hi⟩, rfl⟩

/-- The directed edges of `X.thurstonCell hc` equal `c.thurstonArcs`. -/
lemma thurstonCell_edges {c : DualColoredCycle V} (hc : c ∈ X.cells) :
    (X.thurstonCell hc).edges = c.thurstonArcs := by
  ext ⟨u, v⟩
  rw [DirectedCircuit.mem_edges_iff, DualColoredCycle.mem_thurstonArcs_iff]
  have hpos : 0 < c.verts.length := List.length_pos_iff.mpr c.nonempty
  by_cases hb : c.isBlack
  · simp only [hb, ↓reduceIte]
    have hverts : (X.thurstonCell hc).verts = c.verts := by simp [thurstonCell, hb]
    exact (exists_fin_arc_congr hverts (X.thurstonCell hc).length_pos hpos (u, v)).trans
      c.mem_ambientArcs_iff.symm
  · have hb' : c.isBlack = false := Bool.eq_false_iff.mpr hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    have hverts : (X.thurstonCell hc).verts = c.verts.reverse := by simp [thurstonCell, hb']
    have hposR : 0 < c.verts.reverse.length := by simpa using hpos
    exact (exists_fin_arc_congr hverts (X.thurstonCell hc).length_pos hposR (u, v)).trans
      ((reverse_arc_iff c.verts hpos u v).trans c.mem_ambientArcs_iff.symm)

private lemma thurstonCell_inj :
    ∀ {c₁ : DualColoredCycle V} (hc₁ : c₁ ∈ X.cells)
      {c₂ : DualColoredCycle V} (hc₂ : c₂ ∈ X.cells),
      X.thurstonCell hc₁ = X.thurstonCell hc₂ → c₁ = c₂ := by
  intro c₁ hc₁ c₂ hc₂ h
  have hlen1 := X.length_eq c₁ hc₁
  have hk := X.three_le_k
  have he : (X.thurstonCell hc₁).edges = (X.thurstonCell hc₂).edges :=
    congrArg DirectedCircuit.edges h
  rw [X.thurstonCell_edges hc₁, X.thurstonCell_edges hc₂] at he
  by_contra hne
  have hsub : c₁.undirectedEdges ⊆ c₁.undirectedEdges ∩ c₂.undirectedEdges := by
    intro s hs
    refine mem_inter.mpr ⟨hs, ?_⟩
    rw [DualColoredCycle.undirectedEdges, mem_image] at hs
    obtain ⟨⟨a, b⟩, heA, rfl⟩ := hs
    by_cases hb : c₁.isBlack
    · have heT : (a, b) ∈ c₁.thurstonArcs := by
        rw [DualColoredCycle.mem_thurstonArcs_iff]; simp [hb, heA]
      rw [he] at heT
      exact c₂.sym2_mem_undirectedEdges_of_mem_thurstonArcs heT
    · have heT : (b, a) ∈ c₁.thurstonArcs := by
        rw [DualColoredCycle.mem_thurstonArcs_iff]; simp [hb, heA]
      rw [he] at heT
      simpa [Sym2.eq_swap] using c₂.sym2_mem_undirectedEdges_of_mem_thurstonArcs heT
  have hcard : k ≤ (c₁.undirectedEdges ∩ c₂.undirectedEdges).card := by
    have h1 : (X.thurstonCell hc₁).edges.card = k := by
      rw [(X.thurstonCell hc₁).card_edges, DirectedCircuit.length_def]
      dsimp only [thurstonCell]; split_ifs <;> simp [hlen1]
    have h2 : c₁.ambientArcs.card = k := by
      have hcard := h1
      rw [X.thurstonCell_edges hc₁] at hcard
      by_cases hb : c₁.isBlack
      · simp only [DualColoredCycle.thurstonArcs, hb, ↓reduceIte] at hcard
        exact hcard
      · simp only [DualColoredCycle.thurstonArcs, hb, Bool.false_eq_true, ↓reduceIte,
          Finset.card_image_of_injective _ Prod.swap_injective] at hcard
        exact hcard
    have hinj : Set.InjOn (fun e : V × V ↦ s(e.1, e.2)) c₁.ambientArcs := by
      rintro ⟨a, b⟩ hab ⟨a', b'⟩ ha'b' heqs
      rcases Sym2.eq_iff.mp heqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (c₁.not_reverse_mem_ambientArcs (hlen1 ▸ hk) hab ha'b')
    have hu : c₁.undirectedEdges.card = k := by
      rw [DualColoredCycle.undirectedEdges, Finset.card_image_of_injOn hinj, h2]
    exact hu ▸ Finset.card_le_card hsub
  have := X.inter_edges_subsingleton c₁ hc₁ c₂ hc₂ hne
  omega

/-- The polycell generated by `X : TwoColorableCellComplex V k`, with natural boundary consisting
of edges lying in only one cell (`potential1.tex:831-844`). -/
def toPolycell : Polycell X.thurstonDigraph :=
  let C : Finset (DirectedCircuit X.thurstonDigraph) :=
    X.cells.attach.image fun c ↦ X.thurstonCell c.2
  { cells := C
    boundary := (C.biUnion DirectedCircuit.edges).filter
      fun e ↦ (C.filter fun d ↦ e ∈ d.edges).card = 1
    boundary_sub := Finset.filter_subset _ (C.biUnion DirectedCircuit.edges) }

/-- Definitional unfolding of `X.toPolycell.cells`. -/
lemma toPolycell_cells :
    X.toPolycell.cells = X.cells.attach.image fun c ↦ X.thurstonCell c.2 := by rfl

/-- Definitional unfolding of `X.toPolycell.boundary`. -/
lemma toPolycell_boundary :
    X.toPolycell.boundary =
      X.toPolycell.edges.filter fun e ↦ (X.toPolycell.tile e).card = 1 := by
  rw [Polycell.edges_def]; simp_rw [Polycell.tile_def]; rfl

/-- Every polycell of a 2-dual-colorable length-`k` complex is `k`-regular. -/
theorem toPolycell_isKRegular : X.toPolycell.IsKRegular k := by
  rw [Polycell.isKRegular_def]
  intro d hd
  dsimp only [toPolycell] at hd
  rw [mem_image] at hd
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := hd
  rw [DirectedCircuit.length_def]
  dsimp only [thurstonCell]
  split_ifs <;> simp [X.length_eq c hc]

/-- Every interior edge of `X.toPolycell` belongs to a biface tile of cardinality `2` and satisfies
`UniqueTileEdge` (`potential1.tex:807-809, 831-835`). -/
theorem card_toPolycell_tile_eq_two_and_uniqueTileEdge :
    (∀ e ∈ X.toPolycell.interiorEdges, (X.toPolycell.tile e).card = 2) ∧
      X.toPolycell.UniqueTileEdge := by
  have hcells_eq : ∀ {e : V × V} {c : DualColoredCycle V} (hc : c ∈ X.cells),
      e ∈ (X.thurstonCell hc).edges → s(e.1, e.2) ∈ c.undirectedEdges := by
    intro e c hc h
    rw [X.thurstonCell_edges hc] at h
    exact c.sym2_mem_undirectedEdges_of_mem_thurstonArcs h
  have htile_le : ∀ e : V × V, (X.toPolycell.tile e).card ≤ 2 := by
    intro e
    have hmap : X.toPolycell.tile e ⊆
        ((X.cells.filter fun c ↦ s(e.1, e.2) ∈ c.undirectedEdges).attach.image
          fun c ↦ X.thurstonCell (Finset.mem_filter.mp c.2).1) := by
      intro d hd
      obtain ⟨hdP, hed⟩ := (X.toPolycell.mem_tile_iff).mp hd
      dsimp only [toPolycell] at hdP
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp hdP
      have hmem : c ∈ X.cells.filter fun c ↦ s(e.1, e.2) ∈ c.undirectedEdges :=
        mem_filter.mpr ⟨hc, hcells_eq hc hed⟩
      exact mem_image.mpr ⟨⟨c, hmem⟩, mem_attach _ _, rfl⟩
    calc (X.toPolycell.tile e).card
        ≤ ((X.cells.filter fun c ↦ s(e.1, e.2) ∈ c.undirectedEdges).attach.image
            fun c ↦ X.thurstonCell (Finset.mem_filter.mp c.2).1).card := Finset.card_le_card hmap
      _ ≤ (X.cells.filter fun c ↦ s(e.1, e.2) ∈ c.undirectedEdges).attach.card :=
        Finset.card_image_le
      _ = (X.cells.filter fun c ↦ s(e.1, e.2) ∈ c.undirectedEdges).card := Finset.card_attach
      _ ≤ 2 := X.edge_card_le_two s(e.1, e.2)
  have htwo : ∀ e ∈ X.toPolycell.interiorEdges, (X.toPolycell.tile e).card = 2 := by
    intro e he
    obtain ⟨heP, he_nb⟩ := (X.toPolycell.mem_interiorEdges_iff).mp he
    have hpos := Finset.card_pos.mpr (X.toPolycell.tile_nonempty_of_mem_edges heP)
    have hne1 : (X.toPolycell.tile e).card ≠ 1 := fun h1 ↦ he_nb (by
      rw [Polycell.edges_def] at heP
      rw [Polycell.tile_def] at h1
      dsimp only [toPolycell] at heP h1 ⊢
      exact mem_filter.mpr ⟨heP, h1⟩)
    have hle2 := htile_le e
    omega
  refine ⟨htwo, ?_⟩
  rw [Polycell.uniqueTileEdge_def]
  intro e he e' he' hcommon
  have h2 := htwo e he
  obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (X.toPolycell.tile e).card)
  have he'1 := hcommon d₁ hd₁
  have he'2 := hcommon d₂ hd₂
  obtain ⟨hd₁P, he1⟩ := (X.toPolycell.mem_tile_iff).mp hd₁
  obtain ⟨hd₂P, he2⟩ := (X.toPolycell.mem_tile_iff).mp hd₂
  dsimp only [toPolycell] at hd₁P hd₂P
  obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := mem_image.mp hd₁P
  obtain ⟨⟨c₂, hc₂⟩, _, rfl⟩ := mem_image.mp hd₂P
  have hcne : c₁ ≠ c₂ := fun h ↦ hdne (by subst h; rfl)
  have hs_e : s(e.1, e.2) ∈ c₁.undirectedEdges ∩ c₂.undirectedEdges :=
    mem_inter.mpr ⟨hcells_eq hc₁ he1, hcells_eq hc₂ he2⟩
  have hs_e' : s(e'.1, e'.2) ∈ c₁.undirectedEdges ∩ c₂.undirectedEdges :=
    mem_inter.mpr ⟨hcells_eq hc₁ he'1, hcells_eq hc₂ he'2⟩
  have hle1 := X.inter_edges_subsingleton c₁ hc₁ c₂ hc₂ hcne
  have hs_eq : s(e'.1, e'.2) = s(e.1, e.2) := by
    by_contra hne_s
    have h2' := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hs_e',
      Finset.singleton_subset_iff.mpr hs_e⟩)
    rw [Finset.card_pair hne_s] at h2'; omega
  rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · exact Prod.ext h1 h2'
  · exfalso
    have he_arc : X.thurstonDigraph.Adj e.1 e.2 :=
      X.toPolycell.adj_of_mem_edges ((X.toPolycell.mem_interiorEdges_iff).mp he).1
    have he'_arc : X.thurstonDigraph.Adj e'.1 e'.2 := X.toPolycell.adj_of_mem_edges he'
    rw [h1, h2'] at he'_arc
    exact X.thurstonDigraph_isOriented he_arc he'_arc

end TwoColorableCellComplex

/-- Explicit `DualColoredCycle` of a unit square `(i, j)` in `ℤ × ℤ` (`potential1.tex:831-844`). -/
def dominoDualCycle (i j : ℤ) : DualColoredCycle (ℤ × ℤ) where
  verts := [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
  nonempty := by simp
  nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, not_false_eq_true, List.nodup_nil, and_true]
    repeat' constructor <;> omega
  isBlack := decide ((i + j) % 2 = 0)

private lemma dominoDualCycle_ambientArcs (i j : ℤ) :
    (dominoDualCycle i j).ambientArcs =
      {((i, j), (i + 1, j)), ((i + 1, j), (i + 1, j + 1)),
       ((i + 1, j + 1), (i, j + 1)), ((i, j + 1), (i, j))} := by
  ext e
  rw [DualColoredCycle.mem_ambientArcs_iff]
  simp only [dominoDualCycle, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    change k < 4 at hk
    interval_cases k <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · exact ⟨⟨1, by simp⟩, rfl⟩
    · exact ⟨⟨2, by simp⟩, rfl⟩
    · exact ⟨⟨3, by simp⟩, by simp⟩

private lemma dominoDualCycle_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ dominoDualCycle p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv := congrArg (fun c : DualColoredCycle (ℤ × ℤ) ↦ c.verts[0]?) h
  simp only [dominoDualCycle, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv
  exact Prod.ext hv.1 hv.2

private lemma dominoDualCycle_undirectedEdges (i j : ℤ) :
    (dominoDualCycle i j).undirectedEdges =
      {s((i, j), (i + 1, j)), s((i + 1, j), (i + 1, j + 1)),
       s((i + 1, j + 1), (i, j + 1)), s((i, j + 1), (i, j))} := by
  simp [DualColoredCycle.undirectedEdges, dominoDualCycle_ambientArcs]

private lemma dominoDualCycle_shared_sym2 {i₁ j₁ i₂ j₂ : ℤ} (hne : (i₁, j₁) ≠ (i₂, j₂))
    {s : Sym2 (ℤ × ℤ)}
    (h1 : s ∈ (dominoDualCycle i₁ j₁).undirectedEdges)
    (h2 : s ∈ (dominoDualCycle i₂ j₂).undirectedEdges) :
    (i₂ = i₁ + 1 ∧ j₂ = j₁ ∧ s = s((i₁ + 1, j₁), (i₁ + 1, j₁ + 1))) ∨
    (i₁ = i₂ + 1 ∧ j₂ = j₁ ∧ s = s((i₁, j₁), (i₁, j₁ + 1))) ∨
    (i₂ = i₁ ∧ j₂ = j₁ + 1 ∧ s = s((i₁, j₁ + 1), (i₁ + 1, j₁ + 1))) ∨
    (i₂ = i₁ ∧ j₁ = j₂ + 1 ∧ s = s((i₁, j₁), (i₁ + 1, j₁))) := by
  rw [dominoDualCycle_undirectedEdges] at h1 h2
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> simp only [Sym2.eq_iff, Prod.mk.injEq] at h2
  · rcases h2 with
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
    · exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
    · exfalso; omega
    · exfalso; omega
  · rcases h2 with
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inl ⟨by omega, by omega, rfl⟩
  · rcases h2 with
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Sym2.eq_swap⟩))
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases h2 with
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
      (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inl ⟨by omega, by omega, Sym2.eq_swap⟩)
    · exfalso; omega
    · exfalso; omega
    · exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · exfalso; omega

/-- Every finite square set `S : Finset (ℤ × ℤ)` instantiates
`TwoColorableCellComplex (ℤ × ℤ) 4`. -/
def dominoCellComplex (S : Finset (ℤ × ℤ)) : TwoColorableCellComplex (ℤ × ℤ) 4 where
  three_le_k := by omega
  cells := S.image fun p ↦ dominoDualCycle p.1 p.2
  length_eq c hc := by
    rw [mem_image] at hc; obtain ⟨⟨i, j⟩, _, rfl⟩ := hc; rfl
  inter_edges_subsingleton c₁ hc₁ c₂ hc₂ hne := by
    rw [mem_image] at hc₁ hc₂
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := hc₁; obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := hc₂
    have hpq : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hne (by rw [h])
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
    obtain ⟨hb1, hb2⟩ := mem_inter.mp hb
    rcases dominoDualCycle_shared_sym2 hpq ha1 ha2 with
      ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
      rcases dominoDualCycle_shared_sym2 hpq hb1 hb2 with
        ⟨k1, k2, rfl⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, k2, rfl⟩ <;>
      first | rfl | omega
  edge_card_le_two s := by
    let F := (S.image fun p ↦ dominoDualCycle p.1 p.2).filter fun c ↦ s ∈ c.undirectedEdges
    change F.card ≤ 2
    by_contra hlt; push Not at hlt
    obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
    obtain ⟨hc₁C, hs₁⟩ := mem_filter.mp hc₁
    obtain ⟨hc₂C, hs₂⟩ := mem_filter.mp hc₂
    obtain ⟨hc₃C, hs₃⟩ := mem_filter.mp hc₃
    rw [mem_image] at hc₁C hc₂C hc₃C
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := hc₁C
    obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := hc₂C
    obtain ⟨⟨i₃, j₃⟩, _, rfl⟩ := hc₃C
    have hp12 : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ h12 (by rw [h])
    have hp13 : (i₁, j₁) ≠ (i₃, j₃) := fun h ↦ h13 (by rw [h])
    rcases dominoDualCycle_shared_sym2 hp12 hs₁ hs₂ with
      ⟨h1, h2, hsa⟩ | ⟨h1, h2, hsa⟩ | ⟨h1, h2, hsa⟩ | ⟨h1, h2, hsa⟩ <;>
      rcases dominoDualCycle_shared_sym2 hp13 hs₁ hs₃ with
        ⟨k1, k2, hsb⟩ | ⟨k1, k2, hsb⟩ | ⟨k1, k2, hsb⟩ | ⟨k1, k2, hsb⟩
    all_goals
      have hsab := hsa.symm.trans hsb
      simp only [Sym2.eq_iff, Prod.mk.injEq] at hsab
      exact h23 (congrArg (fun p : ℤ × ℤ ↦ dominoDualCycle p.1 p.2)
        (Prod.ext (by omega) (by omega)))
  two_colorable c₁ hc₁ c₂ hc₂ hne s hs₁ hs₂ := by
    rw [mem_image] at hc₁ hc₂
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := hc₁; obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := hc₂
    have hpq : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hne (by rw [h])
    rcases dominoDualCycle_shared_sym2 hpq hs₁ hs₂ with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      · simp only [dominoDualCycle]; intro hdec
        have heq := decide_eq_decide.mp hdec; omega
  planar_orientation_compatible c₁ hc₁ c₂ hc₂ hne u v h1 h2 := by
    rw [mem_image] at hc₁ hc₂
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := hc₁; obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := hc₂
    rw [dominoDualCycle_ambientArcs] at h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      (have h12 := h1.symm.trans h2; rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h12)
    all_goals first
      | omega
      | exact hne (congrArg (fun p : ℤ × ℤ ↦ dominoDualCycle p.1 p.2)
          (Prod.ext (by omega) (by omega)))

/-- Definitional unfolding of `(dominoCellComplex S).cells`. -/
@[simp] lemma dominoCellComplex_cells (S : Finset (ℤ × ℤ)) :
    (dominoCellComplex S).cells = S.image fun p ↦ dominoDualCycle p.1 p.2 := by rfl

/-- The Thurston edges of `(dominoCellComplex S).thurstonCell` coincide with the directed edges of
`dominoSquareCell`. -/
theorem dominoCellComplex_thurstonEdges_eq (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ}
    (hc : dominoDualCycle p.1 p.2 ∈ (dominoCellComplex S).cells) :
    ((dominoCellComplex S).thurstonCell hc).edges = (dominoSquareCell p.1 p.2).edges := by
  rcases p with ⟨i, j⟩
  rw [TwoColorableCellComplex.thurstonCell_edges]
  ext ⟨u, v⟩
  rw [DualColoredCycle.mem_thurstonArcs_iff, DirectedCircuit.mem_edges_iff]
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  by_cases hpar : (i + j) % 2 = 0
  · have hblk : (dominoDualCycle i j).isBlack = true := by
      simp [dominoDualCycle, hpar]
    simp only [hblk, ↓reduceIte]
    rw [dominoDualCycle_ambientArcs]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨⟨0, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨1, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨2, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨3, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
    · rintro ⟨⟨k, hk⟩, h⟩; rw [hlen] at hk
      interval_cases k <;> simp [dominoSquareCell_verts_def, hpar] at h <;> simp [h]
  · have hwht : (dominoDualCycle i j).isBlack = false := by
      simp [dominoDualCycle, hpar]
    simp only [hwht, Bool.false_eq_true, ↓reduceIte]
    rw [dominoDualCycle_ambientArcs]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨⟨3, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨2, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨1, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
      · exact ⟨⟨0, by omega⟩, by simp [dominoSquareCell_verts_def, hpar]⟩
    · rintro ⟨⟨k, hk⟩, h⟩; rw [hlen] at hk
      interval_cases k <;> simp [dominoSquareCell_verts_def, hpar] at h <;> simp [h]

end

end Papers.arxiv_2101_08347
