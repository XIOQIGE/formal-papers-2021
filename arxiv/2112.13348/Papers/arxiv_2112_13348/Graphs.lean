/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Opinion Graphs, Update Profiles, $\delta$-Triviality, and Edge Matchings

This module formalizes the graph-theoretic definitions of Section 1 of Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`, Definitions 1–3): opinion graphs, update profiles,
global and componentwise $\delta$-triviality, and edge matchings with their induced subgraphs.

## Main declarations

- **Opinion and profile graphs**:
  `Papers.arxiv_2112_13348.opinionGraph`, `Papers.arxiv_2112_13348.profileGraph`,
  `Papers.arxiv_2112_13348.opinionGraph_mono`,
  `Papers.arxiv_2112_13348.opinionGraph_eq_bot_of_neg`,
  `Papers.arxiv_2112_13348.profileGraph_mono`.
- **$\delta$-triviality**:
  `Papers.arxiv_2112_13348.IsDeltaTrivial`, `Papers.arxiv_2112_13348.IsDeltaTrivialOn`,
  `Papers.arxiv_2112_13348.AllComponentsDeltaTrivial`,
  `Papers.arxiv_2112_13348.allComponentsDeltaTrivial_iff_reachable`,
  `Papers.arxiv_2112_13348.isDeltaTrivial_of_connected`.
- **Edge matchings**:
  `Papers.arxiv_2112_13348.matchingGraph`,
  `Papers.arxiv_2112_13348.matchingVerts`,
  `Papers.arxiv_2112_13348.edgeMatchingSubgraph`,
  `Papers.arxiv_2112_13348.isMatching_edgeMatchingSubgraph_iff`,
  `Papers.arxiv_2112_13348.reachable_of_le_matchingGraph_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.13348`):
- Definition 1 (`main.tex`, lines 84–90): `Papers.arxiv_2112_13348.opinionGraph`,
  `Papers.arxiv_2112_13348.profileGraph`.
- Definition 2 (`main.tex`, lines 92–94): `Papers.arxiv_2112_13348.IsDeltaTrivial`,
  `Papers.arxiv_2112_13348.IsDeltaTrivialOn`,
  `Papers.arxiv_2112_13348.AllComponentsDeltaTrivial`.
- Definition 3 (`main.tex`, lines 96–98): `SimpleGraph.IsMatchingSet`
  (`PaperLib.Combinatorics.Domination.Basic`), `Papers.arxiv_2112_13348.matchingGraph`,
  `Papers.arxiv_2112_13348.edgeMatchingSubgraph`.
-/

@[expose] public section

namespace Papers.arxiv_2112_13348

/-! ### 1. Opinion Graphs and Update Profiles -/

section OpinionAndProfile

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- The **opinion graph** at confidence threshold `ε` associated with `x : V → E`: two distinct
agents `i ≠ j` are adjacent iff `‖x i - x j‖ ≤ ε`. -/
def opinionGraph (ε : ℝ) (x : V → E) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ‖x i - x j‖ ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem opinionGraph_def (ε : ℝ) (x : V → E) :
    opinionGraph ε x =
      { Adj := fun i j ↦ i ≠ j ∧ ‖x i - x j‖ ≤ ε
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem opinionGraph_adj {ε : ℝ} {x : V → E} {i j : V} :
    (opinionGraph ε x).Adj i j ↔ i ≠ j ∧ ‖x i - x j‖ ≤ ε := Iff.rfl

/-- Increasing the confidence threshold enlarges the opinion graph. -/
@[gcongr] theorem opinionGraph_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : V → E) :
    opinionGraph ε₁ x ≤ opinionGraph ε₂ x := fun _ _ h ↦ ⟨h.1, h.2.trans hε⟩

/-- For any strictly negative threshold `ε < 0`, the opinion graph has no edges. -/
theorem opinionGraph_eq_bot_of_neg {ε : ℝ} (hε : ε < 0) (x : V → E) :
    opinionGraph ε x = ⊥ := by
  ext i j; simp only [opinionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_le]
  exact fun _ ↦ hε.trans_le (norm_nonneg _)

/-- The **profile** `G_tilde ⊓ opinionGraph ε x` intersecting the update graph and opinion graph. -/
def profileGraph (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) : SimpleGraph V :=
  G_tilde ⊓ opinionGraph ε x

theorem profileGraph_def (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) :
    profileGraph ε G_tilde x = G_tilde ⊓ opinionGraph ε x := rfl

@[simp, grind =] theorem profileGraph_adj {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E} {i j : V} :
    (profileGraph ε G_tilde x).Adj i j ↔ G_tilde.Adj i j ∧ ‖x i - x j‖ ≤ ε :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.ne, h.2⟩⟩

theorem profileGraph_le_left (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) :
    profileGraph ε G_tilde x ≤ G_tilde := inf_le_left

theorem profileGraph_le_opinionGraph (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) :
    profileGraph ε G_tilde x ≤ opinionGraph ε x := inf_le_right

@[simp] theorem profileGraph_top_left (ε : ℝ) (x : V → E) :
    profileGraph ε ⊤ x = opinionGraph ε x := top_inf_eq _

@[simp] theorem profileGraph_bot_left (ε : ℝ) (x : V → E) : profileGraph ε ⊥ x = ⊥ := bot_inf_eq _

/-- Monotonicity of `profileGraph` in both the threshold and the update graph. -/
@[gcongr] theorem profileGraph_mono {ε₁ ε₂ : ℝ} {G₁ G₂ : SimpleGraph V} (hε : ε₁ ≤ ε₂)
    (hG : G₁ ≤ G₂) (x : V → E) : profileGraph ε₁ G₁ x ≤ profileGraph ε₂ G₂ x :=
  inf_le_inf hG (opinionGraph_mono hε x)

end OpinionAndProfile

/-! ### 2. Global and Componentwise $\delta$-Triviality -/

section DeltaTrivial

variable {V E : Type*} [SeminormedAddCommGroup E]

/-- An opinion configuration `x : V → E` is **$\delta$-trivial** if `‖x i - x j‖ ≤ δ` for all
agents `i, j`. -/
def IsDeltaTrivial (δ : ℝ) (x : V → E) : Prop := ∀ i j : V, ‖x i - x j‖ ≤ δ

theorem isDeltaTrivial_def (δ : ℝ) (x : V → E) :
    IsDeltaTrivial δ x ↔ ∀ i j : V, ‖x i - x j‖ ≤ δ := Iff.rfl

/-- Monotonicity of `IsDeltaTrivial` in `δ`. -/
theorem IsDeltaTrivial.mono {δ₁ δ₂ : ℝ} {x : V → E} (h : IsDeltaTrivial δ₁ x) (hδ : δ₁ ≤ δ₂) :
    IsDeltaTrivial δ₂ x := fun i j ↦ (h i j).trans hδ

/-- If `x` is `ε`-trivial, its `ε`-opinion graph is the complete graph `⊤`. -/
theorem opinionGraph_eq_top_of_isDeltaTrivial {ε : ℝ} {x : V → E} (hx : IsDeltaTrivial ε x) :
    opinionGraph ε x = ⊤ := by
  ext i j
  simp only [opinionGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun _ ↦ hx i j

/-- If `x` is `ε`-trivial, the profile graph coincides with the social graph for update. -/
theorem profileGraph_eq_of_isDeltaTrivial {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E}
    (hx : IsDeltaTrivial ε x) : profileGraph ε G_tilde x = G_tilde := by
  rw [profileGraph_def, opinionGraph_eq_top_of_isDeltaTrivial hx, inf_top_eq]

/-- An opinion configuration `x : V → E` is **$\delta$-trivial on `s : Set V`** if every pair in
`s` has opinion distance at most `δ`. -/
def IsDeltaTrivialOn (δ : ℝ) (s : Set V) (x : V → E) : Prop :=
  ∀ ⦃i : V⦄, i ∈ s → ∀ ⦃j : V⦄, j ∈ s → ‖x i - x j‖ ≤ δ

theorem isDeltaTrivialOn_def (δ : ℝ) (s : Set V) (x : V → E) :
    IsDeltaTrivialOn δ s x ↔ ∀ ⦃i : V⦄, i ∈ s → ∀ ⦃j : V⦄, j ∈ s → ‖x i - x j‖ ≤ δ := Iff.rfl

@[simp] theorem isDeltaTrivialOn_univ {δ : ℝ} {x : V → E} :
    IsDeltaTrivialOn δ Set.univ x ↔ IsDeltaTrivial δ x := by simp [IsDeltaTrivialOn, IsDeltaTrivial]

@[simp] theorem isDeltaTrivialOn_empty (δ : ℝ) (x : V → E) :
    IsDeltaTrivialOn δ ∅ x := fun _ hi ↦ False.elim hi

/-- Monotonicity of `IsDeltaTrivialOn` under increasing `δ` and shrinking `s`. -/
theorem IsDeltaTrivialOn.mono {δ₁ δ₂ : ℝ} {s₁ s₂ : Set V} {x : V → E}
    (h : IsDeltaTrivialOn δ₁ s₂ x) (hδ : δ₁ ≤ δ₂) (hs : s₁ ⊆ s₂) :
    IsDeltaTrivialOn δ₂ s₁ x := fun _ hi _ hj ↦ (h (hs hi) (hs hj)).trans hδ

/-- Every connected component of `H : SimpleGraph V` is **$\delta$-trivial** under `x : V → E`. -/
def AllComponentsDeltaTrivial (δ : ℝ) (H : SimpleGraph V) (x : V → E) : Prop :=
  ∀ C : H.ConnectedComponent, IsDeltaTrivialOn δ C.supp x

theorem allComponentsDeltaTrivial_def (δ : ℝ) (H : SimpleGraph V) (x : V → E) :
    AllComponentsDeltaTrivial δ H x ↔
      ∀ C : H.ConnectedComponent, IsDeltaTrivialOn δ C.supp x := Iff.rfl

/-- All connected components of `H` are `δ`-trivial iff every `H`-reachable pair has opinion
distance at most `δ`. -/
theorem allComponentsDeltaTrivial_iff_reachable {δ : ℝ} {H : SimpleGraph V} {x : V → E} :
    AllComponentsDeltaTrivial δ H x ↔ ∀ i j : V, H.Reachable i j → ‖x i - x j‖ ≤ δ := by
  refine ⟨fun h i j hij ↦ h (H.connectedComponentMk i) ?_ ?_, fun h C i hi j hj ↦ ?_⟩
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hij.symm
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi hj
    exact h i j (SimpleGraph.ConnectedComponent.exact (hi.trans hj.symm))

/-- Monotonicity of `AllComponentsDeltaTrivial` in `δ`. -/
theorem AllComponentsDeltaTrivial.mono_delta {δ₁ δ₂ : ℝ} {H : SimpleGraph V} {x : V → E}
    (h : AllComponentsDeltaTrivial δ₁ H x) (hδ : δ₁ ≤ δ₂) :
    AllComponentsDeltaTrivial δ₂ H x := fun C ↦ (h C).mono hδ Set.Subset.rfl

/-- Antitonicity of `AllComponentsDeltaTrivial` with respect to subgraphs. -/
theorem AllComponentsDeltaTrivial.anti_graph {δ : ℝ} {H₁ H₂ : SimpleGraph V} {x : V → E}
    (h : AllComponentsDeltaTrivial δ H₂ x) (hH : H₁ ≤ H₂) :
    AllComponentsDeltaTrivial δ H₁ x := by
  rw [allComponentsDeltaTrivial_iff_reachable] at h ⊢
  exact fun i j hij ↦ h i j (hij.mono hH)

/-- Global `δ`-triviality implies componentwise `δ`-triviality on any graph `H`. -/
theorem IsDeltaTrivial.allComponentsDeltaTrivial {δ : ℝ} {x : V → E} (hx : IsDeltaTrivial δ x)
    (H : SimpleGraph V) : AllComponentsDeltaTrivial δ H x :=
  allComponentsDeltaTrivial_iff_reachable.mpr fun i j _ ↦ hx i j

/-- On a connected graph `H`, componentwise `δ`-triviality implies global `δ`-triviality. -/
theorem isDeltaTrivial_of_connected {δ : ℝ} {H : SimpleGraph V} {x : V → E} (hH : H.Connected)
    (h : AllComponentsDeltaTrivial δ H x) : IsDeltaTrivial δ x :=
  fun i j ↦ (allComponentsDeltaTrivial_iff_reachable.mp h) i j (hH i j)

end DeltaTrivial

/-! ### 3. Edge Matchings and Induced Matching Graphs -/

section Matchings

variable {V : Type*}

/-- The simple graph on `V` whose edges are the non-loop pairs in `M`. -/
def matchingGraph (M : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑M : Set (Sym2 V))

theorem matchingGraph_def (M : Finset (Sym2 V)) :
    matchingGraph M = SimpleGraph.fromEdgeSet (↑M : Set (Sym2 V)) := rfl

@[simp, grind =] theorem matchingGraph_adj {M : Finset (Sym2 V)} {u v : V} :
    (matchingGraph M).Adj u v ↔ s(u, v) ∈ M ∧ u ≠ v := by simp [matchingGraph]

/-- The set of vertices incident to at least one element of `M`. -/
def matchingVerts (M : Finset (Sym2 V)) : Set V := {v : V | ∃ e ∈ M, v ∈ e}

theorem matchingVerts_def (M : Finset (Sym2 V)) : matchingVerts M = {v : V | ∃ e ∈ M, v ∈ e} := rfl

@[simp, grind =] theorem mem_matchingVerts {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- Every endpoint of an edge in `matchingGraph M` belongs to `matchingVerts M`. -/
theorem mem_matchingVerts_of_matchingGraph_adj {M : Finset (Sym2 V)} {u v : V}
    (h : (matchingGraph M).Adj u v) : u ∈ matchingVerts M :=
  ⟨s(u, v), (matchingGraph_adj.mp h).1, Sym2.mem_mk_left u v⟩

/-- Subgraph of `G` with vertex set `matchingVerts M` and edge set `M`. -/
@[simps]
def edgeMatchingSubgraph (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (↑M : Set (Sym2 V)) ⊆ G.edgeSet) : G.Subgraph where
  verts := matchingVerts M
  Adj u v := s(u, v) ∈ M
  adj_sub h := G.mem_edgeSet.mp (hM h)
  edge_vert {u v} h := ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- Equivalence between `SimpleGraph.Subgraph.IsMatching` on `edgeMatchingSubgraph` and
`SimpleGraph.IsMatchingSet`. -/
theorem isMatching_edgeMatchingSubgraph_iff {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : (↑M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (edgeMatchingSubgraph G M hM).IsMatching ↔ G.IsMatchingSet (↑M : Set (Sym2 V)) := by
  constructor
  · intro h
    refine ⟨hM, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_⟩
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hadj₁ : (edgeMatchingSubgraph G M hM).Adj v w₁ := Finset.mem_coe.mp he₁
    have hadj₂ : (edgeMatchingSubgraph G M hM).Adj v w₂ := Finset.mem_coe.mp he₂
    rw [h.eq_of_adj_left hadj₁ hadj₂]
  · rintro ⟨_, hdisj⟩ v hv
    rw [edgeMatchingSubgraph_verts, mem_matchingVerts] at hv
    obtain ⟨e, heM, hve⟩ := hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, heM, fun y hy ↦ ?_⟩
    dsimp at hy; rw [edgeMatchingSubgraph_adj] at hy
    have heq : s(v, y) = s(v, w) := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hy heM hne)
        (Sym2.mem_mk_left v y) (Sym2.mem_mk_left v w)
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((G.mem_edgeSet.mp (hM hy)).ne rfl).elim

/-- If `M` is a matching set in `G`, then `matchingGraph M` is a subgraph of `G`. -/
theorem matchingGraph_le {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (↑M : Set (Sym2 V))) : matchingGraph M ≤ G :=
  fun _ _ huv ↦ G.mem_edgeSet.mp (hM.1 (matchingGraph_adj.mp huv).1)

/-- Intersecting `matchingGraph M` with `G` leaves `matchingGraph M` unchanged for a matching. -/
theorem matchingGraph_inf_eq {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (↑M : Set (Sym2 V))) : matchingGraph M ⊓ G = matchingGraph M :=
  inf_of_le_left (matchingGraph_le hM)

/-- For a matching set `M` in `G`, adjacency in `matchingGraph M` is membership in `M`. -/
theorem matchingGraph_adj_iff {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (↑M : Set (Sym2 V))) {u v : V} :
    (matchingGraph M).Adj u v ↔ s(u, v) ∈ M :=
  ⟨fun h ↦ (matchingGraph_adj.mp h).1,
    fun h ↦ matchingGraph_adj.mpr ⟨h, (G.mem_edgeSet.mp (hM.1 h)).ne⟩⟩

/-- In the matching graph of a matching set, each vertex has at most one neighbor. -/
theorem eq_of_matchingGraph_adj_left {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (↑M : Set (Sym2 V))) {u v w : V} (huv : (matchingGraph M).Adj u v)
    (huw : (matchingGraph M).Adj u w) : v = w :=
  ((isMatching_edgeMatchingSubgraph_iff hM.1).mpr hM).eq_of_adj_left
    ((edgeMatchingSubgraph_adj G M hM.1 u v).mpr ((matchingGraph_adj_iff hM).mp huv))
    ((edgeMatchingSubgraph_adj G M hM.1 u w).mpr ((matchingGraph_adj_iff hM).mp huw))

/-- Every subgraph `H ≤ matchingGraph M` of a matching set has reachability relation reduced to
equality or direct adjacency (connected components of size at most `2`). -/
theorem reachable_of_le_matchingGraph_iff {G H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (↑M : Set (Sym2 V))) (hH : H ≤ matchingGraph M) {u v : V} :
    H.Reachable u v ↔ u = v ∨ H.Adj u v := by
  refine ⟨?_, fun h ↦ h.elim (fun h' ↦ h' ▸ SimpleGraph.Reachable.refl _) fun h' ↦ h'.reachable⟩
  rintro ⟨w⟩
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c hab _ ih =>
    exact ih.elim (fun hbc ↦ Or.inr (hbc ▸ hab)) fun hbc ↦
      Or.inl (eq_of_matchingGraph_adj_left hM (hH hab).symm (hH hbc))

end Matchings

end Papers.arxiv_2112_13348
