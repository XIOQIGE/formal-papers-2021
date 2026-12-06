module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.WeakTopMinorInvariants

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Universal Obstructions Framework and General Edge Subdivision

This module provides the foundational definitions and reusable structural lemmas for Section 5
of `arXiv:2112.07524`:

1. **Universal obstruction framework**: parameterized graph families (`ParamFamily`), monotonicity
   (`IsMonotoneFamily`), dominance (`FamilyLe`), antichains (`IsAntichainFamilies`), family
   parameter (`familyParam`), and universal obstruction sets (`IsUniversalObstruction`).
2. **General edge subdivision** (`subdivideEdges`, `weakSubdiv`, `fullSubdiv`):
   * Exact edge-degree and vertex-degree formulas on original and subdivision vertices.
   * Simplicity (`IsSimpleMultigraph`) preservation and `weakSubdiv_no_adj_edeg_ge_three`.
   * Subgraph transport (`subdivideEdges_subgraph_of_subgraph`) and weak-topological-minor
     contraction (`weakTopMinor_subdivideEdges_of_subset`).
   * Treewidth minor lower bound (`isMinor_subdivideEdges`) and treewidth upper bound
     (`treewidth_subdivideEdges_le` for width `≥ 2`).
   * Biconnectedness preservation (`biconnected_subdivideEdges`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Universal Obstruction Framework -/

section Framework

/-- A parameterized set (sequence) of finite loopless multigraphs indexed by `ℕ`. -/
abbrev ParamFamily := ℕ → FinMultigraph

/-- A parameterized family `H` is `R`-monotone if `R (H i) (H (i + 1))` for all `i : ℕ`. -/
def IsMonotoneFamily (R : FinMultigraph → FinMultigraph → Prop) (H : ParamFamily) : Prop :=
  ∀ i : ℕ, R (H i) (H (i + 1))

/-- Characterization of `IsMonotoneFamily`. -/
theorem isMonotoneFamily_iff {R : FinMultigraph → FinMultigraph → Prop} {H : ParamFamily} :
    IsMonotoneFamily R H ↔ ∀ i : ℕ, R (H i) (H (i + 1)) := Iff.rfl

/-- Dominance `H₁ ≤_R H₂` between parameterized families:
`∃ f : ℕ → ℕ, ∀ i : ℕ, R (H₁ i) (H₂ (f i))`. -/
def FamilyLe (R : FinMultigraph → FinMultigraph → Prop) (H₁ H₂ : ParamFamily) : Prop :=
  ∃ f : ℕ → ℕ, ∀ i : ℕ, R (H₁ i) (H₂ (f i))

/-- Characterization of `FamilyLe`. -/
theorem familyLe_iff {R : FinMultigraph → FinMultigraph → Prop} {H₁ H₂ : ParamFamily} :
    FamilyLe R H₁ H₂ ↔ ∃ f : ℕ → ℕ, ∀ i : ℕ, R (H₁ i) (H₂ (f i)) := Iff.rfl

/-- A finite collection `A : Fin k → ParamFamily` is an `R`-antichain if every member is
`R`-monotone and distinct members are pairwise `R`-incomparable. -/
def IsAntichainFamilies {k : ℕ} (R : FinMultigraph → FinMultigraph → Prop)
    (A : Fin k → ParamFamily) : Prop :=
  (∀ j : Fin k, IsMonotoneFamily R (A j)) ∧
    ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ FamilyLe R (A j₁) (A j₂)

/-- Characterization of `IsAntichainFamilies`. -/
theorem isAntichainFamilies_iff {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {A : Fin k → ParamFamily} :
    IsAntichainFamilies R A ↔
      (∀ j : Fin k, IsMonotoneFamily R (A j)) ∧
        ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ FamilyLe R (A j₁) (A j₂) := Iff.rfl

/-- The obstruction parameter `p_{R, A}(G) = max {i | ∃ j, R (A j i) G}` (`0` if empty). -/
noncomputable def familyParam {k : ℕ} (R : FinMultigraph → FinMultigraph → Prop)
    (A : Fin k → ParamFamily) (G : FinMultigraph) : ℕ :=
  sSup {i : ℕ | ∃ j : Fin k, R (A j i) G}

/-- Definitional equation for `familyParam`. -/
theorem familyParam_eq {k : ℕ} (R : FinMultigraph → FinMultigraph → Prop)
    (A : Fin k → ParamFamily) (G : FinMultigraph) :
    familyParam R A G = sSup {i : ℕ | ∃ j : Fin k, R (A j i) G} := by rfl

/-- `A` is a universal `R`-obstruction set for an `R`-closed graph parameter `p` if `A` is an
`R`-antichain and `p ∼ p_{R, A}`. -/
def IsUniversalObstruction {k : ℕ} (R : FinMultigraph → FinMultigraph → Prop)
    (p : FinMultigraph → ℕ) (A : Fin k → ParamFamily) : Prop :=
  IsAntichainFamilies R A ∧ (∀ H G : FinMultigraph, R H G → p H ≤ p G) ∧
    ParamEquiv p (familyParam R A)

/-- Characterization of `IsUniversalObstruction`. -/
theorem isUniversalObstruction_iff {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {p : FinMultigraph → ℕ} {A : Fin k → ParamFamily} :
    IsUniversalObstruction R p A ↔
      IsAntichainFamilies R A ∧ (∀ H G : FinMultigraph, R H G → p H ≤ p G) ∧
        ParamEquiv p (familyParam R A) := Iff.rfl

/-- If `S = {i | ∃ j, R (A j i) G}` is bounded above and `R (A j i) G`, then
`i ≤ familyParam R A G`. -/
theorem le_familyParam_of_rel {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {A : Fin k → ParamFamily} {G : FinMultigraph} {j : Fin k} {i : ℕ}
    (hbdd : BddAbove {t : ℕ | ∃ j' : Fin k, R (A j' t) G}) (hrel : R (A j i) G) :
    i ≤ familyParam R A G :=
  le_csSup hbdd ⟨j, hrel⟩

/-- If `S` is bounded above and every `t ∈ S` satisfies `t ≤ m`, then `familyParam R A G ≤ m`. -/
theorem familyParam_le_of_forall_le {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {A : Fin k → ParamFamily} {G : FinMultigraph} {m : ℕ}
    (hle : ∀ t : ℕ, (∃ j : Fin k, R (A j t) G) → t ≤ m) :
    familyParam R A G ≤ m := by
  rw [familyParam_eq]
  by_cases hne : ({t : ℕ | ∃ j : Fin k, R (A j t) G}).Nonempty
  · exact csSup_le hne hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le m

/-- If `S` is bounded above and `0 < familyParam R A G`, then the maximum index is attained. -/
theorem exists_of_pos_familyParam {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {A : Fin k → ParamFamily} {G : FinMultigraph}
    (hbdd : BddAbove {t : ℕ | ∃ j : Fin k, R (A j t) G}) (hpos : 0 < familyParam R A G) :
    ∃ j : Fin k, R (A j (familyParam R A G)) G := by
  have hne : ({t : ℕ | ∃ j : Fin k, R (A j t) G}).Nonempty := by
    by_contra hempty
    have h0 : familyParam R A G = 0 := by
      rw [familyParam_eq, Set.not_nonempty_iff_eq_empty.mp hempty, csSup_empty]; rfl
    omega
  exact Nat.sSup_mem hne hbdd

/-- If `S` is bounded above, then `familyParam R A G + 1` is not realized by any family in `A`. -/
theorem not_rel_familyParam_succ {k : ℕ} {R : FinMultigraph → FinMultigraph → Prop}
    {A : Fin k → ParamFamily} {G : FinMultigraph}
    (hbdd : BddAbove {t : ℕ | ∃ j : Fin k, R (A j t) G}) (j : Fin k) :
    ¬ R (A j (familyParam R A G + 1)) G := by
  intro hrel
  have hle := le_familyParam_of_rel hbdd hrel
  omega

end Framework

/-! ### 2. Simplicity and General Edge Subdivision -/

section SubdivideEdges

/-- A `FinMultigraph` is simple if no two distinct edges share the same unordered endpoint pair. -/
def IsSimpleMultigraph (G : FinMultigraph) : Prop :=
  ∀ e₁ e₂ : Fin G.m, G.graph.ends e₁ = G.graph.ends e₂ → e₁ = e₂

/-- Characterization of `IsSimpleMultigraph`. -/
theorem isSimpleMultigraph_iff {G : FinMultigraph} :
    IsSimpleMultigraph G ↔ ∀ e₁ e₂ : Fin G.m, G.graph.ends e₁ = G.graph.ends e₂ → e₁ = e₂ :=
  Iff.rfl

/-- A `FinMultigraph` is simple iff every pair of vertices has edge multiplicity at most `1`. -/
theorem isSimpleMultigraph_iff_edgeMultiplicity_le_one {G : FinMultigraph} :
    IsSimpleMultigraph G ↔ ∀ u v : Fin G.n, G.graph.edgeMultiplicity u v ≤ 1 := by
  classical
  constructor
  · intro hS u v
    rw [Multigraph.edgeMultiplicity_def]
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact hS e₁ e₂ (he₁.trans he₂.symm)
  · intro hM e₁ e₂ heq
    rcases G.graph.exists_isLink e₁ with ⟨u, v, huv⟩
    have h1 := hM u v
    rw [Multigraph.edgeMultiplicity_def] at h1
    exact Finset.card_le_one.mp h1 e₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, huv.ends_eq⟩) e₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, heq.symm.trans huv.ends_eq⟩)

/-- In a simple multigraph, `vdeg = edeg` at every vertex. -/
theorem IsSimpleMultigraph.vdeg_eq_edeg {G : FinMultigraph} (hS : IsSimpleMultigraph G)
    (v : Fin G.n) : vdeg G.graph v = edeg G.graph v := by
  classical
  rw [vdeg_eq, edeg_eq]
  refine Set.ncard_congr
    (fun (w : Fin G.n) (hw : w ∈ G.graph.toSimpleGraph.neighborSet v) ↦
      ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
        ((SimpleGraph.mem_neighborSet _ _ _).mp hw))).2.choose)
    ?_ ?_ ?_
  · intro w hw
    have hspec := ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
      ((SimpleGraph.mem_neighborSet _ _ _).mp hw))).2.choose_spec
    exact (G.graph.inc_iff).mpr (by rw [hspec]; exact Sym2.mem_mk_left v w)
  · intro w₁ w₂ hw₁ hw₂ heq
    have h1 := ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
      ((SimpleGraph.mem_neighborSet _ _ _).mp hw₁))).2.choose_spec
    have h2 := ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
      ((SimpleGraph.mem_neighborSet _ _ _).mp hw₂))).2.choose_spec
    have hp : s(v, w₁) = s(v, w₂) := h1.symm.trans ((congrArg G.graph.ends heq).trans h2)
    rcases Sym2.eq_iff.mp hp with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
  · intro e he
    rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
    have hvmem : v ∈ s(a, b) := hab.ends_eq ▸ (G.graph.inc_iff).mp he
    rcases Sym2.mem_iff.mp hvmem with hva | hvb
    · subst hva
      have hw : b ∈ G.graph.toSimpleGraph.neighborSet v :=
        (SimpleGraph.mem_neighborSet _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hab, e, hab.ends_eq⟩))
      refine ⟨b, hw, hS _ e ?_⟩
      have hspec := ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
        ((SimpleGraph.mem_neighborSet _ _ _).mp hw))).2.choose_spec
      exact hspec.trans hab.ends_eq.symm
    · subst hvb
      have hw : a ∈ G.graph.toSimpleGraph.neighborSet v :=
        (SimpleGraph.mem_neighborSet _ _ _).mpr ((Multigraph.toSimpleGraph_adj _).mpr
          ((G.graph.adj_iff).mpr ⟨(G.loopless.ne_of_isLink hab).symm, e, hab.symm.ends_eq⟩))
      refine ⟨a, hw, hS _ e ?_⟩
      have hspec := ((G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp
        ((SimpleGraph.mem_neighborSet _ _ _).mp hw))).2.choose_spec
      exact hspec.trans hab.symm.ends_eq.symm

/-- Chosen first endpoint of edge `e` in `G`. -/
@[expose] noncomputable def edgeEndA (G : FinMultigraph) (e : Fin G.m) : Fin G.n :=
  (G.graph.exists_isLink e).choose

/-- Chosen second endpoint of edge `e` in `G`. -/
@[expose] noncomputable def edgeEndB (G : FinMultigraph) (e : Fin G.m) : Fin G.n :=
  (G.graph.exists_isLink e).choose_spec.choose

/-- `e` links `edgeEndA G e` and `edgeEndB G e`. -/
lemma edgeEnd_isLink (G : FinMultigraph) (e : Fin G.m) :
    G.graph.IsLink e (edgeEndA G e) (edgeEndB G e) :=
  (G.graph.exists_isLink e).choose_spec.choose_spec

/-- The two chosen endpoints of `e` are distinct (by looplessness). -/
lemma edgeEnd_ne (G : FinMultigraph) (e : Fin G.m) : edgeEndA G e ≠ edgeEndB G e :=
  G.loopless.ne_of_isLink (edgeEnd_isLink G e)

/-- Canonical bijection between `{e // e ∈ S}` and `Fin S.card`. -/
@[expose] noncomputable def subdivEquiv {m : ℕ} (S : Finset (Fin m)) :
    {e : Fin m // e ∈ S} ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

/-- Endpoint map for subdividing every edge `e ∈ S` of `G` once. -/
@[expose] noncomputable def subdivideEdgesEnds (G : FinMultigraph) (S : Finset (Fin G.m))
    (f : Fin (G.m + S.card)) : Sym2 (Fin (G.n + S.card)) := by
  classical
  exact if hf : f.1 < G.m then
    let e : Fin G.m := ⟨f.1, hf⟩
    if he : e ∈ S then
      s(⟨(edgeEndA G e).1, by omega⟩, ⟨G.n + (subdivEquiv S ⟨e, he⟩).1, by omega⟩)
    else
      s(⟨(edgeEndA G e).1, by omega⟩, ⟨(edgeEndB G e).1, by omega⟩)
  else
    let k : Fin S.card := ⟨f.1 - G.m, by omega⟩
    let e : Fin G.m := ((subdivEquiv S).symm k).1
    s(⟨G.n + k.1, by omega⟩, ⟨(edgeEndB G e).1, by omega⟩)

/-- Endpoint formula for a subdivided original edge (`f.1 < G.m`, `⟨f.1, hf⟩ ∈ S`). -/
lemma subdivideEdgesEnds_orig_mem {G : FinMultigraph} {S : Finset (Fin G.m)}
    {f : Fin (G.m + S.card)} (hf : f.1 < G.m) (he : (⟨f.1, hf⟩ : Fin G.m) ∈ S) :
    subdivideEdgesEnds G S f =
      s(⟨(edgeEndA G ⟨f.1, hf⟩).1, by omega⟩,
        ⟨G.n + (subdivEquiv S ⟨⟨f.1, hf⟩, he⟩).1, by omega⟩) := by
  classical
  dsimp only [subdivideEdgesEnds]
  simp only [hf, he, ↓reduceDIte]

/-- Endpoint formula for an unsubdivided original edge (`f.1 < G.m`, `⟨f.1, hf⟩ ∉ S`). -/
lemma subdivideEdgesEnds_orig_notMem {G : FinMultigraph} {S : Finset (Fin G.m)}
    {f : Fin (G.m + S.card)} (hf : f.1 < G.m) (he : (⟨f.1, hf⟩ : Fin G.m) ∉ S) :
    subdivideEdgesEnds G S f =
      s(⟨(edgeEndA G ⟨f.1, hf⟩).1, by omega⟩,
        ⟨(edgeEndB G ⟨f.1, hf⟩).1, by omega⟩) := by
  classical
  dsimp only [subdivideEdgesEnds]
  simp only [hf, he, ↓reduceDIte]

/-- Endpoint formula for the second half of a subdivided edge (`¬ f.1 < G.m`). -/
lemma subdivideEdgesEnds_second {G : FinMultigraph} {S : Finset (Fin G.m)}
    {f : Fin (G.m + S.card)} (hf : ¬ f.1 < G.m) :
    subdivideEdgesEnds G S f =
      s(⟨G.n + (f.1 - G.m), by omega⟩,
        ⟨(edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, by omega⟩).1).1, by omega⟩) := by
  classical
  dsimp only [subdivideEdgesEnds]
  simp only [hf, ↓reduceDIte]

/-- Full branching equation for `subdivideEdgesEnds`. -/
lemma subdivideEdgesEnds_eq (G : FinMultigraph) (S : Finset (Fin G.m))
    (f : Fin (G.m + S.card)) :
    subdivideEdgesEnds G S f =
      if hf : f.1 < G.m then
        if he : (⟨f.1, hf⟩ : Fin G.m) ∈ S then
          s(⟨(edgeEndA G ⟨f.1, hf⟩).1, by omega⟩,
            ⟨G.n + (subdivEquiv S ⟨⟨f.1, hf⟩, he⟩).1, by omega⟩)
        else
          s(⟨(edgeEndA G ⟨f.1, hf⟩).1, by omega⟩,
            ⟨(edgeEndB G ⟨f.1, hf⟩).1, by omega⟩)
      else
        s(⟨G.n + (f.1 - G.m), by omega⟩,
          ⟨(edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, by omega⟩).1).1, by omega⟩) := by
  by_cases hf : f.1 < G.m
  · by_cases he : (⟨f.1, hf⟩ : Fin G.m) ∈ S
    · simp only [hf, he, ↓reduceDIte]; exact subdivideEdgesEnds_orig_mem hf he
    · simp only [hf, he, ↓reduceDIte]; exact subdivideEdgesEnds_orig_notMem hf he
  · simp only [hf, ↓reduceDIte]; exact subdivideEdgesEnds_second hf

/-- The finite loopless multigraph obtained from `G` by subdividing every edge `e ∈ S` once.
Vertices `0, …, G.n - 1` correspond to the original vertices of `G`, and `G.n + k` is the new
subdivision vertex for edge `(subdivEquiv S).symm k`. -/
@[expose] noncomputable def subdivideEdges (G : FinMultigraph) (S : Finset (Fin G.m)) :
    FinMultigraph where
  n := G.n + S.card
  m := G.m + S.card
  graph := ⟨subdivideEdgesEnds G S⟩
  loopless := by
    classical
    rw [Multigraph.isLoopless_iff]
    intro f hdiag
    change (subdivideEdgesEnds G S f).IsDiag at hdiag
    dsimp only [subdivideEdgesEnds] at hdiag
    by_cases hf : f.1 < G.m
    · simp only [hf, ↓reduceDIte] at hdiag
      by_cases he : (⟨f.1, hf⟩ : Fin G.m) ∈ S
      · simp only [he, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
        have hv := congrArg Fin.val hdiag
        dsimp only at hv
        have ha : (edgeEndA G ⟨f.1, hf⟩).1 < G.n := (edgeEndA G ⟨f.1, hf⟩).isLt
        omega
      · simp only [he, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
        have hv := congrArg Fin.val hdiag
        dsimp only at hv
        exact edgeEnd_ne G ⟨f.1, hf⟩ (Fin.ext hv)
    · simp only [hf, ↓reduceDIte, Sym2.mk_isDiag_iff] at hdiag
      have hv := congrArg Fin.val hdiag
      dsimp only at hv
      have hb : (edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, by omega⟩).1).1 < G.n :=
        (edgeEndB G _).isLt
      omega

/-- The weak subdivision `dot(G)` (`arXiv:2112.07524`, Section 5): subdivide once every edge
whose two endpoints both have edge-degree at least `3`. -/
@[expose] noncomputable def weakSubdiv (G : FinMultigraph) : FinMultigraph := by
  classical
  exact subdivideEdges G (Finset.univ.filter fun e : Fin G.m ↦ ∀ v ∈ G.graph.ends e, 3 ≤
    edeg G.graph v)

/-- The full 1-subdivision of `G`: subdivide every edge of `G` once. -/
@[expose] noncomputable def fullSubdiv (G : FinMultigraph) : FinMultigraph :=
  subdivideEdges G Finset.univ

/-- Characterization of `weakSubdiv G` via `subdivideEdges`. -/
lemma weakSubdiv_eq_subdivideEdges (G : FinMultigraph) :
    weakSubdiv G = subdivideEdges G
      (Finset.univ.filter fun e : Fin G.m ↦ ∀ v ∈ G.graph.ends e, 3 ≤ edeg G.graph v) := by
  classical
  rfl

/-- Characterization of `fullSubdiv G` via `subdivideEdges`. -/
lemma fullSubdiv_eq_subdivideEdges (G : FinMultigraph) :
    fullSubdiv G = subdivideEdges G Finset.univ := rfl

/-- `weakSubdiv G` has at least `G.n` vertices. -/
lemma le_weakSubdiv_n (G : FinMultigraph) : G.n ≤ (weakSubdiv G).n := by
  rw [weakSubdiv_eq_subdivideEdges]; exact Nat.le_add_right _ _

/-- `weakSubdiv G` has at least `G.m` edges. -/
lemma le_weakSubdiv_m (G : FinMultigraph) : G.m ≤ (weakSubdiv G).m := by
  rw [weakSubdiv_eq_subdivideEdges]; exact Nat.le_add_right _ _

/-- Number of vertices of `subdivideEdges G S`. -/
lemma subdivideEdges_n (G : FinMultigraph) (S : Finset (Fin G.m)) :
    (subdivideEdges G S).n = G.n + S.card := rfl

/-- Number of edges of `subdivideEdges G S`. -/
lemma subdivideEdges_m (G : FinMultigraph) (S : Finset (Fin G.m)) :
    (subdivideEdges G S).m = G.m + S.card := rfl

/-- Edge endpoints in `subdivideEdges G S`. -/
lemma subdivideEdges_ends (G : FinMultigraph) (S : Finset (Fin G.m)) (f : Fin (G.m + S.card)) :
    (subdivideEdges G S).graph.ends f = subdivideEdgesEnds G S f := rfl

/-- Every original vertex keeps its exact edge-degree under `subdivideEdges`. -/
theorem edeg_subdivideEdges_orig (G : FinMultigraph) (S : Finset (Fin G.m)) (v : Fin G.n) :
    edeg (subdivideEdges G S).graph (⟨v.1, by omega⟩ : Fin (G.n + S.card)) = edeg G.graph v := by
  classical
  dsimp only [subdivideEdges]
  rw [edeg_eq, edeg_eq]
  let v' : Fin (G.n + S.card) := ⟨v.1, by omega⟩
  have hmap_mem : ∀ e : Fin G.m, G.graph.Inc e v →
      (if he : e ∈ S then
        if edgeEndA G e = v then (⟨e.1, by omega⟩ : Fin (G.m + S.card))
        else ⟨G.m + (subdivEquiv S ⟨e, he⟩).1, by omega⟩
      else ⟨e.1, by omega⟩) ∈
        {f : Fin (G.m + S.card) | (Multigraph.mk (subdivideEdgesEnds G S)).Inc f v'} := by
    intro e hev
    change (Multigraph.mk (subdivideEdgesEnds G S)).Inc _ v'
    rw [Multigraph.inc_iff]
    change v' ∈ subdivideEdgesEnds G S _
    have hlink := edgeEnd_isLink G e
    have hvab : v = edgeEndA G e ∨ v = edgeEndB G e := by
      have hm := (G.graph.inc_iff).mp hev
      rw [hlink.ends_eq, Sym2.mem_iff] at hm
      exact hm
    by_cases heS : e ∈ S
    · simp only [heS, ↓reduceDIte]
      by_cases hva : edgeEndA G e = v
      · simp only [hva, ↓reduceIte]; dsimp only [subdivideEdgesEnds]
        have hlt : e.1 < G.m := e.isLt
        simp only [hlt, ↓reduceDIte]
        have heS' : (⟨e.1, hlt⟩ : Fin G.m) ∈ S := heS
        simp only [heS', ↓reduceDIte, Sym2.mem_iff]
        left; exact Fin.ext (by dsimp only [v']; exact (congrArg Fin.val hva).symm)
      · simp only [hva, ↓reduceIte]; dsimp only [subdivideEdgesEnds]
        have hlt : ¬ G.m + (subdivEquiv S ⟨e, heS⟩).1 < G.m := by omega
        simp only [hlt, ↓reduceDIte, Sym2.mem_iff]
        right
        have hsub : (⟨G.m + (subdivEquiv S ⟨e, heS⟩).1 - G.m, by omega⟩ : Fin S.card) =
            subdivEquiv S ⟨e, heS⟩ := Fin.ext (by dsimp only; omega)
        have hvb : v = edgeEndB G e := hvab.elim (fun h ↦ (hva h.symm).elim) id
        apply Fin.ext; dsimp only [v']
        rw [hsub, Equiv.symm_apply_apply]
        exact congrArg Fin.val hvb
    · simp only [heS, ↓reduceDIte]; dsimp only [subdivideEdgesEnds]
      have hlt : e.1 < G.m := e.isLt
      simp only [hlt, ↓reduceDIte]
      have heS' : (⟨e.1, hlt⟩ : Fin G.m) ∉ S := heS
      simp only [heS', ↓reduceDIte, Sym2.mem_iff]
      rcases hvab with rfl | rfl
      · left; exact Fin.ext rfl
      · right; exact Fin.ext rfl
  refine (Set.ncard_congr
    (fun (e : Fin G.m) (_ : e ∈ {e : Fin G.m | G.graph.Inc e v}) ↦
      if he : e ∈ S then
        if edgeEndA G e = v then (⟨e.1, by omega⟩ : Fin (G.m + S.card))
        else ⟨G.m + (subdivEquiv S ⟨e, he⟩).1, by omega⟩
      else ⟨e.1, by omega⟩)
    hmap_mem ?_ ?_).symm
  · intro e₁ e₂ _ _ heq
    have hval := congrArg Fin.val heq
    have h1lt := e₁.isLt; have h2lt := e₂.isLt
    by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S
    · simp only [h1, h2, ↓reduceDIte] at hval
      by_cases ha1 : edgeEndA G e₁ = v <;> by_cases ha2 : edgeEndA G e₂ = v
      · simp only [ha1, ha2, ↓reduceIte] at hval; exact Fin.ext hval
      · simp only [ha1, ha2, ↓reduceIte] at hval; omega
      · simp only [ha1, ha2, ↓reduceIte] at hval; omega
      · simp only [ha1, ha2, ↓reduceIte] at hval
        have hk : subdivEquiv S ⟨e₁, h1⟩ = subdivEquiv S ⟨e₂, h2⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val ((subdivEquiv S).injective hk)
    · simp only [h1, h2, ↓reduceDIte] at hval
      by_cases ha1 : edgeEndA G e₁ = v
      · simp only [ha1, ↓reduceIte] at hval; exact Fin.ext hval
      · simp only [ha1, ↓reduceIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval
      by_cases ha2 : edgeEndA G e₂ = v
      · simp only [ha2, ↓reduceIte] at hval; exact Fin.ext hval
      · simp only [ha2, ↓reduceIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
  · intro f hf
    change (Multigraph.mk (subdivideEdgesEnds G S)).Inc f v' at hf
    rw [Multigraph.inc_iff] at hf
    change v' ∈ subdivideEdgesEnds G S f at hf
    dsimp only [subdivideEdgesEnds] at hf
    by_cases hflt : f.1 < G.m
    · simp only [hflt, ↓reduceDIte] at hf
      by_cases heS : (⟨f.1, hflt⟩ : Fin G.m) ∈ S
      · simp only [heS, ↓reduceDIte, Sym2.mem_iff] at hf
        let e : Fin G.m := ⟨f.1, hflt⟩
        rcases hf with hv1 | hv2
        · have hv1' := congrArg Fin.val hv1; dsimp only [v'] at hv1'
          have hva : edgeEndA G e = v := Fin.ext hv1'.symm
          refine ⟨e, (G.graph.inc_iff).mpr (hva ▸ (edgeEnd_isLink G e).left_mem), ?_⟩
          have heS' : e ∈ S := heS
          simp only [heS', hva, ↓reduceDIte, ↓reduceIte]; exact Fin.ext rfl
        · exfalso; have := congrArg Fin.val hv2; dsimp only [v'] at this; have := v.isLt; omega
      · simp only [heS, ↓reduceDIte, Sym2.mem_iff] at hf
        let e : Fin G.m := ⟨f.1, hflt⟩
        have hvinc : G.graph.Inc e v := by
          rw [Multigraph.inc_iff, (edgeEnd_isLink G e).ends_eq, Sym2.mem_iff]
          rcases hf with hv1 | hv2
          · left; have h := congrArg Fin.val hv1; dsimp only [v'] at h; exact Fin.ext h
          · right; have h := congrArg Fin.val hv2; dsimp only [v'] at h; exact Fin.ext h
        refine ⟨e, hvinc, ?_⟩
        have heS' : e ∉ S := heS
        simp only [heS', ↓reduceDIte]; exact Fin.ext rfl
    · simp only [hflt, ↓reduceDIte, Sym2.mem_iff] at hf
      let k : Fin S.card := ⟨f.1 - G.m, by omega⟩
      let e : Fin G.m := ((subdivEquiv S).symm k).1
      have heS : e ∈ S := ((subdivEquiv S).symm k).2
      rcases hf with hv1 | hv2
      · exfalso; have := congrArg Fin.val hv1; dsimp only [v'] at this; have := v.isLt; omega
      · have hvb : edgeEndB G e = v := Fin.ext (congrArg Fin.val hv2).symm
        have hva : edgeEndA G e ≠ v := fun h ↦ edgeEnd_ne G e (h.trans hvb.symm)
        refine ⟨e, (G.graph.inc_iff).mpr (hvb ▸ (edgeEnd_isLink G e).right_mem), ?_⟩
        simp only [heS, hva, ↓reduceDIte, ↓reduceIte]
        apply Fin.ext; dsimp only
        have heqk : subdivEquiv S ⟨e, heS⟩ = k := (subdivEquiv S).apply_symm_apply k
        rw [heqk]; dsimp only [k]; omega

/-- Every subdivision vertex has edge-degree `2`. -/
theorem edeg_subdivideEdges_new (G : FinMultigraph) (S : Finset (Fin G.m)) (k : Fin S.card) :
    edeg (subdivideEdges G S).graph (⟨G.n + k.1, by omega⟩ : Fin (G.n + S.card)) = 2 := by
  classical
  dsimp only [subdivideEdges]
  let w : Fin (G.n + S.card) := ⟨G.n + k.1, by omega⟩
  let e : Fin G.m := ((subdivEquiv S).symm k).1
  have heS : e ∈ S := ((subdivEquiv S).symm k).2
  let f₁ : Fin (G.m + S.card) := ⟨e.1, by omega⟩
  let f₂ : Fin (G.m + S.card) := ⟨G.m + k.1, by omega⟩
  have hf12 : f₁ ≠ f₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f₁, f₂] at hv; have := e.isLt; omega
  rw [edeg_eq]
  have hset : {f : Fin (G.m + S.card) | (Multigraph.mk (subdivideEdgesEnds G S)).Inc f w} =
      {f₁, f₂} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.inc_iff]
    dsimp only [subdivideEdgesEnds]
    constructor
    · intro hf
      by_cases hflt : f.1 < G.m
      · simp only [hflt, ↓reduceDIte] at hf
        by_cases hS : (⟨f.1, hflt⟩ : Fin G.m) ∈ S
        · simp only [hS, ↓reduceDIte, Sym2.mem_iff] at hf
          rcases hf with h1 | h2
          · exfalso; have hv := congrArg Fin.val h1; dsimp only [w] at hv
            have := (edgeEndA G ⟨f.1, hflt⟩).isLt; omega
          · left
            have hv := congrArg Fin.val h2; dsimp only [w] at hv
            have hk : subdivEquiv S ⟨⟨f.1, hflt⟩, hS⟩ = k := Fin.ext (by omega)
            have he' : (⟨⟨f.1, hflt⟩, hS⟩ : {e : Fin G.m // e ∈ S}) = (subdivEquiv S).symm k :=
              (subdivEquiv S).injective (by rw [hk, Equiv.apply_symm_apply])
            exact Fin.ext (congrArg (fun x : {e : Fin G.m // e ∈ S} ↦ x.1.1) he')
        · simp only [hS, ↓reduceDIte, Sym2.mem_iff] at hf
          exfalso
          rcases hf with h1 | h2
          · have hv := congrArg Fin.val h1; dsimp only [w] at hv
            have := (edgeEndA G ⟨f.1, hflt⟩).isLt; omega
          · have hv := congrArg Fin.val h2; dsimp only [w] at hv
            have := (edgeEndB G ⟨f.1, hflt⟩).isLt; omega
      · simp only [hflt, ↓reduceDIte, Sym2.mem_iff] at hf
        rcases hf with h1 | h2
        · right; have hv := congrArg Fin.val h1; dsimp only [w] at hv
          exact Fin.ext (by dsimp only [f₂]; omega)
        · exfalso; have hv := congrArg Fin.val h2; dsimp only [w] at hv
          have := (edgeEndB G ((subdivEquiv S).symm ⟨f.1 - G.m, by have := f.isLt; omega⟩).1).isLt
          omega
    · rintro (rfl | rfl)
      · have hflt : f₁.1 < G.m := e.isLt
        simp only [hflt, ↓reduceDIte]
        have heS' : (⟨f₁.1, hflt⟩ : Fin G.m) ∈ S := heS
        simp only [heS', ↓reduceDIte, Sym2.mem_iff]
        right; apply Fin.ext; dsimp only [w]
        have heq : subdivEquiv S ⟨⟨f₁.1, hflt⟩, heS'⟩ = k := (subdivEquiv S).apply_symm_apply k
        rw [heq]
      · have hflt : ¬ f₂.1 < G.m := by dsimp only [f₂]; omega
        simp only [hflt, ↓reduceDIte, Sym2.mem_iff]
        left; exact Fin.ext (by dsimp only [w, f₂]; omega)
  rw [hset, Set.ncard_pair hf12]

/-- Every subdivision vertex has vertex-degree `2`. -/
theorem vdeg_subdivideEdges_new (G : FinMultigraph) (S : Finset (Fin G.m)) (k : Fin S.card) :
    vdeg (subdivideEdges G S).graph (⟨G.n + k.1, by omega⟩ : Fin (G.n + S.card)) = 2 := by
  classical
  have hle : vdeg (subdivideEdges G S).graph (⟨G.n + k.1, by omega⟩ : Fin (G.n + S.card)) ≤ 2 :=
    (vdeg_le_edeg _ _).trans (edeg_subdivideEdges_new G S k).le
  dsimp only [subdivideEdges] at hle ⊢
  let w : Fin (G.n + S.card) := ⟨G.n + k.1, by omega⟩
  let e : Fin G.m := ((subdivEquiv S).symm k).1
  have heS : e ∈ S := ((subdivEquiv S).symm k).2
  let a : Fin (G.n + S.card) := ⟨(edgeEndA G e).1, by omega⟩
  let b : Fin (G.n + S.card) := ⟨(edgeEndB G e).1, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [a, b] at hv
    exact edgeEnd_ne G e (Fin.ext hv)
  have hge : 2 ≤ vdeg (Multigraph.mk (subdivideEdgesEnds G S)) w := by
    rw [vdeg_eq]
    calc 2 = ({a, b} : Set (Fin (G.n + S.card))).ncard := (Set.ncard_pair hab).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
          rcases hz with rfl | rfl
          · refine ⟨fun h ↦ by
                have hv := congrArg Fin.val h; dsimp only [w, a] at hv
                have := (edgeEndA G e).isLt; omega,
              ⟨e.1, by omega⟩, ?_⟩
            change subdivideEdgesEnds G S ⟨e.1, by omega⟩ = s(w, a)
            dsimp only [subdivideEdgesEnds]
            have hflt : e.1 < G.m := e.isLt
            simp only [hflt, ↓reduceDIte]
            have heS' : (⟨e.1, hflt⟩ : Fin G.m) ∈ S := heS
            simp only [heS', ↓reduceDIte]
            rw [Sym2.eq_swap]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext rfl)
            dsimp only [w]
            have heq : subdivEquiv S ⟨⟨e.1, hflt⟩, heS'⟩ = k := (subdivEquiv S).apply_symm_apply k
            rw [heq]
          · refine ⟨fun h ↦ by
                have hv := congrArg Fin.val h; dsimp only [w, b] at hv
                have := (edgeEndB G e).isLt; omega,
              ⟨G.m + k.1, by omega⟩, ?_⟩
            change subdivideEdgesEnds G S ⟨G.m + k.1, by omega⟩ = s(w, b)
            dsimp only [subdivideEdgesEnds]
            have hflt : ¬ G.m + k.1 < G.m := by omega
            simp only [hflt, ↓reduceDIte]
            have hkeq : (⟨G.m + k.1 - G.m, by omega⟩ : Fin S.card) = k :=
              Fin.ext (by dsimp only; omega)
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (by dsimp only [w]; omega))
              (Fin.ext (by dsimp only [b]; rw [hkeq]))) (Set.toFinite _)
  change vdeg (Multigraph.mk (subdivideEdgesEnds G S)) w ≤ 2 at hle
  change vdeg (Multigraph.mk (subdivideEdgesEnds G S)) w = 2
  omega

/-- Subdividing edges of a simple multigraph preserves simplicity. -/
theorem IsSimpleMultigraph.subdivideEdges {G : FinMultigraph} (hS : IsSimpleMultigraph G)
    (S : Finset (Fin G.m)) : IsSimpleMultigraph (subdivideEdges G S) := by
  classical
  intro f₁ f₂ heq
  change subdivideEdgesEnds G S f₁ = subdivideEdgesEnds G S f₂ at heq
  dsimp only [subdivideEdgesEnds] at heq
  by_cases h1 : f₁.1 < G.m <;> by_cases h2 : f₂.1 < G.m
  · simp only [h1, h2, ↓reduceDIte] at heq
    by_cases s1 : (⟨f₁.1, h1⟩ : Fin G.m) ∈ S <;> by_cases s2 : (⟨f₂.1, h2⟩ : Fin G.m) ∈ S
    · simp only [s1, s2, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · have hk : subdivEquiv S ⟨⟨f₁.1, h1⟩, s1⟩ = subdivEquiv S ⟨⟨f₂.1, h2⟩, s2⟩ :=
          Fin.ext (by have hv := congrArg Fin.val hb; dsimp only at hv; omega)
        exact Fin.ext (congrArg (fun x : {e : Fin G.m // e ∈ S} ↦ x.1.1)
          ((subdivEquiv S).injective hk))
      · exfalso; have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
    · simp only [s1, s2, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨_, hb⟩ | ⟨_, hb⟩
      · have hv := congrArg Fin.val hb; dsimp only at hv
        have := (edgeEndB G ⟨f₂.1, h2⟩).isLt; omega
      · have hv := congrArg Fin.val hb; dsimp only at hv
        have := (edgeEndA G ⟨f₂.1, h2⟩).isLt; omega
    · simp only [s1, s2, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · have hv := congrArg Fin.val hb; dsimp only at hv
        have := (edgeEndB G ⟨f₁.1, h1⟩).isLt; omega
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
    · simp only [s1, s2, ↓reduceDIte, Sym2.eq_iff] at heq
      have hG : G.graph.ends ⟨f₁.1, h1⟩ = G.graph.ends ⟨f₂.1, h2⟩ := by
        rw [(edgeEnd_isLink G ⟨f₁.1, h1⟩).ends_eq, (edgeEnd_isLink G ⟨f₂.1, h2⟩).ends_eq,
          Sym2.eq_iff]
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp only at hva hvb
          exact Or.inl ⟨Fin.ext hva, Fin.ext hvb⟩
        · have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp only at hva hvb
          exact Or.inr ⟨Fin.ext hva, Fin.ext hvb⟩
      have hfeq := congrArg Fin.val (hS ⟨f₁.1, h1⟩ ⟨f₂.1, h2⟩ hG); dsimp only at hfeq
      exact Fin.ext hfeq
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hf2lt : f₂.1 < G.m + S.card := f₂.isLt
    by_cases s1 : (⟨f₁.1, h1⟩ : Fin G.m) ∈ S
    · simp only [s1, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
      · have hv1 := congrArg Fin.val hb; dsimp only at hv1
        have hk : subdivEquiv S ⟨⟨f₁.1, h1⟩, s1⟩ = ⟨f₂.1 - G.m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have he : ((subdivEquiv S).symm ⟨f₂.1 - G.m, by omega⟩).1 = ⟨f₁.1, h1⟩ := by
          rw [← hk, Equiv.symm_apply_apply]
        have hv2 := congrArg Fin.val ha; dsimp only at hv2
        rw [he] at hv2
        exact edgeEnd_ne G ⟨f₁.1, h1⟩ (Fin.ext hv2)
    · simp only [s1, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
      · have hv := congrArg Fin.val hb; dsimp only at hv
        have := (edgeEndB G ⟨f₁.1, h1⟩).isLt; omega
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hf1lt : f₁.1 < G.m + S.card := f₁.isLt
    by_cases s2 : (⟨f₂.1, h2⟩ : Fin G.m) ∈ S
    · simp only [s2, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₂.1, h2⟩).isLt; omega
      · have hv1 := congrArg Fin.val ha; dsimp only at hv1
        have hk : subdivEquiv S ⟨⟨f₂.1, h2⟩, s2⟩ = ⟨f₁.1 - G.m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have he : ((subdivEquiv S).symm ⟨f₁.1 - G.m, by omega⟩).1 = ⟨f₂.1, h2⟩ := by
          rw [← hk, Equiv.symm_apply_apply]
        have hv2 := congrArg Fin.val hb; dsimp only at hv2
        rw [he] at hv2
        exact edgeEnd_ne G ⟨f₂.1, h2⟩ (Fin.ext hv2.symm)
    · simp only [s2, ↓reduceDIte, Sym2.eq_iff] at heq
      exfalso
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndA G ⟨f₂.1, h2⟩).isLt; omega
      · have hv := congrArg Fin.val ha; dsimp only at hv
        have := (edgeEndB G ⟨f₂.1, h2⟩).isLt; omega
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; exact Fin.ext (by omega)
    · exfalso; have hv := congrArg Fin.val ha; dsimp only at hv
      have := (edgeEndB G ((subdivEquiv S).symm ⟨f₂.1 - G.m, by have := f₂.isLt; omega⟩).1).isLt
      omega

/-- Full 1-subdivision always produces a simple multigraph (even when `G` has parallel edges). -/
theorem isSimpleMultigraph_fullSubdiv (G : FinMultigraph) : IsSimpleMultigraph (fullSubdiv G) := by
  classical
  intro f₁ f₂ heq
  have hf1lt : f₁.1 < G.m + (Finset.univ : Finset (Fin G.m)).card := f₁.isLt
  have hf2lt : f₂.1 < G.m + (Finset.univ : Finset (Fin G.m)).card := f₂.isLt
  change subdivideEdgesEnds G Finset.univ f₁ = subdivideEdgesEnds G Finset.univ f₂ at heq
  dsimp only [subdivideEdgesEnds] at heq
  by_cases h1 : f₁.1 < G.m <;> by_cases h2 : f₂.1 < G.m
  · simp only [h1, h2, Finset.mem_univ, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
    · have hk : subdivEquiv Finset.univ ⟨⟨f₁.1, h1⟩, Finset.mem_univ _⟩ =
          subdivEquiv Finset.univ ⟨⟨f₂.1, h2⟩, Finset.mem_univ _⟩ :=
        Fin.ext (by have hv := congrArg Fin.val hb; dsimp only at hv; omega)
      exact Fin.ext (congrArg (fun x : {e : Fin G.m // e ∈ Finset.univ} ↦ x.1.1)
        ((subdivEquiv Finset.univ).injective hk))
    · exfalso; have hv := congrArg Fin.val ha; dsimp only at hv
      have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
  · simp only [h1, h2, Finset.mem_univ, ↓reduceDIte, Sym2.eq_iff] at heq
    exfalso
    rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; have := (edgeEndA G ⟨f₁.1, h1⟩).isLt; omega
    · have hv1 := congrArg Fin.val hb; dsimp only at hv1
      have hk : subdivEquiv Finset.univ ⟨⟨f₁.1, h1⟩, Finset.mem_univ _⟩ =
          ⟨f₂.1 - G.m, by omega⟩ := Fin.ext (by dsimp only; omega)
      have he : ((subdivEquiv Finset.univ).symm ⟨f₂.1 - G.m, by omega⟩).1 = ⟨f₁.1, h1⟩ := by
        rw [← hk, Equiv.symm_apply_apply]
      have hv2 := congrArg Fin.val ha; dsimp only at hv2
      rw [he] at hv2
      exact edgeEnd_ne G ⟨f₁.1, h1⟩ (Fin.ext hv2)
  · simp only [h1, h2, Finset.mem_univ, ↓reduceDIte, Sym2.eq_iff] at heq
    exfalso
    rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; have := (edgeEndA G ⟨f₂.1, h2⟩).isLt; omega
    · have hv1 := congrArg Fin.val ha; dsimp only at hv1
      have hk : subdivEquiv Finset.univ ⟨⟨f₂.1, h2⟩, Finset.mem_univ _⟩ =
          ⟨f₁.1 - G.m, by omega⟩ := Fin.ext (by dsimp only; omega)
      have he : ((subdivEquiv Finset.univ).symm ⟨f₁.1 - G.m, by omega⟩).1 = ⟨f₂.1, h2⟩ := by
        rw [← hk, Equiv.symm_apply_apply]
      have hv2 := congrArg Fin.val hb; dsimp only at hv2
      rw [he] at hv2
      exact edgeEnd_ne G ⟨f₂.1, h2⟩ (Fin.ext hv2.symm)
  · simp only [h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have hv := congrArg Fin.val ha; dsimp only at hv; exact Fin.ext (by omega)
    · exfalso; have hv := congrArg Fin.val ha; dsimp only at hv
      have := (edgeEndB G ((subdivEquiv Finset.univ).symm ⟨f₂.1 - G.m, by omega⟩).1).isLt
      omega

/-- In `weakSubdiv G`, no two adjacent vertices both have edge-degree at least `3`. -/
theorem weakSubdiv_no_adj_edeg_ge_three (G : FinMultigraph) :
    ∀ u v : Fin (weakSubdiv G).n, (weakSubdiv G).graph.Adj u v →
      3 ≤ edeg (weakSubdiv G).graph u → 3 ≤ edeg (weakSubdiv G).graph v → False := by
  classical
  let S := Finset.univ.filter fun e : Fin G.m ↦ ∀ v ∈ G.graph.ends e, 3 ≤ edeg G.graph v
  change ∀ u v : Fin (subdivideEdges G S).n, (subdivideEdges G S).graph.Adj u v →
    3 ≤ edeg (subdivideEdges G S).graph u → 3 ≤ edeg (subdivideEdges G S).graph v → False
  intro u v huv hu hv
  have huLt : u.1 < G.n + S.card := u.isLt
  have hvLt : v.1 < G.n + S.card := v.isLt
  have hult : u.1 < G.n := by
    by_contra hge
    have hdeg := edeg_subdivideEdges_new G S ⟨u.1 - G.n, by omega⟩
    have hu_eq : (⟨G.n + (u.1 - G.n), by omega⟩ : Fin (G.n + S.card)) = u :=
      Fin.ext (by dsimp only; omega)
    rw [hu_eq] at hdeg; omega
  have hvlt : v.1 < G.n := by
    by_contra hge
    have hdeg := edeg_subdivideEdges_new G S ⟨v.1 - G.n, by omega⟩
    have hv_eq : (⟨G.n + (v.1 - G.n), by omega⟩ : Fin (G.n + S.card)) = v :=
      Fin.ext (by dsimp only; omega)
    rw [hv_eq] at hdeg; omega
  rcases ((subdivideEdges G S).graph.adj_iff).mp huv with ⟨_, f, hf⟩
  change subdivideEdgesEnds G S ⟨f.1, f.isLt⟩ = s(⟨u.1, huLt⟩, ⟨v.1, hvLt⟩) at hf
  dsimp only [subdivideEdgesEnds] at hf
  by_cases hflt : f.1 < G.m
  · simp only [hflt, ↓reduceDIte] at hf
    by_cases heS : (⟨f.1, hflt⟩ : Fin G.m) ∈ S
    · simp only [heS, ↓reduceDIte, Sym2.eq_iff] at hf
      rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := congrArg Fin.val h2; dsimp only at this; omega
      · have := congrArg Fin.val h2; dsimp only at this; omega
    · simp only [heS, ↓reduceDIte, Sym2.eq_iff] at hf
      let e : Fin G.m := ⟨f.1, hflt⟩
      have hu_deg : 3 ≤ edeg G.graph ⟨u.1, hult⟩ := by
        have h1 := edeg_subdivideEdges_orig G S ⟨u.1, hult⟩
        have hueq : (⟨u.1, by omega⟩ : Fin (G.n + S.card)) = u := Fin.ext rfl
        rw [hueq] at h1; omega
      have hv_deg : 3 ≤ edeg G.graph ⟨v.1, hvlt⟩ := by
        have h1 := edeg_subdivideEdges_orig G S ⟨v.1, hvlt⟩
        have hveq : (⟨v.1, by omega⟩ : Fin (G.n + S.card)) = v := Fin.ext rfl
        rw [hveq] at h1; omega
      apply heS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
      rw [(edgeEnd_isLink G e).ends_eq, Sym2.mem_iff] at hw
      rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only at hv1 hv2
        rcases hw with rfl | rfl
        · rwa [show edgeEndA G e = ⟨u.1, hult⟩ from Fin.ext hv1]
        · rwa [show edgeEndB G e = ⟨v.1, hvlt⟩ from Fin.ext hv2]
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only at hv1 hv2
        rcases hw with rfl | rfl
        · rwa [show edgeEndA G e = ⟨v.1, hvlt⟩ from Fin.ext hv1]
        · rwa [show edgeEndB G e = ⟨u.1, hult⟩ from Fin.ext hv2]
  · simp only [hflt, ↓reduceDIte, Sym2.eq_iff] at hf
    rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h1; dsimp only at this; omega
    · have := congrArg Fin.val h1; dsimp only at this; omega

/-- Subgraph transport under `subdivideEdges`: if `φ : H ↪ G` is a subgraph embedding and
`S_H` is the preimage of `S_G` under `φ.toEdge`, then `subdivideEdges H S_H` is a subgraph of
`subdivideEdges G S_G`. -/
theorem subdivideEdges_subgraph_of_subgraph {H G : FinMultigraph}
    (φ : Multigraph.Hom H.graph G.graph) (hφv : Function.Injective φ.toVertex)
    (hφe : Function.Injective φ.toEdge) (S_G : Finset (Fin G.m)) :
    IsMultigraphSubgraph
      (subdivideEdges H (Finset.univ.filter fun e : Fin H.m ↦ φ.toEdge e ∈ S_G)).graph
      (subdivideEdges G S_G).graph := by
  classical
  let S_H : Finset (Fin H.m) := Finset.univ.filter fun e : Fin H.m ↦ φ.toEdge e ∈ S_G
  let vMap : Fin (H.n + S_H.card) → Fin (G.n + S_G.card) := fun x ↦
    if hx : x.1 < H.n then
      ⟨(φ.toVertex ⟨x.1, hx⟩).1, by omega⟩
    else
      let k : Fin S_H.card := ⟨x.1 - H.n, by omega⟩
      let e : Fin H.m := ((subdivEquiv S_H).symm k).1
      have heG : φ.toEdge e ∈ S_G := (Finset.mem_filter.mp ((subdivEquiv S_H).symm k).2).2
      ⟨G.n + (subdivEquiv S_G ⟨φ.toEdge e, heG⟩).1, by omega⟩
  have hlink_map : ∀ e : Fin H.m,
      (φ.toVertex (edgeEndA H e) = edgeEndA G (φ.toEdge e) ∧
        φ.toVertex (edgeEndB H e) = edgeEndB G (φ.toEdge e)) ∨
      (φ.toVertex (edgeEndA H e) = edgeEndB G (φ.toEdge e) ∧
        φ.toVertex (edgeEndB H e) = edgeEndA G (φ.toEdge e)) := by
    intro e
    have h1 := (φ.map_ends e).symm
    rw [(edgeEnd_isLink H e).ends_eq, (edgeEnd_isLink G (φ.toEdge e)).ends_eq,
      Sym2.map_mk, Sym2.eq_iff] at h1
    exact h1
  let eMap : Fin (H.m + S_H.card) → Fin (G.m + S_G.card) := fun f ↦
    if hf : f.1 < H.m then
      let e : Fin H.m := ⟨f.1, hf⟩
      if he : e ∈ S_H then
        have heG : φ.toEdge e ∈ S_G := (Finset.mem_filter.mp he).2
        if φ.toVertex (edgeEndA H e) = edgeEndA G (φ.toEdge e) then
          ⟨(φ.toEdge e).1, by omega⟩
        else
          ⟨G.m + (subdivEquiv S_G ⟨φ.toEdge e, heG⟩).1, by omega⟩
      else
        ⟨(φ.toEdge e).1, by omega⟩
    else
      let k : Fin S_H.card := ⟨f.1 - H.m, by omega⟩
      let e : Fin H.m := ((subdivEquiv S_H).symm k).1
      have heG : φ.toEdge e ∈ S_G := (Finset.mem_filter.mp ((subdivEquiv S_H).symm k).2).2
      if φ.toVertex (edgeEndA H e) = edgeEndA G (φ.toEdge e) then
        ⟨G.m + (subdivEquiv S_G ⟨φ.toEdge e, heG⟩).1, by omega⟩
      else
        ⟨(φ.toEdge e).1, by omega⟩
  have hvInj : Function.Injective vMap := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    dsimp only [vMap] at hv
    by_cases hx : x.1 < H.n <;> by_cases hy : y.1 < H.n
    · simp only [hx, hy, ↓reduceDIte] at hv
      have hxeq := congrArg Fin.val (hφv (Fin.ext hv)); dsimp only at hxeq
      exact Fin.ext hxeq
    · simp only [hx, hy, ↓reduceDIte] at hv
      have := (φ.toVertex ⟨x.1, hx⟩).isLt; omega
    · simp only [hx, hy, ↓reduceDIte] at hv
      have := (φ.toVertex ⟨y.1, hy⟩).isLt; omega
    · simp only [hx, hy, ↓reduceDIte] at hv
      have hkG : subdivEquiv S_G ⟨φ.toEdge ((subdivEquiv S_H).symm ⟨x.1 - H.n, by omega⟩).1, _⟩ =
          subdivEquiv S_G ⟨φ.toEdge ((subdivEquiv S_H).symm ⟨y.1 - H.n, by omega⟩).1, _⟩ :=
        Fin.ext (by omega)
      have heqE : ((subdivEquiv S_H).symm ⟨x.1 - H.n, by omega⟩).1 =
          ((subdivEquiv S_H).symm ⟨y.1 - H.n, by omega⟩).1 :=
        hφe (congrArg Subtype.val ((subdivEquiv S_G).injective hkG))
      have hkH : (⟨x.1 - H.n, by omega⟩ : Fin S_H.card) = ⟨y.1 - H.n, by omega⟩ :=
        (subdivEquiv S_H).symm.injective (Subtype.ext heqE)
      have hkv := congrArg Fin.val hkH; dsimp only at hkv
      exact Fin.ext (by omega)
  have heInj : Function.Injective eMap := by
    intro f₁ f₂ hf
    have hv := congrArg Fin.val hf
    dsimp only [eMap] at hv
    have hlt_eq : ∀ (a b : Fin H.m), (φ.toEdge a).1 = (φ.toEdge b).1 → a = b :=
      fun a b h ↦ hφe (Fin.ext h)
    have hsub_eq : ∀ (a b : {e : Fin H.m // e ∈ S_H}),
        G.m + (subdivEquiv S_G ⟨φ.toEdge a.1, (Finset.mem_filter.mp a.2).2⟩).1 =
        G.m + (subdivEquiv S_G ⟨φ.toEdge b.1, (Finset.mem_filter.mp b.2).2⟩).1 → a = b := by
      intro a b h
      have hk : subdivEquiv S_G ⟨φ.toEdge a.1, (Finset.mem_filter.mp a.2).2⟩ =
          subdivEquiv S_G ⟨φ.toEdge b.1, (Finset.mem_filter.mp b.2).2⟩ := Fin.ext (by omega)
      exact Subtype.ext (hφe (congrArg Subtype.val ((subdivEquiv S_G).injective hk)))
    by_cases h1 : f₁.1 < H.m <;> by_cases h2 : f₂.1 < H.m
    · simp only [h1, h2, ↓reduceDIte] at hv
      by_cases s1 : (⟨f₁.1, h1⟩ : Fin H.m) ∈ S_H <;> by_cases s2 : (⟨f₂.1, h2⟩ : Fin H.m) ∈ S_H
      · simp only [s1, s2, ↓reduceDIte] at hv
        by_cases c1 : φ.toVertex (edgeEndA H ⟨f₁.1, h1⟩) = edgeEndA G (φ.toEdge ⟨f₁.1, h1⟩) <;>
          by_cases c2 : φ.toVertex (edgeEndA H ⟨f₂.1, h2⟩) = edgeEndA G (φ.toEdge ⟨f₂.1, h2⟩)
        · simp only [c1, c2, ↓reduceIte] at hv
          have hfeq := congrArg Fin.val (hlt_eq _ _ hv); dsimp only at hfeq; exact Fin.ext hfeq
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₁.1, h1⟩).isLt; omega
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₂.1, h2⟩).isLt; omega
        · simp only [c1, c2, ↓reduceIte] at hv
          exact Fin.ext (congrArg (fun x : {e : Fin H.m // e ∈ S_H} ↦ x.1.1)
            (hsub_eq ⟨⟨f₁.1, h1⟩, s1⟩ ⟨⟨f₂.1, h2⟩, s2⟩ hv))
      · simp only [s1, s2, ↓reduceDIte] at hv
        by_cases c1 : φ.toVertex (edgeEndA H ⟨f₁.1, h1⟩) = edgeEndA G (φ.toEdge ⟨f₁.1, h1⟩)
        · simp only [c1, ↓reduceIte] at hv
          have hfeq := congrArg Fin.val (hlt_eq _ _ hv); dsimp only at hfeq; exact Fin.ext hfeq
        · simp only [c1, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₂.1, h2⟩).isLt; omega
      · simp only [s1, s2, ↓reduceDIte] at hv
        by_cases c2 : φ.toVertex (edgeEndA H ⟨f₂.1, h2⟩) = edgeEndA G (φ.toEdge ⟨f₂.1, h2⟩)
        · simp only [c2, ↓reduceIte] at hv
          have hfeq := congrArg Fin.val (hlt_eq _ _ hv); dsimp only at hfeq; exact Fin.ext hfeq
        · simp only [c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₁.1, h1⟩).isLt; omega
      · simp only [s1, s2, ↓reduceDIte] at hv
        have hfeq := congrArg Fin.val (hlt_eq _ _ hv); dsimp only at hfeq; exact Fin.ext hfeq
    · simp only [h1, h2, ↓reduceDIte] at hv
      exfalso
      let e₂ : {e : Fin H.m // e ∈ S_H} := (subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩
      by_cases s1 : (⟨f₁.1, h1⟩ : Fin H.m) ∈ S_H
      · simp only [s1, ↓reduceDIte] at hv
        by_cases c1 : φ.toVertex (edgeEndA H ⟨f₁.1, h1⟩) = edgeEndA G (φ.toEdge ⟨f₁.1, h1⟩) <;>
          by_cases c2 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1) =
            edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1)
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₁.1, h1⟩).isLt; omega
        · simp only [c1, c2, ↓reduceIte] at hv
          have heq := hlt_eq ⟨f₁.1, h1⟩ e₂.1 hv
          exact c2 (by rw [← heq]; exact c1)
        · simp only [c1, c2, ↓reduceIte] at hv
          have heq : (⟨f₁.1, h1⟩ : Fin H.m) = e₂.1 :=
            congrArg Subtype.val (hsub_eq ⟨⟨f₁.1, h1⟩, s1⟩ e₂ hv)
          dsimp only [e₂] at heq
          exact c1 (by rw [heq]; exact c2)
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge e₂.1).isLt; omega
      · simp only [s1, ↓reduceDIte] at hv
        by_cases c2 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1) =
          edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1)
        · simp only [c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₁.1, h1⟩).isLt; omega
        · simp only [c2, ↓reduceIte] at hv
          have heq := hlt_eq ⟨f₁.1, h1⟩ e₂.1 hv
          exact s1 (heq ▸ e₂.2)
    · simp only [h1, h2, ↓reduceDIte] at hv
      exfalso
      let e₁ : {e : Fin H.m // e ∈ S_H} := (subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩
      by_cases s2 : (⟨f₂.1, h2⟩ : Fin H.m) ∈ S_H
      · simp only [s2, ↓reduceDIte] at hv
        by_cases c1 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1) =
            edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1) <;>
          by_cases c2 : φ.toVertex (edgeEndA H ⟨f₂.1, h2⟩) = edgeEndA G (φ.toEdge ⟨f₂.1, h2⟩)
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₂.1, h2⟩).isLt; omega
        · simp only [c1, c2, ↓reduceIte] at hv
          have heq : e₁.1 = (⟨f₂.1, h2⟩ : Fin H.m) :=
            congrArg Subtype.val (hsub_eq e₁ ⟨⟨f₂.1, h2⟩, s2⟩ hv)
          dsimp only [e₁] at heq
          exact c2 (by rw [← heq]; exact c1)
        · simp only [c1, c2, ↓reduceIte] at hv
          have heq := hlt_eq e₁.1 ⟨f₂.1, h2⟩ hv
          exact c1 (by rw [heq]; exact c2)
        · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge e₁.1).isLt; omega
      · simp only [s2, ↓reduceDIte] at hv
        by_cases c1 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1) =
          edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1)
        · simp only [c1, ↓reduceIte] at hv; have := (φ.toEdge ⟨f₂.1, h2⟩).isLt; omega
        · simp only [c1, ↓reduceIte] at hv
          have heq := hlt_eq e₁.1 ⟨f₂.1, h2⟩ hv
          exact s2 (heq ▸ e₁.2)
    · simp only [h1, h2, ↓reduceDIte] at hv
      let e₁ : {e : Fin H.m // e ∈ S_H} := (subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩
      let e₂ : {e : Fin H.m // e ∈ S_H} := (subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩
      by_cases c1 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1) =
          edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₁.1 - H.m, by omega⟩).1) <;>
        by_cases c2 : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1) =
          edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f₂.1 - H.m, by omega⟩).1)
      · simp only [c1, c2, ↓reduceIte] at hv
        have heq := hsub_eq e₁ e₂ hv
        have hk : (⟨f₁.1 - H.m, by omega⟩ : Fin S_H.card) = ⟨f₂.1 - H.m, by omega⟩ :=
          (subdivEquiv S_H).symm.injective heq
        have hkv := congrArg Fin.val hk; dsimp only at hkv
        exact Fin.ext (by omega)
      · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge e₂.1).isLt; omega
      · simp only [c1, c2, ↓reduceIte] at hv; have := (φ.toEdge e₁.1).isLt; omega
      · simp only [c1, c2, ↓reduceIte] at hv
        have heq : e₁ = e₂ := Subtype.ext (hlt_eq e₁.1 e₂.1 hv)
        have hk : (⟨f₁.1 - H.m, by omega⟩ : Fin S_H.card) = ⟨f₂.1 - H.m, by omega⟩ :=
          (subdivEquiv S_H).symm.injective heq
        have hkv := congrArg Fin.val hk; dsimp only at hkv
        exact Fin.ext (by omega)
  refine isMultigraphSubgraph_iff.mpr ⟨⟨vMap, eMap, fun f ↦ ?_⟩, hvInj, heInj⟩
  let f' : Fin (H.m + S_H.card) := ⟨f.1, f.isLt⟩
  change subdivideEdgesEnds G S_G (eMap f') = Sym2.map vMap (subdivideEdgesEnds H S_H f')
  dsimp only [eMap, subdivideEdgesEnds]
  by_cases hf : f'.1 < H.m
  · simp only [hf, ↓reduceDIte]
    by_cases he : (⟨f'.1, hf⟩ : Fin H.m) ∈ S_H
    · have heG : φ.toEdge ⟨f'.1, hf⟩ ∈ S_G := (Finset.mem_filter.mp he).2
      simp only [he, ↓reduceDIte, Sym2.map_mk]
      have haLt : (edgeEndA H ⟨f'.1, hf⟩).1 < H.n := (edgeEndA H ⟨f'.1, hf⟩).isLt
      have hwGe : ¬ H.n + (subdivEquiv S_H ⟨⟨f'.1, hf⟩, he⟩).1 < H.n := by omega
      have hsubH : (⟨H.n + (subdivEquiv S_H ⟨⟨f'.1, hf⟩, he⟩).1 - H.n, by omega⟩ :
          Fin S_H.card) = subdivEquiv S_H ⟨⟨f'.1, hf⟩, he⟩ := Fin.ext (by dsimp only; omega)
      by_cases hc : φ.toVertex (edgeEndA H ⟨f'.1, hf⟩) = edgeEndA G (φ.toEdge ⟨f'.1, hf⟩)
      · simp only [hc, ↓reduceIte]
        have hltG : (φ.toEdge ⟨f'.1, hf⟩).1 < G.m := (φ.toEdge ⟨f'.1, hf⟩).isLt
        simp only [hltG, ↓reduceDIte]
        have heG' : (⟨(φ.toEdge ⟨f'.1, hf⟩).1, hltG⟩ : Fin G.m) ∈ S_G := heG
        simp only [heG', ↓reduceDIte]
        dsimp only [vMap]
        simp only [haLt, hwGe, ↓reduceDIte]
        refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (congrArg Fin.val hc).symm) (Fin.ext ?_)
        dsimp only; rw [hsubH, Equiv.symm_apply_apply]
      · simp only [hc, ↓reduceIte]
        have hltG : ¬ G.m + (subdivEquiv S_G ⟨φ.toEdge ⟨f'.1, hf⟩, heG⟩).1 < G.m := by omega
        simp only [hltG, ↓reduceDIte]
        have hsubG : (⟨G.m + (subdivEquiv S_G ⟨φ.toEdge ⟨f'.1, hf⟩, heG⟩).1 - G.m, by omega⟩ :
            Fin S_G.card) = subdivEquiv S_G ⟨φ.toEdge ⟨f'.1, hf⟩, heG⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [vMap]
        simp only [haLt, hwGe, ↓reduceDIte]
        rw [Sym2.eq_swap]
        have hcb : φ.toVertex (edgeEndA H ⟨f'.1, hf⟩) = edgeEndB G (φ.toEdge ⟨f'.1, hf⟩) :=
          (hlink_map ⟨f'.1, hf⟩).elim (fun h ↦ (hc h.1).elim) (fun h ↦ h.1)
        refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [hsubG, Equiv.symm_apply_apply]; exact (congrArg Fin.val hcb).symm
        · dsimp only; rw [hsubH, Equiv.symm_apply_apply]; dsimp only; omega
    · have heG : φ.toEdge ⟨f'.1, hf⟩ ∉ S_G :=
        fun h ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [he, ↓reduceDIte, Sym2.map_mk]
      have hltG : (φ.toEdge ⟨f'.1, hf⟩).1 < G.m := (φ.toEdge ⟨f'.1, hf⟩).isLt
      simp only [hltG, ↓reduceDIte]
      have heG' : (⟨(φ.toEdge ⟨f'.1, hf⟩).1, hltG⟩ : Fin G.m) ∉ S_G := heG
      simp only [heG', ↓reduceDIte]
      have haLt : (edgeEndA H ⟨f'.1, hf⟩).1 < H.n := (edgeEndA H ⟨f'.1, hf⟩).isLt
      have hbLt : (edgeEndB H ⟨f'.1, hf⟩).1 < H.n := (edgeEndB H ⟨f'.1, hf⟩).isLt
      dsimp only [vMap]
      simp only [haLt, hbLt, ↓reduceDIte]
      rcases hlink_map ⟨f'.1, hf⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (fun x y ↦ s(x, y))
          (Fin.ext (congrArg Fin.val h1).symm) (Fin.ext (congrArg Fin.val h2).symm)
      · rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y ↦ s(x, y))
          (Fin.ext (congrArg Fin.val h1).symm) (Fin.ext (congrArg Fin.val h2).symm)
  · simp only [hf, ↓reduceDIte, Sym2.map_mk]
    have hkLt : f'.1 - H.m < S_H.card := by have := f'.isLt; omega
    have heS : ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1 ∈ S_H :=
      ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).2
    have heG : φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1 ∈ S_G :=
      (Finset.mem_filter.mp heS).2
    have hbLt : (edgeEndB H ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1).1 < H.n :=
      (edgeEndB H _).isLt
    have hwGe : ¬ H.n + (f'.1 - H.m) < H.n := by omega
    have hsubH : (⟨H.n + (f'.1 - H.m) - H.n, by omega⟩ : Fin S_H.card) =
        ⟨f'.1 - H.m, hkLt⟩ := Fin.ext (by dsimp only; omega)
    by_cases hc : φ.toVertex (edgeEndA H ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1) =
        edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1)
    · simp only [hc, ↓reduceIte]
      have hltG : ¬ G.m + (subdivEquiv S_G
          ⟨φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1, heG⟩).1 < G.m := by omega
      simp only [hltG, ↓reduceDIte]
      have hsubG : (⟨G.m + (subdivEquiv S_G
          ⟨φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1, heG⟩).1 - G.m, by omega⟩ :
          Fin S_G.card) = subdivEquiv S_G
            ⟨φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1, heG⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only [vMap]
      simp only [hbLt, hwGe, ↓reduceDIte]
      have hcb : φ.toVertex (edgeEndB H ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1) =
          edgeEndB G (φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1) :=
        (hlink_map _).elim (fun h ↦ h.2)
          (fun h ↦ (edgeEnd_ne G _ (hc.symm.trans h.1)).elim)
      refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only; rw [hsubH]; omega
      · dsimp only; rw [hsubG, Equiv.symm_apply_apply]; exact (congrArg Fin.val hcb).symm
    · simp only [hc, ↓reduceIte]
      have hltG : (φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1).1 < G.m :=
        (φ.toEdge _).isLt
      simp only [hltG, ↓reduceDIte]
      have heG' : (⟨(φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1).1, hltG⟩ :
          Fin G.m) ∈ S_G := heG
      simp only [heG', ↓reduceDIte]
      dsimp only [vMap]
      simp only [hbLt, hwGe, ↓reduceDIte]
      rw [Sym2.eq_swap]
      have hcb : φ.toVertex (edgeEndB H ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1) =
          edgeEndA G (φ.toEdge ((subdivEquiv S_H).symm ⟨f'.1 - H.m, hkLt⟩).1) :=
        (hlink_map _).elim (fun h ↦ (hc h.1).elim) (fun h ↦ h.2)
      refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        refine congrArg (fun x ↦ G.n + (subdivEquiv S_G x).1) (Subtype.ext (Fin.ext ?_))
        dsimp only
        exact congrArg (fun y : Fin S_H.card ↦ (φ.toEdge ((subdivEquiv S_H).symm y).1).1)
          hsubH.symm
      · exact (congrArg Fin.val hcb).symm

end SubdivideEdges

end Papers.arxiv_2112_07524
