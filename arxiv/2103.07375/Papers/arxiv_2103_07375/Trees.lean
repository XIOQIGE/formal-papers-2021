module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.ExtremalBounds
public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension

import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Fractional Metric Dimension and Fractional Edge Dimension of Trees

This module formalizes the tree results from Section 3 of Eunjeong Yi, *On the edge dimension and
fractional edge dimension of graphs* (`arXiv:2103.07375`):

1. **Bipartite fractional comparison principle**: on any finite connected bipartite graph $G$,
   every vertex resolving function is an edge resolving function, yielding
   $\mathrm{edim}_f(G) \le \dim_f(G)$.
2. **Exterior major vertex partition and terminal subtrees**: defines $M_1(T)$, $M_2(T)$,
   $ex_1(T)$, $V(T_w)$, and $E(T_w)$ on canonical `SimpleGraph` trees, building on
   `SimpleGraph.terminalLeafSet`, `SimpleGraph.terminalDegree`, and
   `SimpleGraph.exteriorBranchSet`.
3. **Tree edge-resolving subtree lemma (`\label{lemma_tree2}`)**: for any finite tree $T$ with
   $ex(T) \ge 2$, $w \in M_2(T)$, $e_1 \in E(T_w)$, and $e_2 \in E(T) \setminus E(T_w)$, either
   $V(T_w) \subseteq R_e\{e_1, e_2\}$ or $V(T_{w'}) \subseteq R_e\{e_1, e_2\}$ for some
   $w' \in M_2(T) \setminus \{w\}$.
4. **Exact fractional dimensions of trees (`\label{dim_frac_graph}`(a), `\label{edim_frac_tree}`)**:
   $\dim_f(T) = (\sigma(T) - ex_1(T)) / 2$ for every finite tree of order at least $2$, and
   $\mathrm{edim}_f(T) = (\sigma(T) - ex_1(T)) / 2 = \dim_f(T)$ for every finite tree of order at
   least $3$.

## Main declarations

* `Connected.isEdgeResolvingFun_of_isBipartite`,
  `Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite`.
* `exteriorMajorDegOneSet`, `exteriorMajorDegGeTwoSet`, `exteriorMajorDegOneCount`,
  `terminalSubtreeVerts`, `terminalSubtreeEdges`.
* `lemma_tree2`: subtree edge-resolving dichotomy on trees with $ex(T) \ge 2$.
* `tree_fractionalMetricDim_eq`, `tree_fractionalEdgeMetricDim_eq`,
  `tree_fractionalEdgeMetricDim_eq_fractionalMetricDim`.

## Source correspondence

* Section 3 (`main.tex:726-732`, `\label{dim_frac_graph}`(a)): `exteriorMajorDegOneSet`,
  `exteriorMajorDegGeTwoSet`, `exteriorMajorDegOneCount`, `terminalSubtreeVerts`,
  `terminalSubtreeEdges`, `tree_fractionalMetricDim_eq`.
* Section 3 (`main.tex:759-787`, `\label{lemma_tree2}`, `\label{edim_frac_tree}`): `lemma_tree2`,
  `tree_fractionalEdgeMetricDim_eq`, `tree_fractionalEdgeMetricDim_eq_fractionalMetricDim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

universe u

/-! ### 1. Bipartite Fractional Metric-to-Edge-Metric Comparison -/

section BipartiteFractional

variable {V : Type u}

private lemma bool_pair_align_of_ne {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma dist_eq_edgeDist_or_succ_of_adj {G : SimpleGraph V} (w : V) {a b : V}
    (hadj : G.Adj a b) :
    G.dist w a = G.edgeDist w s(a, b) ∨ G.dist w a = G.edgeDist w s(a, b) + 1 := by
  rw [SimpleGraph.edgeDist_mk]
  by_cases hreach : G.Reachable w a
  · have hdiff := hadj.diff_dist_adj (u := w)
    omega
  · have hreachb : ¬ G.Reachable w b := fun hb ↦ hreach (hb.trans hadj.symm.reachable)
    rw [dist_eq_zero_of_not_reachable hreach, dist_eq_zero_of_not_reachable hreachb]
    omega

private lemma Connected.dist_eq_of_edgeDist_eq_of_color_eq {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring Bool) {w x₁ x₂ y₁ y₂ : V}
    (hx : G.Adj x₁ x₂) (hy : G.Adj y₁ y₂) (hcol : c x₁ = c y₁)
    (hdist : G.edgeDist w s(x₁, x₂) = G.edgeDist w s(y₁, y₂)) :
    G.dist w x₁ = G.dist w y₁ := by
  have hx_mem := dist_eq_edgeDist_or_succ_of_adj w hx
  have hy_mem := dist_eq_edgeDist_or_succ_of_adj w hy
  rw [hdist] at hx_mem
  have hev : ∀ z : V, Even (G.dist w z) ↔ c w = c z := fun z ↦ by
    obtain ⟨p, hp⟩ := (hconn w z).exists_walk_length_eq_dist
    rw [← hp]
    simpa using c.even_length_iff_congr p
  have heven : Even (G.dist w x₁) ↔ Even (G.dist w y₁) := by
    rw [hev x₁, hev y₁, hcol]
  rcases hx_mem with h1 | h1 <;> rcases hy_mem with h2 | h2
  · exact h1.trans h2.symm
  · exfalso; rw [h1, h2, Nat.even_add_one] at heven; tauto
  · exfalso; rw [h1, h2, Nat.even_add_one] at heven; tauto
  · exact h1.trans h2.symm

/-- On any finite connected bipartite simple graph $G$, every vertex resolving function is also an
edge resolving function. -/
theorem Connected.isEdgeResolvingFun_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {g : V → ℝ} (hg : G.IsResolvingFun g) :
    G.IsEdgeResolvingFun g := by
  classical
  obtain ⟨c2⟩ := hbip
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c2
  refine ⟨hg.1, fun e₁ e₂ he ↦ ?_⟩
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ x₁ x₂ =>
    induction s₂ using Sym2.ind with
    | _ y₁ y₂ =>
      have hx : G.Adj x₁ x₂ := hs₁
      have hy : G.Adj y₁ y₂ := hs₂
      have sub_of_align : ∀ {a₁ a₂ b₁ b₂ : V}, G.Adj a₁ a₂ → G.Adj b₁ b₂ →
          s(a₁, a₂) ≠ s(b₁, b₂) → c a₁ = c b₁ → c a₂ = c b₂ →
          1 ≤ ∑ z ∈ G.edgeResolvingFinset s(a₁, a₂) s(b₁, b₂), g z := by
        intro a₁ a₂ b₁ b₂ ha hb hne_s hc1 hc2
        by_cases h1 : a₁ ≠ b₁
        · refine (hg.one_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun z _ _ ↦ hg.nonneg z)
          intro w hw
          rw [G.mem_vertexResolvingFinset_iff, ← G.mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist] at hw
          rw [G.mem_edgeResolvingFinset_iff, ← G.mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
          exact fun heq ↦ hw (Connected.dist_eq_of_edgeDist_eq_of_color_eq hconn c ha hb hc1 heq)
        · push Not at h1
          have h2 : a₂ ≠ b₂ := fun h2 ↦ hne_s (by rw [h1, h2])
          refine (hg.one_le_sum h2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun z _ _ ↦ hg.nonneg z)
          intro w hw
          rw [G.mem_vertexResolvingFinset_iff, ← G.mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist] at hw
          rw [G.mem_edgeResolvingFinset_iff, ← G.mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
          intro heq
          have heq' : G.edgeDist w s(a₂, a₁) = G.edgeDist w s(b₂, b₁) := by
            simpa only [Sym2.eq_swap] using heq
          exact hw
            (Connected.dist_eq_of_edgeDist_eq_of_color_eq hconn c ha.symm hb.symm hc2 heq')
      have hne_s : s(x₁, x₂) ≠ s(y₁, y₂) := fun h ↦ he (Subtype.ext h)
      rcases bool_pair_align_of_ne (c.valid hx) (c.valid hy) with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · exact sub_of_align hx hy hne_s hc1 hc2
      · have hne_swap : s(x₁, x₂) ≠ s(y₂, y₁) := by
          rwa [Sym2.eq_swap (a := y₂)]
        simpa only [Sym2.eq_swap (a := y₂)] using sub_of_align hx hy.symm hne_swap hc1 hc2

/-- On any finite connected bipartite simple graph $G$, $\mathrm{edim}_f(G) \le \dim_f(G)$. -/
theorem Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.fractionalEdgeMetricDim ≤ G.fractionalMetricDim := by
  obtain ⟨g, hg, hsum⟩ := G.exists_isResolvingFun_sum_eq_fractionalMetricDim
  exact (G.fractionalEdgeMetricDim_le_sum
    (Connected.isEdgeResolvingFun_of_isBipartite hconn hbip hg)).trans_eq hsum

/-- Every tree is bipartite (two-colorable by root distance parity). -/
theorem isTree_isBipartite {T : SimpleGraph V} (hT : T.IsTree) : T.IsBipartite := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  refine ⟨Coloring.mk (fun x ↦ (⟨T.dist v₀ x % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro x y hadj heq
  have hmod : T.dist v₀ x % 2 = T.dist v₀ y % 2 := congrArg Fin.val heq
  have hbr : T.IsBridge s(x, y) := hT.isBridge_of_adj hadj
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y v₀ with hx | hy
  · have hd := hbr.dist_eq_add_one_add_of_adj hadj hx (T.self_mem_bridgeReachSet y x)
    rw [SimpleGraph.dist_self, add_zero] at hd
    omega
  · have hbr' : T.IsBridge s(y, x) := hT.isBridge_of_adj hadj.symm
    have hd := hbr'.dist_eq_add_one_add_of_adj hadj.symm hy (T.self_mem_bridgeReachSet x y)
    rw [SimpleGraph.dist_self, add_zero] at hd
    omega

end BipartiteFractional

/-! ### 2. Exterior Major Subsets and Terminal Subtrees of Trees -/

section TreeDefinitions

variable {V : Type u}

/-- The set $M_1(T)$ of exterior major vertices of $T$ having terminal degree $1$. -/
def exteriorMajorDegOneSet (T : SimpleGraph V) : Set V :=
  {w ∈ T.exteriorBranchSet | T.terminalDegree w = 1}

/-- The set $M_2(T)$ of exterior major vertices of $T$ having terminal degree at least $2$. -/
def exteriorMajorDegGeTwoSet (T : SimpleGraph V) : Set V :=
  {w ∈ T.exteriorBranchSet | 2 ≤ T.terminalDegree w}

/-- The count $ex_1(T) = |M_1(T)|$ of exterior major vertices of $T$ of terminal degree $1$. -/
noncomputable def exteriorMajorDegOneCount (T : SimpleGraph V) : ℕ :=
  (exteriorMajorDegOneSet T).ncard

/-- Membership characterization for `exteriorMajorDegOneSet T`. -/
theorem mem_exteriorMajorDegOneSet {T : SimpleGraph V} {w : V} :
    w ∈ exteriorMajorDegOneSet T ↔ w ∈ T.exteriorBranchSet ∧ T.terminalDegree w = 1 := by
  rfl

/-- Definitional expansion of `exteriorMajorDegOneCount T` as `(exteriorMajorDegOneSet T).ncard`. -/
theorem exteriorMajorDegOneCount_def (T : SimpleGraph V) :
    exteriorMajorDegOneCount T = (exteriorMajorDegOneSet T).ncard := by
  rfl

/-- The vertex set $V(T_v)$ of the terminal subtree $T_v$ associated with $v$: $v$ together with all
vertices lying on shortest paths in $T$ between $v$ and its terminal leaves $L(v)$. -/
def terminalSubtreeVerts (T : SimpleGraph V) (v : V) : Set V :=
  {v} ∪ {x : V | ∃ u ∈ T.terminalLeafSet v, T.dist v x + T.dist x u = T.dist v u}

/-- The edge set $E(T_v) \subseteq E(T)$ of edges of $T$ having both endpoints in $V(T_v)$. -/
def terminalSubtreeEdges (T : SimpleGraph V) (v : V) : Set T.edgeSet :=
  {e : T.edgeSet | ∀ z ∈ e.1, z ∈ terminalSubtreeVerts T v}

/-- Partition of `T.exteriorBranchSet` into $M_1(T)$ and $M_2(T)$. -/
theorem exteriorBranchSet_eq_union (T : SimpleGraph V) :
    T.exteriorBranchSet = exteriorMajorDegOneSet T ∪ exteriorMajorDegGeTwoSet T := by
  ext w
  simp only [Set.mem_union, exteriorMajorDegOneSet, exteriorMajorDegGeTwoSet, Set.mem_ofPred_eq]
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hpos : 0 < T.terminalDegree w := hw.terminalDegree_pos
  by_cases h1 : T.terminalDegree w = 1
  · exact Or.inl ⟨hw, h1⟩
  · exact Or.inr ⟨hw, by omega⟩

/-- $M_1(T)$ and $M_2(T)$ are disjoint. -/
theorem disjoint_exteriorMajorDegOneSet_exteriorMajorDegGeTwoSet (T : SimpleGraph V) :
    Disjoint (exteriorMajorDegOneSet T) (exteriorMajorDegGeTwoSet T) := by
  refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
  have h1 : T.terminalDegree w = 1 := hw1.2
  have h2 : 2 ≤ T.terminalDegree w := hw2.2
  omega

private noncomputable def termStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : V :=
  Classical.choose (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)

private lemma termStep_adj {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : T.Adj v (termStep hT h) :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.1

private lemma mem_bridgeReachSet_termStep {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (h : T.IsTerminalLeafOf v u) : u ∈ T.bridgeReachSet (termStep hT h) v :=
  (Classical.choose_spec (hT.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf h)).1.2

/-- In a finite tree $T$, a branch `T.bridgeReachSet y v` containing a terminal leaf $u \in L(v)$
consists precisely of the non-$v$ vertices on the shortest path from $v$ to $u$. -/
private lemma mem_terminal_bridgeReachSet_iff_dist_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u y x : V} (hu : T.IsTerminalLeafOf v u) (hy : T.Adj v y)
    (hu_mem : u ∈ T.bridgeReachSet y v) :
    x ∈ T.bridgeReachSet y v ↔ x ≠ v ∧ T.dist v x + T.dist x u = T.dist v u := by
  classical
  cases nonempty_fintype V
  refine ⟨fun hx_mem ↦ ?_, fun ⟨hxv, hsum⟩ ↦ ?_⟩
  · have hxv : x ≠ v := fun hEq ↦
      (hT.isBridge_of_adj hy).notMem_bridgeReachSet_swap (hEq ▸ hx_mem)
    refine ⟨hxv, ?_⟩
    -- Prove by induction on `T.dist x u`? Even cleaner: walk/ancestor in rooted tree `(T, v)`!
    -- Every vertex in `T.bridgeReachSet y v` has degree ≤ 2 in `T`, and `u` is the unique leaf!
    -- Use `hT.confluent v x u`:
    have hu_sec : hT.IsAncestor v y u :=
      hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hy ▸ hu_mem)
    have hx_sec : hT.IsAncestor v y x :=
      hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector hy ▸ hx_mem)
    let c := hT.confluent v x u
    have hc_sec : hT.IsAncestor v y c := hT.isAncestor_confluent_iff.mpr ⟨hx_sec, hu_sec⟩
    have hc_mem : c ∈ T.bridgeReachSet y v := hT.bridgeReachSet_eq_sector hy ▸ hc_sec
    have hcv : c ≠ v := fun hEq ↦
      (hT.isBridge_of_adj hy).notMem_bridgeReachSet_swap (hEq ▸ hc_mem)
    by_cases hcx : c = x
    · have hxu : hT.IsAncestor v x u := by
        simpa [c, hcx] using hT.confluent_isAncestor_right v x u
      exact hT.isAncestor_iff_dist_add_dist_eq.mp hxu
    · exfalso
      by_cases hcu : c = u
      · have hux : hT.IsAncestor v u x := by
          simpa [c, hcu] using hT.confluent_isAncestor_left v x u
        have hux_ne : u ≠ x := fun hEq ↦ hcx (hcu.trans hEq)
        obtain ⟨z, ⟨hz_ch, -⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := u) (v := x)).mp ⟨hux, hux_ne.symm⟩
        have hp_ch : hT.IsChild v (hT.treeParent v u) u := hT.isChild_treeParent hu.ne
        have hne_pz : hT.treeParent v u ≠ z := fun h ↦ by
          have h1 := hp_ch.vertexLength_eq
          have h2 := hz_ch.vertexLength_eq
          rw [h] at h1
          omega
        exact hu.isLeaf.eq_of_adj hp_ch.adj.symm hz_ch.adj |> hne_pz
      · obtain ⟨y₁, ⟨hy₁_ch, hx_s1⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := c) (v := x)).mp
            ⟨hT.confluent_isAncestor_left v x u, Ne.symm hcx⟩
        obtain ⟨y₂, ⟨hy₂_ch, hu_s2⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := c) (v := u)).mp
            ⟨hT.confluent_isAncestor_right v x u, Ne.symm hcu⟩
        have hy12 : y₁ ≠ y₂ := fun hEq ↦ by
          subst hEq
          have hle :=
            hT.vertexLength_le_of_isAncestor (hT.isAncestor_confluent_iff.mpr ⟨hx_s1, hu_s2⟩)
          have hlen := hy₁_ch.vertexLength_eq
          rw [show hT.confluent v x u = c from rfl] at hle
          omega
        have hp_ch : hT.IsChild v (hT.treeParent v c) c := hT.isChild_treeParent hcv
        have hpy1 : hT.treeParent v c ≠ y₁ := fun h ↦ by
          have h1 := hp_ch.vertexLength_eq; have h2 := hy₁_ch.vertexLength_eq; rw [h] at h1; omega
        have hpy2 : hT.treeParent v c ≠ y₂ := fun h ↦ by
          have h1 := hp_ch.vertexLength_eq; have h2 := hy₂_ch.vertexLength_eq; rw [h] at h1; omega
        have hc_br : T.IsBranchVertex c :=
          ⟨hT.treeParent v c, y₁, y₂, hp_ch.adj.symm, hy₁_ch.adj, hy₂_ch.adj, hpy1, hpy2, hy12⟩
        exact hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet hu hy hu_mem hc_mem hc_br
  · by_contra hx_not
    have hx_swap : x ∈ T.bridgeReachSet v y :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hy.symm) x).mpr hx_not
    have hbr : T.IsBridge s(v, y) := hT.isBridge_of_adj hy
    have hxu := hbr.dist_eq_add_one_add_of_adj hy hx_swap hu_mem
    have hvu := hbr.dist_eq_add_one_add_of_adj hy (T.self_mem_bridgeReachSet v y) hu_mem
    rw [SimpleGraph.dist_self, zero_add] at hvu
    have hpos : 0 < T.dist v x := hT.connected.pos_dist_of_ne hxv.symm
    rw [T.dist_comm (u := x) (v := v)] at hxu
    omega

/-- Decomposition of $V(T_v)$ into $\{v\}$ and the disjoint terminal branches attached to $v$. -/
private lemma terminalSubtreeVerts_eq_insert_biUnion [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) :
    terminalSubtreeVerts T v =
      insert v (⋃ (u : V) (hu : u ∈ T.terminalLeafSet v), T.bridgeReachSet (termStep hT hu) v) := by
  ext x
  simp only [terminalSubtreeVerts, Set.singleton_union, Set.mem_insert_iff, Set.mem_ofPred_eq,
    Set.mem_iUnion]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp only [hxv, false_or]
    refine ⟨fun ⟨u, hu, hsum⟩ ↦ ⟨u, hu,
      (mem_terminal_bridgeReachSet_iff_dist_eq hT hu (termStep_adj hT hu)
        (mem_bridgeReachSet_termStep hT hu)).mpr ⟨hxv, hsum⟩⟩,
      fun ⟨u, hu, hx_mem⟩ ↦ ⟨u, hu,
        ((mem_terminal_bridgeReachSet_iff_dist_eq hT hu (termStep_adj hT hu)
          (mem_bridgeReachSet_termStep hT hu)).mp hx_mem).2⟩⟩

/-- Every non-$v$ vertex of $V(T_v)$ is not a branch vertex of $T$. -/
private lemma not_isBranchVertex_of_mem_terminalSubtreeVerts_ne [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v x : V} (hx : x ∈ terminalSubtreeVerts T v) (hxv : x ≠ v) :
    ¬ T.IsBranchVertex x := by
  rw [terminalSubtreeVerts_eq_insert_biUnion hT v, Set.mem_insert_iff] at hx
  rcases hx with rfl | hx_u
  · exact (hxv rfl).elim
  · simp only [Set.mem_iUnion] at hx_u
    obtain ⟨u, hu, hx_mem⟩ := hx_u
    exact hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet hu (termStep_adj hT hu)
      (mem_bridgeReachSet_termStep hT hu) hx_mem

/-- For distinct vertices $v_1 \ne v_2$, their terminal subtrees $V(T_{v_1})$ and $V(T_{v_2})$
are disjoint whenever both $v_1, v_2$ are branch vertices of $T$. -/
private lemma disjoint_terminalSubtreeVerts_of_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ v₂ : V} (hv₁ : T.IsBranchVertex v₁) (hv₂ : T.IsBranchVertex v₂) (hne : v₁ ≠ v₂) :
    Disjoint (terminalSubtreeVerts T v₁) (terminalSubtreeVerts T v₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  by_cases hx1 : x = v₁
  · subst hx1
    exact not_isBranchVertex_of_mem_terminalSubtreeVerts_ne hT hx₂ hne hv₁
  · by_cases hx2 : x = v₂
    · subst hx2
      exact not_isBranchVertex_of_mem_terminalSubtreeVerts_ne hT hx₁ hne.symm hv₂
    · rw [terminalSubtreeVerts_eq_insert_biUnion hT v₁, Set.mem_insert_iff] at hx₁
      rw [terminalSubtreeVerts_eq_insert_biUnion hT v₂, Set.mem_insert_iff] at hx₂
      have hx₁' := hx₁.resolve_left hx1
      have hx₂' := hx₂.resolve_left hx2
      simp only [Set.mem_iUnion] at hx₁' hx₂'
      obtain ⟨u₁, hu₁, hm₁⟩ := hx₁'
      obtain ⟨u₂, hu₂, hm₂⟩ := hx₂'
      have hpair : (v₁, u₁) ≠ (v₂, u₂) := fun h ↦ hne (Prod.mk.inj h).1
      exact Set.disjoint_left.mp (hT.disjoint_terminal_bridgeReachSet_of_ne hu₁ hu₂
        (termStep_adj hT hu₁) (mem_bridgeReachSet_termStep hT hu₁)
        (termStep_adj hT hu₂) (mem_bridgeReachSet_termStep hT hu₂) hpair) hm₁ hm₂

end TreeDefinitions

/-! ### 3. Bridge-Branch Helper Lemmas and Subtree Edge-Resolving Dichotomy -/

section TreeSubtreeLemma

variable {V : Type u}

private lemma exists_isLeaf_in_bridgeReachSet [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u z : V} (huz : T.Adj u z) : ∃ ℓ ∈ T.bridgeReachSet z u, T.IsLeaf ℓ := by
  classical
  cases nonempty_fintype V
  obtain ⟨ℓ, hℓF, hℓ_max⟩ := Finset.exists_max_image (T.bridgeReachSet z u).toFinset (T.dist u)
    ⟨z, Set.mem_toFinset.mpr (T.self_mem_bridgeReachSet z u)⟩
  have hℓ : ℓ ∈ T.bridgeReachSet z u := Set.mem_toFinset.mp hℓF
  have hℓu : ℓ ≠ u := fun hEq ↦ (hT.isBridge_of_adj huz).notMem_bridgeReachSet_swap (hEq ▸ hℓ)
  have hp : hT.IsChild u (hT.treeParent u ℓ) ℓ := hT.isChild_treeParent hℓu
  refine ⟨ℓ, hℓ, hT.treeParent u ℓ, hp.adj.symm, fun w hwℓ ↦ ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hwℓ with hch | hch
  · have hℓ_sec : hT.IsAncestor u z ℓ :=
      hT.mem_sector_iff.mp (hT.bridgeReachSet_eq_sector huz ▸ hℓ)
    have hw_mem : w ∈ T.bridgeReachSet z u :=
      hT.bridgeReachSet_eq_sector huz ▸ hT.isAncestor_trans hℓ_sec hch.isAncestor
    have hle := hℓ_max w (Set.mem_toFinset.mpr hw_mem)
    have hstep := (hT.isChild_iff_adj_and_dist_eq.mp hch).2
    omega
  · exact hch.unique_parent hp

private lemma isTerminalLeafOf_of_no_branch_in_bridgeReachSet {T : SimpleGraph V} (hT : T.IsTree)
    {b z ℓ : V} (hb : T.IsBranchVertex b) (hbz : T.Adj b z)
    (hno : ∀ w ∈ T.bridgeReachSet z b, ¬ T.IsBranchVertex w)
    (hℓ_mem : ℓ ∈ T.bridgeReachSet z b) (hℓ : T.IsLeaf ℓ) : T.IsTerminalLeafOf b ℓ := by
  refine ⟨hb, hℓ, fun w hwb hne ↦ ?_⟩
  have hbr : T.IsBridge s(z, b) := hT.isBridge_of_adj hbz.symm
  have hw_swap : w ∈ T.bridgeReachSet b z :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr w).mpr fun hw ↦ hno w hw hwb
  have hd_w := hbr.dist_eq_add_one_add_of_adj hbz.symm hℓ_mem hw_swap
  have hd_b := hbr.dist_eq_add_one_add_of_adj hbz.symm hℓ_mem (T.self_mem_bridgeReachSet b z)
  have hpos : 0 < T.dist b w := hT.connected.pos_dist_of_ne hne.symm
  rw [SimpleGraph.dist_self, add_zero] at hd_b
  omega

/-- If a bridge reachability set `T.bridgeReachSet z u` (`T.Adj u z`) in a finite tree contains at
least one branch vertex, then it contains a vertex $b \in M_2(T)$ together with two distinct
terminal leaves $\ell_1 \ne \ell_2$ of $b$ both lying inside `T.bridgeReachSet z u`. -/
private lemma exists_M2_and_two_leaves_in_bridgeReachSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u z : V} (huz : T.Adj u z)
    (hex : ∃ c ∈ T.bridgeReachSet z u, T.IsBranchVertex c) :
    ∃ b ∈ exteriorMajorDegGeTwoSet T ∩ T.bridgeReachSet z u,
      ∃ ℓ₁ ℓ₂ : V, ℓ₁ ≠ ℓ₂ ∧
        ℓ₁ ∈ T.terminalLeafSet b ∩ T.bridgeReachSet z u ∧
        ℓ₂ ∈ T.terminalLeafSet b ∩ T.bridgeReachSet z u := by
  classical
  cases nonempty_fintype V
  obtain ⟨c₀, hc₀_mem, hc₀_br⟩ := hex
  let F := (T.bridgeReachSet z u ∩ T.branchVertexSet).toFinset
  obtain ⟨b, hbF, hb_max⟩ := Finset.exists_max_image F (T.dist u)
    ⟨c₀, Set.mem_toFinset.mpr ⟨hc₀_mem, hc₀_br⟩⟩
  obtain ⟨hb_reach, hb_br⟩ : b ∈ T.bridgeReachSet z u ∧ T.IsBranchVertex b :=
    Set.mem_toFinset.mp hbF
  have hbu : u ≠ b := fun hEq ↦
    (hT.isBridge_of_adj huz).notMem_bridgeReachSet_swap (hEq ▸ hb_reach)
  have hu_compl : u ∈ ({b}ᶜ : Set V) := hbu
  rw [← hT.biUnion_bridgeReachSet_neighborSet b, Set.mem_iUnion₂] at hu_compl
  obtain ⟨y₀, hy₀, hu_y₀⟩ := hu_compl
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hb_br
  obtain ⟨y₁, y₂, hy_ne, hy₁0, hy₂0, hy₁_adj, hy₂_adj⟩ :
      ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ≠ y₀ ∧ y₂ ≠ y₀ ∧ T.Adj b y₁ ∧ T.Adj b y₂ := by
    by_cases h1 : a₁ = y₀
    · subst h1; exact ⟨a₂, a₃, h23, h12.symm, h13.symm, ha₂, ha₃⟩
    · by_cases h2 : a₂ = y₀
      · subst h2; exact ⟨a₁, a₃, h13, h1, h23.symm, ha₁, ha₃⟩
      · exact ⟨a₁, a₂, h12, h1, h2, ha₁, ha₂⟩
  have sub_zu : ∀ {y : V}, T.Adj b y → y ≠ y₀ → T.bridgeReachSet y b ⊆ T.bridgeReachSet z u := by
    intro y hy hy0 s hs
    by_contra hs_not
    have hs_swap : s ∈ T.bridgeReachSet u z :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj huz.symm) s).mpr hs_not
    have hbr_uz : T.IsBridge s(u, z) := hT.isBridge_of_adj huz
    have hd_sb := hbr_uz.dist_eq_add_one_add_of_adj huz hs_swap hb_reach
    have hd_ub := hbr_uz.dist_eq_add_one_add_of_adj huz (T.self_mem_bridgeReachSet u z) hb_reach
    rw [SimpleGraph.dist_self, zero_add] at hd_ub
    have hd_us := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₀ hy hy0.symm hu_y₀ hs
    have hd_uy₀ := (hT.isBridge_of_adj hy₀).dist_eq_add_one_add_of_adj hy₀
      (T.self_mem_bridgeReachSet b y₀) hu_y₀
    rw [SimpleGraph.dist_self, zero_add, T.dist_comm (u := b) (v := u),
      T.dist_comm (u := y₀) (v := u)] at hd_uy₀
    have hd_bs := (hT.isBridge_of_adj hy).dist_eq_add_one_add_of_adj hy
      (T.self_mem_bridgeReachSet b y) hs
    rw [SimpleGraph.dist_self, zero_add, T.dist_comm (u := b) (v := s)] at hd_bs
    rw [T.dist_comm (u := u) (v := s)] at hd_us
    omega
  have no_br :
      ∀ {y : V}, T.Adj b y → y ≠ y₀ → ∀ w ∈ T.bridgeReachSet y b, ¬ T.IsBranchVertex w := by
    intro y hy hy0 w hw hwb
    have hw_zu : w ∈ T.bridgeReachSet z u := sub_zu hy hy0 hw
    have hle : T.dist u w ≤ T.dist u b := hb_max w (Set.mem_toFinset.mpr ⟨hw_zu, hwb⟩)
    have hd_uw := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₀ hy hy0.symm hu_y₀ hw
    have hd_uy₀ := (hT.isBridge_of_adj hy₀).dist_eq_add_one_add_of_adj hy₀
      (T.self_mem_bridgeReachSet b y₀) hu_y₀
    rw [SimpleGraph.dist_self, zero_add, T.dist_comm (u := b) (v := u),
      T.dist_comm (u := y₀) (v := u)] at hd_uy₀
    omega
  obtain ⟨ℓ₁, hℓ₁_m, hℓ₁_l⟩ := exists_isLeaf_in_bridgeReachSet hT hy₁_adj
  obtain ⟨ℓ₂, hℓ₂_m, hℓ₂_l⟩ := exists_isLeaf_in_bridgeReachSet hT hy₂_adj
  have hℓ₁_t : ℓ₁ ∈ T.terminalLeafSet b :=
    isTerminalLeafOf_of_no_branch_in_bridgeReachSet hT hb_br hy₁_adj
      (no_br hy₁_adj hy₁0) hℓ₁_m hℓ₁_l
  have hℓ₂_t : ℓ₂ ∈ T.terminalLeafSet b :=
    isTerminalLeafOf_of_no_branch_in_bridgeReachSet hT hb_br hy₂_adj
      (no_br hy₂_adj hy₂0) hℓ₂_m hℓ₂_l
  have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun hEq ↦ Set.disjoint_left.mp
    (hT.pairwise_disjoint_bridgeReachSet_neighborSet b (i := ⟨y₁, hy₁_adj⟩) (j := ⟨y₂, hy₂_adj⟩)
      (fun h ↦ hy_ne (congrArg Subtype.val h))) hℓ₁_m (hEq ▸ hℓ₂_m)
  have hdeg2 : 2 ≤ T.terminalDegree b := by
    have hle := Set.ncard_le_ncard (Set.pair_subset hℓ₁_t hℓ₂_t) (Set.toFinite _)
    rwa [Set.ncard_pair hℓ_ne, ← terminalDegree_def] at hle
  have hb_M2 : b ∈ exteriorMajorDegGeTwoSet T := ⟨⟨hb_br, by omega⟩, hdeg2⟩
  exact ⟨b, ⟨hb_M2, hb_reach⟩, ℓ₁, ℓ₂, hℓ_ne,
    ⟨hℓ₁_t, sub_zu hy₁_adj hy₁0 hℓ₁_m⟩, ⟨hℓ₂_t, sub_zu hy₂_adj hy₂0 hℓ₂_m⟩⟩

/-- Triangle inequality for `edgeDist` on any connected simple graph. -/
private lemma Connected.edgeDist_le_dist_add_edgeDist {G : SimpleGraph V} (hconn : G.Connected)
    (x u : V) (e : Sym2 V) : G.edgeDist x e ≤ G.dist x u + G.edgeDist u e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.edgeDist_mk]
    have h1 := hconn.dist_triangle (u := x) (v := u) (w := a)
    have h2 := hconn.dist_triangle (u := x) (v := u) (w := b)
    omega

/-- In a finite tree $T$, for any vertex $u$, any $x \in V(T_u)$, and any edge
$e \in E(T) \setminus E(T_u)$, every shortest walk from $x$ to $e$ passes through $u$:
`T.edgeDist x e.1 = T.dist x u + T.edgeDist u e.1`. -/
private lemma edgeDist_eq_dist_add_edgeDist_of_notMem_terminalSubtreeEdges [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {u x : V} (hx : x ∈ terminalSubtreeVerts T u)
    {e : T.edgeSet} (he : e ∉ terminalSubtreeEdges T u) :
    T.edgeDist x e.1 = T.dist x u + T.edgeDist u e.1 := by
  rw [terminalSubtreeVerts_eq_insert_biUnion hT u, Set.mem_insert_iff] at hx
  rcases hx with rfl | hx_br
  · simp
  · simp only [Set.mem_iUnion] at hx_br
    obtain ⟨ℓ, hℓ, hx_mem⟩ := hx_br
    let y := termStep hT hℓ
    have hy : T.Adj u y := termStep_adj hT hℓ
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := hs
      have hy_sub : T.bridgeReachSet y u ⊆ terminalSubtreeVerts T u := fun z hz ↦ by
        rw [terminalSubtreeVerts_eq_insert_biUnion hT u]
        exact Set.mem_insert_of_mem u (Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hz⟩)
      have hnot_ab : a ∉ T.bridgeReachSet y u ∧ b ∉ T.bridgeReachSet y u := by
        have hne_s : s(a, b) ≠ s(u, y) := fun hEq ↦ he fun z hz ↦ by
          change z ∈ s(a, b) at hz
          rw [hEq] at hz
          rcases Sym2.mem_iff.mp hz with hz1 | hz2
          · rw [hz1]; exact Set.mem_union_left _ rfl
          · rw [hz2]; exact hy_sub (T.self_mem_bridgeReachSet y u)
        have hne_s' : s(a, b) ≠ s(y, u) := by rw [Sym2.eq_swap (a := y)]; exact hne_s
        refine ⟨fun ha ↦ he fun z hz ↦ ?_, fun hb ↦ he fun z hz ↦ ?_⟩
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hy_sub ha
          · exact hy_sub ((hab.mem_bridgeReachSet_iff hne_s').mp ha)
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hy_sub ((hab.mem_bridgeReachSet_iff hne_s').mpr hb)
          · exact hy_sub hb
      have ha_swap : a ∈ T.bridgeReachSet u y :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
          (hT.isBridge_of_adj hy.symm) a).mpr hnot_ab.1
      have hb_swap : b ∈ T.bridgeReachSet u y :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
          (hT.isBridge_of_adj hy.symm) b).mpr hnot_ab.2
      have hbr_yu : T.IsBridge s(y, u) := hT.isBridge_of_adj hy.symm
      have hxa := hbr_yu.dist_eq_add_one_add_of_adj hy.symm hx_mem ha_swap
      have hxb := hbr_yu.dist_eq_add_one_add_of_adj hy.symm hx_mem hb_swap
      have hxu := hbr_yu.dist_eq_add_one_add_of_adj hy.symm hx_mem (T.self_mem_bridgeReachSet u y)
      rw [SimpleGraph.dist_self, add_zero] at hxu
      dsimp only
      simp only [SimpleGraph.edgeDist_mk]
      omega

/-- Universal subtree edge-resolving criterion: if $e_b \notin E(T_u)$ and
$\mathrm{edgeDist}(u, e_a) < \mathrm{edgeDist}(u, e_b)$, then $V(T_u) \subseteq R_e\{e_a, e_b\}$. -/
private lemma terminalSubtreeVerts_subset_edgeResolvingSet_of_edgeDist_lt [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {u : V} {ea eb : T.edgeSet}
    (heb : eb ∉ terminalSubtreeEdges T u) (hlt : T.edgeDist u ea.1 < T.edgeDist u eb.1) :
    terminalSubtreeVerts T u ⊆ T.edgeResolvingSet ea.1 eb.1 := by
  intro x hx
  rw [hT.connected.mem_edgeResolvingSet_iff_dist]
  have hle := Connected.edgeDist_le_dist_add_edgeDist hT.connected x u ea.1
  have heq := edgeDist_eq_dist_add_edgeDist_of_notMem_terminalSubtreeEdges hT hx heb
  omega

/-- Every vertex of $V(T_w)$ lies on the same side of any edge $s(a, b) \notin E(T_w)$ as $w$. -/
private lemma terminalSubtreeVerts_subset_bridgeReachSet_of_notMem [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {w a b : V} (hab : T.Adj a b)
    (he : (⟨s(a, b), hab⟩ : T.edgeSet) ∉ terminalSubtreeEdges T w)
    (hw : w ∈ T.bridgeReachSet a b) :
    terminalSubtreeVerts T w ⊆ T.bridgeReachSet a b := by
  intro x hx
  by_contra hx_not
  have hx_swap : x ∈ T.bridgeReachSet b a :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
      (hT.isBridge_of_adj hab) x).mpr hx_not
  rw [terminalSubtreeVerts_eq_insert_biUnion hT w, Set.mem_insert_iff] at hx
  rcases hx with rfl | hx_br
  · exact hx_not hw
  · simp only [Set.mem_iUnion] at hx_br
    obtain ⟨ℓ, hℓ, hx_mem⟩ := hx_br
    have hsum : T.dist w x + T.dist x ℓ = T.dist w ℓ :=
      ((mem_terminal_bridgeReachSet_iff_dist_eq hT hℓ (termStep_adj hT hℓ)
        (mem_bridgeReachSet_termStep hT hℓ)).mp hx_mem).2
    have hbr : T.IsBridge s(a, b) := hT.isBridge_of_adj hab
    have hwx := hbr.dist_eq_add_one_add_of_adj hab hw hx_swap
    -- Also check whether ℓ ∈ bridgeReachSet b a or a b:
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap a b ℓ with hℓ_a | hℓ_b
    · have hxℓ := hbr.dist_eq_add_one_add_of_adj hab hℓ_a hx_swap
      have hwℓ_le := hT.connected.dist_triangle (u := w) (v := a) (w := ℓ)
      rw [T.dist_comm (u := ℓ) (v := x), T.dist_comm (u := ℓ) (v := a)] at hxℓ
      omega
    · have hwℓ := hbr.dist_eq_add_one_add_of_adj hab hw hℓ_b
      -- Both a and b lie on the w-ℓ shortest path, so a, b ∈ terminalSubtreeVerts T w!
      have ha_in : a ∈ terminalSubtreeVerts T w := by
        by_cases haw : a = w
        · subst haw; exact Set.mem_union_left _ rfl
        · refine Set.mem_union_right _ ⟨ℓ, hℓ, ?_⟩
          have haℓ := hbr.dist_eq_add_one_add_of_adj hab (T.self_mem_bridgeReachSet a b) hℓ_b
          rw [SimpleGraph.dist_self, zero_add] at haℓ
          omega
      have hb_in : b ∈ terminalSubtreeVerts T w := by
        by_cases hbw : b = w
        · subst hbw; exact Set.mem_union_left _ rfl
        · refine Set.mem_union_right _ ⟨ℓ, hℓ, ?_⟩
          have hwb := hbr.dist_eq_add_one_add_of_adj hab hw (T.self_mem_bridgeReachSet b a)
          rw [SimpleGraph.dist_self, add_zero] at hwb
          omega
      exact he fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ha_in
        · exact hb_in

/-- Subtree edge-resolving dichotomy on finite trees: if $ex(T) \ge 2$, $w \in M_2(T)$,
$e_1 \in E(T_w)$, and $e_2 \in E(T) \setminus E(T_w)$, then either
$V(T_w) \subseteq R_e\{e_1, e_2\}$ or $V(T_{w'}) \subseteq R_e\{e_1, e_2\}$ for some
$w' \in M_2(T) \setminus \{w\}$. -/
theorem lemma_tree2 [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hex : 2 ≤ T.exteriorBranchSet.ncard) {w : V} (hw : w ∈ exteriorMajorDegGeTwoSet T)
    {e₁ e₂ : T.edgeSet} (he₁ : e₁ ∈ terminalSubtreeEdges T w)
    (he₂ : e₂ ∉ terminalSubtreeEdges T w) :
    terminalSubtreeVerts T w ⊆ T.edgeResolvingSet e₁.1 e₂.1 ∨
      ∃ w' ∈ exteriorMajorDegGeTwoSet T \ {w},
        terminalSubtreeVerts T w' ⊆ T.edgeResolvingSet e₁.1 e₂.1 := by
  by_cases hlt_w : T.edgeDist w e₁.1 < T.edgeDist w e₂.1
  · exact Or.inl (terminalSubtreeVerts_subset_edgeResolvingSet_of_edgeDist_lt hT he₂ hlt_w)
  · push Not at hlt_w
    right
    -- Suffices to find w' ∈ M_2(T) \ {w} with T.edgeDist w' e₂.1 < T.edgeDist w' e₁.1!
    suffices hfind : ∃ w' ∈ exteriorMajorDegGeTwoSet T \ {w},
        T.edgeDist w' e₂.1 < T.edgeDist w' e₁.1 by
      obtain ⟨w', ⟨hw'M, hw'ne⟩, hw'lt⟩ := hfind
      have hw'ne' : w' ≠ w := Set.mem_singleton_iff.not.mp hw'ne
      have he₁_not : e₁ ∉ terminalSubtreeEdges T w' := fun he₁' ↦ by
        rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ p q =>
          exact Set.disjoint_left.mp
            (disjoint_terminalSubtreeVerts_of_ne hT hw.1.isBranchVertex hw'M.1.isBranchVertex
              hw'ne'.symm)
            (he₁ p (Sym2.mem_mk_left p q)) (he₁' p (Sym2.mem_mk_left p q))
      refine ⟨w', ⟨hw'M, hw'ne⟩, ?_⟩
      rw [T.edgeResolvingSet_comm]
      exact terminalSubtreeVerts_subset_edgeResolvingSet_of_edgeDist_lt hT he₁_not hw'lt
    -- Orient e₂ = s(a, b) so w ∈ T.bridgeReachSet a b:
    have orient_e2 : ∃ a b : V, ∃ hab : T.Adj a b,
        e₂ = ⟨s(a, b), hab⟩ ∧ w ∈ T.bridgeReachSet a b := by
      rcases e₂ with ⟨s₂, hs₂⟩
      induction s₂ using Sym2.ind with
      | _ a b =>
        rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap a b w with hwa | hwb
        · exact ⟨a, b, hs₂, rfl, hwa⟩
        · exact ⟨b, a, hs₂.symm, Subtype.ext Sym2.eq_swap, hwb⟩
    obtain ⟨a, b, hab, rfl, hw_ab⟩ := orient_e2
    have hTw_ab : terminalSubtreeVerts T w ⊆ T.bridgeReachSet a b :=
      terminalSubtreeVerts_subset_bridgeReachSet_of_notMem hT hab he₂ hw_ab
    -- Every z ∈ T.bridgeReachSet b a has edgeDist z e₂.1 < edgeDist z e₁.1:
    have hlt_on_ba : ∀ z ∈ T.bridgeReachSet b a,
        T.edgeDist z s(a, b) < T.edgeDist z e₁.1 := by
      intro z hz
      have hbr : T.IsBridge s(a, b) := hT.isBridge_of_adj hab
      have hza := hbr.dist_eq_add_one_add_of_adj hab (T.self_mem_bridgeReachSet a b) hz
      rw [SimpleGraph.dist_self, zero_add, T.dist_comm (u := a) (v := z),
        T.dist_comm (u := b) (v := z)] at hza
      have hed2 : T.edgeDist z s(a, b) = T.dist z b := by
        simp only [SimpleGraph.edgeDist_mk]; omega
      rcases e₁ with ⟨s₁, hs₁⟩
      induction s₁ using Sym2.ind with
      | _ p q =>
        have hp_ab : p ∈ T.bridgeReachSet a b := hTw_ab (he₁ p (Sym2.mem_mk_left p q))
        have hq_ab : q ∈ T.bridgeReachSet a b := hTw_ab (he₁ q (Sym2.mem_mk_right p q))
        have hzp := hbr.dist_eq_add_one_add_of_adj hab hp_ab hz
        have hzq := hbr.dist_eq_add_one_add_of_adj hab hq_ab hz
        rw [T.dist_comm (u := p) (v := z), T.dist_comm (u := b) (v := z)] at hzp
        rw [T.dist_comm (u := q) (v := z), T.dist_comm (u := b) (v := z)] at hzq
        dsimp only
        simp only [SimpleGraph.edgeDist_mk] at hed2 ⊢
        omega
    by_cases hex_ba : ∃ c ∈ T.bridgeReachSet b a, T.IsBranchVertex c
    · obtain ⟨w', ⟨hw'M, hw'ba⟩, -⟩ :=
        exists_M2_and_two_leaves_in_bridgeReachSet hT hab hex_ba
      have hw'ne : w' ≠ w := fun hEq ↦
        Set.disjoint_left.mp (hT.isBridge_of_adj hab).disjoint_bridgeReachSet hw_ab (hEq ▸ hw'ba)
      exact ⟨w', ⟨hw'M, hw'ne⟩, hlt_on_ba w' hw'ba⟩
    · -- No branch vertex in bridgeReachSet b a: pick a leaf ℓ ∈ bridgeReachSet b a!
      push Not at hex_ba
      obtain ⟨v_ex, hv_ex⟩ := (Set.ncard_pos (Set.toFinite T.exteriorBranchSet)).mp
        (by omega : 0 < T.exteriorBranchSet.ncard)
      obtain ⟨ℓ, hℓ_ba, hℓ_leaf⟩ := exists_isLeaf_in_bridgeReachSet hT hab
      obtain ⟨u, hu_t, -⟩ := hT.existsUnique_isTerminalLeafOf ⟨v_ex, hv_ex.isBranchVertex⟩ hℓ_leaf
      have hu_br : T.IsBranchVertex u := hu_t.isBranchVertex
      have hu_ab : u ∈ T.bridgeReachSet a b :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
          (hT.isBridge_of_adj hab.symm) u).mpr fun hub ↦ hex_ba u hub hu_br
      -- Show s(a, b) ∈ terminalSubtreeEdges T u:
      have hbr_ab : T.IsBridge s(a, b) := hT.isBridge_of_adj hab
      have huℓ := hbr_ab.dist_eq_add_one_add_of_adj hab hu_ab hℓ_ba
      have ha_Tu : a ∈ terminalSubtreeVerts T u := by
        by_cases hau : a = u
        · subst hau; exact Set.mem_union_left _ rfl
        · refine Set.mem_union_right _ ⟨ℓ, hu_t, ?_⟩
          have haℓ := hbr_ab.dist_eq_add_one_add_of_adj hab (T.self_mem_bridgeReachSet a b) hℓ_ba
          rw [SimpleGraph.dist_self, zero_add] at haℓ
          omega
      have hb_Tu : b ∈ terminalSubtreeVerts T u := by
        by_cases hbu : b = u
        · subst hbu; exact Set.mem_union_left _ rfl
        · refine Set.mem_union_right _ ⟨ℓ, hu_t, ?_⟩
          have hub := hbr_ab.dist_eq_add_one_add_of_adj hab hu_ab (T.self_mem_bridgeReachSet b a)
          rw [SimpleGraph.dist_self, add_zero] at hub
          omega
      have he₂_Tu : (⟨s(a, b), hab⟩ : T.edgeSet) ∈ terminalSubtreeEdges T u := fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ha_Tu
        · exact hb_Tu
      have huw : u ≠ w := fun hEq ↦ he₂ (hEq ▸ he₂_Tu)
      -- Compute edgeDist u e₂.1 < edgeDist u e₁.1:
      have he₁_not_Tu : e₁ ∉ terminalSubtreeEdges T u := fun he₁_u ↦ by
        rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ p q =>
          exact Set.disjoint_left.mp
            (disjoint_terminalSubtreeVerts_of_ne hT hw.1.isBranchVertex hu_br huw.symm)
            (he₁ p (Sym2.mem_mk_left p q)) (he₁_u p (Sym2.mem_mk_left p q))
      have hw_e2 : T.edgeDist w s(a, b) = T.dist w u + T.edgeDist u s(a, b) := by
        -- w is a branch vertex ≠ u, so w lies on the u-side of bridge u-y_ℓ:
        let y_ℓ := termStep hT hu_t
        have hy_ℓ : T.Adj u y_ℓ := termStep_adj hT hu_t
        have hℓ_y : ℓ ∈ T.bridgeReachSet y_ℓ u := mem_bridgeReachSet_termStep hT hu_t
        have hw_not_y : w ∉ T.bridgeReachSet y_ℓ u := fun hwy ↦
          hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet hu_t hy_ℓ hℓ_y hwy
            hw.1.isBranchVertex
        have hw_uy : w ∈ T.bridgeReachSet u y_ℓ :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (hT.isBridge_of_adj hy_ℓ.symm) w).mpr hw_not_y
        have hb_ne_u : b ≠ u := fun hEq ↦ hex_ba b (T.self_mem_bridgeReachSet b a) (hEq ▸ hu_br)
        have hb_y : b ∈ T.bridgeReachSet y_ℓ u := by
          -- b ∈ terminalSubtreeVerts T u \ {u} and lies on u-ℓ path!
          have hub := hbr_ab.dist_eq_add_one_add_of_adj hab hu_ab (T.self_mem_bridgeReachSet b a)
          rw [SimpleGraph.dist_self, add_zero] at hub
          exact (mem_terminal_bridgeReachSet_iff_dist_eq hT hu_t hy_ℓ hℓ_y).mpr
            ⟨hb_ne_u, by omega⟩
        have ha_uy_or : a = u ∨ a ∈ T.bridgeReachSet y_ℓ u := by
          by_cases hau : a = u
          · exact Or.inl hau
          · right
            have haℓ := hbr_ab.dist_eq_add_one_add_of_adj hab (T.self_mem_bridgeReachSet a b) hℓ_ba
            rw [SimpleGraph.dist_self, zero_add] at haℓ
            exact (mem_terminal_bridgeReachSet_iff_dist_eq hT hu_t hy_ℓ hℓ_y).mpr
              ⟨hau, by omega⟩
        have hbr_uy : T.IsBridge s(u, y_ℓ) := hT.isBridge_of_adj hy_ℓ
        have hwb := hbr_uy.dist_eq_add_one_add_of_adj hy_ℓ hw_uy hb_y
        have hub_d := hbr_uy.dist_eq_add_one_add_of_adj hy_ℓ (T.self_mem_bridgeReachSet u y_ℓ) hb_y
        rw [SimpleGraph.dist_self, zero_add] at hub_d
        rcases ha_uy_or with rfl | ha_y
        · simp only [SimpleGraph.edgeDist_mk, SimpleGraph.dist_self]; omega
        · have hwa := hbr_uy.dist_eq_add_one_add_of_adj hy_ℓ hw_uy ha_y
          have hua_d := hbr_uy.dist_eq_add_one_add_of_adj hy_ℓ
            (T.self_mem_bridgeReachSet u y_ℓ) ha_y
          rw [SimpleGraph.dist_self, zero_add] at hua_d
          simp only [SimpleGraph.edgeDist_mk]; omega
      have hu_e1 : T.edgeDist u e₁.1 = T.dist u w + T.edgeDist w e₁.1 := by
        -- Symmetrically, u ∉ V(T_w) and e₁ ∈ E(T_w)!
        rcases e₁ with ⟨s₁, hs₁⟩
        induction s₁ using Sym2.ind with
        | _ p q =>
          have hp_w : p ∈ terminalSubtreeVerts T w := he₁ p (Sym2.mem_mk_left p q)
          have hq_w : q ∈ terminalSubtreeVerts T w := he₁ q (Sym2.mem_mk_right p q)
          have dist_u_Tw :
              ∀ x ∈ terminalSubtreeVerts T w, T.dist u x = T.dist u w + T.dist w x := by
            intro x hx
            rw [terminalSubtreeVerts_eq_insert_biUnion hT w, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx_b
            · simp
            · simp only [Set.mem_iUnion] at hx_b
              obtain ⟨ℓ', hℓ', hx_m⟩ := hx_b
              let y' := termStep hT hℓ'
              have hy' : T.Adj w y' := termStep_adj hT hℓ'
              have hu_not : u ∉ T.bridgeReachSet y' w := fun huy ↦
                hT.not_isBranchVertex_of_mem_terminal_bridgeReachSet hℓ' hy'
                  (mem_bridgeReachSet_termStep hT hℓ') huy hu_br
              have hu_wy : u ∈ T.bridgeReachSet w y' :=
                (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
                  (hT.isBridge_of_adj hy'.symm) u).mpr hu_not
              have hbr_wy : T.IsBridge s(w, y') := hT.isBridge_of_adj hy'
              have hux := hbr_wy.dist_eq_add_one_add_of_adj hy' hu_wy hx_m
              have hwx := hbr_wy.dist_eq_add_one_add_of_adj hy'
                (T.self_mem_bridgeReachSet w y') hx_m
              rw [SimpleGraph.dist_self, zero_add] at hwx
              omega
          dsimp only
          simp only [SimpleGraph.edgeDist_mk, dist_u_Tw p hp_w, dist_u_Tw q hq_w]
          omega
      have hpos_uw : 0 < T.dist u w := hT.connected.pos_dist_of_ne huw
      dsimp only at hlt_w
      have hlt_u : T.edgeDist u s(a, b) < T.edgeDist u e₁.1 := by
        rw [T.dist_comm (u := w) (v := u)] at hw_e2
        omega
      by_cases hu_M2 : 2 ≤ T.terminalDegree u
      · exact ⟨u, ⟨⟨⟨hu_br, by omega⟩, hu_M2⟩, huw⟩, hlt_u⟩
      · -- u ∈ M_1(T): pick a third neighbor z of u distinct from y_ℓ and y_w!
        have hu_deg1 : T.terminalDegree u = 1 := by
          have hpos_t : 0 < T.terminalDegree u :=
            (isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mpr ⟨ℓ, hu_t⟩).terminalDegree_pos
          omega
        let y_ℓ := termStep hT hu_t
        have hy_ℓ : T.Adj u y_ℓ := termStep_adj hT hu_t
        have hw_compl : w ∈ ({u}ᶜ : Set V) := huw.symm
        rw [← hT.biUnion_bridgeReachSet_neighborSet u, Set.mem_iUnion₂] at hw_compl
        obtain ⟨y_w, hy_w, hw_yw⟩ := hw_compl
        obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ := isBranchVertex_iff.mp hu_br
        obtain ⟨z, hz_ℓ, hz_w, hz_adj⟩ : ∃ z : V, z ≠ y_ℓ ∧ z ≠ y_w ∧ T.Adj u z := by
          by_cases h1 : a₁ ≠ y_ℓ ∧ a₁ ≠ y_w
          · exact ⟨a₁, h1.1, h1.2, ha₁⟩
          · by_cases h2 : a₂ ≠ y_ℓ ∧ a₂ ≠ y_w
            · exact ⟨a₂, h2.1, h2.2, ha₂⟩
            · refine ⟨a₃, fun h3l ↦ ?_, fun h3w ↦ ?_, ha₃⟩
              · by_cases ha1l : a₁ = y_ℓ
                · exact h13 (ha1l.trans h3l.symm)
                · have ha1w : a₁ = y_w := by tauto
                  by_cases ha2l : a₂ = y_ℓ
                  · exact h23 (ha2l.trans h3l.symm)
                  · have ha2w : a₂ = y_w := by tauto
                    exact h12 (ha1w.trans ha2w.symm)
              · by_cases ha1w : a₁ = y_w
                · exact h13 (ha1w.trans h3w.symm)
                · have ha1l : a₁ = y_ℓ := by tauto
                  by_cases ha2w : a₂ = y_w
                  · exact h23 (ha2w.trans h3w.symm)
                  · have ha2l : a₂ = y_ℓ := by tauto
                    exact h12 (ha1l.trans ha2l.symm)
        -- bridgeReachSet z u must contain a branch vertex (else ter(u) ≥ 2)!
        have hex_zu : ∃ c ∈ T.bridgeReachSet z u, T.IsBranchVertex c := by
          by_contra hno_zu
          push Not at hno_zu
          obtain ⟨ℓ₂, hℓ₂_m, hℓ₂_l⟩ := exists_isLeaf_in_bridgeReachSet hT hz_adj
          have hℓ₂_t : ℓ₂ ∈ T.terminalLeafSet u :=
            isTerminalLeafOf_of_no_branch_in_bridgeReachSet hT hu_br hz_adj hno_zu hℓ₂_m hℓ₂_l
          have hℓ_ne : ℓ ≠ ℓ₂ := fun hEq ↦ Set.disjoint_left.mp
            (hT.pairwise_disjoint_bridgeReachSet_neighborSet u
              (i := ⟨y_ℓ, hy_ℓ⟩) (j := ⟨z, hz_adj⟩)
              (fun h ↦ hz_ℓ.symm (congrArg Subtype.val h)))
            (mem_bridgeReachSet_termStep hT hu_t) (hEq ▸ hℓ₂_m)
          have hle2 := Set.ncard_le_ncard (Set.pair_subset hu_t hℓ₂_t) (Set.toFinite _)
          rw [Set.ncard_pair hℓ_ne, ← terminalDegree_def] at hle2
          omega
        obtain ⟨w', ⟨hw'M, hw'zu⟩, -⟩ :=
          exists_M2_and_two_leaves_in_bridgeReachSet hT hz_adj hex_zu
        have hw'ne : w' ≠ w := fun hEq ↦ Set.disjoint_left.mp
          (hT.pairwise_disjoint_bridgeReachSet_neighborSet u
            (i := ⟨z, hz_adj⟩) (j := ⟨y_w, hy_w⟩)
            (fun h ↦ hz_w (congrArg Subtype.val h)))
          hw'zu (hEq ▸ hw_yw)
        -- For every x_0 = w' ∈ bridgeReachSet z u, both s(a, b) and e₁ lie in bridgeReachSet u z!
        have hbr_zu : T.IsBridge s(z, u) := hT.isBridge_of_adj hz_adj.symm
        have in_uz_of_Tu : terminalSubtreeVerts T u ⊆ T.bridgeReachSet u z := by
          intro x hx
          have hnot_zu : x ∉ T.bridgeReachSet z u := by
            rw [terminalSubtreeVerts_eq_insert_biUnion hT u, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx_b
            · exact (hT.isBridge_of_adj hz_adj).notMem_bridgeReachSet_swap
            · simp only [Set.mem_iUnion] at hx_b
              obtain ⟨ℓ', hℓ', hx_m⟩ := hx_b
              have hℓ'_eq : ℓ' = ℓ := by
                have hcard1 : (T.terminalLeafSet u).ncard = 1 := hu_deg1
                obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp hcard1
                have h1 : ℓ' = q := Set.mem_singleton_iff.mp (hq ▸ hℓ')
                have h2 : ℓ = q := Set.mem_singleton_iff.mp (hq ▸ hu_t)
                exact h1.trans h2.symm
              subst hℓ'_eq
              exact Set.disjoint_left.mp
                (hT.pairwise_disjoint_bridgeReachSet_neighborSet u
                  (i := ⟨termStep hT hℓ', termStep_adj hT hℓ'⟩) (j := ⟨z, hz_adj⟩)
                  (fun h ↦ by
                    have hy_eq : termStep hT hℓ' = y_ℓ := rfl
                    exact hz_ℓ.symm (hy_eq ▸ congrArg Subtype.val h)))
                hx_m
          exact (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_zu x).mpr hnot_zu
        have in_uz_of_Tw : terminalSubtreeVerts T w ⊆ T.bridgeReachSet u z := by
          intro x hx
          have hnot_zu : x ∉ T.bridgeReachSet z u := fun hx_zu ↦ by
            -- Since w ∈ bridgeReachSet y_w u and u ∉ V(T_w), x ∈ bridgeReachSet y_w u:
            have hu_not_Tw : u ∉ terminalSubtreeVerts T w := fun hu_Tw ↦
              not_isBranchVertex_of_mem_terminalSubtreeVerts_ne hT hu_Tw huw hu_br
            have hTw_yw : terminalSubtreeVerts T w ⊆ T.bridgeReachSet y_w u := by
              have hne_edge : (⟨s(y_w, u), hy_w.symm⟩ : T.edgeSet) ∉ terminalSubtreeEdges T w :=
                fun he_yw ↦ hu_not_Tw (he_yw u (Sym2.mem_mk_right y_w u))
              exact terminalSubtreeVerts_subset_bridgeReachSet_of_notMem hT hy_w.symm hne_edge hw_yw
            exact Set.disjoint_left.mp
              (hT.pairwise_disjoint_bridgeReachSet_neighborSet u
                (i := ⟨y_w, hy_w⟩) (j := ⟨z, hz_adj⟩)
                (fun h ↦ hz_w.symm (congrArg Subtype.val h)))
              (hTw_yw hx) hx_zu
          exact (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_zu x).mpr hnot_zu
        have dist_w'_uz : ∀ x ∈ T.bridgeReachSet u z,
            T.dist w' x = T.dist w' u + T.dist u x := by
          intro x hx
          have h1 := hbr_zu.dist_eq_add_one_add_of_adj hz_adj.symm hw'zu hx
          have h2 := hbr_zu.dist_eq_add_one_add_of_adj hz_adj.symm hw'zu
            (T.self_mem_bridgeReachSet u z)
          rw [SimpleGraph.dist_self, add_zero] at h2
          omega
        have hed_w'_2 : T.edgeDist w' s(a, b) = T.dist w' u + T.edgeDist u s(a, b) := by
          simp only [SimpleGraph.edgeDist_mk, dist_w'_uz a (in_uz_of_Tu ha_Tu),
            dist_w'_uz b (in_uz_of_Tu hb_Tu)]
          omega
        have hed_w'_1 : T.edgeDist w' e₁.1 = T.dist w' u + T.edgeDist u e₁.1 := by
          rcases e₁ with ⟨s₁, hs₁⟩
          induction s₁ using Sym2.ind with
          | _ p q =>
            dsimp only
            simp only [SimpleGraph.edgeDist_mk,
              dist_w'_uz p (in_uz_of_Tw (he₁ p (Sym2.mem_mk_left p q))),
              dist_w'_uz q (in_uz_of_Tw (he₁ q (Sym2.mem_mk_right p q)))]
            omega
        exact ⟨w', ⟨hw'M, hw'ne⟩, by dsimp only; omega⟩

end TreeSubtreeLemma

/-! ### 4. Exact $\dim_f(T)$ and $\mathrm{edim}_f(T)$ Formulas on Trees -/

section TreeFractionalDimensions

variable {V : Type u}

private lemma ncard_leafSet_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).leafSet.ncard = 2 := by
  have hleaf : (pathGraph n).leafSet = ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
    ext x
    simp only [mem_leafSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      have hx0 : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ hnot.1 (Fin.ext h)
      have hxn : x.1 + 1 < n := by
        have := x.2
        have hne : x.1 ≠ n - 1 := fun h ↦ hnot.2 (Fin.ext h)
        omega
      let a : Fin n := ⟨x.1 - 1, by omega⟩
      let b : Fin n := ⟨x.1 + 1, hxn⟩
      have ha : (pathGraph n).Adj x a := pathGraph_adj.mpr (Or.inr (by dsimp [a]; omega))
      have hb : (pathGraph n).Adj x b := pathGraph_adj.mpr (Or.inl rfl)
      have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
      exact hab (hx.eq_of_adj ha hb)
    · rcases hx with rfl | rfl
      · refine ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), fun w hw ↦ ?_⟩
        dsimp at hw
        rw [pathGraph_adj] at hw
        exact Fin.ext (by dsimp at hw ⊢; omega)
      · refine ⟨⟨n - 2, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)), fun w hw ↦ ?_⟩
        dsimp at hw
        rw [pathGraph_adj] at hw
        have := w.2
        exact Fin.ext (by dsimp at hw ⊢; omega)
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  rw [hleaf, Set.ncard_pair hne]

private lemma sum_M2_terminalDegree_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hb : ∃ v : V, T.IsBranchVertex v) :
    ∑ v ∈ (Set.toFinite (exteriorMajorDegGeTwoSet T)).toFinset, T.terminalDegree v =
      T.leafSet.ncard - exteriorMajorDegOneCount T := by
  classical
  let E := (Set.toFinite T.exteriorBranchSet).toFinset
  let E1 := (Set.toFinite (exteriorMajorDegOneSet T)).toFinset
  let E2 := (Set.toFinite (exteriorMajorDegGeTwoSet T)).toFinset
  have hU : E = E1 ∪ E2 := by
    ext w
    simp only [E, E1, E2, Set.Finite.mem_toFinset, Finset.mem_union, ← Set.mem_union,
      ← exteriorBranchSet_eq_union]
  have hdisj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    Set.disjoint_left.mp (disjoint_exteriorMajorDegOneSet_exteriorMajorDegGeTwoSet T)
      ((Set.Finite.mem_toFinset _).mp hw1) ((Set.Finite.mem_toFinset _).mp hw2)
  have hleaf := hT.ncard_leafSet_eq_sum_terminalDegree hb
  change T.leafSet.ncard = ∑ v ∈ E, T.terminalDegree v at hleaf
  rw [hU, Finset.sum_union hdisj] at hleaf
  have hsum1 : ∑ v ∈ E1, T.terminalDegree v = exteriorMajorDegOneCount T := by
    have h1 : ∀ v ∈ E1, T.terminalDegree v = 1 := fun v hv ↦
      ((Set.Finite.mem_toFinset _).mp hv).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      exteriorMajorDegOneCount,
      Set.ncard_eq_toFinset_card (exteriorMajorDegOneSet T) (Set.toFinite _)]
  rw [hsum1] at hleaf
  change ∑ v ∈ E2, T.terminalDegree v = T.leafSet.ncard - exteriorMajorDegOneCount T
  omega

/-- Lower bound $(\sigma(T) - ex_1(T)) / 2 \le \mathrm{edim}_f(T)$ on any finite tree possessing at
least one branch vertex. -/
private lemma half_leaf_sub_ex1_le_fractionalEdgeMetricDim [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 ≤
      T.fractionalEdgeMetricDim := by
  classical
  refine T.le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
  let E2 := (Set.toFinite (exteriorMajorDegGeTwoSet T)).toFinset
  let B : (Σ v : E2, T.terminalLeafSet v.1) → Finset V :=
    fun q ↦ (T.bridgeReachSet (termStep hT q.2.2) q.1.1).toFinset
  let U : Finset (Σ v : E2, T.terminalLeafSet v.1) := Finset.univ
  have hdisj : (U : Set (Σ v : E2, T.terminalLeafSet v.1)).PairwiseDisjoint B :=
    fun q₁ _ q₂ _ hne ↦ by
      have hpair : (q₁.1.1, q₁.2.1) ≠ (q₂.1.1, q₂.2.1) := fun hEq ↦ hne <| by
        rcases q₁ with ⟨⟨v₁, hv₁⟩, ⟨u₁, hu₁⟩⟩
        rcases q₂ with ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        rfl
      have hd := hT.disjoint_terminal_bridgeReachSet_of_ne q₁.2.2 q₂.2.2
        (termStep_adj hT q₁.2.2) (mem_bridgeReachSet_termStep hT q₁.2.2)
        (termStep_adj hT q₂.2.2) (mem_bridgeReachSet_termStep hT q₂.2.2) hpair
      exact Set.disjoint_toFinset.mpr hd
  have htot : ∑ v : E2, ∑ u : T.terminalLeafSet v.1, (∑ z ∈ B ⟨v, u⟩, g z) ≤ ∑ z : V, g z := by
    rw [← Fintype.sum_sigma (f := fun q ↦ ∑ z ∈ B q, g z)]
    change ∑ q ∈ U, ∑ z ∈ B q, g z ≤ ∑ z : V, g z
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ hg.nonneg z
  have per_v : ∀ v : E2,
      (T.terminalDegree v.1 : ℝ) / 2 ≤ ∑ u : T.terminalLeafSet v.1, (∑ z ∈ B ⟨v, u⟩, g z) := by
    intro v
    have hv_M2 : v.1 ∈ exteriorMajorDegGeTwoSet T := (Set.Finite.mem_toFinset _).mp v.2
    have hcard_L : Fintype.card (T.terminalLeafSet v.1) = T.terminalDegree v.1 := by
      rw [terminalDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have h2 : 2 ≤ (Finset.univ : Finset (T.terminalLeafSet v.1)).card := by
      rw [Finset.card_univ, hcard_L]; exact hv_M2.2
    have hbound := half_card_le_sum_of_forall_one_le_add (S := Finset.univ) h2
      (g := fun u : T.terminalLeafSet v.1 ↦ ∑ z ∈ B ⟨v, u⟩, g z) ?_
    · simpa [Finset.card_univ, hcard_L] using hbound
    · intro u₁ _ u₂ _ hu_ne
      have hu_val_ne : u₁.1 ≠ u₂.1 := fun h ↦ hu_ne (Subtype.ext h)
      obtain ⟨hy_ne, hdist⟩ := hT.exists_dist_eq_of_disjoint_terminal_branch u₁.2 u₂.2 hu_val_ne
        (termStep_adj hT u₁.2) (mem_bridgeReachSet_termStep hT u₁.2)
        (termStep_adj hT u₂.2) (mem_bridgeReachSet_termStep hT u₂.2)
      let e₁ : T.edgeSet := ⟨s(v.1, termStep hT u₁.2), termStep_adj hT u₁.2⟩
      let e₂ : T.edgeSet := ⟨s(v.1, termStep hT u₂.2), termStep_adj hT u₂.2⟩
      have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
        have hm : termStep hT u₁.2 ∈ e₂.1 := by
          rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · exact (termStep_adj hT u₁.2).ne h1.symm
        · exact hy_ne h2
      have hsub : T.edgeResolvingFinset e₁.1 e₂.1 ⊆ B ⟨v, u₁⟩ ∪ B ⟨v, u₂⟩ := by
        intro s hs
        rw [T.mem_edgeResolvingFinset_iff, ← T.mem_edgeResolvingSet_iff,
          hT.connected.mem_edgeResolvingSet_iff_dist] at hs
        by_contra hs_not
        have hs_out : s ∉ T.bridgeReachSet (termStep hT u₁.2) v.1 ∪
            T.bridgeReachSet (termStep hT u₂.2) v.1 := by
          rintro (hm | hm)
          · exact hs_not (Finset.mem_union_left _ (Set.mem_toFinset.mpr hm))
          · exact hs_not (Finset.mem_union_right _ (Set.mem_toFinset.mpr hm))
        obtain ⟨hd1, hd2⟩ := hdist s hs_out
        apply hs
        simp only [e₁, e₂, SimpleGraph.edgeDist_mk, hd1, hd2]
      have hdisj12 : Disjoint (B ⟨v, u₁⟩) (B ⟨v, u₂⟩) := by
        refine hdisj (Finset.mem_univ _) (Finset.mem_univ _) fun hEq ↦ hu_ne ?_
        exact eq_of_heq (Sigma.mk.inj hEq).2
      calc (1 : ℝ)
          ≤ ∑ z ∈ T.edgeResolvingFinset e₁.1 e₂.1, g z := hg.one_le_sum he_ne
        _ ≤ ∑ z ∈ B ⟨v, u₁⟩ ∪ B ⟨v, u₂⟩, g z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z
        _ = (∑ z ∈ B ⟨v, u₁⟩, g z) + ∑ z ∈ B ⟨v, u₂⟩, g z := Finset.sum_union hdisj12
  have hsum_E2 : ∑ v : E2, ((T.terminalDegree v.1 : ℝ) / 2) =
      ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 := by
    have hbij : ∑ v : E2, ((T.terminalDegree v.1 : ℝ) / 2) =
        ∑ v ∈ E2, ((T.terminalDegree v : ℝ) / 2) :=
      Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_div]
    have hnat := sum_M2_terminalDegree_eq hT hb
    have hle_ex1 : exteriorMajorDegOneCount T ≤ T.leafSet.ncard := by
      rw [exteriorMajorDegOneCount]
      exact (Set.ncard_le_ncard (fun w (hw : w ∈ exteriorMajorDegOneSet T) ↦ hw.1)
        (Set.toFinite _)).trans (hT.ncard_exteriorBranchSet_le_ncard_leafSet hb)
    have hcast : (∑ v ∈ E2, (T.terminalDegree v : ℝ)) =
        (T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ) := by
      have hnatR : ((∑ v ∈ E2, T.terminalDegree v : ℕ) : ℝ) =
          ((T.leafSet.ncard - exteriorMajorDegOneCount T : ℕ) : ℝ) := by rw [hnat]
      rw [Nat.cast_sum, Nat.cast_sub hle_ex1] at hnatR
      exact hnatR
    rw [hcast]
  linarith [Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ per_v v]

/-- In any finite tree possessing at least one branch vertex, every vertex resolving set
$R_v\{x, z\}$ ($x \ne z$) contains at least two distinct terminal leaves of vertices in $M_2(T)$. -/
private lemma exists_two_M2_leaves_in_vertexResolvingSet [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) {x z : V} (hxz : x ≠ z) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
      (∃ w₁ ∈ exteriorMajorDegGeTwoSet T, u₁ ∈ T.terminalLeafSet w₁) ∧
      (∃ w₂ ∈ exteriorMajorDegGeTwoSet T, u₂ ∈ T.terminalLeafSet w₂) ∧
      u₁ ∈ T.vertexResolvingSet x z ∧ u₂ ∈ T.vertexResolvingSet x z := by
  have hz_compl : z ∈ ({x}ᶜ : Set V) := hxz.symm
  rw [← hT.biUnion_bridgeReachSet_neighborSet x, Set.mem_iUnion₂] at hz_compl
  obtain ⟨yx, hyx, hz_yx⟩ := hz_compl
  have hx_compl : x ∈ ({z}ᶜ : Set V) := hxz
  rw [← hT.biUnion_bridgeReachSet_neighborSet z, Set.mem_iUnion₂] at hx_compl
  obtain ⟨yz, hyz, hx_yz⟩ := hx_compl
  let Hx := T.bridgeReachSet x yx
  let Hz := T.bridgeReachSet z yz
  have hHx_sub : Hx ⊆ T.vertexResolvingSet x z := fun u hu ↦ by
    rw [hT.connected.mem_vertexResolvingSet_iff_dist]
    have hd := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx hu hz_yx
    omega
  have hHz_sub : Hz ⊆ T.vertexResolvingSet x z := fun u hu ↦ by
    rw [hT.connected.mem_vertexResolvingSet_iff_dist]
    have hd := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz hu hx_yz
    omega
  have hHxz_disj : Disjoint Hx Hz := Set.disjoint_left.mpr fun u hux huz ↦ by
    have hd1 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx hux hz_yx
    have hd2 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz huz hx_yz
    omega
  by_cases hex_x : ∃ c ∈ Hx, T.IsBranchVertex c
  · obtain ⟨b, ⟨hbM, _⟩, ℓ₁, ℓ₂, hne, ⟨h1t, h1m⟩, ⟨h2t, h2m⟩⟩ :=
      exists_M2_and_two_leaves_in_bridgeReachSet hT hyx.symm hex_x
    exact ⟨ℓ₁, ℓ₂, hne, ⟨b, hbM, h1t⟩, ⟨b, hbM, h2t⟩, hHx_sub h1m, hHx_sub h2m⟩
  · by_cases hex_z : ∃ c ∈ Hz, T.IsBranchVertex c
    · obtain ⟨b, ⟨hbM, _⟩, ℓ₁, ℓ₂, hne, ⟨h1t, h1m⟩, ⟨h2t, h2m⟩⟩ :=
        exists_M2_and_two_leaves_in_bridgeReachSet hT hyz.symm hex_z
      exact ⟨ℓ₁, ℓ₂, hne, ⟨b, hbM, h1t⟩, ⟨b, hbM, h2t⟩, hHz_sub h1m, hHz_sub h2m⟩
    · push Not at hex_x hex_z
      obtain ⟨ℓx, hℓx_m, hℓx_l⟩ := exists_isLeaf_in_bridgeReachSet hT hyx.symm
      obtain ⟨ℓz, hℓz_m, hℓz_l⟩ := exists_isLeaf_in_bridgeReachSet hT hyz.symm
      have hℓ_ne : ℓx ≠ ℓz := fun hEq ↦ Set.disjoint_left.mp hHxz_disj hℓx_m (hEq ▸ hℓz_m)
      obtain ⟨v₁, hv₁_t, -⟩ := hT.existsUnique_isTerminalLeafOf hb hℓx_l
      obtain ⟨v₂, hv₂_t, -⟩ := hT.existsUnique_isTerminalLeafOf hb hℓz_l
      by_cases hboth : 2 ≤ T.terminalDegree v₁ ∧ 2 ≤ T.terminalDegree v₂
      · exact ⟨ℓx, ℓz, hℓ_ne,
          ⟨v₁, ⟨⟨hv₁_t.isBranchVertex, by omega⟩, hboth.1⟩, hv₁_t⟩,
          ⟨v₂, ⟨⟨hv₂_t.isBranchVertex, by omega⟩, hboth.2⟩, hv₂_t⟩,
          hHx_sub hℓx_m, hHz_sub hℓz_m⟩
      · -- At least one of v₁, v₂ has terminalDegree = 1!
        -- Show v₁ is strictly closer to x than every w ≠ v₁, and v₂ strictly closer to z!
        have hv₁_closest : ∀ w : V, T.IsBranchVertex w → w ≠ v₁ → T.dist x v₁ < T.dist x w := by
          intro w hw hne_w
          have hlt := hv₁_t.dist_lt hw hne_w
          have hv₁_out : v₁ ∈ T.bridgeReachSet yx x :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
              (hT.isBridge_of_adj hyx) v₁).mpr fun hm ↦ hex_x v₁ hm hv₁_t.isBranchVertex
          have hw_out : w ∈ T.bridgeReachSet yx x :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
              (hT.isBridge_of_adj hyx) w).mpr fun hm ↦ hex_x w hm hw
          have hd1 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx hℓx_m hv₁_out
          have hd2 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx hℓx_m hw_out
          have hx1 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx
            (T.self_mem_bridgeReachSet x yx) hv₁_out
          have hx2 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx
            (T.self_mem_bridgeReachSet x yx) hw_out
          rw [SimpleGraph.dist_self, zero_add] at hx1 hx2
          omega
        have hv₂_closest : ∀ w : V, T.IsBranchVertex w → w ≠ v₂ → T.dist z v₂ < T.dist z w := by
          intro w hw hne_w
          have hlt := hv₂_t.dist_lt hw hne_w
          have hv₂_out : v₂ ∈ T.bridgeReachSet yz z :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
              (hT.isBridge_of_adj hyz) v₂).mpr fun hm ↦ hex_z v₂ hm hv₂_t.isBranchVertex
          have hw_out : w ∈ T.bridgeReachSet yz z :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
              (hT.isBridge_of_adj hyz) w).mpr fun hm ↦ hex_z w hm hw
          have hd1 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz hℓz_m hv₂_out
          have hd2 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz hℓz_m hw_out
          have hz1 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz
            (T.self_mem_bridgeReachSet z yz) hv₂_out
          have hz2 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz
            (T.self_mem_bridgeReachSet z yz) hw_out
          rw [SimpleGraph.dist_self, zero_add] at hz1 hz2
          omega
        have hv12_ne : v₁ ≠ v₂ := fun hEq ↦ by
          subst hEq
          have hdeg2 : 2 ≤ T.terminalDegree v₁ := by
            have hle := Set.ncard_le_ncard
              (Set.pair_subset (s := T.terminalLeafSet v₁) hv₁_t hv₂_t) (Set.toFinite _)
            rwa [Set.ncard_pair hℓ_ne, ← terminalDegree_def] at hle
          exact hboth ⟨hdeg2, hdeg2⟩
        have hsep_v1_or_v2 : T.dist v₁ x ≠ T.dist v₁ z ∨ T.dist v₂ x ≠ T.dist v₂ z := by
          by_cases h1 : T.dist v₁ x = T.dist v₁ z
          · right
            have ha := hv₁_closest v₂ hv₂_t.isBranchVertex hv12_ne.symm
            have hb' := hv₂_closest v₁ hv₁_t.isBranchVertex hv12_ne
            rw [T.dist_comm (u := x) (v := v₁), T.dist_comm (u := x) (v := v₂)] at ha
            rw [T.dist_comm (u := z) (v := v₂), T.dist_comm (u := z) (v := v₁)] at hb'
            omega
          · exact Or.inl h1
        -- General step: for v ∈ {v₁, v₂} with dist v x ≠ dist v z, pick third branch y₃ of v!
        have third_branch : ∀ (v ℓ₀ : V), T.IsTerminalLeafOf v ℓ₀ →
            ((v = v₁ ∧ ℓ₀ = ℓx ∧ ℓ₀ ∈ Hx) ∨ (v = v₂ ∧ ℓ₀ = ℓz ∧ ℓ₀ ∈ Hz)) →
            T.dist v x ≠ T.dist v z →
            ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
              (∃ w₁ ∈ exteriorMajorDegGeTwoSet T, u₁ ∈ T.terminalLeafSet w₁) ∧
              (∃ w₂ ∈ exteriorMajorDegGeTwoSet T, u₂ ∈ T.terminalLeafSet w₂) ∧
              u₁ ∈ T.vertexResolvingSet x z ∧ u₂ ∈ T.vertexResolvingSet x z := by
          intro v ℓ₀ hvt hside hd_ne
          have hvx : x ≠ v := fun hEq ↦
            hex_x v (hEq ▸ T.self_mem_bridgeReachSet x yx) hvt.isBranchVertex
          have hvz : z ≠ v := fun hEq ↦
            hex_z v (hEq ▸ T.self_mem_bridgeReachSet z yz) hvt.isBranchVertex
          have hx_c : x ∈ ({v}ᶜ : Set V) := hvx
          have hz_c : z ∈ ({v}ᶜ : Set V) := hvz
          rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at hx_c hz_c
          obtain ⟨ax, hax, hx_ax⟩ := hx_c
          obtain ⟨az, haz, hz_az⟩ := hz_c
          obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, h12, h13, h23⟩ :=
            isBranchVertex_iff.mp hvt.isBranchVertex
          obtain ⟨y₃, hy3x, hy3z, hy₃⟩ : ∃ y₃ : V, y₃ ≠ ax ∧ y₃ ≠ az ∧ T.Adj v y₃ := by
            by_cases h1 : a₁ ≠ ax ∧ a₁ ≠ az
            · exact ⟨a₁, h1.1, h1.2, ha₁⟩
            · by_cases h2 : a₂ ≠ ax ∧ a₂ ≠ az
              · exact ⟨a₂, h2.1, h2.2, ha₂⟩
              · refine ⟨a₃, fun h3x ↦ ?_, fun h3z ↦ ?_, ha₃⟩
                · by_cases ha1x : a₁ = ax
                  · exact h13 (ha1x.trans h3x.symm)
                  · have ha1z : a₁ = az := by tauto
                    by_cases ha2x : a₂ = ax
                    · exact h23 (ha2x.trans h3x.symm)
                    · have ha2z : a₂ = az := by tauto
                      exact h12 (ha1z.trans ha2z.symm)
                · by_cases ha1z : a₁ = az
                  · exact h13 (ha1z.trans h3z.symm)
                  · have ha1x : a₁ = ax := by tauto
                    by_cases ha2z : a₂ = az
                    · exact h23 (ha2z.trans h3z.symm)
                    · have ha2x : a₂ = ax := by tauto
                      exact h12 (ha1x.trans ha2x.symm)
          have hy₃_sub : T.bridgeReachSet y₃ v ⊆ T.vertexResolvingSet x z := fun u hu ↦ by
            rw [hT.connected.mem_vertexResolvingSet_iff_dist]
            have hux := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₃ hax hy3x hu hx_ax
            have huz := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hy₃ haz hy3z hu hz_az
            have hvx_d := (hT.isBridge_of_adj hax).dist_eq_add_one_add_of_adj hax
              (T.self_mem_bridgeReachSet v ax) hx_ax
            have hvz_d := (hT.isBridge_of_adj haz).dist_eq_add_one_add_of_adj haz
              (T.self_mem_bridgeReachSet v az) hz_az
            rw [SimpleGraph.dist_self, zero_add] at hvx_d hvz_d
            omega
          by_cases hex3 : ∃ c ∈ T.bridgeReachSet y₃ v, T.IsBranchVertex c
          · obtain ⟨b, ⟨hbM, _⟩, ℓ₁, ℓ₂, hne, ⟨h1t, h1m⟩, ⟨h2t, h2m⟩⟩ :=
              exists_M2_and_two_leaves_in_bridgeReachSet hT hy₃ hex3
            exact ⟨ℓ₁, ℓ₂, hne, ⟨b, hbM, h1t⟩, ⟨b, hbM, h2t⟩, hy₃_sub h1m, hy₃_sub h2m⟩
          · push Not at hex3
            obtain ⟨ℓ₃, hℓ₃_m, hℓ₃_l⟩ := exists_isLeaf_in_bridgeReachSet hT hy₃
            have hℓ₃_t : ℓ₃ ∈ T.terminalLeafSet v :=
              isTerminalLeafOf_of_no_branch_in_bridgeReachSet hT hvt.isBranchVertex hy₃ hex3
                hℓ₃_m hℓ₃_l
            -- Show ℓ₀ ∉ bridgeReachSet y₃ v, hence ℓ₀ ≠ ℓ₃ and v ∈ M_2(T)!
            have hℓ₀_not_y3 : ℓ₀ ∉ T.bridgeReachSet y₃ v := fun h0_y3 ↦ by
              rcases hside with ⟨_, _, h0_Hx⟩ | ⟨_, _, h0_Hz⟩
              · have h0_ax : ℓ₀ ∈ T.bridgeReachSet ax v := by
                  by_contra h0_not
                  have h0_c : ℓ₀ ∈ ({v}ᶜ : Set V) := hvt.ne
                  rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at h0_c
                  obtain ⟨a', ha', h0_a'⟩ := h0_c
                  have hne_a : ax ≠ a' := fun h ↦ h0_not (h ▸ h0_a')
                  have hd1 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hax ha' hne_a
                    hx_ax h0_a'
                  have hvx_d := (hT.isBridge_of_adj hax).dist_eq_add_one_add_of_adj hax
                    (T.self_mem_bridgeReachSet v ax) hx_ax
                  have hv0_d := (hT.isBridge_of_adj ha').dist_eq_add_one_add_of_adj ha'
                    (T.self_mem_bridgeReachSet v a') h0_a'
                  have hv_out : v ∈ T.bridgeReachSet yx x :=
                    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
                      (hT.isBridge_of_adj hyx) v).mpr fun hm ↦ hex_x v hm hvt.isBranchVertex
                  have hd2 := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx h0_Hx hv_out
                  have hx_v := (hT.isBridge_of_adj hyx).dist_eq_add_one_add_of_adj hyx
                    (T.self_mem_bridgeReachSet x yx) hv_out
                  rw [SimpleGraph.dist_self, zero_add] at hvx_d hv0_d hx_v
                  have hpos : 0 < T.dist v x := hT.connected.pos_dist_of_ne hvx.symm
                  rw [T.dist_comm (u := ax) (v := x)] at hvx_d
                  rw [T.dist_comm (u := ℓ₀) (v := v), T.dist_comm (u := ℓ₀) (v := x)] at hd2
                  rw [T.dist_comm (u := x) (v := v)] at hx_v
                  omega
                exact Set.disjoint_left.mp
                  (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
                    (i := ⟨ax, hax⟩) (j := ⟨y₃, hy₃⟩)
                    (fun h ↦ hy3x.symm (congrArg Subtype.val h)))
                  h0_ax h0_y3
              · have h0_az : ℓ₀ ∈ T.bridgeReachSet az v := by
                  by_contra h0_not
                  have h0_c : ℓ₀ ∈ ({v}ᶜ : Set V) := hvt.ne
                  rw [← hT.biUnion_bridgeReachSet_neighborSet v, Set.mem_iUnion₂] at h0_c
                  obtain ⟨a', ha', h0_a'⟩ := h0_c
                  have hne_a : az ≠ a' := fun h ↦ h0_not (h ▸ h0_a')
                  have hd1 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor haz ha' hne_a
                    hz_az h0_a'
                  have hvz_d := (hT.isBridge_of_adj haz).dist_eq_add_one_add_of_adj haz
                    (T.self_mem_bridgeReachSet v az) hz_az
                  have hv0_d := (hT.isBridge_of_adj ha').dist_eq_add_one_add_of_adj ha'
                    (T.self_mem_bridgeReachSet v a') h0_a'
                  have hv_out : v ∈ T.bridgeReachSet yz z :=
                    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
                      (hT.isBridge_of_adj hyz) v).mpr fun hm ↦ hex_z v hm hvt.isBranchVertex
                  have hd2 := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz h0_Hz hv_out
                  have hz_v := (hT.isBridge_of_adj hyz).dist_eq_add_one_add_of_adj hyz
                    (T.self_mem_bridgeReachSet z yz) hv_out
                  rw [SimpleGraph.dist_self, zero_add] at hvz_d hv0_d hz_v
                  have hpos : 0 < T.dist v z := hT.connected.pos_dist_of_ne hvz.symm
                  rw [T.dist_comm (u := az) (v := z)] at hvz_d
                  rw [T.dist_comm (u := ℓ₀) (v := v), T.dist_comm (u := ℓ₀) (v := z)] at hd2
                  rw [T.dist_comm (u := z) (v := v)] at hz_v
                  omega
                exact Set.disjoint_left.mp
                  (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
                    (i := ⟨az, haz⟩) (j := ⟨y₃, hy₃⟩)
                    (fun h ↦ hy3z.symm (congrArg Subtype.val h)))
                  h0_az h0_y3
            have h03_ne : ℓ₀ ≠ ℓ₃ := fun hEq ↦ hℓ₀_not_y3 (hEq ▸ hℓ₃_m)
            have hdeg_v : 2 ≤ T.terminalDegree v := by
              have hle := Set.ncard_le_ncard (Set.pair_subset hvt hℓ₃_t) (Set.toFinite _)
              rwa [Set.ncard_pair h03_ne, ← terminalDegree_def] at hle
            have hv_M2 : v ∈ exteriorMajorDegGeTwoSet T := ⟨⟨hvt.isBranchVertex, by omega⟩, hdeg_v⟩
            have h0_rv : ℓ₀ ∈ T.vertexResolvingSet x z := by
              rcases hside with ⟨_, _, h0_Hx⟩ | ⟨_, _, h0_Hz⟩
              · exact hHx_sub h0_Hx
              · exact hHz_sub h0_Hz
            exact ⟨ℓ₀, ℓ₃, h03_ne, ⟨v, hv_M2, hvt⟩, ⟨v, hv_M2, hℓ₃_t⟩, h0_rv, hy₃_sub hℓ₃_m⟩
        rcases hsep_v1_or_v2 with hd1 | hd2
        · exact third_branch v₁ ℓx hv₁_t (Or.inl ⟨rfl, rfl, hℓx_m⟩) hd1
        · exact third_branch v₂ ℓz hv₂_t (Or.inr ⟨rfl, rfl, hℓz_m⟩) hd2

/-- Upper bound $\dim_f(T) \le (\sigma(T) - ex_1(T)) / 2$ on any finite tree possessing at least one
branch vertex. -/
private lemma fractionalMetricDim_le_half_leaf_sub_ex1 [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb : ∃ v : V, T.IsBranchVertex v) :
    T.fractionalMetricDim ≤ ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 := by
  classical
  let M2L : Set V := {u : V | ∃ w ∈ exteriorMajorDegGeTwoSet T, u ∈ T.terminalLeafSet w}
  let F : Finset V := M2L.toFinset
  let h : V → ℝ := fun u ↦ if u ∈ F then (1 / 2 : ℝ) else 0
  have hh_res : T.IsResolvingFun h := by
    refine ⟨fun u ↦ by dsimp [h]; split_ifs <;> norm_num, fun x z hxz ↦ ?_⟩
    obtain ⟨u₁, u₂, hne, hu₁M, hu₂M, hu₁R, hu₂R⟩ :=
      exists_two_M2_leaves_in_vertexResolvingSet hT hb hxz
    have hpair : ({u₁, u₂} : Finset V) ⊆ T.vertexResolvingFinset x z := by
      intro u hu
      rw [T.mem_vertexResolvingFinset_iff, ← T.mem_vertexResolvingSet_iff]
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact hu₁R
      · exact (Finset.mem_singleton.mp hu2) ▸ hu₂R
    have hu₁F : u₁ ∈ F := Set.mem_toFinset.mpr hu₁M
    have hu₂F : u₂ ∈ F := Set.mem_toFinset.mpr hu₂M
    calc (1 : ℝ)
        = h u₁ + h u₂ := by simp [h, hu₁F, hu₂F]; ring
      _ = ∑ u ∈ ({u₁, u₂} : Finset V), h u := (Finset.sum_pair hne).symm
      _ ≤ ∑ u ∈ T.vertexResolvingFinset x z, h u :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair fun u _ _ ↦ by
            dsimp [h]; split_ifs <;> norm_num
  have hF_card : F.card = T.leafSet.ncard - exteriorMajorDegOneCount T := by
    let E2 := (Set.toFinite (exteriorMajorDegGeTwoSet T)).toFinset
    have hbi : E2.biUnion (fun w ↦ (T.terminalLeafSet w).toFinset) = F := by
      ext u
      simp [E2, F, M2L]
    have hdisj : (E2 : Set V).PairwiseDisjoint (fun w ↦ (T.terminalLeafSet w).toFinset) :=
      fun _ _ _ _ hne ↦ Set.disjoint_toFinset.mpr (disjoint_terminalLeafSet_of_ne hne)
    rw [← hbi, Finset.card_biUnion hdisj]
    have hcongr : ∑ w ∈ E2, (T.terminalLeafSet w).toFinset.card =
        ∑ w ∈ E2, T.terminalDegree w :=
      Finset.sum_congr rfl fun w _ ↦ by rw [terminalDegree_def, Set.ncard_eq_toFinset_card']
    exact hcongr.trans (sum_M2_terminalDegree_eq hT hb)
  have hsum : ∑ u : V, h u = ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 := by
    have h1 : ∑ u : V, h u = (F.card : ℝ) * (1 / 2 : ℝ) := by
      simp [h]
    have hle_ex1 : exteriorMajorDegOneCount T ≤ T.leafSet.ncard := by
      rw [exteriorMajorDegOneCount]
      exact (Set.ncard_le_ncard (fun w (hw : w ∈ exteriorMajorDegOneSet T) ↦ hw.1)
        (Set.toFinite _)).trans (hT.ncard_exteriorBranchSet_le_ncard_leafSet hb)
    rw [h1, hF_card, Nat.cast_sub hle_ex1]
    ring
  exact (T.fractionalMetricDim_le_sum hh_res).trans_eq hsum

/-- For every finite nontrivial tree $T$ of order at least $2$,
$\dim_f(T) = (\sigma(T) - ex_1(T)) / 2$. -/
theorem tree_fractionalMetricDim_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    T.fractionalMetricDim =
      ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 := by
  classical
  by_cases hb : ∃ v : V, T.IsBranchVertex v
  · refine le_antisymm (fractionalMetricDim_le_half_leaf_sub_ex1 hT hb) ?_
    exact (half_leaf_sub_ex1_le_fractionalEdgeMetricDim hT hb).trans
      (Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite hT.connected
        (isTree_isBipartite hT))
  · have hpath : Nonempty (T ≃g pathGraph (Fintype.card V)) :=
      (hT.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph).mp hb
    obtain ⟨e⟩ := hpath
    have hdim1 : T.fractionalMetricDim = 1 :=
      (dim_frac_eq_one_iff_iso_pathGraph hT.connected hcard).mpr ⟨e⟩
    have hex0 : exteriorMajorDegOneCount T = 0 := by
      rw [exteriorMajorDegOneCount]
      have hemp : exteriorMajorDegOneSet T = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hb ⟨w, hw.1.isBranchVertex⟩
      rw [hemp, Set.ncard_empty]
    have hleaf2 : T.leafSet.ncard = 2 := by
      have himg : e '' T.leafSet = (pathGraph (Fintype.card V)).leafSet := by
        ext y
        simp only [Set.mem_image, mem_leafSet_iff]
        refine ⟨by rintro ⟨x, hx, rfl⟩; exact (e.isLeaf_iff x).mp hx,
          fun hy ↦ ⟨e.symm y, (e.isLeaf_iff (e.symm y)).mpr (by simpa using hy),
            e.apply_symm_apply y⟩⟩
      rw [← Set.ncard_image_of_injective _ e.injective, himg, ncard_leafSet_pathGraph hcard]
    rw [hdim1, hex0, hleaf2]
    norm_num

/-- For every finite tree $T$ of order at least $3$,
$\mathrm{edim}_f(T) = (\sigma(T) - ex_1(T)) / 2$. -/
theorem tree_fractionalEdgeMetricDim_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    T.fractionalEdgeMetricDim =
      ((T.leafSet.ncard : ℝ) - (exteriorMajorDegOneCount T : ℝ)) / 2 := by
  classical
  by_cases hb : ∃ v : V, T.IsBranchVertex v
  · refine le_antisymm ?_ (half_leaf_sub_ex1_le_fractionalEdgeMetricDim hT hb)
    exact (Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite hT.connected
      (isTree_isBipartite hT)).trans (fractionalMetricDim_le_half_leaf_sub_ex1 hT hb)
  · have hpath : Nonempty (T ≃g pathGraph (Fintype.card V)) :=
      (hT.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph).mp hb
    obtain ⟨e⟩ := hpath
    have hdim1 : T.fractionalEdgeMetricDim = 1 :=
      (edim_frac_eq_one_iff_iso_pathGraph hT.connected hcard).mpr ⟨e⟩
    have hex0 : exteriorMajorDegOneCount T = 0 := by
      rw [exteriorMajorDegOneCount]
      have hemp : exteriorMajorDegOneSet T = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hb ⟨w, hw.1.isBranchVertex⟩
      rw [hemp, Set.ncard_empty]
    have hleaf2 : T.leafSet.ncard = 2 := by
      have himg : e '' T.leafSet = (pathGraph (Fintype.card V)).leafSet := by
        ext y
        simp only [Set.mem_image, mem_leafSet_iff]
        refine ⟨by rintro ⟨x, hx, rfl⟩; exact (e.isLeaf_iff x).mp hx,
          fun hy ↦ ⟨e.symm y, (e.isLeaf_iff (e.symm y)).mpr (by simpa using hy),
            e.apply_symm_apply y⟩⟩
      rw [← Set.ncard_image_of_injective _ e.injective, himg,
        ncard_leafSet_pathGraph (by omega : 2 ≤ Fintype.card V)]
    rw [hdim1, hex0, hleaf2]
    norm_num

/-- On every finite tree $T$ of order at least $3$, $\mathrm{edim}_f(T) = \dim_f(T)$. -/
theorem tree_fractionalEdgeMetricDim_eq_fractionalMetricDim [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    T.fractionalEdgeMetricDim = T.fractionalMetricDim :=
  (tree_fractionalEdgeMetricDim_eq hT hcard).trans
    (tree_fractionalMetricDim_eq hT (by omega : 2 ≤ Fintype.card V)).symm

end TreeFractionalDimensions

end Papers.arxiv_2103_07375
