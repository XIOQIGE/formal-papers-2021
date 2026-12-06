module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.Defs

import Mathlib.Data.Finset.Powerset

/-!
# Generalized $k = 2$ Tree Split and Tree-Gluing Helpers (Section 4.2, Theorem 9)

This module formalizes the generalized `k = 2` balanced tree splitting procedure
(`main.tex:479-498`) and reusable tree-gluing and child-subtree splitting helpers powering the
`k = 2` and `k = 3` cases of **Theorem 9**.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Shared distance & tree-gluing helpers -/

/-- Triangle inequality for graph distance in a connected graph. -/
theorem gdist_tri {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h := G.edist_triangle (u := u) (v := v) (w := w)
  rw [← (hconn u w).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist,
    ← (hconn v w).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Adjacent vertices in a connected graph have graph distance `1`. -/
theorem gdist_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : G.Adj u v) : G.dist u v = 1 := by
  have h1 : G.edist u v = 1 := G.edist_eq_one_iff_adj.mpr h
  rw [← (hconn u v).coe_dist_eq_edist] at h1
  exact_mod_cast h1

/-- Graph distance in `G` is at most graph distance in any connected induced subgraph. -/
theorem gdist_le_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (x y : S) :
    G.dist x.1 y.1 ≤ (G.induce S).dist x y := by
  obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
  let q : G.Walk x.1 y.1 := p.map (SimpleGraph.Embedding.induce S).toHom
  have hlen : q.length = p.length := SimpleGraph.Walk.length_map _ _
  exact (SimpleGraph.dist_le q).trans (by rw [hlen, hp])

/-- Gluing two trees `(S₁, T₁)` and `(S₂, T₂)` that intersect in a single shared vertex `v` yields
a tree on `S₁ ∪ S₂` whose edges all come from `T₁` or `T₂`. -/
theorem exists_tree_glue_shared_root {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {S₁ S₂ : Finset V} {T₁ : SimpleGraph S₁} {T₂ : SimpleGraph S₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {v : V} (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂)
    (hinter : S₁ ∩ S₂ = {v}) {d : ℕ}
    (hd₁ : ∀ x y : S₁, T₁.Adj x y → T.dist x.1 y.1 ≤ d)
    (hd₂ : ∀ x y : S₂, T₂.Adj x y → T.dist x.1 y.1 ≤ d) :
    ∃ T' : SimpleGraph (S₁ ∪ S₂ : Finset V),
      T'.IsTree ∧ ∀ x y : (S₁ ∪ S₂ : Finset V), T'.Adj x y → T.dist x.1 y.1 ≤ d := by
  classical
  let r₁ : S₁ := ⟨v, hv₁⟩
  let r₂ : S₂ := ⟨v, hv₂⟩
  have hmem_inter : ∀ {x : V}, x ∈ S₁ → x ∈ S₂ → x = v := fun h1 h2 =>
    Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
  let p : (S₁ ∪ S₂ : Finset V) → (S₁ ∪ S₂ : Finset V) := fun x =>
    if hx1 : x.1 ∈ S₁ then
      ⟨(hT₁.parent r₁ ⟨x.1, hx1⟩).1, Finset.mem_union_left _ (hT₁.parent r₁ ⟨x.1, hx1⟩).2⟩
    else
      have hx2 : x.1 ∈ S₂ := (Finset.mem_union.mp x.2).resolve_left hx1
      ⟨(hT₂.parent r₂ ⟨x.1, hx2⟩).1, Finset.mem_union_right _ (hT₂.parent r₂ ⟨x.1, hx2⟩).2⟩
  let rk : (S₁ ∪ S₂ : Finset V) → ℕ := fun x =>
    if hx1 : x.1 ∈ S₁ then rootedDepth hT₁ r₁ ⟨x.1, hx1⟩
    else rootedDepth hT₂ r₂ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx1⟩
  have hv_union : v ∈ S₁ ∪ S₂ := Finset.mem_union_left _ hv₁
  have htree : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨v, hv_union⟩ p rk ?_ ?_
    · apply Subtype.ext
      simp only [p, hv₁, ↓reduceDIte]
      change (hT₁.parent r₁ r₁).1 = v
      rw [hT₁.parent_self]
    · intro x hx
      have hxv : x.1 ≠ v := fun h => hx (Subtype.ext h)
      by_cases hx1 : x.1 ∈ S₁
      · have hne1 : (⟨x.1, hx1⟩ : S₁) ≠ r₁ := fun h => hxv (congrArg Subtype.val h)
        have hpar := rootedDepth_parent hT₁ r₁ hne1
        simp only [p, rk, hx1, ↓reduceDIte, (hT₁.parent r₁ ⟨x.1, hx1⟩).2, Subtype.eta]
        omega
      · have hx2 : x.1 ∈ S₂ := (Finset.mem_union.mp x.2).resolve_left hx1
        have hne2 : (⟨x.1, hx2⟩ : S₂) ≠ r₂ := fun h => hxv (congrArg Subtype.val h)
        have hpar := rootedDepth_parent hT₂ r₂ hne2
        simp only [p, rk, hx1, ↓reduceDIte]
        by_cases hp1 : (hT₂.parent r₂ ⟨x.1, hx2⟩).1 ∈ S₁
        · have hpv : (hT₂.parent r₂ ⟨x.1, hx2⟩).1 = v :=
            hmem_inter hp1 (hT₂.parent r₂ ⟨x.1, hx2⟩).2
          have hdep0 : rootedDepth hT₁ r₁ ⟨(hT₂.parent r₂ ⟨x.1, hx2⟩).1, hp1⟩ = 0 := by
            rw [rootedDepth_eq_zero_iff]; exact Subtype.ext hpv
          simp only [hp1, ↓reduceDIte, hdep0]
          omega
        · simp only [hp1, ↓reduceDIte, Subtype.eta]
          omega
  refine ⟨SimpleGraph.parentGraph p, htree, fun x y hxy => ?_⟩
  have hstep : ∀ a : (S₁ ∪ S₂ : Finset V), a.1 ≠ v → T.dist a.1 (p a).1 ≤ d := by
    intro a hav
    by_cases ha1 : a.1 ∈ S₁
    · have hne1 : (⟨a.1, ha1⟩ : S₁) ≠ r₁ := fun h => hav (congrArg Subtype.val h)
      simp only [p, ha1, ↓reduceDIte]
      exact hd₁ ⟨a.1, ha1⟩ (hT₁.parent r₁ ⟨a.1, ha1⟩) (hT₁.adj_parent r₁ hne1)
    · have ha2 : a.1 ∈ S₂ := (Finset.mem_union.mp a.2).resolve_left ha1
      have hne2 : (⟨a.1, ha2⟩ : S₂) ≠ r₂ := fun h => hav (congrArg Subtype.val h)
      simp only [p, ha1, ↓reduceDIte]
      exact hd₂ ⟨a.1, ha2⟩ (hT₂.parent r₂ ⟨a.1, ha2⟩) (hT₂.adj_parent r₂ hne2)
  rcases (SimpleGraph.parentGraph_adj.mp hxy) with ⟨hne, hEq | hEq⟩
  · subst hEq
    by_cases hxv : x.1 = v
    · exfalso; apply hne; apply Subtype.ext; simp only [p, hxv, hv₁, ↓reduceDIte]
      change v = (hT₁.parent r₁ r₁).1; rw [hT₁.parent_self]
    · exact hstep x hxv
  · subst hEq
    rw [SimpleGraph.dist_comm]
    by_cases hyv : y.1 = v
    · exfalso; apply hne; apply Subtype.ext; simp only [p, hyv, hv₁, ↓reduceDIte]
      change (hT₁.parent r₁ r₁).1 = v; rw [hT₁.parent_self]
    · exact hstep y hyv

/-- Gluing two vertex-disjoint trees `(S₁, T₁)` and `(S₂, T₂)` by adding a single bridge edge
between `r₁ ∈ S₁` and `r₂ ∈ S₂` yields a tree on `S₁ ∪ S₂`. -/
theorem exists_tree_glue_disjoint {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {S₁ S₂ : Finset V} {T₁ : SimpleGraph S₁} {T₂ : SimpleGraph S₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hdisj : Disjoint S₁ S₂)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ S₁) (hr₂ : r₂ ∈ S₂) {d : ℕ}
    (hbridge : T.dist r₁ r₂ ≤ d)
    (hd₁ : ∀ x y : S₁, T₁.Adj x y → T.dist x.1 y.1 ≤ d)
    (hd₂ : ∀ x y : S₂, T₂.Adj x y → T.dist x.1 y.1 ≤ d) :
    ∃ T' : SimpleGraph (S₁ ∪ S₂ : Finset V),
      T'.IsTree ∧ ∀ x y : (S₁ ∪ S₂ : Finset V), T'.Adj x y → T.dist x.1 y.1 ≤ d := by
  classical
  let root₁ : S₁ := ⟨r₁, hr₁⟩
  let root₂ : S₂ := ⟨r₂, hr₂⟩
  let p : (S₁ ∪ S₂ : Finset V) → (S₁ ∪ S₂ : Finset V) := fun x =>
    if hx1 : x.1 ∈ S₁ then
      ⟨(hT₁.parent root₁ ⟨x.1, hx1⟩).1, Finset.mem_union_left _ (hT₁.parent root₁ ⟨x.1, hx1⟩).2⟩
    else
      if x.1 = r₂ then ⟨r₁, Finset.mem_union_left _ hr₁⟩
      else
        have hx2 : x.1 ∈ S₂ := (Finset.mem_union.mp x.2).resolve_left hx1
        ⟨(hT₂.parent root₂ ⟨x.1, hx2⟩).1, Finset.mem_union_right _ (hT₂.parent root₂ ⟨x.1, hx2⟩).2⟩
  let rk : (S₁ ∪ S₂ : Finset V) → ℕ := fun x =>
    if hx1 : x.1 ∈ S₁ then rootedDepth hT₁ root₁ ⟨x.1, hx1⟩
    else 1 + rootedDepth hT₂ root₂ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx1⟩
  have hr₁_u : r₁ ∈ S₁ ∪ S₂ := Finset.mem_union_left _ hr₁
  have htree : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨r₁, hr₁_u⟩ p rk ?_ ?_
    · apply Subtype.ext
      simp only [p, hr₁, ↓reduceDIte]
      change (hT₁.parent root₁ root₁).1 = r₁
      rw [hT₁.parent_self]
    · intro x hx
      have hxr : x.1 ≠ r₁ := fun h => hx (Subtype.ext h)
      by_cases hx1 : x.1 ∈ S₁
      · have hne1 : (⟨x.1, hx1⟩ : S₁) ≠ root₁ := fun h => hxr (congrArg Subtype.val h)
        have hpar := rootedDepth_parent hT₁ root₁ hne1
        simp only [p, rk, hx1, ↓reduceDIte, (hT₁.parent root₁ ⟨x.1, hx1⟩).2, Subtype.eta]
        omega
      · have hx2 : x.1 ∈ S₂ := (Finset.mem_union.mp x.2).resolve_left hx1
        by_cases hxr2 : x.1 = r₂
        · have hr2_n1 : r₂ ∉ S₁ := Finset.disjoint_right.mp hdisj hr₂
          simp only [p, rk, hxr2, hr2_n1, ↓reduceDIte, ↓reduceIte, hr₁]
          have h0 : rootedDepth hT₁ root₁ ⟨r₁, hr₁⟩ = 0 := rootedDepth_self hT₁ root₁
          omega
        · have hne2 : (⟨x.1, hx2⟩ : S₂) ≠ root₂ := fun h => hxr2 (congrArg Subtype.val h)
          have hpar := rootedDepth_parent hT₂ root₂ hne2
          have hp_n1 : (hT₂.parent root₂ ⟨x.1, hx2⟩).1 ∉ S₁ :=
            Finset.disjoint_right.mp hdisj (hT₂.parent root₂ ⟨x.1, hx2⟩).2
          simp only [p, rk, hx1, hxr2, ↓reduceDIte, ↓reduceIte, hp_n1, Subtype.eta]
          omega
  refine ⟨SimpleGraph.parentGraph p, htree, fun x y hxy => ?_⟩
  have hstep : ∀ a : (S₁ ∪ S₂ : Finset V), a.1 ≠ r₁ → T.dist a.1 (p a).1 ≤ d := by
    intro a har
    by_cases ha1 : a.1 ∈ S₁
    · have hne1 : (⟨a.1, ha1⟩ : S₁) ≠ root₁ := fun h => har (congrArg Subtype.val h)
      simp only [p, ha1, ↓reduceDIte]
      exact hd₁ ⟨a.1, ha1⟩ (hT₁.parent root₁ ⟨a.1, ha1⟩) (hT₁.adj_parent root₁ hne1)
    · have ha2 : a.1 ∈ S₂ := (Finset.mem_union.mp a.2).resolve_left ha1
      by_cases har2 : a.1 = r₂
      · have hr2_n1 : r₂ ∉ S₁ := Finset.disjoint_right.mp hdisj hr₂
        simp only [p, har2, hr2_n1, ↓reduceDIte, ↓reduceIte]
        rw [SimpleGraph.dist_comm]; exact hbridge
      · have hne2 : (⟨a.1, ha2⟩ : S₂) ≠ root₂ := fun h => har2 (congrArg Subtype.val h)
        simp only [p, ha1, har2, ↓reduceDIte, ↓reduceIte]
        exact hd₂ ⟨a.1, ha2⟩ (hT₂.parent root₂ ⟨a.1, ha2⟩) (hT₂.adj_parent root₂ hne2)
  rcases SimpleGraph.parentGraph_adj.mp hxy with ⟨hne, hEq | hEq⟩
  · subst hEq
    by_cases hxr : x.1 = r₁
    · exfalso; apply hne; apply Subtype.ext; simp only [p, hxr, hr₁, ↓reduceDIte]
      change r₁ = (hT₁.parent root₁ root₁).1; rw [hT₁.parent_self]
    · exact hstep x hxr
  · subst hEq
    rw [SimpleGraph.dist_comm]
    by_cases hyr : y.1 = r₁
    · exfalso; apply hne; apply Subtype.ext; simp only [p, hyr, hr₁, ↓reduceDIte]
      change (hT₁.parent root₁ root₁).1 = r₁; rw [hT₁.parent_self]
    · exact hstep y hyr

/-- Iteratively glue a list of pairwise disjoint trees onto a base tree `(S₀, T₀)` rooted at `r₀`
when every attached tree's root lies at distance at most `d` from `r₀`. -/
private theorem exists_tree_glue_list {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {d : ℕ} {S₀ : Finset V} {T₀ : SimpleGraph S₀} (hT₀ : T₀.IsTree)
    {r₀ : V} (hr₀ : r₀ ∈ S₀)
    (hd₀ : ∀ x y : S₀, T₀.Adj x y → T.dist x.1 y.1 ≤ d)
    (L : List (Σ' (S : Finset V), { r : V // r ∈ S }))
    (hdisj₀ : ∀ e ∈ L, Disjoint S₀ e.1)
    (hpw : L.Pairwise fun a b => Disjoint a.1 b.1)
    (htrees : ∀ e ∈ L, ∃ Te : SimpleGraph e.1, Te.IsTree ∧
      ∀ x y : e.1, Te.Adj x y → T.dist x.1 y.1 ≤ d)
    (hbridges : ∀ e ∈ L, T.dist r₀ e.2.1 ≤ d) :
    let U : Finset V := S₀ ∪ L.foldr (fun e acc => e.1 ∪ acc) ∅
    ∃ TU : SimpleGraph U, TU.IsTree ∧ ∀ x y : U, TU.Adj x y → T.dist x.1 y.1 ≤ d := by
  induction L generalizing S₀ T₀ with
  | nil =>
    dsimp only
    rw [List.foldr_nil, Finset.union_empty]
    exact ⟨T₀, hT₀, hd₀⟩
  | cons e rest ih =>
    obtain ⟨Te, hTe, hde⟩ := htrees e List.mem_cons_self
    have hdisj_e : Disjoint S₀ e.1 := hdisj₀ e List.mem_cons_self
    have hbr_e : T.dist r₀ e.2.1 ≤ d := hbridges e List.mem_cons_self
    obtain ⟨T₁, hT₁, hd₁⟩ := exists_tree_glue_disjoint hT₀ hTe hdisj_e hr₀ e.2.2 hbr_e hd₀ hde
    have hr₀' : r₀ ∈ S₀ ∪ e.1 := Finset.mem_union_left _ hr₀
    have hpw_cons := List.pairwise_cons.mp hpw
    have hdisj₁ : ∀ f ∈ rest, Disjoint (S₀ ∪ e.1) f.1 := fun f hf =>
      Finset.disjoint_union_left.mpr
        ⟨hdisj₀ f (List.mem_cons_of_mem _ hf), hpw_cons.1 f hf⟩
    obtain ⟨TU, hTU, hdU⟩ := ih hT₁ hr₀' hd₁ hdisj₁ hpw_cons.2
      (fun f hf => htrees f (List.mem_cons_of_mem _ hf))
      (fun f hf => hbridges f (List.mem_cons_of_mem _ hf))
    have hset : (S₀ ∪ e.1) ∪ rest.foldr (fun x acc => x.1 ∪ acc) ∅ =
        S₀ ∪ (e :: rest).foldr (fun x acc => x.1 ∪ acc) ∅ := by
      simp [List.foldr_cons, Finset.union_assoc]
    rw [← hset]
    exact ⟨TU, hTU, hdU⟩

/-! ### Generalized $k = 2$ Tree Split (`main.tex:479-498`) -/

/-- **Generalized $k = 2$ tree split (`main.tex:479-498`)**: Given a finite tree `T` rooted at a
leaf `r` with unique child `b`, and arbitrary positive sizes `n₁, n₂ ≥ 1` with `|V| = n₁ + n₂`,
there exist complementary vertex sets `R, B` (`r ∈ R`, `b ∈ B`, `|R| = n₁`, `|B| = n₂`) and trees
`TR` on `R`, `TB` on `B` whose edges all have length at most `2` in the graph metric of `T`. -/
theorem exists_tree_two_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r b : V}
    (hchild : childrenFinset hT r r = {b})
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hcard : Fintype.card V = n₁ + n₂) :
    ∃ (R B : Finset V) (TR : SimpleGraph R) (TB : SimpleGraph B),
      Disjoint R B ∧ R ∪ B = Finset.univ ∧ r ∈ R ∧ b ∈ B ∧
      R.card = n₁ ∧ B.card = n₂ ∧ TR.IsTree ∧ TB.IsTree ∧
      (∀ x y : R, TR.Adj x y → T.dist x.1 y.1 ≤ 2) ∧
      (∀ x y : B, TB.Adj x y → T.dist x.1 y.1 ≤ 2) := by
  classical
  let R₀ : Finset V := Finset.univ.filter fun x => Even (rootedDepth hT r x)
  let B₀ : Finset V := Finset.univ.filter fun x => Odd (rootedDepth hT r x)
  have hRB₀_disj : Disjoint R₀ B₀ := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hxR).2) (Finset.mem_filter.mp hxB).2
  have hRB₀_union : R₀ ∪ B₀ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, R₀, B₀, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.even_or_odd (rootedDepth hT r x)
  have hRB₀_sum : R₀.card + B₀.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hRB₀_disj, hRB₀_union, Finset.card_univ]
  have hr_R₀ : r ∈ R₀ := by simp [R₀]
  have hb_depth : rootedDepth hT r b = 1 := by
    have hb_mem : b ∈ childrenFinset hT r r := by rw [hchild]; simp
    have hcm := (mem_childrenFinset hT r r b).mp hb_mem
    have hpar := rootedDepth_parent hT r hcm.1
    rw [hcm.2, rootedDepth_self] at hpar
    omega
  have hb_B₀ : b ∈ B₀ := by simp [B₀, hb_depth]
  have hdepth1_eq_b : ∀ x : V, rootedDepth hT r x = 1 → x = b := by
    intro x hx
    have hxr : x ≠ r := fun h => by rw [h, rootedDepth_self] at hx; omega
    have hp0 : rootedDepth hT r (hT.parent r x) = 0 := by
      have hpar := rootedDepth_parent hT r hxr; omega
    have hpr : hT.parent r x = r := (rootedDepth_eq_zero_iff hT r _).mp hp0
    have hxc : x ∈ childrenFinset hT r r := (mem_childrenFinset hT r r x).mpr ⟨hxr, hpr⟩
    rw [hchild, Finset.mem_singleton] at hxc
    exact hxc
  have hdist_parent : ∀ {x : V}, x ≠ r → T.dist x (hT.parent r x) = 1 := fun hx =>
    gdist_one hT.connected (hT.adj_parent r hx)
  have hdist_grand : ∀ {x : V} (hx : x ≠ r) (_ : hT.parent r x ≠ r),
      T.dist x (hT.parent r (hT.parent r x)) ≤ 2 := by
    intro x hx hpx
    have h1 := hdist_parent hx
    have h2 := hdist_parent hpx
    have htri := gdist_tri hT.connected x (hT.parent r x) (hT.parent r (hT.parent r x))
    omega
  -- Helper: a subset `S ⊆ R₀` of size `n₁` minimizing depth sum yields `(R = S, B = Sᶜ)`.
  by_cases hle : n₁ ≤ R₀.card
  · have hpow_ne : (R₀.powersetCard n₁).Nonempty := by
      obtain ⟨S, hSR, hSc⟩ := Finset.exists_subset_card_eq hle
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSR, hSc⟩⟩
    obtain ⟨R, hR_mem, hR_min⟩ :=
      Finset.exists_min_image (R₀.powersetCard n₁) (fun S => ∑ x ∈ S, rootedDepth hT r x) hpow_ne
    obtain ⟨hR_sub, hR_card⟩ := Finset.mem_powersetCard.mp hR_mem
    let B : Finset V := Rᶜ
    have hB_card : B.card = n₂ := by rw [Finset.card_compl, hR_card, hcard]; omega
    have hB₀_sub : B₀ ⊆ B := fun x hxB =>
      Finset.mem_compl.mpr fun hxR => Finset.disjoint_left.mp hRB₀_disj (hR_sub hxR) hxB
    have hr_R : r ∈ R := by
      by_contra hr_nR
      obtain ⟨w, hwR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hwr : w ≠ r := fun h => hr_nR (h ▸ hwR)
      have hw_pos : 0 < rootedDepth hT r w := by
        by_contra h0
        exact hwr ((rootedDepth_eq_zero_iff hT r w).mp (by omega))
      let R' : Finset V := insert r (R.erase w)
      have hr_ner : r ∉ R.erase w := fun h => hr_nR (Finset.mem_of_mem_erase h)
      have hR'_mem : R' ∈ R₀.powersetCard n₁ := by
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hr_R₀ ((Finset.erase_subset _ _).trans hR_sub), ?_⟩
        rw [Finset.card_insert_of_notMem hr_ner, Finset.card_erase_of_mem hwR, hR_card]; omega
      have hmin := hR_min R' hR'_mem
      have hs1 : ∑ z ∈ R', rootedDepth hT r z =
          rootedDepth hT r r + ∑ z ∈ R.erase w, rootedDepth hT r z := Finset.sum_insert hr_ner
      have hs2 : ∑ z ∈ R, rootedDepth hT r z =
          rootedDepth hT r w + ∑ z ∈ R.erase w, rootedDepth hT r z :=
        (Finset.add_sum_erase R (fun z => rootedDepth hT r z) hwR).symm
      rw [rootedDepth_self] at hs1
      omega
    have hR_grand : ∀ x ∈ R, x ≠ r →
        hT.parent r x ≠ r ∧ hT.parent r (hT.parent r x) ∈ R := by
      intro x hxR hxr
      have hx_even : Even (rootedDepth hT r x) := (Finset.mem_filter.mp (hR_sub hxR)).2
      have hx_pos : 0 < rootedDepth hT r x := by
        by_contra h0; exact hxr ((rootedDepth_eq_zero_iff hT r x).mp (by omega))
      have hx_ge2 : 2 ≤ rootedDepth hT r x := by
        obtain ⟨k, hk⟩ := hx_even; omega
      have hpx_dep : rootedDepth hT r (hT.parent r x) + 1 = rootedDepth hT r x :=
        rootedDepth_parent hT r hxr
      have hpx_ne : hT.parent r x ≠ r := fun h => by rw [h, rootedDepth_self] at hpx_dep; omega
      have hpp_dep : rootedDepth hT r (hT.parent r (hT.parent r x)) + 1 =
          rootedDepth hT r (hT.parent r x) := rootedDepth_parent hT r hpx_ne
      refine ⟨hpx_ne, ?_⟩
      by_contra hpp_nR
      have hpp_R₀ : hT.parent r (hT.parent r x) ∈ R₀ := by
        simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨k, hk⟩ := hx_even
        exact ⟨k - 1, by omega⟩
      let R' : Finset V := insert (hT.parent r (hT.parent r x)) (R.erase x)
      have hpp_ner : hT.parent r (hT.parent r x) ∉ R.erase x :=
        fun h => hpp_nR (Finset.mem_of_mem_erase h)
      have hR'_mem : R' ∈ R₀.powersetCard n₁ := by
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hpp_R₀ ((Finset.erase_subset _ _).trans hR_sub), ?_⟩
        rw [Finset.card_insert_of_notMem hpp_ner, Finset.card_erase_of_mem hxR, hR_card]; omega
      have hmin := hR_min R' hR'_mem
      have hs1 : ∑ z ∈ R', rootedDepth hT r z =
          rootedDepth hT r (hT.parent r (hT.parent r x)) +
            ∑ z ∈ R.erase x, rootedDepth hT r z := Finset.sum_insert hpp_ner
      have hs2 : ∑ z ∈ R, rootedDepth hT r z =
          rootedDepth hT r x + ∑ z ∈ R.erase x, rootedDepth hT r z :=
        (Finset.add_sum_erase R (fun z => rootedDepth hT r z) hxR).symm
      omega
    -- Tree `TR` on `R`: connect each `x ∈ R \ {r}` to its grandparent.
    let pR : R → R := fun x =>
      if h : x.1 = r then ⟨r, hr_R⟩
      else ⟨hT.parent r (hT.parent r x.1), (hR_grand x.1 x.2 h).2⟩
    have hTR_tree : (SimpleGraph.parentGraph pR).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨r, hr_R⟩ pR (fun x => rootedDepth hT r x.1)
        (by simp [pR]) ?_
      intro x hx
      have hxr : x.1 ≠ r := fun h => hx (Subtype.ext h)
      have hpx_ne := (hR_grand x.1 x.2 hxr).1
      have h1 := rootedDepth_parent hT r hxr
      have h2 := rootedDepth_parent hT r hpx_ne
      simp only [pR, hxr, ↓reduceDIte]
      omega
    -- Tree `TB` on `B`: connect each `x ∈ B \ {b}` to parent (`x ∈ R₀`) or grandparent (`x ∈ B₀`).
    have hB_parent : ∀ x : B, x.1 ≠ b →
        ∃ y : B, rootedDepth hT r y.1 < rootedDepth hT r x.1 ∧ T.dist x.1 y.1 ≤ 2 := by
      intro ⟨x, hxB⟩ hxb
      have hxr : x ≠ r := fun h => Finset.mem_compl.mp hxB (h ▸ hr_R)
      have hpar := rootedDepth_parent hT r hxr
      rcases Nat.even_or_odd (rootedDepth hT r x) with hev | hodd
      · have hp_odd : Odd (rootedDepth hT r (hT.parent r x)) := by
          obtain ⟨k, hk⟩ := hev
          have hpos : 0 < rootedDepth hT r x := by
            by_contra h0; exact hxr ((rootedDepth_eq_zero_iff hT r x).mp (by omega))
          exact ⟨k - 1, by omega⟩
        have hp_B : hT.parent r x ∈ B :=
          hB₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_odd⟩)
        exact ⟨⟨hT.parent r x, hp_B⟩, by dsimp only; omega,
          by dsimp only; rw [hdist_parent hxr]; omega⟩
      · have hx_ge3 : 3 ≤ rootedDepth hT r x := by
          obtain ⟨k, hk⟩ := hodd
          have hne1 : rootedDepth hT r x ≠ 1 := fun h => hxb (hdepth1_eq_b x h)
          omega
        have hpx_ne : hT.parent r x ≠ r := fun h => by rw [h, rootedDepth_self] at hpar; omega
        have hpp_dep := rootedDepth_parent hT r hpx_ne
        have hpp_odd : Odd (rootedDepth hT r (hT.parent r (hT.parent r x))) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k - 1, by omega⟩
        have hpp_B : hT.parent r (hT.parent r x) ∈ B :=
          hB₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp_odd⟩)
        exact ⟨⟨hT.parent r (hT.parent r x), hpp_B⟩, by dsimp only; omega,
          by dsimp only; exact hdist_grand hxr hpx_ne⟩
    let pB : B → B := fun x =>
      if h : x.1 = b then ⟨b, hB₀_sub hb_B₀⟩ else (hB_parent x h).choose
    have hTB_tree : (SimpleGraph.parentGraph pB).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨b, hB₀_sub hb_B₀⟩ pB (fun x => rootedDepth hT r x.1)
        (by simp [pB]) ?_
      intro x hx
      have hxb : x.1 ≠ b := fun h => hx (Subtype.ext h)
      simp only [pB, hxb, ↓reduceDIte]
      exact (hB_parent x hxb).choose_spec.1
    refine ⟨R, B, SimpleGraph.parentGraph pR, SimpleGraph.parentGraph pB,
      disjoint_compl_right, Finset.union_compl R, hr_R, hB₀_sub hb_B₀, hR_card, hB_card,
      hTR_tree, hTB_tree, ?_, ?_⟩
    · intro x y hxy
      rcases (SimpleGraph.parentGraph_adj.mp hxy).2 with hEq | hEq
      · subst hEq
        by_cases hxr : x.1 = r
        · simp [pR, hxr]
        · simp only [pR, hxr, ↓reduceDIte]
          exact hdist_grand hxr (hR_grand x.1 x.2 hxr).1
      · subst hEq
        rw [SimpleGraph.dist_comm]
        by_cases hyr : y.1 = r
        · simp [pR, hyr]
        · simp only [pR, hyr, ↓reduceDIte]
          exact hdist_grand hyr (hR_grand y.1 y.2 hyr).1
    · intro x y hxy
      rcases (SimpleGraph.parentGraph_adj.mp hxy).2 with hEq | hEq
      · subst hEq
        by_cases hxb : x.1 = b
        · simp [pB, hxb]
        · simp only [pB, hxb, ↓reduceDIte]
          exact (hB_parent x hxb).choose_spec.2
      · subst hEq
        rw [SimpleGraph.dist_comm]
        by_cases hyb : y.1 = b
        · simp [pB, hyb]
        · simp only [pB, hyb, ↓reduceDIte]
          exact (hB_parent y hyb).choose_spec.2
  · -- Symmetric case: `n₂ ≤ B₀.card`. Pick `B ⊆ B₀` of size `n₂` minimizing depth sum, `R = Bᶜ`.
    have hleB : n₂ ≤ B₀.card := by omega
    have hpow_ne : (B₀.powersetCard n₂).Nonempty := by
      obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq hleB
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSB, hSc⟩⟩
    obtain ⟨B, hB_mem, hB_min⟩ :=
      Finset.exists_min_image (B₀.powersetCard n₂) (fun S => ∑ x ∈ S, rootedDepth hT r x) hpow_ne
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB_mem
    let R : Finset V := Bᶜ
    have hR_card : R.card = n₁ := by rw [Finset.card_compl, hB_card, hcard]; omega
    have hR₀_sub : R₀ ⊆ R := fun x hxR =>
      Finset.mem_compl.mpr fun hxB => Finset.disjoint_left.mp hRB₀_disj hxR (hB_sub hxB)
    have hb_B : b ∈ B := by
      by_contra hb_nB
      obtain ⟨w, hwB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hwb : w ≠ b := fun h => hb_nB (h ▸ hwB)
      have hw_odd : Odd (rootedDepth hT r w) := (Finset.mem_filter.mp (hB_sub hwB)).2
      have hw_ge3 : 3 ≤ rootedDepth hT r w := by
        obtain ⟨k, hk⟩ := hw_odd
        have hne1 : rootedDepth hT r w ≠ 1 := fun h => hwb (hdepth1_eq_b w h)
        omega
      let B' : Finset V := insert b (B.erase w)
      have hb_ner : b ∉ B.erase w := fun h => hb_nB (Finset.mem_of_mem_erase h)
      have hB'_mem : B' ∈ B₀.powersetCard n₂ := by
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hb_B₀ ((Finset.erase_subset _ _).trans hB_sub), ?_⟩
        rw [Finset.card_insert_of_notMem hb_ner, Finset.card_erase_of_mem hwB, hB_card]; omega
      have hmin := hB_min B' hB'_mem
      have hs1 : ∑ z ∈ B', rootedDepth hT r z =
          rootedDepth hT r b + ∑ z ∈ B.erase w, rootedDepth hT r z := Finset.sum_insert hb_ner
      have hs2 : ∑ z ∈ B, rootedDepth hT r z =
          rootedDepth hT r w + ∑ z ∈ B.erase w, rootedDepth hT r z :=
        (Finset.add_sum_erase B (fun z => rootedDepth hT r z) hwB).symm
      rw [hb_depth] at hs1
      omega
    have hB_grand : ∀ x ∈ B, x ≠ b →
        x ≠ r ∧ hT.parent r x ≠ r ∧ hT.parent r (hT.parent r x) ∈ B := by
      intro x hxB hxb
      have hx_odd : Odd (rootedDepth hT r x) := (Finset.mem_filter.mp (hB_sub hxB)).2
      have hx_ge3 : 3 ≤ rootedDepth hT r x := by
        obtain ⟨k, hk⟩ := hx_odd
        have hne1 : rootedDepth hT r x ≠ 1 := fun h => hxb (hdepth1_eq_b x h)
        omega
      have hxr : x ≠ r := fun h => by rw [h, rootedDepth_self] at hx_ge3; omega
      have hpx_dep := rootedDepth_parent hT r hxr
      have hpx_ne : hT.parent r x ≠ r := fun h => by rw [h, rootedDepth_self] at hpx_dep; omega
      have hpp_dep := rootedDepth_parent hT r hpx_ne
      refine ⟨hxr, hpx_ne, ?_⟩
      by_contra hpp_nB
      have hpp_B₀ : hT.parent r (hT.parent r x) ∈ B₀ := by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨k, hk⟩ := hx_odd
        exact ⟨k - 1, by omega⟩
      let B' : Finset V := insert (hT.parent r (hT.parent r x)) (B.erase x)
      have hpp_ner : hT.parent r (hT.parent r x) ∉ B.erase x :=
        fun h => hpp_nB (Finset.mem_of_mem_erase h)
      have hB'_mem : B' ∈ B₀.powersetCard n₂ := by
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hpp_B₀ ((Finset.erase_subset _ _).trans hB_sub), ?_⟩
        rw [Finset.card_insert_of_notMem hpp_ner, Finset.card_erase_of_mem hxB, hB_card]; omega
      have hmin := hB_min B' hB'_mem
      have hs1 : ∑ z ∈ B', rootedDepth hT r z =
          rootedDepth hT r (hT.parent r (hT.parent r x)) +
            ∑ z ∈ B.erase x, rootedDepth hT r z := Finset.sum_insert hpp_ner
      have hs2 : ∑ z ∈ B, rootedDepth hT r z =
          rootedDepth hT r x + ∑ z ∈ B.erase x, rootedDepth hT r z :=
        (Finset.add_sum_erase B (fun z => rootedDepth hT r z) hxB).symm
      omega
    let pB : B → B := fun x =>
      if h : x.1 = b then ⟨b, hb_B⟩
      else ⟨hT.parent r (hT.parent r x.1), (hB_grand x.1 x.2 h).2.2⟩
    have hTB_tree : (SimpleGraph.parentGraph pB).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨b, hb_B⟩ pB (fun x => rootedDepth hT r x.1)
        (by simp [pB]) ?_
      intro x hx
      have hxb : x.1 ≠ b := fun h => hx (Subtype.ext h)
      have hg := hB_grand x.1 x.2 hxb
      have h1 := rootedDepth_parent hT r hg.1
      have h2 := rootedDepth_parent hT r hg.2.1
      simp only [pB, hxb, ↓reduceDIte]
      omega
    have hR_parent : ∀ x : R, x.1 ≠ r →
        ∃ y : R, rootedDepth hT r y.1 < rootedDepth hT r x.1 ∧ T.dist x.1 y.1 ≤ 2 := by
      intro ⟨x, hxR⟩ hxr
      dsimp only at hxr ⊢
      have hpar := rootedDepth_parent hT r hxr
      rcases Nat.even_or_odd (rootedDepth hT r x) with hev | hodd
      · have hx_pos : 0 < rootedDepth hT r x := by
          by_contra h0; exact hxr ((rootedDepth_eq_zero_iff hT r x).mp (by omega))
        have hx_ge2 : 2 ≤ rootedDepth hT r x := by obtain ⟨k, hk⟩ := hev; omega
        have hpx_ne : hT.parent r x ≠ r := fun h => by rw [h, rootedDepth_self] at hpar; omega
        have hpp_dep := rootedDepth_parent hT r hpx_ne
        have hpp_ev : Even (rootedDepth hT r (hT.parent r (hT.parent r x))) := by
          obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
        have hpp_R : hT.parent r (hT.parent r x) ∈ R :=
          hR₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp_ev⟩)
        exact ⟨⟨hT.parent r (hT.parent r x), hpp_R⟩, by dsimp only; omega,
          by dsimp only; exact hdist_grand hxr hpx_ne⟩
      · have hp_ev : Even (rootedDepth hT r (hT.parent r x)) := by
          obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
        have hp_R : hT.parent r x ∈ R :=
          hR₀_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_ev⟩)
        exact ⟨⟨hT.parent r x, hp_R⟩, by dsimp only; omega,
          by dsimp only; rw [hdist_parent hxr]; omega⟩
    let pR : R → R := fun x =>
      if h : x.1 = r then ⟨r, hR₀_sub hr_R₀⟩ else (hR_parent x h).choose
    have hTR_tree : (SimpleGraph.parentGraph pR).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨r, hR₀_sub hr_R₀⟩ pR (fun x => rootedDepth hT r x.1)
        (by simp [pR]) ?_
      intro x hx
      have hxr : x.1 ≠ r := fun h => hx (Subtype.ext h)
      simp only [pR, hxr, ↓reduceDIte]
      exact (hR_parent x hxr).choose_spec.1
    refine ⟨R, B, SimpleGraph.parentGraph pR, SimpleGraph.parentGraph pB,
      disjoint_compl_left, by rw [Finset.union_comm]; exact Finset.union_compl B,
      hR₀_sub hr_R₀, hb_B, hR_card, hB_card, hTR_tree, hTB_tree, ?_, ?_⟩
    · intro x y hxy
      rcases (SimpleGraph.parentGraph_adj.mp hxy).2 with hEq | hEq
      · subst hEq
        by_cases hxr : x.1 = r
        · simp [pR, hxr]
        · simp only [pR, hxr, ↓reduceDIte]
          exact (hR_parent x hxr).choose_spec.2
      · subst hEq
        rw [SimpleGraph.dist_comm]
        by_cases hyr : y.1 = r
        · simp [pR, hyr]
        · simp only [pR, hyr, ↓reduceDIte]
          exact (hR_parent y hyr).choose_spec.2
    · intro x y hxy
      rcases (SimpleGraph.parentGraph_adj.mp hxy).2 with hEq | hEq
      · subst hEq
        by_cases hxb : x.1 = b
        · simp [pB, hxb]
        · simp only [pB, hxb, ↓reduceDIte]
          have hg := hB_grand x.1 x.2 hxb
          exact hdist_grand hg.1 hg.2.1
      · subst hEq
        rw [SimpleGraph.dist_comm]
        by_cases hyb : y.1 = b
        · simp [pB, hyb]
        · simp only [pB, hyb, ↓reduceDIte]
          have hg := hB_grand y.1 y.2 hyb
          exact hdist_grand hg.1 hg.2.1

/-! ### Helper for $k = 3$: splitting `U_j^v` (subtree of child `u` plus parent `v`) -/

/-- For a child `u` of `v` in a tree `T` rooted at `r₀`, the augmented subtree
`U_u^v := insert v (rootedSubtree hT r₀ u)` induces a tree in which `v` is a leaf with unique
child `u`. Applying `exists_tree_two_split` splits `U_u^v` into `T_v` (containing `v`, size `n_v`)
and `T_u` (containing `u`, size `n_u`), both having edges of distance `≤ 2` in `T`. -/
theorem exists_child_subtree_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ v u : V)
    (hu_child : u ∈ childrenFinset hT r₀ v)
    {n_v n_u : ℕ} (hnv : 1 ≤ n_v) (hnu : 1 ≤ n_u)
    (hcard : (rootedSubtree hT r₀ u).card + 1 = n_v + n_u) :
    let U := rootedSubtree hT r₀ u
    ∃ (Tv Tu : Finset V) (GTv : SimpleGraph Tv) (GTu : SimpleGraph Tu),
      Disjoint Tv Tu ∧ Tv ∪ Tu = insert v U ∧ v ∈ Tv ∧ u ∈ Tu ∧
      Tv.card = n_v ∧ Tu.card = n_u ∧ GTv.IsTree ∧ GTu.IsTree ∧
      (∀ x y : Tv, GTv.Adj x y → T.dist x.1 y.1 ≤ 2) ∧
      (∀ x y : Tu, GTu.Adj x y → T.dist x.1 y.1 ≤ 2) := by
  classical
  have hcm := (mem_childrenFinset hT r₀ v u).mp hu_child
  set U : Finset V := rootedSubtree hT r₀ u
  have hv_nU : v ∉ U := by
    rw [mem_rootedSubtree]
    intro hmem
    have hle := rootedDepth_le_of_mem_pathTo hT r₀ hmem
    have hpar := rootedDepth_parent hT r₀ hcm.1
    rw [hcm.2] at hpar
    omega
  have huv_adj : T.Adj v u := hcm.2 ▸ (hT.adj_parent r₀ hcm.1).symm
  have hU_ne_r0 : ∀ z ∈ U, z ≠ r₀ := by
    intro z hz hzr
    rw [hzr] at hz
    have hmem := (mem_rootedSubtree hT r₀ u r₀).mp hz
    rw [SimpleGraph.IsTree.pathTo_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact hcm.1 hmem
  let W : Finset V := insert v U
  have hW_card : Fintype.card W = n_v + n_u := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hv_nU]
    omega
  have hW_tree : (T.induce (W : Set V)).IsTree := by
    let p : W → W := fun x =>
      if hx : x.1 = v then ⟨v, Finset.mem_insert_self v U⟩
      else
        have hxU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left hx
        have hxr : x.1 ≠ r₀ := hU_ne_r0 x.1 hxU
        if hxu : x.1 = u then ⟨v, Finset.mem_insert_self v U⟩
        else
          have hpU : hT.parent r₀ x.1 ∈ U := by
            have hmem := (mem_rootedSubtree hT r₀ u x.1).mp hxU
            rw [pathTo_eq_cons_parent hT r₀ hxr, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hmem
            exact (mem_rootedSubtree hT r₀ u _).mpr (hmem.resolve_left (Ne.symm hxu))
          ⟨hT.parent r₀ x.1, Finset.mem_insert_of_mem hpU⟩
    let rk : W → ℕ := fun x =>
      if x.1 = v then 0 else rootedDepth hT r₀ x.1 + 1
    have hpt : (SimpleGraph.parentGraph p).IsTree := by
      refine isTree_parentGraph_of_rank_lt ⟨v, Finset.mem_insert_self v U⟩ p rk (by simp [p]) ?_
      intro x hx
      have hxv : x.1 ≠ v := fun h => hx (Subtype.ext h)
      by_cases hxu : x.1 = u
      · simp only [p, rk, hxu, huv_adj.ne.symm, ↓reduceDIte, ↓reduceIte]
        omega
      · have hxU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left hxv
        have hxr : x.1 ≠ r₀ := hU_ne_r0 x.1 hxU
        have hpar := rootedDepth_parent hT r₀ hxr
        have hp_nv : hT.parent r₀ x.1 ≠ v := by
          intro hEq
          have hpU : hT.parent r₀ x.1 ∈ U := by
            have hmem := (mem_rootedSubtree hT r₀ u x.1).mp hxU
            rw [pathTo_eq_cons_parent hT r₀ hxr, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hmem
            exact (mem_rootedSubtree hT r₀ u _).mpr (hmem.resolve_left (Ne.symm hxu))
          exact hv_nU (hEq ▸ hpU)
        simp only [p, rk, hxv, hxu, hp_nv, ↓reduceDIte, ↓reduceIte]
        omega
    have hEq : T.induce (W : Set V) = SimpleGraph.parentGraph p := by
      ext x y
      simp only [SimpleGraph.induce_adj, SimpleGraph.parentGraph_adj, hT.adj_iff_parent r₀]
      have hp_eq : ∀ a : W, a.1 ≠ v →
          a.1 ≠ r₀ ∧ (p a).1 = hT.parent r₀ a.1 := by
        intro a hav
        have haU : a.1 ∈ U := (Finset.mem_insert.mp a.2).resolve_left hav
        have har : a.1 ≠ r₀ := hU_ne_r0 a.1 haU
        refine ⟨har, ?_⟩
        by_cases hau : a.1 = u
        · simp only [p, hau, huv_adj.ne.symm, ↓reduceDIte, hcm.2]
        · simp only [p, hav, hau, ↓reduceDIte]
      constructor
      · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
        · have hxv : x.1 ≠ v := by
            intro hxv_eq
            have hyU : y.1 ∈ U := (Finset.mem_insert.mp y.2).resolve_left
              (fun h => (hT.adj_parent r₀ hx).ne (hpx.trans (h.trans hxv_eq.symm)).symm)
            have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ u y.1).mp hyU)
            have h1 := rootedDepth_parent hT r₀ hx
            have h2 := rootedDepth_parent hT r₀ hcm.1
            rw [hpx] at h1; rw [hxv_eq] at h1; rw [hcm.2] at h2
            omega
          refine ⟨fun hEq => (hT.adj_parent r₀ hx).ne
            (hpx.trans (congrArg Subtype.val hEq).symm).symm, Or.inl (Subtype.ext ?_)⟩
          rw [(hp_eq x hxv).2, hpx]
        · have hyv : y.1 ≠ v := by
            intro hyv_eq
            have hxU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left
              (fun h => (hT.adj_parent r₀ hy).ne (hpy.trans (h.trans hyv_eq.symm)).symm)
            have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ u x.1).mp hxU)
            have h1 := rootedDepth_parent hT r₀ hy
            have h2 := rootedDepth_parent hT r₀ hcm.1
            rw [hpy] at h1; rw [hyv_eq] at h1; rw [hcm.2] at h2
            omega
          refine ⟨fun hEq => (hT.adj_parent r₀ hy).ne (hpy.trans (congrArg Subtype.val hEq)).symm,
            Or.inr (Subtype.ext ?_)⟩
          rw [(hp_eq y hyv).2, hpy]
      · rintro ⟨hne, h1 | h2⟩
        · have hxv : x.1 ≠ v := fun h => hne (by
            rw [← h1]; apply Subtype.ext; simp [p, h])
          exact Or.inl ⟨(hp_eq x hxv).1, (hp_eq x hxv).2.symm.trans (congrArg Subtype.val h1)⟩
        · have hyv : y.1 ≠ v := fun h => hne (by
            rw [← h2]; apply Subtype.ext; simp [p, h])
          exact Or.inr ⟨(hp_eq y hyv).1, (hp_eq y hyv).2.symm.trans (congrArg Subtype.val h2)⟩
    rw [hEq]
    exact hpt
  let rv : W := ⟨v, Finset.mem_insert_self v U⟩
  let ru : W := ⟨u, Finset.mem_insert_of_mem (self_mem_rootedSubtree hT r₀ u)⟩
  have hrv_ru : rv ≠ ru := fun h => huv_adj.ne (congrArg Subtype.val h)
  have hchild_W : childrenFinset hW_tree rv rv = {ru} := by
    ext x
    simp only [mem_childrenFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hxr, hpx⟩
      have hadjW : (T.induce (W : Set V)).Adj x rv := hpx ▸ hW_tree.adj_parent rv hxr
      have hadj : T.Adj x.1 v := SimpleGraph.induce_adj.mp hadjW
      have hxU : x.1 ∈ U := (Finset.mem_insert.mp x.2).resolve_left (fun h => hxr (Subtype.ext h))
      rcases (hT.adj_iff_parent r₀).mp hadj with ⟨hx_ne, hpx_T⟩ | ⟨hv_ne, hpv_T⟩
      · -- `x` is a child of `v` in `T`, and `x ∈ rootedSubtree hT r₀ u`, so `x = u`!
        have hu_mem := (mem_rootedSubtree hT r₀ u x.1).mp hxU
        rw [pathTo_eq_cons_parent hT r₀ hx_ne, SimpleGraph.Walk.support_cons, hpx_T,
          List.mem_cons] at hu_mem
        rcases hu_mem with hEq | hu_v
        · exact Subtype.ext hEq.symm
        · exact absurd ((mem_rootedSubtree hT r₀ u v).mpr hu_v) hv_nU
      · -- `parent r₀ v = x`, impossible since `x ∈ U` has depth `> depth v`.
        have hle := rootedDepth_le_of_mem_pathTo hT r₀ ((mem_rootedSubtree hT r₀ u x.1).mp hxU)
        have h1 := rootedDepth_parent hT r₀ hv_ne
        have h2 := rootedDepth_parent hT r₀ hcm.1
        rw [hpv_T] at h1; rw [hcm.2] at h2
        omega
    · rintro rfl
      refine ⟨hrv_ru.symm, ?_⟩
      have hadjW : (T.induce (W : Set V)).Adj rv ru := huv_adj
      rcases (hW_tree.adj_iff_parent rv).mp hadjW with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd rfl h
      · exact h
  obtain ⟨Rv, Ru, TRv, TRu, hdisjW, hunionW, hrv_mem, hru_mem, hRv_card, hRu_card,
    hTRv_tree, hTRu_tree, hTRv_d, hTRu_d⟩ :=
    exists_tree_two_split hW_tree hchild_W hnv hnu hW_card
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let Tv : Finset V := Rv.map emb
  let Tu : Finset V := Ru.map emb
  let eqvV : Rv ≃ Tv :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hm : x.1 ∈ Tv := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hm).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_map.mp hy).choose_spec.2 }
  let eqvU : Ru ≃ Tu :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hm : x.1 ∈ Tu := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hm).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_map.mp hy).choose_spec.2 }
  have hcomap : ∀ {α β : Type _} [Finite α] [Finite β] {G : SimpleGraph α}
      (hG : G.IsTree) (f : β ≃ α), (G.comap f).IsTree := by
    intro α β _ _ G hG f
    obtain ⟨r⟩ := hG.connected.nonempty
    let p : β → β := fun x => f.symm (hG.parent r (f x))
    have hpt : (SimpleGraph.parentGraph p).IsTree := by
      refine isTree_parentGraph_of_rank_lt (f.symm r) p (fun x => rootedDepth hG r (f x))
        (by simp [p]) ?_
      intro x hx
      have hfx : f x ≠ r := fun h => hx (f.injective (by simp [h]))
      simp only [p, Equiv.apply_symm_apply]
      have hpar := rootedDepth_parent hG r hfx
      omega
    have hEq : G.comap f = SimpleGraph.parentGraph p := by
      ext x y
      simp only [SimpleGraph.comap_adj, SimpleGraph.parentGraph_adj, hG.adj_iff_parent r]
      constructor
      · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
        · refine ⟨fun hEq => ?_, Or.inl (by simp [p, hpx])⟩
          rw [hEq] at hpx; exact (hG.adj_parent r (hEq ▸ hx)).ne hpx.symm
        · refine ⟨fun hEq => ?_, Or.inr (by simp [p, hpy])⟩
          rw [← hEq] at hpy; exact (hG.adj_parent r (hEq.symm ▸ hy)).ne hpy.symm
      · rintro ⟨hne, h1 | h2⟩
        · have hx : f x ≠ r := fun h => hne (by
            rw [← h1]; simp only [p, h, hG.parent_self]; exact (f.symm_apply_eq.mpr h.symm).symm)
          exact Or.inl ⟨hx, by simpa [p] using congrArg f h1⟩
        · have hy : f y ≠ r := fun h => hne (by
            rw [← h2]; simp only [p, h, hG.parent_self]; exact f.symm_apply_eq.mpr h.symm)
          exact Or.inr ⟨hy, by simpa [p] using congrArg f h2⟩
    rw [hEq]
    exact hpt
  refine ⟨Tv, Tu, TRv.comap eqvV.symm, TRu.comap eqvU.symm, ?_, ?_,
    Finset.mem_map.mpr ⟨rv, hrv_mem, rfl⟩, Finset.mem_map.mpr ⟨ru, hru_mem, rfl⟩,
    by rw [Finset.card_map, hRv_card], by rw [Finset.card_map, hRu_card],
    hcomap hTRv_tree eqvV.symm, hcomap hTRu_tree eqvU.symm, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxv hxu
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hxv
    obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hxu
    have : y₁ = y₂ := Subtype.ext hEq.symm
    subst this
    exact Finset.disjoint_left.mp hdisjW hy₁ hy₂
  · ext x
    simp only [Tv, Tu, Finset.mem_union, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact y.2
    · intro hxW
      have hx_u : (⟨x, hxW⟩ : W) ∈ Rv ∪ Ru := hunionW ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hx_u with h1 | h2
      · exact Or.inl ⟨⟨x, hxW⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨x, hxW⟩, h2, rfl⟩
  · intro x y hxy
    have hx_val : (eqvV.symm x).1.1 = x.1 := (Finset.mem_map.mp x.2).choose_spec.2
    have hy_val : (eqvV.symm y).1.1 = y.1 := (Finset.mem_map.mp y.2).choose_spec.2
    rw [← hx_val, ← hy_val]
    exact (gdist_le_induce hW_tree.connected _ _).trans (hTRv_d _ _ hxy)
  · intro x y hxy
    have hx_val : (eqvU.symm x).1.1 = x.1 := (Finset.mem_map.mp x.2).choose_spec.2
    have hy_val : (eqvU.symm y).1.1 = y.1 := (Finset.mem_map.mp y.2).choose_spec.2
    rw [← hx_val, ← hy_val]
    exact (gdist_le_induce hW_tree.connected _ _).trans (hTRu_d _ _ hxy)

/-! ### Prefix-splitting a child list of a node `v` with modified first child -/

/-- Prefix-splitting a child list `cs` of a node `v`: given initial weight `s₀ < n` and total weight
`s₀ + ∑_{u ∈ cs} |rootedSubtree hT r₀ u| ≥ n`, find the first child `u` whose addition reaches or
exceeds `n`. -/
theorem exists_prefix_split_children {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ v : V)
    (cs : List V) (hcs_nd : cs.Nodup)
    (hcs_child : ∀ u ∈ cs, u ∈ childrenFinset hT r₀ v)
    {n s₀ : ℕ} (hs₀_lt : s₀ < n)
    (hsum_ge : n ≤ s₀ + (cs.map fun u => (rootedSubtree hT r₀ u).card).sum) :
    ∃ (pre suf : List V) (u : V),
      cs = pre ++ u :: suf ∧
      s₀ + (pre.map fun c => (rootedSubtree hT r₀ c).card).sum < n ∧
      n ≤ s₀ + (pre.map fun c => (rootedSubtree hT r₀ c).card).sum +
        (rootedSubtree hT r₀ u).card := by
  induction cs generalizing s₀ with
  | nil => simp at hsum_ge; omega
  | cons u rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum_ge
    by_cases h1 : n ≤ s₀ + (rootedSubtree hT r₀ u).card
    · exact ⟨[], rest, u, rfl, by simpa using hs₀_lt, by simpa using h1⟩
    · have hnd_r := (List.nodup_cons.mp hcs_nd).2
      have hch_r : ∀ c ∈ rest, c ∈ childrenFinset hT r₀ v :=
        fun c hc => hcs_child c (List.mem_cons_of_mem _ hc)
      obtain ⟨pre, suf, u', hEq, hlt, hge⟩ :=
        ih hnd_r hch_r (s₀ := s₀ + (rootedSubtree hT r₀ u).card) (by omega) (by omega)
      refine ⟨u :: pre, suf, u', by rw [hEq]; rfl, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega

/-- Helper: build a tree on `⋃_{u ∈ L} rootedSubtree hT r₀ u` together with a base tree `(S₀, T₀)`
whose root `r_base` lies at distance at most `2` from every `u ∈ L`. -/
theorem exists_glue_child_subtrees {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ v : V)
    {S₀ : Finset V} {T₀ : SimpleGraph S₀} (hT₀ : T₀.IsTree) {r_base : V} (hr_base : r_base ∈ S₀)
    (hd₀ : ∀ x y : S₀, T₀.Adj x y → T.dist x.1 y.1 ≤ 2)
    (L : List V) (hL_nd : L.Nodup)
    (hL_ch : ∀ u ∈ L, u ∈ childrenFinset hT r₀ v)
    (hdisj₀ : ∀ u ∈ L, Disjoint S₀ (rootedSubtree hT r₀ u))
    (hdist_base : ∀ u ∈ L, T.dist r_base u ≤ 2) :
    let U : Finset V := S₀ ∪ L.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅
    U.card = S₀.card + (L.map fun u => (rootedSubtree hT r₀ u).card).sum ∧
    ∃ TU : SimpleGraph U, TU.IsTree ∧ ∀ x y : U, TU.Adj x y → T.dist x.1 y.1 ≤ 2 := by
  classical
  have hpw_sub :
      L.Pairwise fun a b => Disjoint (rootedSubtree hT r₀ a) (rootedSubtree hT r₀ b) := by
    refine List.Pairwise.imp_of_mem ?_ hL_nd
    intro a b ha hb hab
    exact disjoint_rootedSubtree_children hT r₀ v (hL_ch a ha) (hL_ch b hb) hab
  have hdisj_fold : ∀ (A : Finset V) (M : List V),
      (∀ u ∈ M, Disjoint A (rootedSubtree hT r₀ u)) →
      Disjoint A (M.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅) := by
    intro A M hM
    induction M with
    | nil => simp
    | cons w ws ihw =>
      simp only [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨hM w List.mem_cons_self, ihw (fun z hz => hM z (List.mem_cons_of_mem _ hz))⟩
  have hcard_fold : ∀ (M : List V),
      (M.Pairwise fun a b => Disjoint (rootedSubtree hT r₀ a) (rootedSubtree hT r₀ b)) →
      (M.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅).card =
        (M.map fun u => (rootedSubtree hT r₀ u).card).sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons u rest ih =>
      have hp := List.pairwise_cons.mp hM
      have hdisj : Disjoint (rootedSubtree hT r₀ u)
          (rest.foldr (fun c acc => rootedSubtree hT r₀ c ∪ acc) ∅) :=
        hdisj_fold _ rest hp.1
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.card_union_of_disjoint hdisj, ih hp.2]
  have hdisj_S₀ : Disjoint S₀ (L.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅) :=
    hdisj_fold S₀ L hdisj₀
  refine ⟨by rw [Finset.card_union_of_disjoint hdisj_S₀, hcard_fold L hpw_sub], ?_⟩
  let L' : List (Σ' (S : Finset V), { r : V // r ∈ S }) :=
    L.map fun u => ⟨rootedSubtree hT r₀ u, ⟨u, self_mem_rootedSubtree hT r₀ u⟩⟩
  have hfold_eq : L'.foldr (fun e acc => e.1 ∪ acc) ∅ =
      L.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅ := by
    have hgen : ∀ M : List V,
        (M.map fun u => (⟨rootedSubtree hT r₀ u, ⟨u, self_mem_rootedSubtree hT r₀ u⟩⟩ :
          Σ' (S : Finset V), { r : V // r ∈ S })).foldr (fun e acc => e.1 ∪ acc) ∅ =
        M.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅ := by
      intro M
      induction M with
      | nil => rfl
      | cons u rest ih => simp [ih]
    exact hgen L
  have hres := exists_tree_glue_list hT₀ hr_base hd₀ L'
    (by
      intro e he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      exact hdisj₀ u hu)
    (by
      rw [List.pairwise_map]
      exact hpw_sub)
    (by
      intro e he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      have hcm := (mem_childrenFinset hT r₀ v u).mp (hL_ch u hu)
      refine ⟨T.induce (rootedSubtree hT r₀ u : Set V), isTree_rootedSubtree hT r₀ hcm.1,
        fun x y hxy => ?_⟩
      exact (gdist_one hT.connected hxy).le.trans (by omega))
    (by
      intro e he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      exact hdist_base u hu)
  dsimp only at hres ⊢
  rw [hfold_eq] at hres
  exact hres

/-- Membership in `L.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅`. -/
theorem mem_foldr_subtrees {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V) (L : List V) (x : V) :
    x ∈ L.foldr (fun u acc => rootedSubtree hT r₀ u ∪ acc) ∅ ↔
      ∃ u ∈ L, x ∈ rootedSubtree hT r₀ u := by
  induction L with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨w, hw, hxw⟩)
      · exact ⟨u, Or.inl rfl, h⟩
      · exact ⟨w, Or.inr hw, hxw⟩
    · rintro ⟨w, rfl | hw, hxw⟩
      · exact Or.inl hxw
      · exact Or.inr ⟨w, hw, hxw⟩


end Papers.arxiv_2111_05780
