module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SteinerTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Steiner Distance in Finite Simple Graphs

Definitions and combinatorial properties of the Steiner distance $d_G(S)$ of a vertex subset in a
finite simple graph (`arXiv:2107.05742`, Section 1 and Section 2 prerequisites), formalized under
standard Lean axioms inside `Papers.arxiv_2107_05742` on top of `SimpleGraph.IsSteinerTree` and
`SimpleGraph.IsVertexConnected`.

## Main declarations

- `steinerDist`, `steinerDist_def`, `steinerDist_le_card_edgeFinset'`,
  `exists_connected_subgraph_card_edgeFinset'_eq`, `isSteinerTree_of_connected_card_edgeFinset'_eq`,
  `steinerDist_eq_sInf_isSteinerTree`, `exists_isSteinerTree_card_edgeFinset'_eq`,
  `steinerDist_iso`, `steinerDist_empty`, `steinerDist_singleton`, `steinerDist_pair`.
- `card_sub_one_le_steinerDist`, `steinerDist_le_card_sub_one`, `steinerDist_univ`,
  `steinerDist_eq_card_sub_one_iff`, `exists_powersetCard_steinerDist_eq`,
  `forall_steinerDist_eq_iff_isVertexConnected`.

## Source correspondence

Corresponds to `main.tex`:
- **Section 1 (Introduction)**: definition of $S$-Steiner tree and Steiner distance $d_G(S)$,
  reduction $d_G(\{u, v\}) = d_G(u, v)$, and lower bound $d_G(S) \ge |S| - 1$.
- **Section 2 (Proof ingredients for sharp bounds)**: sandwich bounds $k - 1 \le d_G(S) \le n - 1$,
  leaf-peeling existence of a $k$-subset with $d_G(S) = k - 1$, and equality equivalence
  $\forall |S| = k,\, d_G(S) = k - 1 \iff \kappa(G) \ge n - k + 1$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

private lemma map_map_symm_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S : Finset V) :
    (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨y, ⟨z, hz, hy⟩, hx⟩
    have hxz : x = z := by
      rw [← hx, ← hy]
      exact e.left_inv z
    exact hxz ▸ hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv x⟩

section SteinerDist

variable {V W : Type*}

/-- The **Steiner distance** $d_G(S)$ of a vertex subset `S : Finset V` in a finite simple graph
`G`, defined as the minimum number of edges of a connected subgraph of `G` whose vertex set
contains `S` (returning `0` by `Nat.sInf` totalization if no such connected subgraph exists). -/
noncomputable def steinerDist [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  sInf {m : ℕ | ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧ H.edgeFinset'.card = m}

/-- Definitional formula for `steinerDist`. -/
lemma steinerDist_def [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    steinerDist G S =
      sInf {m : ℕ |
        ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧ H.edgeFinset'.card = m} := by
  rw [steinerDist]

/-- Any connected subgraph `H` covering `S` bounds `steinerDist G S` above by
`H.edgeFinset'.card`. -/
theorem steinerDist_le_card_edgeFinset' [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {H : G.Subgraph} (hH : H.Connected) (hS : (S : Set V) ⊆ H.verts) :
    steinerDist G S ≤ H.edgeFinset'.card :=
  Nat.sInf_le ⟨H, hH, hS, rfl⟩

/-- Every connected graph admits a connected subgraph covering `S` whose edge count attains
`steinerDist G S`. -/
theorem exists_connected_subgraph_card_edgeFinset'_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (S : Finset V) :
    ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧
      H.edgeFinset'.card = steinerDist G S := by
  have htop : (⊤ : G.Subgraph).Connected := ⟨Subgraph.topIso.connected_iff.mpr hG⟩
  have hne :
      ({m : ℕ |
        ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧
          H.edgeFinset'.card = m}).Nonempty :=
    ⟨(⊤ : G.Subgraph).edgeFinset'.card, ⊤, htop, Set.subset_univ _, rfl⟩
  exact Nat.sInf_mem hne

/-- Any connected subgraph `H` covering `S` of minimum size `steinerDist G S` is a Steiner tree
for `S` in `G` (in particular, `H.coe.IsTree`). -/
theorem isSteinerTree_of_connected_card_edgeFinset'_eq [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {H : G.Subgraph} (hH : H.Connected) (hS : (S : Set V) ⊆ H.verts)
    (hcard : H.edgeFinset'.card = steinerDist G S) :
    G.IsSteinerTree (S : Set V) H := by
  obtain ⟨T, hTH, hT⟩ := exists_isSteinerTree_le_of_connected hH hS
  have hle : H.edgeFinset'.card ≤ T.edgeFinset'.card :=
    hcard ▸ steinerDist_le_card_edgeFinset' hT.connected hT.subset_verts
  have hedgeFin : T.edgeFinset' = H.edgeFinset' :=
    Finset.eq_of_subset_of_card_le (Subgraph.edgeFinset'_mono hTH) hle
  have hedge : T.edgeSet = H.edgeSet := by
    rw [← T.coe_edgeFinset', ← H.coe_edgeFinset', hedgeFin]
  rcases subsingleton_or_nontrivial H.verts with hsub | hnt
  · have := hH.coe.nonempty
    exact ⟨IsTree.of_subsingleton, hS⟩
  · have hverts : T.verts = H.verts := Set.Subset.antisymm hTH.1 fun v hv ↦ by
      obtain ⟨w, hw⟩ := hH.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
      have he : s(v, w) ∈ T.edgeSet := hedge ▸ (Subgraph.mem_edgeSet.mpr hw)
      exact T.mem_verts_of_mem_edge he (Sym2.mem_mk_left v w)
    have hTeq : T = H := Subgraph.ext hverts <| funext₂ fun u v ↦ propext
      ⟨fun huv ↦ hTH.2 huv, fun huv ↦
        Subgraph.mem_edgeSet.mp (hedge ▸ Subgraph.mem_edgeSet.mpr huv)⟩
    exact hTeq ▸ hT

/-- `steinerDist G S` equals the minimum edge count of an `S`-Steiner tree in `G`. -/
theorem steinerDist_eq_sInf_isSteinerTree [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    steinerDist G S =
      sInf {m : ℕ | ∃ T : G.Subgraph, G.IsSteinerTree (S : Set V) T ∧ T.edgeFinset'.card = m} := by
  let A : Set ℕ :=
    {m : ℕ | ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧ H.edgeFinset'.card = m}
  let B : Set ℕ :=
    {m : ℕ | ∃ T : G.Subgraph, G.IsSteinerTree (S : Set V) T ∧ T.edgeFinset'.card = m}
  have hBA : B ⊆ A := fun m ⟨T, hT, hm⟩ ↦ ⟨T, hT.connected, hT.subset_verts, hm⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hB : B = ∅ := Set.subset_empty_iff.mp (hA ▸ hBA)
    change sInf A = sInf B
    rw [hA, hB]
  · obtain ⟨H, hH, hS, hcard⟩ := Nat.sInf_mem hA
    have hmemB : sInf A ∈ B :=
      ⟨H, isSteinerTree_of_connected_card_edgeFinset'_eq hH hS hcard, hcard⟩
    change sInf A = sInf B
    exact le_antisymm (Nat.sInf_le (hBA (Nat.sInf_mem ⟨sInf A, hmemB⟩))) (Nat.sInf_le hmemB)

/-- Every connected graph admits a minimum-size Steiner tree for `S` attaining `steinerDist G S`. -/
theorem exists_isSteinerTree_card_edgeFinset'_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (S : Finset V) :
    ∃ T : G.Subgraph, G.IsSteinerTree (S : Set V) T ∧ T.edgeFinset'.card = steinerDist G S := by
  obtain ⟨H, hH, hS, hcard⟩ := exists_connected_subgraph_card_edgeFinset'_eq hG S
  exact ⟨H, isSteinerTree_of_connected_card_edgeFinset'_eq hH hS hcard, hcard⟩

private lemma steinerDist_set_subset_map [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (S : Finset V) :
    {m : ℕ | ∃ H : G.Subgraph, H.Connected ∧ (S : Set V) ⊆ H.verts ∧ H.edgeFinset'.card = m} ⊆
      {m : ℕ | ∃ H' : G'.Subgraph, H'.Connected ∧
        ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) ⊆ H'.verts ∧
        H'.edgeFinset'.card = m} := by
  rintro m ⟨H, hH, hS, rfl⟩
  let H' : G'.Subgraph := H.map e.toHom
  let eH : H.coe ≃g H'.coe :=
    { toFun := fun x ↦ ⟨e x.1, Set.mem_image_of_mem e x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := by
        intro a b
        change H'.Adj (e a.1) (e b.1) ↔ H.Adj a.1 b.1
        simp only [H', Subgraph.map_adj, Relation.Map]
        exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
          e.injective hx ▸ e.injective hy ▸ hxy, fun h ↦ ⟨a.1, b.1, h, rfl, rfl⟩⟩ }
  have hH' : H'.Connected := ⟨eH.connected_iff.mp hH.coe⟩
  have hS' : ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) ⊆ H'.verts := by
    rw [Finset.coe_map]
    exact Set.image_mono hS
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hedge : H'.edgeFinset' = H.edgeFinset'.map f := by
    ext x
    rw [Subgraph.mem_edgeFinset', Finset.mem_map]
    simp only [H', Subgraph.edgeSet_map, Set.mem_image, Subgraph.mem_edgeFinset']
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  exact ⟨H', hH', hS', by rw [hedge, Finset.card_map]⟩

/-- Graph isomorphisms preserve Steiner distance. -/
theorem steinerDist_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (S : Finset V) :
    steinerDist G' (S.map e.toEquiv.toEmbedding) = steinerDist G S := by
  have h1 := steinerDist_set_subset_map e S
  have h2 := steinerDist_set_subset_map e.symm (S.map e.toEquiv.toEmbedding)
  rw [map_map_symm_iso e S] at h2
  exact congrArg sInf (Set.Subset.antisymm h2 h1)

/-- In a connected graph, the Steiner distance of the empty vertex set is `0`. -/
theorem steinerDist_empty [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    steinerDist G ∅ = 0 := by
  obtain ⟨v⟩ := hG.nonempty
  have hle := steinerDist_le_card_edgeFinset' (S := ∅)
    (Subgraph.singletonSubgraph_connected (G := G) (v := v)) (by simp)
  have hcard : (G.singletonSubgraph v).edgeFinset'.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Subgraph.mem_edgeFinset', edgeSet_singletonSubgraph] at he
    exact he
  exact Nat.eq_zero_of_le_zero (hle.trans_eq hcard)

/-- In any finite simple graph, the Steiner distance of a singleton `{v}` is `0`. -/
theorem steinerDist_singleton [Fintype V] (G : SimpleGraph V) (v : V) :
    steinerDist G {v} = 0 := by
  have hle := steinerDist_le_card_edgeFinset' (S := {v})
    (Subgraph.singletonSubgraph_connected (G := G) (v := v)) (by simp)
  have hcard : (G.singletonSubgraph v).edgeFinset'.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Subgraph.mem_edgeFinset', edgeSet_singletonSubgraph] at he
    exact he
  exact Nat.eq_zero_of_le_zero (hle.trans_eq hcard)

/-- In a connected finite simple graph, the Steiner distance of `{u, v}` equals `G.dist u v`. -/
theorem steinerDist_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : steinerDist G {u, v} = G.dist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, -, hlen⟩ := hG.exists_path_of_dist u v
    have hS : (({u, v} : Finset V) : Set V) ⊆ p.toSubgraph.verts := by
      rintro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact p.start_mem_verts_toSubgraph
      · exact p.end_mem_verts_toSubgraph
    have hcard : p.toSubgraph.edgeFinset' = p.edges.toFinset := by
      ext e
      rw [Subgraph.mem_edgeFinset', Walk.mem_edges_toSubgraph, List.mem_toFinset]
    calc steinerDist G {u, v}
        ≤ p.toSubgraph.edgeFinset'.card := steinerDist_le_card_edgeFinset' p.toSubgraph_connected hS
      _ = p.edges.toFinset.card := by rw [hcard]
      _ ≤ p.edges.length := List.toFinset_card_le _
      _ = G.dist u v := by rw [Walk.length_edges, hlen]
  · obtain ⟨T, hT, hcard⟩ := exists_isSteinerTree_card_edgeFinset'_eq hG {u, v}
    have hu : u ∈ T.verts := hT.subset_verts (by simp)
    have hv : v ∈ T.verts := hT.subset_verts (by simp)
    obtain ⟨q, hq⟩ := hT.connected.coe.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
    let q' : G.Walk u v := q.map T.hom
    have hq' : q'.IsPath := hq.map T.hom_injective
    have hsub : q'.edges.toFinset ⊆ T.edgeFinset' := by
      intro e he
      rw [List.mem_toFinset] at he
      rw [Subgraph.mem_edgeFinset']
      have he' : e ∈ (q.map T.hom).edges := he
      rw [Walk.edges_map] at he'
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
      have he₀_set : e₀ ∈ T.coe.edgeSet := Walk.edges_subset_edgeSet q he₀
      induction e₀ using Sym2.ind with | _ a b =>
      exact Subgraph.mem_edgeSet.mpr he₀_set
    calc G.dist u v
        ≤ q'.length := dist_le q'
      _ = q'.edges.length := q'.length_edges.symm
      _ = q'.edges.toFinset.card := (List.toFinset_card_of_nodup hq'.isTrail.edges_nodup).symm
      _ ≤ T.edgeFinset'.card := Finset.card_le_card hsub
      _ = steinerDist G {u, v} := hcard

/-- In a connected finite simple graph, every vertex subset `S` satisfies
`S.card - 1 ≤ steinerDist G S`. -/
theorem card_sub_one_le_steinerDist [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (S : Finset V) : S.card - 1 ≤ steinerDist G S := by
  obtain ⟨T, hT, hcard⟩ := exists_isSteinerTree_card_edgeFinset'_eq hG S
  have hnc : S.card ≤ T.verts.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hT.subset_verts (Set.toFinite _)
  have htree := hT.card_edgeFinset'_add_one
  omega

/-- In a connected finite simple graph, every vertex subset `S` satisfies
`steinerDist G S ≤ Fintype.card V - 1`. -/
theorem steinerDist_le_card_sub_one [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (S : Finset V) : steinerDist G S ≤ Fintype.card V - 1 := by
  obtain ⟨T, hT⟩ := hG.exists_isSteinerTree (Set.univ : Set V)
  have huniv : T.verts = Set.univ := Set.univ_subset_iff.mp hT.subset_verts
  have htree := hT.card_edgeFinset'_add_one
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at htree
  have hle := steinerDist_le_card_edgeFinset' (S := S) hT.connected (huniv ▸ Set.subset_univ _)
  omega

/-- In a connected finite simple graph, `steinerDist G Finset.univ = Fintype.card V - 1`. -/
theorem steinerDist_univ [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    steinerDist G Finset.univ = Fintype.card V - 1 := by
  refine le_antisymm (steinerDist_le_card_sub_one hG _) ?_
  simpa using card_sub_one_le_steinerDist hG Finset.univ

/-- In a connected finite simple graph, a nonempty subset `S` has `steinerDist G S = S.card - 1`
if and only if the induced subgraph `G.induce (S : Set V)` is connected. -/
theorem steinerDist_eq_card_sub_one_iff [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    steinerDist G S = S.card - 1 ↔ (G.induce (S : Set V)).Connected := by
  constructor
  · intro hd
    obtain ⟨T, hT, hcard⟩ := exists_isSteinerTree_card_edgeFinset'_eq hG S
    have htree := hT.card_edgeFinset'_add_one
    have hSne : 1 ≤ S.card := Finset.one_le_card.mpr hS
    have hnc : T.verts.ncard = (S : Set V).ncard := by
      rw [Set.ncard_coe_finset]
      omega
    have hverts : T.verts = (S : Set V) :=
      (Set.eq_of_subset_of_ncard_le hT.subset_verts hnc.le (Set.toFinite _)).symm
    have hle : T ≤ (⊤ : G.Subgraph).induce (S : Set V) :=
      hverts ▸ (Subgraph.le_induce_top_verts (G' := T))
    have htop : ((⊤ : G.Subgraph).induce (S : Set V)).Connected :=
      hT.connected.mono hle (by simpa using hverts)
    exact connected_induce_iff.mpr htop
  · intro hconn
    have htop : ((⊤ : G.Subgraph).induce (S : Set V)).Connected :=
      connected_induce_iff.mp hconn
    obtain ⟨T, hTle, hT⟩ :=
      exists_isSteinerTree_le_of_connected htop (by simp : (S : Set V) ⊆ _)
    have hverts : T.verts = (S : Set V) :=
      Set.Subset.antisymm (by simpa using hTle.1) hT.subset_verts
    have htree := hT.card_edgeFinset'_add_one
    rw [hverts, Set.ncard_coe_finset] at htree
    have hle := steinerDist_le_card_edgeFinset' hT.connected hT.subset_verts
    have hge := card_sub_one_le_steinerDist hG S
    omega

private lemma exists_subset_connected_induce {G : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ (m : ℕ) (s : Finset V), (G.induce (s : Set V)).Connected → s.card = k + m →
      ∃ S ⊆ s, S.card = k ∧ (G.induce (S : Set V)).Connected
  | 0, s, hconn, hcard => ⟨s, Finset.Subset.rfl, by simpa using hcard, hconn⟩
  | m + 1, s, hconn, hcard => by
    classical
    have h2 : 1 < s.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    have : Nontrivial (s : Set V) := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
    obtain ⟨v, hv⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
    let s' : Finset V := s.erase v.1
    let iso : G.induce (s' : Set V) ≃g (G.induce (s : Set V)).induce ({v}ᶜ) :=
      { toFun := fun x ↦ ⟨⟨x.1, Finset.erase_subset _ _ x.2⟩,
          fun hx ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx)⟩
        invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hs'_conn : (G.induce (s' : Set V)).Connected := iso.connected_iff.mpr hv
    have hs'_card : s'.card = k + m := by
      rw [Finset.card_erase_of_mem v.2, hcard]
      omega
    obtain ⟨S, hSs', hSk, hSconn⟩ := exists_subset_connected_induce hk1 m s' hs'_conn hs'_card
    exact ⟨S, hSs'.trans (Finset.erase_subset _ _), hSk, hSconn⟩

/-- In a connected finite graph of order `n`, for every `1 ≤ k ≤ n` there exists a `k`-element
vertex subset `S` with `steinerDist G S = k - 1`. -/
theorem exists_powersetCard_steinerDist_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ S ∈ (Finset.univ : Finset V).powersetCard k, steinerDist G S = k - 1 := by
  classical
  let iso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have huniv : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := iso.connected_iff.mp hG
  have hcard : (Finset.univ : Finset V).card = k + (Fintype.card V - k) := by
    rw [Finset.card_univ]
    omega
  obtain ⟨S, -, hSk, hSconn⟩ :=
    exists_subset_connected_induce hk1 (Fintype.card V - k) Finset.univ huniv hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩, ?_⟩
  rw [(steinerDist_eq_card_sub_one_iff hG hSne).mpr hSconn, hSk]

/-- In a connected finite graph of order `n` and for `2 ≤ k ≤ n`, every `k`-element subset has
Steiner distance `k - 1` if and only if `G` is `(n - k + 1)`-vertex-connected. -/
theorem forall_steinerDist_eq_iff_isVertexConnected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (∀ S ∈ (Finset.univ : Finset V).powersetCard k, steinerDist G S = k - 1) ↔
      G.IsVertexConnected ((Fintype.card V - k + 1 : ℕ) : ℕ∞) := by
  classical
  rw [isVertexConnected_iff]
  have hcard_enat : ((Fintype.card V - k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    norm_cast
    omega
  refine ⟨fun hall ↦ ⟨hcard_enat, fun s hs ↦ ?_⟩, fun ⟨_, hpre⟩ S hS ↦ ?_⟩
  · let sFin : Finset V := s.toFinset
    let R : Finset V := Finset.univ \ sFin
    have hRs : (R : Set V) = sᶜ := by
      ext x
      simp [R, sFin]
    have hs_card : sFin.card < Fintype.card V - k + 1 := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
      exact_mod_cast hs
    have hRk : k ≤ R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    rw [← hRs]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases eq_or_ne u v with rfl | huv
    · exact Reachable.rfl
    · have hpair : ({u, v} : Finset V) ⊆ R :=
        Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
      have hsub : (R \ {u, v}).card ≥ k - 2 := by
        rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair huv]
        omega
      obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hsub
      let S : Finset V := insert u (insert v T)
      have huT : u ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTR h)).2 (by simp)
      have hvT : v ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTR h)).2 (by simp)
      have hScard : S.card = k := by
        dsimp [S]
        rw [Finset.card_insert_of_notMem (by simp [huv, huT]),
          Finset.card_insert_of_notMem hvT, hTcard]
        omega
      have hSR : S ⊆ R := by
        intro x hx
        simp only [S, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxT
        · exact hu
        · exact hv
        · exact (Finset.mem_sdiff.mp (hTR hxT)).1
      have hSne : S.Nonempty := ⟨u, by simp [S]⟩
      have hd := hall S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
      rw [← hScard] at hd
      have hSconn := (steinerDist_eq_card_sub_one_iff hG hSne).mp hd
      have hreach := hSconn ⟨u, by simp [S]⟩ ⟨v, by simp [S]⟩
      exact hreach.map (induceHomOfLE G (Finset.coe_subset.mpr hSR)).toHom
  · obtain ⟨-, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hs_enc : ((S : Set V)ᶜ).encard < ((Fintype.card V - k + 1 : ℕ) : ℕ∞) := by
      have hcoe : (S : Set V)ᶜ = ((Finset.univ \ S : Finset V) : Set V) := by
        ext x
        simp
      rw [hcoe, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hScard]
      norm_cast
      omega
    have hpreS := hpre hs_enc
    rw [compl_compl] at hpreS
    have : Nonempty (S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    have hconnS : (G.induce (S : Set V)).Connected := ⟨hpreS⟩
    rw [(steinerDist_eq_card_sub_one_iff hG hSne).mpr hconnS, hScard]

end SteinerDist

end Papers.arxiv_2107_05742

end
