module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Darabi, Yaser Alizadeh, Sandi
   Klavžar, Kinkar Chandra Das, "On the Relation Between Wiener Index and Eccentricity of a
   Graph", arXiv:2103.02307, https://arxiv.org/abs/2103.02307. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bridge Contraction Monotonicity and Conjecture Sharpness for `W(G) - ε(G)`

This module formalizes Section 4 ("Two conjectures") of Darabi, Alizadeh, Klavžar, and Das,
*On the Relation Between Wiener Index and Eccentricity of a Graph* (`arXiv:2103.02307v1`), under
standard Lean axioms:

1. **Edge-contraction conjecture and the bridge contraction theorem**: states the general
   edge-contraction specialization (`edgeContractionDiffConjecture_holds`) of the open
   conjecture `SimpleGraph.EdgeContractionDiffConjecture` and proves unconditionally that
   contracting any bridge `e` in a connected finite graph `G` of order `|V| ≥ 3` satisfies
   `W(G.e) - ε(G.e) ≤ W(G) - ε(G)` (`IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_le`
   and `IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le`), following the exact
   component-transmission identity `W(G) - W(G.e) = d_{G_u}(u) + d_{G_v}(v) + n(G_u) n(G_v)` and
   eccentricity-drop case split (`n(G_v) = 1` vs. `n(G_v) ≥ 2`).
2. **Paw-graph edge-deletion counterexample**: constructs `pawGraph` and
   `pawDeletedEdgeGraph = pawGraph.deleteEdges {s(0, 1)}` (isomorphic to `K_{1, 3}`) on `Fin 4`
   and proves `W(pawGraph) - ε(pawGraph) = 8 - 7 = 1 < 2 = 9 - 7 = W(H) - ε(H)`, showing that
   monotonicity of `W(G) - ε(G)` fails under edge deletion and therefore cannot extend to general
   graph minors.
3. **Path-maximality conjecture, unconditional path equality, and radius-`3` non-path equality
   trees `T_7`, `T_8`**: proves unconditionally that every path graph `pathGraph n` attains the
   conjectured upper bound `⌊n³ / 6 - 3n² / 4 + n / 3 + 1 / 4⌋`
   (`wienerIndex_sub_totalEccentricity_pathGraph`) with radius threshold
   `(4 : ℕ∞) ≤ (pathGraph n).radius ↔ 8 ≤ n` for `1 ≤ n` (`four_le_radius_pathGraph_iff`), and
   constructs the radius-`3` trees `treeSeven` on `Fin 7` and `treeEight` on `Fin 8`, proving that
   both are trees of radius `3` (`treeSeven_radius`, `treeEight_radius`) attaining equality
   (`52 - 29 = 23` and `79 - 39 = 40`) in `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`
   while not being isomorphic to paths.

## Main declarations

* `Papers.arxiv_2103_02307.edgeContractionDiffConjecture_holds`: specialization of
  `SimpleGraph.EdgeContractionDiffConjecture` to any edge `e : G.edgeSet` in a connected finite
  graph with `3 ≤ Fintype.card V`.
* `Papers.arxiv_2103_02307.IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_le`,
  `Papers.arxiv_2103_02307.IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le`:
  unconditional bridge contraction theorem `W(G.e) - ε(G.e) ≤ W(G) - ε(G)`.
* `Papers.arxiv_2103_02307.pawGraph`, `Papers.arxiv_2103_02307.pawDeletedEdgeGraph`,
  `Papers.arxiv_2103_02307.pawGraph_edge_deletion_increases_wienerIndex_sub_totalEccentricity`:
  paw-graph edge-deletion counterexample to minor monotonicity.
* `Papers.arxiv_2103_02307.pathMaxWienerSubTotalEccentricityConjecture_holds_of_radius_ge_four`:
  specialization of `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`.
* `Papers.arxiv_2103_02307.wienerIndex_sub_totalEccentricity_pathGraph`,
  `Papers.arxiv_2103_02307.four_le_radius_pathGraph_iff`: unconditional attainment of the
  conjectured upper bound on `pathGraph n` and characterization `(4 : ℕ∞) ≤ (pathGraph n).radius ↔
  8 ≤ n` (`1 ≤ n`).
* `Papers.arxiv_2103_02307.treeSeven`, `Papers.arxiv_2103_02307.treeSeven_radius`,
  `Papers.arxiv_2103_02307.treeSeven_attains_pathMax_bound_not_iso_pathGraph`,
  `Papers.arxiv_2103_02307.treeEight`, `Papers.arxiv_2103_02307.treeEight_radius`,
  `Papers.arxiv_2103_02307.treeEight_attains_pathMax_bound_not_iso_pathGraph`: radius-`3`
  non-path equality witnesses `T_7` and `T_8`.

## Source correspondence

`main.tex` (`arXiv:2103.02307v1`, Section 4 ``,
lines 371--427):
* Conjecture 4.1 (``, lines 378--382): canonical definition
  `SimpleGraph.EdgeContractionDiffConjecture` and paper specialization
  `Papers.arxiv_2103_02307.edgeContractionDiffConjecture_holds`.
* Theorem 4.2 and proof (lines 386--413):
  `Papers.arxiv_2103_02307.IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_le` and
  `Papers.arxiv_2103_02307.IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le`.
* Paw-graph edge-deletion counterexample (lines 415--416):
  `Papers.arxiv_2103_02307.pawGraph`, `Papers.arxiv_2103_02307.pawDeletedEdgeGraph`,
  `Papers.arxiv_2103_02307.pawDeletedEdgeGraph_eq_starGraph`,
  `Papers.arxiv_2103_02307.pawGraph_edge_deletion_increases_wienerIndex_sub_totalEccentricity`.
* Conjecture 4.3 and path attainment (lines 419--423): canonical definition
  `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`,
  `Papers.arxiv_2103_02307.pathMaxWienerSubTotalEccentricityConjecture_holds_of_radius_ge_four`,
  `Papers.arxiv_2103_02307.wienerIndex_sub_totalEccentricity_pathGraph`, and
  `Papers.arxiv_2103_02307.four_le_radius_pathGraph_iff`.
* Radius-`3` sharpness trees `T_7` and `T_8` (lines 425--426):
  `Papers.arxiv_2103_02307.treeSeven`, `Papers.arxiv_2103_02307.treeSeven_isTree`,
  `Papers.arxiv_2103_02307.treeSeven_radius`,
  `Papers.arxiv_2103_02307.treeSeven_attains_pathMax_bound_not_iso_pathGraph`,
  `Papers.arxiv_2103_02307.treeEight`, `Papers.arxiv_2103_02307.treeEight_isTree`,
  `Papers.arxiv_2103_02307.treeEight_radius`,
  `Papers.arxiv_2103_02307.treeEight_attains_pathMax_bound_not_iso_pathGraph`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2103_02307

open SimpleGraph

/-- Scoped decidability instance for `SimpleGraph.edgeSetoid` equivalence under `[DecidableEq V]`,
enabling `Quotient.fintype` synthesis on `Quotient (edgeSetoid e)`. -/
scoped instance instDecidableRelEdgeSetoid {V : Type*} [DecidableEq V] (e : Sym2 V) :
    DecidableRel (@HasEquiv.Equiv V (@instHasEquivOfSetoid V (edgeSetoid e))) :=
  fun x y ↦ decidable_of_iff (x = y ∨ s(x, y) = e) edgeSetoid_rel_iff.symm

/-! ### 1. Bridge Contraction Metric and Wiener-Difference Formula -/

section BridgeContraction

private lemma walk_contractEdge_le {V : Type*} {G : SimpleGraph V} (e : Sym2 V)
    {a b : V} (p : G.Walk a b) :
    ∃ q : (G.contractEdge e).Walk (contractProj e a) (contractProj e b),
      q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons x y _ hxy _ ih =>
    classical
    obtain ⟨q, hq⟩ := ih
    by_cases heq : contractProj e x = contractProj e y
    · rw [heq]
      exact ⟨q, by simp; omega⟩
    · have hadj : (G.contractEdge e).Adj (contractProj e x) (contractProj e y) :=
        contractEdge_adj_iff.mpr ⟨heq, x, y, hxy, rfl, rfl⟩
      exact ⟨.cons hadj q, by simp; omega⟩

private lemma dist_contractEdge_le {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (e : Sym2 V) (a b : V) :
    (G.contractEdge e).dist (contractProj e a) (contractProj e b) ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := walk_contractEdge_le e p
  exact (dist_le q).trans (hp ▸ hq)

private lemma dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (a x y : V) (hxy : G.Adj x y) :
    G.dist a y ≤ G.dist a x + 1 := by
  obtain ⟨p, hp⟩ := (hG a x).exists_walk_length_eq_dist
  calc G.dist a y ≤ (p.append hxy.toWalk).length := dist_le _
    _ = G.dist a x + 1 := by simp [hp]

private lemma bridge_potential_le_dist_contractEdge {V : Type*} {G : SimpleGraph V}
    {u v : V} (hG : G.Connected) (hbr : G.IsBridge s(u, v))
    {a : V} (ha : a ∈ G.bridgeReachSet u v) (z : V)
    [DecidablePred (· ∈ G.bridgeReachSet u v)] :
    (if z ∈ G.bridgeReachSet u v then G.dist a z else G.dist a u + G.dist v z) ≤
      (G.contractEdge s(u, v)).dist (contractProj s(u, v) a) (contractProj s(u, v) z) := by
  let f : V → ℕ := fun w ↦
    if w ∈ G.bridgeReachSet u v then G.dist a w else G.dist a u + G.dist v w
  have hf_uv : f u = f v := by
    have hu : u ∈ G.bridgeReachSet u v := G.self_mem_bridgeReachSet u v
    have hv : v ∉ G.bridgeReachSet u v := hbr.notMem_bridgeReachSet
    simp [f, hu, hv]
  let F : Quotient (edgeSetoid s(u, v)) → ℕ :=
    Quotient.lift f fun x y hrel ↦ by
      rcases hrel with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf_uv
        · exact hf_uv.symm
  have hstep : ∀ {c₁ c₂ : Quotient (edgeSetoid s(u, v))},
      (G.contractEdge s(u, v)).Adj c₁ c₂ → F c₂ ≤ F c₁ + 1 := by
    intro c₁ c₂ hadjC
    obtain ⟨hc_ne, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hadjC
    have hne_e : s(x, y) ≠ s(u, v) := fun heq ↦
      hc_ne (contractProj_eq_iff.mpr (Or.inr heq))
    have hiff := hxy.mem_bridgeReachSet_iff hne_e
    change f y ≤ f x + 1
    by_cases hx : x ∈ G.bridgeReachSet u v
    · have hy : y ∈ G.bridgeReachSet u v := hiff.mp hx
      simp only [f, hx, hy, ↓reduceIte]
      exact dist_le_add_one_of_adj hG a x y hxy
    · have hy : y ∉ G.bridgeReachSet u v := fun hy ↦ hx (hiff.mpr hy)
      simp only [f, hx, hy, ↓reduceIte]
      have hvy := dist_le_add_one_of_adj hG v x y hxy
      omega
  have hwalk : ∀ {c₁ c₂ : Quotient (edgeSetoid s(u, v))}
      (q : (G.contractEdge s(u, v)).Walk c₁ c₂), F c₂ ≤ F c₁ + q.length := by
    intro c₁ c₂ q
    induction q with
    | nil => simp
    | @cons c₁ c₂ c₃ hadjC r ih =>
      have h1 := hstep hadjC
      rw [Walk.length_cons]
      omega
  have hadj : G.Adj u v := hG.preconnected.adj_of_isBridge hbr
  have hconnH : (G.contractEdge s(u, v)).Connected := hadj.connected_contractEdge_iff.mpr hG
  obtain ⟨q, hq⟩ :=
    (hconnH (contractProj s(u, v) a) (contractProj s(u, v) z)).exists_walk_length_eq_dist
  have hle := hwalk q
  have hFa : F (contractProj s(u, v) a) = 0 := by
    change f a = 0
    simp [f, ha]
  have hFz : F (contractProj s(u, v) z) = f z := rfl
  dsimp only [f] at hFz
  omega

private lemma dist_contractEdge_same_side {V : Type*} {G : SimpleGraph V} {u v : V}
    {e : Sym2 V} (he : e = s(u, v)) (hG : G.Connected) (hbr : G.IsBridge s(u, v))
    {a b : V} (ha : a ∈ G.bridgeReachSet u v) (hb : b ∈ G.bridgeReachSet u v) :
    (G.contractEdge e).dist (contractProj e a) (contractProj e b) = G.dist a b := by
  subst he
  classical
  refine le_antisymm (dist_contractEdge_le hG s(u, v) a b) ?_
  have hpot := bridge_potential_le_dist_contractEdge hG hbr ha b
  simpa [hb] using hpot

private lemma dist_contractEdge_opp_side {V : Type*} {G : SimpleGraph V} {u v : V}
    {e : Sym2 V} (he : e = s(u, v)) (hG : G.Connected) (hbr : G.IsBridge s(u, v))
    {a b : V} (ha : a ∈ G.bridgeReachSet u v) (hb : b ∈ G.bridgeReachSet v u) :
    (G.contractEdge e).dist (contractProj e a) (contractProj e b) =
      G.dist a u + G.dist v b := by
  subst he
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨p₁, hp₁⟩ := (hG a u).exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂⟩ := (hG v b).exists_walk_length_eq_dist
    obtain ⟨q₁, hq₁⟩ := walk_contractEdge_le s(u, v) p₁
    obtain ⟨q₂, hq₂⟩ := walk_contractEdge_le s(u, v) p₂
    have hπ_uv : contractProj s(u, v) u = contractProj s(u, v) v :=
      contractProj_eq_iff.mpr (Or.inr rfl)
    let q : (G.contractEdge s(u, v)).Walk (contractProj s(u, v) a) (contractProj s(u, v) b) :=
      q₁.append (q₂.copy hπ_uv.symm rfl)
    have hlen : q.length ≤ G.dist a u + G.dist v b := by
      have hlen_eq : q.length = q₁.length + q₂.length := by simp [q]
      omega
    exact (dist_le q).trans hlen
  · have hb' : b ∉ G.bridgeReachSet u v :=
      (hG.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr b).mp hb
    have hpot := bridge_potential_le_dist_contractEdge hG hbr ha b
    simpa [hb'] using hpot

private lemma dist_le_dist_contractEdge_add_one {V : Type*} {G : SimpleGraph V} {u v : V}
    {e : Sym2 V} (he : e = s(u, v)) (hG : G.Connected) (hbr : G.IsBridge s(u, v)) (x y : V) :
    G.dist x y ≤ (G.contractEdge e).dist (contractProj e x) (contractProj e y) + 1 := by
  rcases hG.preconnected.mem_bridgeReachSet_or_swap u v x with hx | hx <;>
    rcases hG.preconnected.mem_bridgeReachSet_or_swap u v y with hy | hy
  · rw [dist_contractEdge_same_side he hG hbr hx hy]
    omega
  · rw [dist_contractEdge_opp_side he hG hbr hx hy,
      hG.dist_eq_add_one_add_of_isBridge hbr hx hy]
    omega
  · rw [G.dist_comm (u := x) (v := y), (G.contractEdge e).dist_comm,
      dist_contractEdge_opp_side he hG hbr hy hx,
      hG.dist_eq_add_one_add_of_isBridge hbr hy hx]
    omega
  · have hbr' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    rw [dist_contractEdge_same_side (he.trans Sym2.eq_swap) hG hbr' hx hy]
    omega

private lemma sum_quotient_edgeSetoid_eq_sum_erase
    {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (hne : u ≠ v)
    {e : Sym2 V} (he : e = s(u, v))
    {M : Type*} [AddCommMonoid M] (g : Quotient (edgeSetoid e) → M) :
    (∑ c : Quotient (edgeSetoid e), g c) =
      ∑ x ∈ Finset.univ.erase v, g (contractProj e x) := by
  subst he
  symm
  refine Finset.sum_bij (fun x _ ↦ contractProj s(u, v) x)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro x₁ hx₁ x₂ hx₂ h
    have hx₁v : x₁ ≠ v := (Finset.mem_erase.mp hx₁).1
    have hx₂v : x₂ ≠ v := (Finset.mem_erase.mp hx₂).1
    rcases contractProj_eq_iff.mp h with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact (hx₂v rfl).elim
      · exact (hx₁v rfl).elim
  · intro c _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    by_cases hxv : x = v
    · subst hxv
      exact ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩,
        contractProj_eq_iff.mpr (Or.inr rfl)⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩, rfl⟩

private lemma card_sub_one_le_transmission {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.Connected) (o : W) :
    Fintype.card W - 1 ≤ H.transmission o := by
  classical
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun w ↦ H.dist o w)
    (Finset.mem_univ o), dist_self, zero_add]
  have h1 : ∀ w ∈ Finset.univ.erase o, 1 ≤ H.dist o w := fun w hw ↦ by
    have hne : o ≠ w := (Finset.mem_erase.mp hw).1.symm
    exact Nat.pos_of_ne_zero fun h0 ↦ hne ((hH o w).dist_eq_zero_iff.mp h0)
  calc Fintype.card W - 1
      = #(Finset.univ.erase o) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ]
    _ = ∑ _w ∈ Finset.univ.erase o, 1 := by simp
    _ ≤ ∑ w ∈ Finset.univ.erase o, H.dist o w := Finset.sum_le_sum h1

private lemma toNat_eccent_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V) :
    (G.eccent x).toNat ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨y, hy⟩ := hG.exists_dist_eq_toNat_eccent x
  obtain ⟨p, hp, hlen⟩ := (hG x y).exists_path_of_dist
  have hcard : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard
  omega

private lemma toNat_eccent_le_contractEdge_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {e : Sym2 V} (he : e = s(u, v))
    (hG : G.Connected) (hbr : G.IsBridge s(u, v)) (x : V) :
    (G.eccent x).toNat ≤ ((G.contractEdge e).eccent (contractProj e x)).toNat + 1 := by
  have hadj : G.Adj u v := hG.preconnected.adj_of_isBridge hbr
  have hconnH : (G.contractEdge e).Connected := by
    subst he; exact hadj.connected_contractEdge_iff.mpr hG
  obtain ⟨y, hy⟩ := hG.exists_dist_eq_toNat_eccent x
  have hd := dist_le_dist_contractEdge_add_one he hG hbr x y
  have hecc := hconnH.dist_le_toNat_eccent (contractProj e x) (contractProj e y)
  omega

private lemma toNat_eccent_eq_contractEdge_of_card_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {e : Sym2 V} (he : e = s(u, v))
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (hbr : G.IsBridge s(u, v))
    (hnv : (G.edgeSide v u).card = 1) :
    (G.eccent u).toNat = ((G.contractEdge e).eccent (contractProj e u)).toNat := by
  classical
  have hadj : G.Adj u v := hG.preconnected.adj_of_isBridge hbr
  have hconnH : (G.contractEdge e).Connected := by
    subst he; exact hadj.connected_contractEdge_iff.mpr hG
  have hSv_eq : G.edgeSide v u = {v} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hnv
    have hv_mem : v ∈ G.edgeSide v u := G.self_mem_edgeSide v u
    rw [hz, Finset.mem_singleton] at hv_mem
    exact hv_mem ▸ hz
  have hcard_sum := hG.card_edgeSide_add_swap hbr
  have hnu : 2 ≤ (G.edgeSide u v).card := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz⟩ := hG.exists_dist_eq_toNat_eccent u
    rcases hG.preconnected.mem_bridgeReachSet_or_swap u v z with hzu | hzv
    · rw [← hz, ← dist_contractEdge_same_side he hG hbr (G.self_mem_bridgeReachSet u v) hzu]
      exact hconnH.dist_le_toNat_eccent _ _
    · have hzv_fin : z ∈ G.edgeSide v u := by
        rw [← Finset.mem_coe, coe_edgeSide_eq_bridgeReachSet]; exact hzv
      rw [hSv_eq, Finset.mem_singleton] at hzv_fin
      rw [hzv_fin] at hz
      have hu_mem : u ∈ G.edgeSide u v := G.self_mem_edgeSide u v
      have hpos : 0 < ((G.edgeSide u v).erase u).card := by
        rw [Finset.card_erase_of_mem hu_mem]; omega
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hpos
      obtain ⟨hw_ne, hw_side⟩ := Finset.mem_erase.mp hw_er
      have hw_br : w ∈ G.bridgeReachSet u v := by
        rw [← coe_edgeSide_eq_bridgeReachSet]; exact hw_side
      have hdist_pos : 1 ≤ G.dist u w :=
        Nat.pos_of_ne_zero fun h0 ↦ hw_ne.symm ((hG u w).dist_eq_zero_iff.mp h0)
      have hdist_uv : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      have hle_w : G.dist u w ≤ ((G.contractEdge e).eccent (contractProj e u)).toNat := by
        rw [← dist_contractEdge_same_side he hG hbr (G.self_mem_bridgeReachSet u v) hw_br]
        exact hconnH.dist_le_toNat_eccent _ _
      omega
  · obtain ⟨c, hc⟩ := hconnH.exists_dist_eq_toNat_eccent (contractProj e u)
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    rw [← contractProj_def] at hc
    have hle1 : (G.contractEdge e).dist (contractProj e u) (contractProj e z) ≤ G.dist u z := by
      subst he; exact dist_contractEdge_le hG s(u, v) u z
    have hle2 : G.dist u z ≤ (G.eccent u).toNat := hG.dist_le_toNat_eccent u z
    omega

/-- Paper's exact Wiener-index difference formula (lines 393–403): contracting a bridge
`e = s(u, v)` reduces `W(G)` by `d_{G_u}(u) + d_{G_v}(v) + n(G_u) n(G_v)`. -/
private lemma wienerIndex_eq_contractEdge_add_transmissions {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u v : V} {e : Sym2 V} (he : e = s(u, v))
    (hG : G.Connected) (hbr : G.IsBridge s(u, v))
    [Fintype (G.bridgeReachSet u v)] [Fintype (G.bridgeReachSet v u)] :
    G.wienerIndex =
      (G.contractEdge e).wienerIndex +
        (G.induce (G.bridgeReachSet u v)).transmission ⟨u, G.self_mem_bridgeReachSet u v⟩ +
        (G.induce (G.bridgeReachSet v u)).transmission ⟨v, G.self_mem_bridgeReachSet v u⟩ +
        (G.edgeSide u v).card * (G.edgeSide v u).card := by
  set Su : Finset V := G.edgeSide u v
  set Sv : Finset V := G.edgeSide v u
  have hadj : G.Adj u v := hG.preconnected.adj_of_isBridge hbr
  have hbr_swap : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hdisj : Disjoint Su Sv := Finset.disjoint_coe.mp <| by
    rw [coe_edgeSide_eq_bridgeReachSet, coe_edgeSide_eq_bridgeReachSet]
    exact hbr.disjoint_bridgeReachSet
  have hunion : Su ∪ Sv = Finset.univ := Finset.coe_inj.mp <| by
    rw [Finset.coe_union, coe_edgeSide_eq_bridgeReachSet, coe_edgeSide_eq_bridgeReachSet,
      Finset.coe_univ]
    exact hG.preconnected.bridgeReachSet_union_swap u v
  have hv_Su : v ∉ Su := fun h ↦ hbr.notMem_bridgeReachSet <| by
    rw [← coe_edgeSide_eq_bridgeReachSet]; exact h
  have hv_Sv : v ∈ Sv := G.self_mem_edgeSide v u
  have hu_Su : u ∈ Su := G.self_mem_edgeSide u v
  have hdisj_er : Disjoint Su (Sv.erase v) :=
    hdisj.mono_right (Finset.erase_subset v Sv)
  have hunion_er : Su ∪ Sv.erase v = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h ↦ ?_, fun hxv ↦ ?_⟩
    · rcases h with hx | ⟨hxv, _⟩
      · exact fun hxv ↦ hv_Su (hxv ▸ hx)
      · exact hxv
    · have hx_univ : x ∈ Su ∪ Sv := hunion.symm ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx_univ with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hxv, hx⟩
  -- Relate component transmissions to sums over `Su` and `Sv`
  have htr_u : (G.induce (G.bridgeReachSet u v)).transmission ⟨u, G.self_mem_bridgeReachSet u v⟩ =
      ∑ x ∈ Su, G.dist u x := by
    rw [transmission_def]
    refine Finset.sum_bij (fun (x : G.bridgeReachSet u v) _ ↦ x.1)
      (fun x _ ↦ by rw [← Finset.mem_coe, coe_edgeSide_eq_bridgeReachSet]; exact x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hx⟩,
        Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ hbr.dist_induce_bridgeReachSet ⟨u, G.self_mem_bridgeReachSet u v⟩ x)
  have htr_v : (G.induce (G.bridgeReachSet v u)).transmission ⟨v, G.self_mem_bridgeReachSet v u⟩ =
      ∑ y ∈ Sv, G.dist v y := by
    rw [transmission_def]
    refine Finset.sum_bij (fun (y : G.bridgeReachSet v u) _ ↦ y.1)
      (fun y _ ↦ by rw [← Finset.mem_coe, coe_edgeSide_eq_bridgeReachSet]; exact y.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hy⟩,
        Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ hbr_swap.dist_induce_bridgeReachSet ⟨v, G.self_mem_bridgeReachSet v u⟩ y)
  -- Expand `2 * G.wienerIndex` across `Su ∪ Sv`
  have h2G : 2 * G.wienerIndex =
      (∑ x ∈ Su, ∑ y ∈ Su, G.dist x y) + (∑ x ∈ Sv, ∑ y ∈ Sv, G.dist x y) +
        2 * (∑ x ∈ Su, ∑ y ∈ Sv, G.dist x y) := by
    rw [G.two_mul_wienerIndex]
    simp_rw [transmission_def, ← hunion, Finset.sum_union hdisj]
    have hsymm : (∑ x ∈ Sv, ∑ y ∈ Su, G.dist x y) = ∑ x ∈ Su, ∑ y ∈ Sv, G.dist x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ G.dist_comm
    linarith [Finset.sum_add_distrib (s := Su) (f := fun x ↦ ∑ y ∈ Su, G.dist x y)
        (g := fun x ↦ ∑ y ∈ Sv, G.dist x y),
      Finset.sum_add_distrib (s := Sv) (f := fun x ↦ ∑ y ∈ Su, G.dist x y)
        (g := fun x ↦ ∑ y ∈ Sv, G.dist x y)]
  -- Expand `2 * (G.contractEdge e).wienerIndex` across `Su ∪ Sv.erase v`
  have h2H : 2 * (G.contractEdge e).wienerIndex =
      (∑ x ∈ Su, ∑ y ∈ Su, G.dist x y) +
        (∑ x ∈ Sv.erase v, ∑ y ∈ Sv.erase v, G.dist x y) +
        2 * (∑ x ∈ Su, ∑ y ∈ Sv.erase v, (G.dist x u + G.dist v y)) := by
    rw [(G.contractEdge e).two_mul_wienerIndex,
      sum_quotient_edgeSetoid_eq_sum_erase hadj.ne he]
    have hinner : ∀ x ∈ Finset.univ.erase v,
        (G.contractEdge e).transmission (contractProj e x) =
          ∑ y ∈ Finset.univ.erase v,
            (G.contractEdge e).dist (contractProj e x) (contractProj e y) := by
      intro x _
      rw [transmission_def, sum_quotient_edgeSetoid_eq_sum_erase hadj.ne he]
    rw [Finset.sum_congr rfl hinner]
    simp_rw [← hunion_er, Finset.sum_union hdisj_er]
    have hSuSu : (∑ x ∈ Su, ∑ y ∈ Su,
          (G.contractEdge e).dist (contractProj e x) (contractProj e y)) =
        ∑ x ∈ Su, ∑ y ∈ Su, G.dist x y :=
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        dist_contractEdge_same_side he hG hbr
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hx)
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hy)
    have hSvSv : (∑ x ∈ Sv.erase v, ∑ y ∈ Sv.erase v,
          (G.contractEdge e).dist (contractProj e x) (contractProj e y)) =
        ∑ x ∈ Sv.erase v, ∑ y ∈ Sv.erase v, G.dist x y :=
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        dist_contractEdge_same_side (he.trans Sym2.eq_swap) hG hbr_swap
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact Finset.mem_of_mem_erase hx)
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact Finset.mem_of_mem_erase hy)
    have hSuSv : (∑ x ∈ Su, ∑ y ∈ Sv.erase v,
          (G.contractEdge e).dist (contractProj e x) (contractProj e y)) =
        ∑ x ∈ Su, ∑ y ∈ Sv.erase v, (G.dist x u + G.dist v y) :=
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        dist_contractEdge_opp_side he hG hbr
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hx)
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact Finset.mem_of_mem_erase hy)
    have hSvSu : (∑ x ∈ Sv.erase v, ∑ y ∈ Su,
          (G.contractEdge e).dist (contractProj e x) (contractProj e y)) =
        ∑ x ∈ Su, ∑ y ∈ Sv.erase v, (G.dist x u + G.dist v y) := by
      rw [Finset.sum_comm, ← hSuSv]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        (G.contractEdge e).dist_comm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSuSu, hSvSv, hSuSv, hSvSu]
    ring
  -- Evaluate the cross and erased terms
  have hSv_split : (∑ x ∈ Sv, ∑ y ∈ Sv, G.dist x y) =
      2 * (∑ y ∈ Sv, G.dist v y) + ∑ x ∈ Sv.erase v, ∑ y ∈ Sv.erase v, G.dist x y := by
    rw [← Finset.add_sum_erase Sv (fun x ↦ ∑ y ∈ Sv, G.dist x y) hv_Sv]
    have hrow : ∀ x ∈ Sv.erase v,
        (∑ y ∈ Sv, G.dist x y) = G.dist v x + ∑ y ∈ Sv.erase v, G.dist x y := fun x _ ↦ by
      rw [← Finset.add_sum_erase Sv (fun y ↦ G.dist x y) hv_Sv, G.dist_comm (u := x) (v := v)]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    have hcol : (∑ x ∈ Sv.erase v, G.dist v x) = ∑ y ∈ Sv, G.dist v y := by
      rw [← Finset.add_sum_erase Sv (fun y ↦ G.dist v y) hv_Sv, dist_self, zero_add]
    rw [hcol]
    ring
  have hcross_G : (∑ x ∈ Su, ∑ y ∈ Sv, G.dist x y) =
      Sv.card * (∑ x ∈ Su, G.dist u x) + Su.card * Sv.card +
        Su.card * (∑ y ∈ Sv, G.dist v y) := by
    have hrow_G : ∀ x ∈ Su, (∑ y ∈ Sv, G.dist x y) =
        Sv.card * G.dist u x + Sv.card + ∑ y ∈ Sv, G.dist v y := fun x hx ↦ by
      have hdecomp : ∀ y ∈ Sv, G.dist x y = (G.dist u x + 1) + G.dist v y := fun y hy ↦ by
        rw [G.dist_comm (u := u) (v := x)]
        exact hG.dist_eq_add_one_add_of_isBridge hbr
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hx)
          (by rw [← coe_edgeSide_eq_bridgeReachSet]; exact hy)
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hrow_G, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcross_H : (∑ x ∈ Su, ∑ y ∈ Sv.erase v, (G.dist x u + G.dist v y)) =
      (Sv.card - 1) * (∑ x ∈ Su, G.dist u x) + Su.card * (∑ y ∈ Sv, G.dist v y) := by
    have hcard_er : (Sv.erase v).card = Sv.card - 1 := Finset.card_erase_of_mem hv_Sv
    have hsum_v : (∑ y ∈ Sv.erase v, G.dist v y) = ∑ y ∈ Sv, G.dist v y := by
      rw [← Finset.add_sum_erase Sv (fun y ↦ G.dist v y) hv_Sv, dist_self, zero_add]
    have hcomm_u : ∀ x ∈ Su, (∑ y ∈ Sv.erase v, (G.dist x u + G.dist v y)) =
        (Sv.card - 1) * G.dist u x + ∑ y ∈ Sv, G.dist v y := fun x _ ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_er, hsum_v,
        G.dist_comm (u := x) (v := u)]
    rw [Finset.sum_congr rfl hcomm_u, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul]
  have hpos_v : 1 ≤ Sv.card := Finset.one_le_card.mpr ⟨v, hv_Sv⟩
  have hpos_u : 1 ≤ Su.card := Finset.one_le_card.mpr ⟨u, hu_Su⟩
  rw [htr_u, htr_v]
  have hsub_v : (Sv.card - 1) * (∑ x ∈ Su, G.dist u x) + (∑ x ∈ Su, G.dist u x) =
      Sv.card * (∑ x ∈ Su, G.dist u x) := by
    have : Sv.card - 1 + 1 = Sv.card := by omega
    calc (Sv.card - 1) * (∑ x ∈ Su, G.dist u x) + (∑ x ∈ Su, G.dist u x)
        = (Sv.card - 1 + 1) * (∑ x ∈ Su, G.dist u x) := by ring
      _ = Sv.card * (∑ x ∈ Su, G.dist u x) := by rw [this]
  omega

private lemma wienerIndex_sub_totalEccentricity_contractEdge_le_of_card_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} {e : Sym2 V} (he : e = s(u, v)) (hbr : G.IsBridge s(u, v))
    (hle : (G.edgeSide v u).card ≤ (G.edgeSide u v).card) :
    ((G.contractEdge e).wienerIndex : ℤ) - (G.contractEdge e).totalEccentricity ≤
      (G.wienerIndex : ℤ) - G.totalEccentricity := by
  classical
  set Su : Finset V := G.edgeSide u v
  set Sv : Finset V := G.edgeSide v u
  have hadj : G.Adj u v := hG.preconnected.adj_of_isBridge hbr
  have hcard_sum : Su.card + Sv.card = Fintype.card V := hG.card_edgeSide_add_swap hbr
  have hcard_u : Fintype.card (G.bridgeReachSet u v) = Su.card := by
    rw [← Fintype.card_coe Su]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [← coe_edgeSide_eq_bridgeReachSet]; rfl)
  have hcard_v : Fintype.card (G.bridgeReachSet v u) = Sv.card := by
    rw [← Fintype.card_coe Sv]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [← coe_edgeSide_eq_bridgeReachSet]; rfl)
  have hW : G.wienerIndex =
      (G.contractEdge e).wienerIndex +
        (G.induce (G.bridgeReachSet u v)).transmission ⟨u, G.self_mem_bridgeReachSet u v⟩ +
        (G.induce (G.bridgeReachSet v u)).transmission ⟨v, G.self_mem_bridgeReachSet v u⟩ +
        Su.card * Sv.card :=
    wienerIndex_eq_contractEdge_add_transmissions he hG hbr
  have htr_u_lb : Su.card - 1 ≤
      (G.induce (G.bridgeReachSet u v)).transmission ⟨u, G.self_mem_bridgeReachSet u v⟩ := by
    rw [← hcard_u]
    exact card_sub_one_le_transmission (G.connected_induce_bridgeReachSet u v) _
  have htr_v_lb : Sv.card - 1 ≤
      (G.induce (G.bridgeReachSet v u)).transmission ⟨v, G.self_mem_bridgeReachSet v u⟩ := by
    rw [← hcard_v]
    exact card_sub_one_le_transmission (G.connected_induce_bridgeReachSet v u) _
  have hpos_v : 1 ≤ Sv.card := Finset.one_le_card.mpr ⟨v, G.self_mem_edgeSide v u⟩
  have hecc_v_le : (G.eccent v).toNat ≤ Fintype.card V - 1 :=
    toNat_eccent_le_card_sub_one hG v
  have htotal_H : (G.contractEdge e).totalEccentricity =
      ∑ x ∈ Finset.univ.erase v, ((G.contractEdge e).eccent (contractProj e x)).toNat := by
    rw [totalEccentricity_def, sum_quotient_edgeSetoid_eq_sum_erase hadj.ne he]
  have htotal_G : G.totalEccentricity =
      (G.eccent v).toNat + ∑ x ∈ Finset.univ.erase v, (G.eccent x).toNat := by
    rw [totalEccentricity_def, ← Finset.add_sum_erase Finset.univ
      (fun x ↦ (G.eccent x).toNat) (Finset.mem_univ v)]
  rcases eq_or_lt_of_le hpos_v with hnv1 | hnv2
  · -- Case 1: `n(G_v) = 1` (paper lines 404–407)
    have hnv : Sv.card = 1 := hnv1.symm
    have hnu : 2 ≤ Su.card := by omega
    have hu_er : u ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr ⟨hadj.ne, Finset.mem_univ u⟩
    have hecc_u_eq : (G.eccent u).toNat =
        ((G.contractEdge e).eccent (contractProj e u)).toNat :=
      toNat_eccent_eq_contractEdge_of_card_eq_one he hG hn hbr hnv
    have hsum_er_G : (∑ x ∈ Finset.univ.erase v, (G.eccent x).toNat) =
        (G.eccent u).toNat + ∑ x ∈ (Finset.univ.erase v).erase u, (G.eccent x).toNat :=
      (Finset.add_sum_erase _ _ hu_er).symm
    have hsum_er_H : (∑ x ∈ Finset.univ.erase v,
          ((G.contractEdge e).eccent (contractProj e x)).toNat) =
        ((G.contractEdge e).eccent (contractProj e u)).toNat +
          ∑ x ∈ (Finset.univ.erase v).erase u,
            ((G.contractEdge e).eccent (contractProj e x)).toNat :=
      (Finset.add_sum_erase _ _ hu_er).symm
    have hsum_rest : (∑ x ∈ (Finset.univ.erase v).erase u, (G.eccent x).toNat) ≤
        (∑ x ∈ (Finset.univ.erase v).erase u,
          ((G.contractEdge e).eccent (contractProj e x)).toNat) + (Su.card - 1) := by
      have hcard_rest : ((Finset.univ.erase v).erase u).card = Su.card - 1 := by
        rw [Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
        omega
      calc (∑ x ∈ (Finset.univ.erase v).erase u, (G.eccent x).toNat)
          ≤ ∑ x ∈ (Finset.univ.erase v).erase u,
              (((G.contractEdge e).eccent (contractProj e x)).toNat + 1) :=
            Finset.sum_le_sum fun x _ ↦
              toNat_eccent_le_contractEdge_add_one he hG hbr x
        _ = (∑ x ∈ (Finset.univ.erase v).erase u,
              ((G.contractEdge e).eccent (contractProj e x)).toNat) + (Su.card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_rest]
    have hecc_diff : G.totalEccentricity ≤
        (G.contractEdge e).totalEccentricity + (2 * Su.card - 1) := by
      rw [htotal_G, htotal_H, hsum_er_G, hsum_er_H, hecc_u_eq]
      omega
    have hW_diff : (G.contractEdge e).wienerIndex + (2 * Su.card - 1) ≤ G.wienerIndex := by
      rw [hW, hnv, mul_one]
      omega
    omega
  · -- Case 2: `n(G_v) ≥ 2` (paper lines 408–412)
    have hnu2 : 2 ≤ Su.card := by omega
    have hprod : Su.card + Sv.card ≤ Su.card * Sv.card := by
      nlinarith
    have hW_diff : (G.contractEdge e).wienerIndex + (2 * Fintype.card V - 2) ≤ G.wienerIndex := by
      rw [hW]
      omega
    have hsum_er : (∑ x ∈ Finset.univ.erase v, (G.eccent x).toNat) ≤
        (∑ x ∈ Finset.univ.erase v,
          ((G.contractEdge e).eccent (contractProj e x)).toNat) + (Fintype.card V - 1) := by
      calc (∑ x ∈ Finset.univ.erase v, (G.eccent x).toNat)
          ≤ ∑ x ∈ Finset.univ.erase v,
              (((G.contractEdge e).eccent (contractProj e x)).toNat + 1) :=
            Finset.sum_le_sum fun x _ ↦
              toNat_eccent_le_contractEdge_add_one he hG hbr x
        _ = (∑ x ∈ Finset.univ.erase v,
              ((G.contractEdge e).eccent (contractProj e x)).toNat) + (Fintype.card V - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hecc_diff : G.totalEccentricity ≤
        (G.contractEdge e).totalEccentricity + (2 * Fintype.card V - 2) := by
      rw [htotal_G, htotal_H]
      omega
    omega

/-- Specialization of `SimpleGraph.EdgeContractionDiffConjecture` to any edge `e : G.edgeSet` in
a connected finite simple graph of order at least `3`. -/
theorem edgeContractionDiffConjecture_holds.{u}
    (hconj : SimpleGraph.EdgeContractionDiffConjecture.{u})
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (e : G.edgeSet) [Fintype (Quotient (edgeSetoid e.1))]
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ((G.contractEdge e.1).wienerIndex : ℤ) - (G.contractEdge e.1).totalEccentricity ≤
      (G.wienerIndex : ℤ) - G.totalEccentricity :=
  SimpleGraph.edgeContractionDiffConjecture_iff.mp hconj G e hG hn

/-- **Bridge contraction theorem (endpoint-pair form)**: if `s(u, v)` is a bridge of a connected
finite simple graph `G` with `3 ≤ Fintype.card V`, then contracting `s(u, v)` does not increase
`W(G) - ε(G)`. -/
theorem IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} [instQ : Fintype (Quotient (edgeSetoid s(u, v)))] (hbr : G.IsBridge s(u, v)) :
    ((G.contractEdge s(u, v)).wienerIndex : ℤ) -
      (G.contractEdge s(u, v)).totalEccentricity ≤
      (G.wienerIndex : ℤ) - G.totalEccentricity := by
  classical
  let instC : Fintype (Quotient (edgeSetoid s(u, v))) :=
    @Quotient.fintype V _ (edgeSetoid s(u, v)) (instDecidableRelEdgeSetoid s(u, v))
  have hsub : instQ = instC := Subsingleton.elim instQ instC
  have hW_eq : @wienerIndex _ (G.contractEdge s(u, v)) instQ =
      @wienerIndex _ (G.contractEdge s(u, v)) instC := congrArg _ hsub
  have hE_eq : @totalEccentricity _ (G.contractEdge s(u, v)) instQ =
      @totalEccentricity _ (G.contractEdge s(u, v)) instC := congrArg _ hsub
  rw [hW_eq, hE_eq]
  rcases le_total (G.edgeSide v u).card (G.edgeSide u v).card with hle | hle
  · exact wienerIndex_sub_totalEccentricity_contractEdge_le_of_card_le hG hn rfl hbr hle
  · have hbr' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    exact wienerIndex_sub_totalEccentricity_contractEdge_le_of_card_le hG hn Sym2.eq_swap hbr' hle

/-- **Bridge contraction theorem**: if `e` is a bridge of a connected finite simple graph `G`
with `3 ≤ Fintype.card V`, then contracting `e` does not increase `W(G) - ε(G)`. -/
theorem IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_le
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {e : Sym2 V} [instQ : Fintype (Quotient (edgeSetoid e))] (hbr : G.IsBridge e) :
    ((G.contractEdge e).wienerIndex : ℤ) - (G.contractEdge e).totalEccentricity ≤
      (G.wienerIndex : ℤ) - G.totalEccentricity := by
  revert instQ hbr
  induction e using Sym2.ind with
  | _ u v =>
    intro instQ hbr
    exact IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le hG hn hbr

end BridgeContraction

/-! ### 2. Decidable Distance-Matrix Certificates on `Fin (n + 1)` -/

section FiniteGraphEvaluator

private def IsDistMatrix {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (d : Fin (n + 1) → Fin (n + 1) → ℕ) : Prop :=
  (∀ u, d u u = 0) ∧
  (∀ u x v, G.Adj u x → d u v ≤ d x v + 1) ∧
  (∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v)

private instance instDecidableIsDistMatrix {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    Decidable (IsDistMatrix G d) :=
  decidable_of_iff
    ((∀ u, d u u = 0) ∧
      (∀ u x v, G.Adj u x → d u v ≤ d x v + 1) ∧
      (∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ d w v + 1 = d u v))
    Iff.rfl

private lemma IsDistMatrix.exists_walk {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) :
    ∀ k (u v : Fin (n + 1)), d u v = k → ∃ p : G.Walk u v, p.length = k
  | 0, u, v, h0 => by
    by_cases huv : u = v
    · subst huv; exact ⟨.nil, rfl⟩
    · obtain ⟨w, _, hw⟩ := hd.2.2 u v huv
      omega
  | k + 1, u, v, hk => by
    by_cases huv : u = v
    · subst huv
      have := hd.1 u
      omega
    · obtain ⟨w, huw, hw⟩ := hd.2.2 u v huv
      obtain ⟨p, hp⟩ := hd.exists_walk k w v (by omega)
      exact ⟨.cons huw p, by simp [hp]⟩

private lemma IsDistMatrix.connected {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) : G.Connected :=
  ⟨fun u v ↦ let ⟨p, _⟩ := hd.exists_walk (d u v) u v rfl; ⟨p⟩⟩

private lemma IsDistMatrix.le_walk_length {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d)
    {u v : Fin (n + 1)} (p : G.Walk u v) : d u v ≤ p.length := by
  induction p with
  | nil => simp [hd.1]
  | @cons u x v hux _ ih =>
    have hstep := hd.2.1 u x v hux
    rw [Walk.length_cons]
    omega

private lemma IsDistMatrix.dist_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) (u v : Fin (n + 1)) :
    G.dist u v = d u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hd.exists_walk (d u v) u v rfl
    exact (dist_le p).trans_eq hp
  · obtain ⟨q, hq⟩ := (hd.connected u v).exists_walk_length_eq_dist
    exact (hd.le_walk_length q).trans_eq hq

private lemma IsDistMatrix.toNat_eccent_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) (u : Fin (n + 1)) :
    (G.eccent u).toNat = Finset.univ.sup (d u) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := hd.connected.exists_dist_eq_toNat_eccent u
    rw [← hv, hd.dist_eq u v]
    exact Finset.le_sup (f := d u) (Finset.mem_univ v)
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [← hd.dist_eq u v]
    exact hd.connected.dist_le_toNat_eccent u v

private lemma IsDistMatrix.wienerIndex_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) :
    G.wienerIndex = (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), d u v) / 2 := by
  simp_rw [wienerIndex_def, transmission_def, hd.dist_eq]

private lemma IsDistMatrix.totalEccentricity_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) :
    G.totalEccentricity = ∑ u : Fin (n + 1), Finset.univ.sup (d u) := by
  simp_rw [totalEccentricity_def, hd.toNat_eccent_eq]

private lemma IsDistMatrix.toNat_radius_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d) :
    G.radius.toNat =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Finset.univ.sup (d u)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [← hd.toNat_eccent_eq u]
    exact hd.connected.toNat_radius_le_toNat_eccent u
  · obtain ⟨u, _, hu⟩ := hd.connected.exists_mem_center_toNat_eccent_eq
    rw [← hu, hd.toNat_eccent_eq u]
    exact Finset.inf'_le _ (Finset.mem_univ u)

private lemma IsDistMatrix.isTree_of_card_adj {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    [DecidableRel G.Adj] {d : Fin (n + 1) → Fin (n + 1) → ℕ} (hd : IsDistMatrix G d)
    (hcard : #(Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ G.Adj p.1 p.2) = 2 * n) :
    G.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨hd.connected, ?_⟩
  have h2 : 2 * #G.edgeFinset = 2 * n := G.two_mul_card_edgeFinset.trans hcard
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_fin]
  omega

end FiniteGraphEvaluator

/-! ### 3. Paw-Graph Edge-Deletion Counterexample -/

section PawCounterexample

/-- The paw graph on `Fin 4`, consisting of the triangle `{0, 1, 2}` together with the pendant
edge `{2, 3}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `pawGraph`. -/
@[simp, grind =]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := by
  delta pawGraph
  rfl

/-- Definitional expansion of `pawGraph`. -/
theorem pawGraph_def :
    pawGraph =
      { Adj := fun u v ↦
          s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
        symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩
        loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ } := by
  ext u v
  exact pawGraph_adj u v

/-- Decidable adjacency for `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun u v ↦
  decidable_of_iff _ (pawGraph_adj u v).symm

/-- The graph `pawGraph - s(0, 1)` on `Fin 4` obtained by deleting the degree-`2` triangle edge
`s(0, 1)` from `pawGraph` (isomorphic to `K_{1, 3}`). -/
def pawDeletedEdgeGraph : SimpleGraph (Fin 4) :=
  pawGraph.deleteEdges {s(0, 1)}

/-- Definitional expansion of `pawDeletedEdgeGraph`. -/
theorem pawDeletedEdgeGraph_def :
    pawDeletedEdgeGraph = pawGraph.deleteEdges {s(0, 1)} := by
  delta pawDeletedEdgeGraph
  rfl

/-- Adjacency characterization for `pawDeletedEdgeGraph`. -/
@[simp, grind =]
theorem pawDeletedEdgeGraph_adj (u v : Fin 4) :
    pawDeletedEdgeGraph.Adj u v ↔ pawGraph.Adj u v ∧ s(u, v) ≠ s(0, 1) := by
  rw [pawDeletedEdgeGraph_def, deleteEdges_adj, Set.mem_singleton_iff]

/-- Decidable adjacency for `pawDeletedEdgeGraph`. -/
instance instDecidableRelPawDeletedEdgeGraphAdj : DecidableRel pawDeletedEdgeGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (pawDeletedEdgeGraph_adj u v).symm

/-- Deleting `s(0, 1)` from `pawGraph` yields the star graph `K_{1, 3}` centered at `2`. -/
theorem pawDeletedEdgeGraph_eq_starGraph :
    pawDeletedEdgeGraph = SimpleGraph.starGraph (2 : Fin 4) := by
  ext u v
  rw [pawDeletedEdgeGraph_adj, pawGraph_adj, starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

private def pawDist (u v : Fin 4) : ℕ :=
  if u = v then 0 else if pawGraph.Adj u v then 1 else 2

private lemma isDistMatrix_pawGraph : IsDistMatrix pawGraph pawDist := by decide

private def pawDeletedDist (u v : Fin 4) : ℕ :=
  if u = v then 0 else if pawDeletedEdgeGraph.Adj u v then 1 else 2

private lemma isDistMatrix_pawDeletedEdgeGraph :
    IsDistMatrix pawDeletedEdgeGraph pawDeletedDist := by decide

/-- The paw graph has Wiener index `8`. -/
theorem pawGraph_wienerIndex : pawGraph.wienerIndex = 8 := by
  rw [isDistMatrix_pawGraph.wienerIndex_eq]
  decide

/-- The paw graph has total eccentricity `7`. -/
theorem pawGraph_totalEccentricity : pawGraph.totalEccentricity = 7 := by
  rw [isDistMatrix_pawGraph.totalEccentricity_eq]
  decide

/-- For the paw graph `G`, `W(G) - ε(G) = 8 - 7 = 1`. -/
theorem pawGraph_wienerIndex_sub_totalEccentricity :
    (pawGraph.wienerIndex : ℤ) - pawGraph.totalEccentricity = 1 := by
  rw [pawGraph_wienerIndex, pawGraph_totalEccentricity]
  decide

/-- The edge-deleted paw graph `H = G - e = K_{1, 3}` has Wiener index `9`. -/
theorem pawDeletedEdgeGraph_wienerIndex : pawDeletedEdgeGraph.wienerIndex = 9 := by
  rw [isDistMatrix_pawDeletedEdgeGraph.wienerIndex_eq]
  decide

/-- The edge-deleted paw graph `H = G - e = K_{1, 3}` has total eccentricity `7`. -/
theorem pawDeletedEdgeGraph_totalEccentricity : pawDeletedEdgeGraph.totalEccentricity = 7 := by
  rw [isDistMatrix_pawDeletedEdgeGraph.totalEccentricity_eq]
  decide

/-- For `H = pawGraph - s(0, 1)`, `W(H) - ε(H) = 9 - 7 = 2`. -/
theorem pawDeletedEdgeGraph_wienerIndex_sub_totalEccentricity :
    (pawDeletedEdgeGraph.wienerIndex : ℤ) - pawDeletedEdgeGraph.totalEccentricity = 2 := by
  rw [pawDeletedEdgeGraph_wienerIndex, pawDeletedEdgeGraph_totalEccentricity]
  decide

/-- Deleting the non-bridge edge `s(0, 1)` of `pawGraph` strictly increases `W(G) - ε(G)` from `1`
to `2`, showing that `SimpleGraph.EdgeContractionDiffConjecture` cannot be extended from edge
contractions to arbitrary graph minors. -/
theorem pawGraph_edge_deletion_increases_wienerIndex_sub_totalEccentricity :
    (pawGraph.wienerIndex : ℤ) - pawGraph.totalEccentricity <
      (pawDeletedEdgeGraph.wienerIndex : ℤ) - pawDeletedEdgeGraph.totalEccentricity := by
  rw [pawGraph_wienerIndex_sub_totalEccentricity,
    pawDeletedEdgeGraph_wienerIndex_sub_totalEccentricity]
  decide

end PawCounterexample

/-! ### 4. Path-Maximality Conjecture and Radius-3 Equality Witnesses `T_7` and `T_8` -/

section RadiusThreeTrees

/-- Specialization of `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture` to any connected
finite simple graph of radius at least `4`. -/
theorem pathMaxWienerSubTotalEccentricityConjecture_holds_of_radius_ge_four.{u}
    (hconj : SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hrad : (4 : ℕ∞) ≤ G.radius) :
    ((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) ≤
      ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ∧
    (((G.wienerIndex : ℤ) - (G.totalEccentricity : ℤ) =
        ⌊(1 / 6 : ℚ) * (Fintype.card V : ℚ) ^ 3 - (3 / 4 : ℚ) * (Fintype.card V : ℚ) ^ 2 +
          (1 / 3 : ℚ) * (Fintype.card V : ℚ) + (1 / 4 : ℚ)⌋) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V))) :=
  SimpleGraph.pathMaxWienerSubTotalEccentricityConjecture_iff.mp hconj G hG hrad

private lemma two_mul_sum_range_sub :
    ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (m - i)) = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, tsub_zero]
    have ih := two_mul_sum_range_sub m
    linarith

private lemma six_mul_wienerIndex_pathGraph (n : ℕ) :
    6 * ((pathGraph n).wienerIndex : ℤ) = (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  let S : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, Nat.dist i j
  have hS : ∀ m : ℕ, 3 * (S m : ℤ) = (m : ℤ) * ((m : ℤ) ^ 2 - 1) := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hstep : S (m + 1) = S m + 2 * (∑ i ∈ Finset.range m, (m - i)) := by
        dsimp only [S]
        rw [Finset.sum_range_succ]
        have hrow : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), Nat.dist i j) =
            (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, Nat.dist i j) +
              ∑ i ∈ Finset.range m, (m - i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_range_succ]
          have hlt : i < m := Finset.mem_range.mp hi
          rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
        have hlast : (∑ j ∈ Finset.range (m + 1), Nat.dist m j) =
            ∑ j ∈ Finset.range m, (m - j) := by
          rw [Finset.sum_range_succ, Nat.dist_self, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j < m := Finset.mem_range.mp hj
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hlt)]
        rw [hrow, hlast]
        ring
      have h2sum : (2 * (∑ i ∈ Finset.range m, (m - i)) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        exact_mod_cast two_mul_sum_range_sub m
      have hstepZ : (S (m + 1) : ℤ) = (S m : ℤ) + (m : ℤ) * ((m : ℤ) + 1) := by
        have hcast : (S (m + 1) : ℤ) =
            (S m : ℤ) + ((2 * (∑ i ∈ Finset.range m, (m - i)) : ℕ) : ℤ) := by
          exact_mod_cast hstep
        rw [hcast, Nat.cast_mul, Nat.cast_ofNat] at *
        linarith
      calc 3 * (S (m + 1) : ℤ)
          = 3 * (S m : ℤ) + 3 * ((m : ℤ) * ((m : ℤ) + 1)) := by rw [hstepZ]; ring
        _ = (m : ℤ) * ((m : ℤ) ^ 2 - 1) + 3 * ((m : ℤ) * ((m : ℤ) + 1)) := by rw [ih]
        _ = ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) ^ 2 - 1) := by push_cast; ring
  have h2W : 2 * (pathGraph n).wienerIndex = S n := by
    rw [(pathGraph n).two_mul_wienerIndex]
    simp_rw [transmission_def, dist_pathGraph_eq_natDist]
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, Nat.dist i.val j.val) = ∑ j ∈ Finset.range n, Nat.dist i.val j :=
      fun i ↦ Fin.sum_univ_eq_sum_range (fun j ↦ Nat.dist i.val j) n
    simp_rw [h1]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range n, Nat.dist i j) n
  have h2WZ : 2 * ((pathGraph n).wienerIndex : ℤ) = (S n : ℤ) := by exact_mod_cast h2W
  linarith [hS n]

private lemma totalEccentricity_pathGraph_parity (n : ℕ) :
    ((∀ k : ℕ, n = 2 * k → ((pathGraph n).totalEccentricity : ℤ) =
        (k : ℤ) * (3 * (k : ℤ) - 1)) ∧
      (∀ k : ℕ, n = 2 * k + 1 → ((pathGraph n).totalEccentricity : ℤ) =
        (k : ℤ) * (3 * (k : ℤ) + 2))) := by
  let E : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, max i (m - 1 - i)
  have hE_eq : ∀ m : ℕ, (pathGraph m).totalEccentricity = E m := fun m ↦ by
    rw [totalEccentricity_pathGraph]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ max i (m - 1 - i)) m
  have hE_step : ∀ m : ℕ, E (m + 2) = E m + 3 * m + 2 := fun m ↦ by
    dsimp only [E]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : (∑ k ∈ Finset.range m, max (k + 1) (m + 2 - 1 - (k + 1))) =
        (∑ k ∈ Finset.range m, max k (m - 1 - k)) + m := by
      calc (∑ k ∈ Finset.range m, max (k + 1) (m + 2 - 1 - (k + 1)))
          = ∑ k ∈ Finset.range m, (max k (m - 1 - k) + 1) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hlt : k < m := Finset.mem_range.mp hk
              omega
        _ = (∑ k ∈ Finset.range m, max k (m - 1 - k)) + m := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                mul_one]
    rw [hmid]
    have h0 : max 0 (m + 2 - 1 - 0) = m + 1 := by omega
    have hlast : max (m + 1) (m + 2 - 1 - (m + 1)) = m + 1 := by omega
    omega
  have hEven : ∀ k : ℕ, (E (2 * k) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
    intro k
    induction k with
    | zero => simp [E]
    | succ k ih =>
      have h1 : E (2 * (k + 1)) = E (2 * k) + 3 * (2 * k) + 2 := hE_step (2 * k)
      have h1Z : (E (2 * (k + 1)) : ℤ) = (E (2 * k) : ℤ) + 6 * (k : ℤ) + 2 := by
        exact_mod_cast (show E (2 * (k + 1)) = E (2 * k) + 6 * k + 2 by omega)
      rw [h1Z, ih]
      push_cast
      ring
  have hOdd : ∀ k : ℕ, (E (2 * k + 1) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 2) := by
    intro k
    induction k with
    | zero => simp [E]
    | succ k ih =>
      have h1 : E (2 * (k + 1) + 1) = E (2 * k + 1) + 3 * (2 * k + 1) + 2 := hE_step (2 * k + 1)
      have h1Z : (E (2 * (k + 1) + 1) : ℤ) = (E (2 * k + 1) : ℤ) + 6 * (k : ℤ) + 5 := by
        exact_mod_cast (show E (2 * (k + 1) + 1) = E (2 * k + 1) + 6 * k + 5 by omega)
      rw [h1Z, ih]
      push_cast
      ring
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · subst hk; rw [hE_eq]; exact hEven k
  · subst hk; rw [hE_eq]; exact hOdd k

/-- Every path graph `pathGraph n` attains the upper-bound formula
`⌊n³ / 6 - 3n² / 4 + n / 3 + 1 / 4⌋` of `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`
unconditionally. -/
theorem wienerIndex_sub_totalEccentricity_pathGraph (n : ℕ) :
    ((pathGraph n).wienerIndex : ℤ) - ((pathGraph n).totalEccentricity : ℤ) =
      ⌊(1 / 6 : ℚ) * (n : ℚ) ^ 3 - (3 / 4 : ℚ) * (n : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (n : ℚ) + (1 / 4 : ℚ)⌋ := by
  set D : ℤ := ((pathGraph n).wienerIndex : ℤ) - ((pathGraph n).totalEccentricity : ℤ)
  have h6W : 6 * ((pathGraph n).wienerIndex : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
    exact_mod_cast six_mul_wienerIndex_pathGraph n
  have hW : ((pathGraph n).wienerIndex : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) / 6 := by
    linarith
  have hDQ : (D : ℚ) = ((pathGraph n).wienerIndex : ℚ) - ((pathGraph n).totalEccentricity : ℚ) :=
    by simp [D]
  let k : ℕ := n / 2
  have hpar : n = 2 * k ∨ n = 2 * k + 1 := by omega
  rcases hpar with heven | hodd
  · have hE : ((pathGraph n).totalEccentricity : ℚ) = (k : ℚ) * (3 * (k : ℚ) - 1) := by
      exact_mod_cast (totalEccentricity_pathGraph_parity n).1 k heven
    have hnQ : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast heven
    have hq : (1 / 6 : ℚ) * (n : ℚ) ^ 3 - (3 / 4 : ℚ) * (n : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (n : ℚ) + (1 / 4 : ℚ) = (D : ℚ) + (1 / 4 : ℚ) := by
      rw [hDQ, hW, hE, hnQ]
      ring
    rw [hq]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  · have hE : ((pathGraph n).totalEccentricity : ℚ) = (k : ℚ) * (3 * (k : ℚ) + 2) := by
      exact_mod_cast (totalEccentricity_pathGraph_parity n).2 k hodd
    have hnQ : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hodd
    have hq : (1 / 6 : ℚ) * (n : ℚ) ^ 3 - (3 / 4 : ℚ) * (n : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (n : ℚ) + (1 / 4 : ℚ) = (D : ℚ) := by
      rw [hDQ, hW, hE, hnQ]
      ring
    rw [hq, Int.floor_intCast]

/-- On any nonempty path graph `pathGraph n` (`1 ≤ n`), the radius condition
`(4 : ℕ∞) ≤ (pathGraph n).radius` holds if and only if `8 ≤ n`. -/
theorem four_le_radius_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℕ∞) ≤ (pathGraph n).radius ↔ 8 ≤ n := by
  rw [radius_pathGraph hn]
  norm_cast
  omega

private def branchedPathDist (m : ℕ) (u v : Fin (m + 1)) : ℕ :=
  if u = v then 0
  else if u.val = m then 1 + Nat.dist 1 v.val
  else if v.val = m then 1 + Nat.dist u.val 1
  else Nat.dist u.val v.val

/-- The radius-`3` tree `T_7` on `Fin 7` obtained from the `6`-vertex path `0 - 1 - 2 - 3 - 4 - 5`
by attaching leaf `6` to vertex `1`. -/
def treeSeven : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 6 ∧ v.val < 6 ∧ Nat.dist u.val v.val = 1) ∨
      (u.val = 6 ∧ v.val = 1) ∨
      (u.val = 1 ∧ v.val = 6)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, Nat.dist_comm u.val v.val ▸ hd⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
    · omega
    · omega⟩

/-- Adjacency characterization for `treeSeven`. -/
@[simp, grind =]
theorem treeSeven_adj (u v : Fin 7) :
    treeSeven.Adj u v ↔
      (u.val < 6 ∧ v.val < 6 ∧ Nat.dist u.val v.val = 1) ∨
        (u.val = 6 ∧ v.val = 1) ∨
        (u.val = 1 ∧ v.val = 6) := by
  delta treeSeven
  rfl

/-- Definitional expansion of `treeSeven`. -/
theorem treeSeven_def :
    treeSeven =
      { Adj := fun u v ↦
          (u.val < 6 ∧ v.val < 6 ∧ Nat.dist u.val v.val = 1) ∨
            (u.val = 6 ∧ v.val = 1) ∨
            (u.val = 1 ∧ v.val = 6)
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨hu, hv, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨hv, hu, Nat.dist_comm u.val v.val ▸ hd⟩
          · exact Or.inr (Or.inr ⟨hv, hu⟩)
          · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, _, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
          · omega
          · omega⟩ } := by
  ext u v
  exact treeSeven_adj u v

/-- Decidable adjacency for `treeSeven`. -/
instance instDecidableRelTreeSevenAdj : DecidableRel treeSeven.Adj := fun u v ↦
  decidable_of_iff _ (treeSeven_adj u v).symm

private lemma isDistMatrix_treeSeven : IsDistMatrix treeSeven (branchedPathDist 6) := by
  decide

/-- `treeSeven` is a tree on `7` vertices. -/
theorem treeSeven_isTree : treeSeven.IsTree :=
  isDistMatrix_treeSeven.isTree_of_card_adj (by decide)

/-- `treeSeven` has `ℕ`-valued radius `3`. -/
theorem treeSeven_radius_eq_three : (treeSeven.radius).toNat = 3 := by
  rw [isDistMatrix_treeSeven.toNat_radius_eq]
  decide

/-- `treeSeven` has extended radius `3`. -/
theorem treeSeven_radius : treeSeven.radius = 3 := by
  rw [← isDistMatrix_treeSeven.connected.coe_toNat_radius, treeSeven_radius_eq_three]
  rfl

/-- `treeSeven` has Wiener index `52` and total eccentricity `29`, so
`W(T_7) - ε(T_7) = 52 - 29 = 23`. -/
theorem treeSeven_wienerIndex_sub_totalEccentricity :
    (treeSeven.wienerIndex : ℤ) - treeSeven.totalEccentricity = 23 := by
  have hw : treeSeven.wienerIndex = 52 := by
    rw [isDistMatrix_treeSeven.wienerIndex_eq]; decide
  have he : treeSeven.totalEccentricity = 29 := by
    rw [isDistMatrix_treeSeven.totalEccentricity_eq]; decide
  rw [hw, he]
  decide

/-- `treeSeven` attains the upper-bound formula of
`SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture` at `n = 7` while not being isomorphic to
`pathGraph 7`, demonstrating necessity of the radius hypothesis `(4 : ℕ∞) ≤ G.radius`. -/
theorem treeSeven_attains_pathMax_bound_not_iso_pathGraph :
    (treeSeven.wienerIndex : ℤ) - treeSeven.totalEccentricity =
      ⌊(1 / 6 : ℚ) * (Fintype.card (Fin 7) : ℚ) ^ 3 -
        (3 / 4 : ℚ) * (Fintype.card (Fin 7) : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (Fintype.card (Fin 7) : ℚ) + (1 / 4 : ℚ)⌋ ∧
      ¬ Nonempty (treeSeven ≃g pathGraph 7) := by
  refine ⟨?_, ?_⟩
  · rw [treeSeven_wienerIndex_sub_totalEccentricity, Fintype.card_fin]
    norm_num
  · rintro ⟨e⟩
    have h01 : (pathGraph 7).Adj (e 1) (e 0) := e.map_rel_iff.mpr (by decide)
    have h21 : (pathGraph 7).Adj (e 1) (e 2) := e.map_rel_iff.mpr (by decide)
    have h61 : (pathGraph 7).Adj (e 1) (e 6) := e.map_rel_iff.mpr (by decide)
    have hne02 : e 0 ≠ e 2 := fun h ↦ (by decide : (0 : Fin 7) ≠ 2) (e.injective h)
    have hne06 : e 0 ≠ e 6 := fun h ↦ (by decide : (0 : Fin 7) ≠ 6) (e.injective h)
    have hne26 : e 2 ≠ e 6 := fun h ↦ (by decide : (2 : Fin 7) ≠ 6) (e.injective h)
    rw [pathGraph_adj] at h01 h21 h61
    omega

/-- The radius-`3` tree `T_8` on `Fin 8` obtained from the `7`-vertex path
`0 - 1 - 2 - 3 - 4 - 5 - 6` by attaching leaf `7` to vertex `1`. -/
def treeEight : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.val < 7 ∧ v.val < 7 ∧ Nat.dist u.val v.val = 1) ∨
      (u.val = 7 ∧ v.val = 1) ∨
      (u.val = 1 ∧ v.val = 7)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, Nat.dist_comm u.val v.val ▸ hd⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
    · omega
    · omega⟩

/-- Adjacency characterization for `treeEight`. -/
@[simp, grind =]
theorem treeEight_adj (u v : Fin 8) :
    treeEight.Adj u v ↔
      (u.val < 7 ∧ v.val < 7 ∧ Nat.dist u.val v.val = 1) ∨
        (u.val = 7 ∧ v.val = 1) ∨
        (u.val = 1 ∧ v.val = 7) := by
  delta treeEight
  rfl

/-- Definitional expansion of `treeEight`. -/
theorem treeEight_def :
    treeEight =
      { Adj := fun u v ↦
          (u.val < 7 ∧ v.val < 7 ∧ Nat.dist u.val v.val = 1) ∨
            (u.val = 7 ∧ v.val = 1) ∨
            (u.val = 1 ∧ v.val = 7)
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨hu, hv, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨hv, hu, Nat.dist_comm u.val v.val ▸ hd⟩
          · exact Or.inr (Or.inr ⟨hv, hu⟩)
          · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, _, hd⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
          · omega
          · omega⟩ } := by
  ext u v
  exact treeEight_adj u v

/-- Decidable adjacency for `treeEight`. -/
instance instDecidableRelTreeEightAdj : DecidableRel treeEight.Adj := fun u v ↦
  decidable_of_iff _ (treeEight_adj u v).symm

private lemma isDistMatrix_treeEight : IsDistMatrix treeEight (branchedPathDist 7) := by
  decide

/-- `treeEight` is a tree on `8` vertices. -/
theorem treeEight_isTree : treeEight.IsTree :=
  isDistMatrix_treeEight.isTree_of_card_adj (by decide)

/-- `treeEight` has `ℕ`-valued radius `3`. -/
theorem treeEight_radius_eq_three : (treeEight.radius).toNat = 3 := by
  rw [isDistMatrix_treeEight.toNat_radius_eq]
  decide

/-- `treeEight` has extended radius `3`. -/
theorem treeEight_radius : treeEight.radius = 3 := by
  rw [← isDistMatrix_treeEight.connected.coe_toNat_radius, treeEight_radius_eq_three]
  rfl

/-- `treeEight` has Wiener index `79` and total eccentricity `39`, so
`W(T_8) - ε(T_8) = 79 - 39 = 40`. -/
theorem treeEight_wienerIndex_sub_totalEccentricity :
    (treeEight.wienerIndex : ℤ) - treeEight.totalEccentricity = 40 := by
  have hw : treeEight.wienerIndex = 79 := by
    rw [isDistMatrix_treeEight.wienerIndex_eq]; decide
  have he : treeEight.totalEccentricity = 39 := by
    rw [isDistMatrix_treeEight.totalEccentricity_eq]; decide
  rw [hw, he]
  decide

/-- `treeEight` attains the upper-bound formula of
`SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture` at `n = 8` while not being isomorphic to
`pathGraph 8`, providing an even-order sharpness witness for `(4 : ℕ∞) ≤ G.radius`. -/
theorem treeEight_attains_pathMax_bound_not_iso_pathGraph :
    (treeEight.wienerIndex : ℤ) - treeEight.totalEccentricity =
      ⌊(1 / 6 : ℚ) * (Fintype.card (Fin 8) : ℚ) ^ 3 -
        (3 / 4 : ℚ) * (Fintype.card (Fin 8) : ℚ) ^ 2 +
        (1 / 3 : ℚ) * (Fintype.card (Fin 8) : ℚ) + (1 / 4 : ℚ)⌋ ∧
      ¬ Nonempty (treeEight ≃g pathGraph 8) := by
  refine ⟨?_, ?_⟩
  · rw [treeEight_wienerIndex_sub_totalEccentricity, Fintype.card_fin]
    norm_num
  · rintro ⟨e⟩
    have h01 : (pathGraph 8).Adj (e 1) (e 0) := e.map_rel_iff.mpr (by decide)
    have h21 : (pathGraph 8).Adj (e 1) (e 2) := e.map_rel_iff.mpr (by decide)
    have h71 : (pathGraph 8).Adj (e 1) (e 7) := e.map_rel_iff.mpr (by decide)
    have hne02 : e 0 ≠ e 2 := fun h ↦ (by decide : (0 : Fin 8) ≠ 2) (e.injective h)
    have hne07 : e 0 ≠ e 7 := fun h ↦ (by decide : (0 : Fin 8) ≠ 7) (e.injective h)
    have hne27 : e 2 ≠ e 7 := fun h ↦ (by decide : (2 : Fin 8) ≠ 7) (e.injective h)
    rw [pathGraph_adj] at h01 h21 h71
    omega

end RadiusThreeTrees

end Papers.arxiv_2103_02307
