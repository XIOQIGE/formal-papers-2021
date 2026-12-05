module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelly Guest, Andrew Johnson, Peter Johnson,
   William Jones, Yuki Takahashi, Zhichun (Joy) Zhang, "Graphs with prescribed radius, diameter,
   and center", arXiv:2111.00415 (v1), https://arxiv.org/abs/2111.00415. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Metric Bounds and Extreme Cases for Prescribed Radius, Diameter, and Center

This module formalizes under standard Lean axioms the introductory metric bounds and existence
result for finite connected graphs of prescribed radius and diameter, together with the complete
characterizations of the two extreme parameter regimes $\mathrm{rad}(G) = \mathrm{diam}(G)$ and
$(\mathrm{rad}(G), \mathrm{diam}(G)) = (1, 2)$ on canonical `SimpleGraph` carriers:

1. **Metric bounds and existence for $1 \le r \le d \le 2r$**:
   characterization of central vertices via natural-number eccentricity,
   $\mathrm{rad}(G) \le \mathrm{diam}(G) \le 2\,\mathrm{rad}(G)$ for finite connected graphs, and
   construction of a finite connected simple graph realizing any integers $1 \le r \le d \le 2r$.
2. **Self-centered extreme $r = d$**:
   $C(G) = V(G)$ if and only if $\mathrm{rad}(G) = \mathrm{diam}(G)$, explicit induced-subgraph
   isomorphism $G[C(G)] \cong G$ when $C(G) = V(G)$, equivalence between
   $(G[C(G)] \cong H \wedge \mathrm{rad}(G) = \mathrm{diam}(G))$ and
   $(H \cong G \wedge \mathrm{rad}(H) = \mathrm{diam}(H))$, and characterization of graphs $H$
   realizable as centers with $\mathrm{rad}(G) = \mathrm{diam}(G) = r$.
3. **Radius-$1$, diameter-$2$ extreme $(r, d) = (1, 2)$**:
   universal-adjacency characterization of central vertices when $\mathrm{rad}(G) = 1$,
   completeness of the induced center $G[C(G)] = \top$, existence of non-neighbors inside the
   complement $V(G) \setminus C(G)$ when $\mathrm{diam}(G) = 2$, complete join characterization
   $G \cong K_t \vee Y$ with $t > 0$, $|V(Y)| > 1$, and $\deg_Y(y) < |V(Y)| - 1$, and
   characterization of realizable centers $H$ as nonempty complete graphs $K_t$.

## Main declarations

* `Papers.arxiv_2111_00415.mem_center_iff_toNat_eccent_eq`
* `Papers.arxiv_2111_00415.rad_le_diam_and_diam_le_two_mul_rad`
* `Papers.arxiv_2111_00415.exists_connected_rad_diam`
* `Papers.arxiv_2111_00415.center_eq_univ_iff_rad_eq_diam`
* `Papers.arxiv_2111_00415.centerIsoSelf`
* `Papers.arxiv_2111_00415.nonempty_center_iso_self_of_rad_eq_diam`
* `Papers.arxiv_2111_00415.center_iso_and_rad_eq_diam_iff`
* `Papers.arxiv_2111_00415.exists_connected_rad_eq_diam_center_iso_iff`
* `Papers.arxiv_2111_00415.mem_center_iff_forall_adj_of_rad_eq_one`
* `Papers.arxiv_2111_00415.induce_center_eq_top_of_rad_eq_one`
* `Papers.arxiv_2111_00415.non_neighbor_outside_center_of_rad_one_diam_two`
* `Papers.arxiv_2111_00415.degree_lt_card_sub_one_iff_exists_non_neighbor`
* `Papers.arxiv_2111_00415.center_join_top_eq_range_inl`
* `Papers.arxiv_2111_00415.joinTopCenterIso`
* `Papers.arxiv_2111_00415.rad_one_diam_two_join_spec`
* `Papers.arxiv_2111_00415.rad_one_diam_two_join_spec_of_finite`
* `Papers.arxiv_2111_00415.rad_one_diam_two_decomp_join`
* `Papers.arxiv_2111_00415.rad_one_diam_two_iff_exists_join`
* `Papers.arxiv_2111_00415.exists_rad_one_diam_two_center_iso_iff`
* `Papers.arxiv_2111_00415.eq_top_iff_exists_iso_complete_fin`
* `Papers.arxiv_2111_00415.exists_rad_one_diam_two_center_iso_iff_exists_iso_complete_fin`
* `Papers.arxiv_2111_00415.join_complete_two_cycle_four_rad_one_diam_two`

## Source correspondence

Corresponds to `GraphsPrescribed.tex` (`arXiv:2111.00415v1`):
* Section 1, lines 84–95 (eccentricity, radius, diameter, central vertices,
  $\mathrm{rad}(G) \le \mathrm{diam}(G) \le 2\,\mathrm{rad}(G)$, and existence of a connected graph
  with $\mathrm{rad}(G) = r$ and $\mathrm{diam}(G) = d$ whenever $1 \le r \le d \le 2r$):
  `mem_center_iff_toNat_eccent_eq`, `rad_le_diam_and_diam_le_two_mul_rad`,
  `exists_connected_rad_diam`.
* Section 2.1, lines 116–117 ($\mathrm{rad}(G) = \mathrm{diam}(G)$ self-centered regime):
  `center_eq_univ_iff_rad_eq_diam`, `centerIsoSelf`, `nonempty_center_iso_self_of_rad_eq_diam`,
  `center_iso_and_rad_eq_diam_iff`, `exists_connected_rad_eq_diam_center_iso_iff`.
* Section 2.2, lines 119–125 ($r = 1, d = 2$ complete join characterization $K_t \vee Y$):
  `mem_center_iff_forall_adj_of_rad_eq_one`, `induce_center_eq_top_of_rad_eq_one`,
  `non_neighbor_outside_center_of_rad_one_diam_two`,
  `degree_lt_card_sub_one_iff_exists_non_neighbor`, `center_join_top_eq_range_inl`,
  `joinTopCenterIso`, `rad_one_diam_two_join_spec`, `rad_one_diam_two_join_spec_of_finite`,
  `rad_one_diam_two_decomp_join`, `rad_one_diam_two_iff_exists_join`,
  `exists_rad_one_diam_two_center_iso_iff`, `eq_top_iff_exists_iso_complete_fin`,
  `exists_rad_one_diam_two_center_iso_iff_exists_iso_complete_fin`,
  `join_complete_two_cycle_four_rad_one_diam_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00415

universe u

/-! ### Metric bounds and existence of graphs with prescribed radius and diameter -/

/-- In a finite connected simple graph `G`, a vertex `v` belongs to the center `G.center` if and
only if its `ℕ`-valued eccentricity `(G.eccent v).toNat` equals `G.radius.toNat`. -/
theorem mem_center_iff_toNat_eccent_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    v ∈ G.center ↔ (G.eccent v).toNat = G.radius.toNat := by
  refine ⟨fun h ↦ congrArg ENat.toNat h, fun h ↦ ?_⟩
  rw [G.mem_center_iff, ← hG.coe_toNat_eccent v, ← hG.coe_toNat_radius, h]

/-- Every finite connected simple graph `G` satisfies
`G.radius.toNat ≤ G.diam` and `G.diam ≤ 2 * G.radius.toNat`. -/
theorem rad_le_diam_and_diam_le_two_mul_rad {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.radius.toNat ≤ G.diam ∧ G.diam ≤ 2 * G.radius.toNat := by
  have : Nonempty V := hG.nonempty
  refine ⟨ENat.toNat_le_toNat G.radius_le_ediam hG.ediam_ne_top, ?_⟩
  have hle : G.ediam ≤ ((2 * G.radius.toNat : ℕ) : ℕ∞) := by
    calc G.ediam ≤ 2 * G.radius := G.ediam_le_two_mul_radius
      _ = 2 * (G.radius.toNat : ℕ∞) := by rw [hG.coe_toNat_radius]
      _ = ((2 * G.radius.toNat : ℕ) : ℕ∞) := by push_cast; rfl
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hle (ENat.natCast_ne_top _)

/-- Auxiliary finite graph on `Fin (2 * r) ⊕ Fin k` obtained by attaching a path `pathGraph k` to
vertex `0` of the even cycle `cycleGraph (2 * r)`. -/
private def cycleTailGraph (r k : ℕ) : SimpleGraph (Fin (2 * r) ⊕ Fin k) where
  Adj
    | .inl i, .inl j => (SimpleGraph.cycleGraph (2 * r)).Adj i j
    | .inr a, .inr b => (SimpleGraph.pathGraph k).Adj a b
    | .inl i, .inr a => i.val = 0 ∧ a.val = 0
    | .inr a, .inl i => a.val = 0 ∧ i.val = 0
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl i => exact (SimpleGraph.cycleGraph (2 * r)).loopless.irrefl i h
    | inr a => exact (SimpleGraph.pathGraph k).loopless.irrefl a h⟩

private def cycleTailInlHom (r k : ℕ) :
    SimpleGraph.cycleGraph (2 * r) →g cycleTailGraph r k where
  toFun := Sum.inl
  map_rel' h := h

private def cycleTailInrHom (r k : ℕ) :
    SimpleGraph.pathGraph k →g cycleTailGraph r k where
  toFun := Sum.inr
  map_rel' h := h

private lemma connected_cycleTailGraph {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (cycleTailGraph r k).Connected := by
  let c₀ : Fin (2 * r) := ⟨0, by omega⟩
  let p₀ : Fin k := ⟨0, by omega⟩
  have hc : (SimpleGraph.cycleGraph (2 * r)).Connected :=
    SimpleGraph.connected_cycleGraph (by omega)
  have hp : (SimpleGraph.pathGraph k).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hbridge : (cycleTailGraph r k).Reachable (.inr p₀) (.inl c₀) :=
    SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨.inl c₀⟩⟩
  have hto : ∀ z : Fin (2 * r) ⊕ Fin k, (cycleTailGraph r k).Reachable z (.inl c₀) := by
    rintro (i | a)
    · exact (hc i c₀).map (cycleTailInlHom r k)
    · exact ((hp a p₀).map (cycleTailInrHom r k)).trans hbridge
  exact (hto x).trans (hto y).symm

private def cycleTailProj {r k : ℕ} (hr : 1 ≤ r) : Fin (2 * r) ⊕ Fin k → Fin (2 * r)
  | .inl i => i
  | .inr _ => ⟨0, by omega⟩

private lemma edist_cycleTailProj_le_walk_length {r k : ℕ} (hr : 1 ≤ r)
    {x y : Fin (2 * r) ⊕ Fin k} (w : (cycleTailGraph r k).Walk x y) :
    (SimpleGraph.cycleGraph (2 * r)).edist (cycleTailProj hr x) (cycleTailProj hr y) ≤
      w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep :
        (SimpleGraph.cycleGraph (2 * r)).edist (cycleTailProj hr u) (cycleTailProj hr v) ≤ 1 := by
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          exact (SimpleGraph.edist_eq_one_iff_adj (G := SimpleGraph.cycleGraph (2 * r)) |>.mpr
            hadj).le
        | inr a =>
          have hi : i = ⟨0, by omega⟩ := Fin.ext hadj.1
          simp [cycleTailProj, hi]
      | inr a =>
        cases v with
        | inl i =>
          have hi : i = ⟨0, by omega⟩ := Fin.ext hadj.2
          simp [cycleTailProj, hi]
        | inr b => simp [cycleTailProj]
    calc (SimpleGraph.cycleGraph (2 * r)).edist (cycleTailProj hr u) (cycleTailProj hr z)
        ≤ (SimpleGraph.cycleGraph (2 * r)).edist (cycleTailProj hr u) (cycleTailProj hr v) +
            (SimpleGraph.cycleGraph (2 * r)).edist (cycleTailProj hr v) (cycleTailProj hr z) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + w'.length := add_le_add hstep ih
      _ = w'.length + 1 := add_comm _ _

private def cycleTailCoord {r k : ℕ} (hr : 1 ≤ r) : Fin (2 * r) ⊕ Fin k → ℤ
  | .inl i => -(SimpleGraph.cycleDist (2 * r) i ⟨0, by omega⟩ : ℤ)
  | .inr a => (a.val : ℤ) + 1

private lemma natAbs_cycleTailCoord_le_walk_length {r k : ℕ} (hr : 1 ≤ r)
    {x y : Fin (2 * r) ⊕ Fin k} (w : (cycleTailGraph r k).Walk x y) :
    Int.natAbs (cycleTailCoord hr x - cycleTailCoord hr y) ≤ w.length := by
  let c₀ : Fin (2 * r) := ⟨0, by omega⟩
  have hc0 : SimpleGraph.cycleDist (2 * r) c₀ ⟨0, by omega⟩ = 0 := SimpleGraph.cycleDist_self c₀
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hstep : Int.natAbs (cycleTailCoord hr u - cycleTailCoord hr v) ≤ 1 := by
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hadjC : (SimpleGraph.cycleGraph (2 * r)).Adj i j := hadj
          have h1 : (SimpleGraph.cycleGraph (2 * r)).edist i c₀ ≤
              (SimpleGraph.cycleGraph (2 * r)).edist i j +
                (SimpleGraph.cycleGraph (2 * r)).edist j c₀ := SimpleGraph.edist_triangle
          have h2 : (SimpleGraph.cycleGraph (2 * r)).edist j c₀ ≤
              (SimpleGraph.cycleGraph (2 * r)).edist j i +
                (SimpleGraph.cycleGraph (2 * r)).edist i c₀ := SimpleGraph.edist_triangle
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjC, SimpleGraph.edist_cycleGraph,
            SimpleGraph.edist_cycleGraph] at h1
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjC.symm, SimpleGraph.edist_cycleGraph,
            SimpleGraph.edist_cycleGraph] at h2
          have h1' : SimpleGraph.cycleDist (2 * r) i c₀ ≤
              1 + SimpleGraph.cycleDist (2 * r) j c₀ := by exact_mod_cast h1
          have h2' : SimpleGraph.cycleDist (2 * r) j c₀ ≤
              1 + SimpleGraph.cycleDist (2 * r) i c₀ := by exact_mod_cast h2
          dsimp [cycleTailCoord, c₀] at h1' h2' ⊢
          omega
        | inr a =>
          have hi : i = c₀ := Fin.ext hadj.1
          have ha : a.val = 0 := hadj.2
          subst hi
          dsimp [cycleTailCoord]
          rw [hc0, ha]
          decide
      | inr a =>
        cases v with
        | inl i =>
          have ha : a.val = 0 := hadj.1
          have hi : i = c₀ := Fin.ext hadj.2
          subst hi
          dsimp [cycleTailCoord]
          rw [hc0, ha]
          decide
        | inr b =>
          have hp := SimpleGraph.pathGraph_adj.mp hadj
          dsimp [cycleTailCoord]
          omega
    omega

private lemma edist_cycleTailGraph_inl_inl {r k : ℕ} (hr : 1 ≤ r) (i j : Fin (2 * r)) :
    (cycleTailGraph r k).edist (.inl i) (.inl j) = SimpleGraph.cycleDist (2 * r) i j := by
  rw [← SimpleGraph.edist_cycleGraph]
  refine le_antisymm ((cycleTailInlHom r k).edist_le i j) ?_
  exact le_iInf fun w ↦ edist_cycleTailProj_le_walk_length hr w

private lemma edist_cycleTailGraph_inr_inr {r k : ℕ} (hr : 1 ≤ r) (a b : Fin k) :
    (cycleTailGraph r k).edist (.inr a) (.inr b) =
      (Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) : ℕ) := by
  refine le_antisymm ?_ ?_
  · exact ((cycleTailInrHom r k).edist_le a b).trans_eq (SimpleGraph.edist_pathGraph a b)
  · refine le_iInf fun w ↦ ?_
    have h := natAbs_cycleTailCoord_le_walk_length hr w
    have hEq :
        Int.natAbs (cycleTailCoord (k := k) hr (.inr a) - cycleTailCoord (k := k) hr (.inr b)) =
          Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
      dsimp [cycleTailCoord]; omega
    exact Nat.cast_le.mpr (hEq ▸ h)

private lemma edist_cycleTailGraph_inl_inr {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (i : Fin (2 * r)) (a : Fin k) :
    (cycleTailGraph r k).edist (.inl i) (.inr a) =
      ((SimpleGraph.cycleDist (2 * r) i ⟨0, by omega⟩ + a.val + 1 : ℕ) : ℕ∞) := by
  let c₀ : Fin (2 * r) := ⟨0, by omega⟩
  let p₀ : Fin k := ⟨0, by omega⟩
  refine le_antisymm ?_ ?_
  · have h1 : (cycleTailGraph r k).edist (.inl i) (.inl c₀) =
        SimpleGraph.cycleDist (2 * r) i c₀ := edist_cycleTailGraph_inl_inl hr i c₀
    have h2 : (cycleTailGraph r k).edist (.inl c₀) (.inr p₀) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr ⟨rfl, rfl⟩
    have h3 : (cycleTailGraph r k).edist (.inr p₀) (.inr a) = (a.val : ℕ∞) := by
      rw [edist_cycleTailGraph_inr_inr hr p₀ a]
      congr 1
      dsimp [p₀]
      omega
    calc (cycleTailGraph r k).edist (.inl i) (.inr a)
        ≤ (cycleTailGraph r k).edist (.inl i) (.inl c₀) +
            (cycleTailGraph r k).edist (.inl c₀) (.inr a) := SimpleGraph.edist_triangle
      _ ≤ (cycleTailGraph r k).edist (.inl i) (.inl c₀) +
            ((cycleTailGraph r k).edist (.inl c₀) (.inr p₀) +
              (cycleTailGraph r k).edist (.inr p₀) (.inr a)) :=
          add_le_add_right SimpleGraph.edist_triangle _
      _ = ((SimpleGraph.cycleDist (2 * r) i c₀ + a.val + 1 : ℕ) : ℕ∞) := by
          rw [h1, h2, h3]
          push_cast
          abel
  · refine le_iInf fun w ↦ ?_
    have h := natAbs_cycleTailCoord_le_walk_length hr w
    have hEq :
        Int.natAbs (cycleTailCoord (k := k) hr (.inl i) - cycleTailCoord (k := k) hr (.inr a)) =
          SimpleGraph.cycleDist (2 * r) i c₀ + a.val + 1 := by
      dsimp [cycleTailCoord, c₀]
      omega
    exact Nat.cast_le.mpr (hEq ▸ h)

/-- For any integers `r, d : ℕ` satisfying `1 ≤ r`, `r ≤ d`, and `d ≤ 2 * r`, there exists a
finite connected simple graph `G` with `G.radius.toNat = r` and `G.diam = d`. -/
theorem exists_connected_rad_diam {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (hd : d ≤ 2 * r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.radius.toNat = r ∧ G.diam = d := by
  have hdiv : 2 * r / 2 = r := by omega
  rcases eq_or_lt_of_le hrd with rfl | hlt
  · refine ⟨Fin (2 * r), inferInstance, SimpleGraph.cycleGraph (2 * r),
      SimpleGraph.connected_cycleGraph (by omega), ?_, ?_⟩
    · rw [SimpleGraph.toNat_radius_cycleGraph (by omega), hdiv]
    · have hecc : ∀ i : Fin (2 * r), (SimpleGraph.cycleGraph (2 * r)).eccent i = (r : ℕ∞) := by
        intro i
        rw [SimpleGraph.eccent_cycleGraph, hdiv]
      have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
      have hediam : (SimpleGraph.cycleGraph (2 * r)).ediam = (r : ℕ∞) := by
        simp [SimpleGraph.ediam, hecc]
      rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]
  · let k := d - r
    have hk : 1 ≤ k := by omega
    have hkr : k ≤ r := by omega
    let c₀ : Fin (2 * r) := ⟨0, by omega⟩
    have : NeZero (2 * r) := ⟨by omega⟩
    let cAnt : Fin (2 * r) := SimpleGraph.cycleAntipodeIso (2 * r) c₀
    have hcAnt : SimpleGraph.cycleDist (2 * r) cAnt c₀ = r := by
      rw [SimpleGraph.cycleDist_comm, ← SimpleGraph.dist_cycleGraph,
        SimpleGraph.dist_cycleGraph_cycleAntipodeIso, hdiv]
    refine ⟨Fin (2 * r) ⊕ Fin k, inferInstance, cycleTailGraph r k,
      connected_cycleTailGraph hr hk, ?_, ?_⟩
    · have hrad : (cycleTailGraph r k).radius = (r : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · refine (cycleTailGraph r k).radius_le_eccent (u := .inl c₀) |>.trans ?_
          rw [SimpleGraph.eccent_le_iff]
          rintro (j | a)
          · rw [edist_cycleTailGraph_inl_inl hr, Nat.cast_le]
            exact (SimpleGraph.cycleDist_le_half c₀ j).trans_eq hdiv
          · rw [edist_cycleTailGraph_inl_inr hr hk, Nat.cast_le]
            have h0 : SimpleGraph.cycleDist (2 * r) c₀ c₀ = 0 := SimpleGraph.cycleDist_self c₀
            change SimpleGraph.cycleDist (2 * r) c₀ c₀ + a.val + 1 ≤ r
            omega
        · refine le_iInf ?_
          rintro (i | a)
          · calc (r : ℕ∞) = (SimpleGraph.cycleGraph (2 * r)).eccent i := by
                  rw [SimpleGraph.eccent_cycleGraph, hdiv]
              _ = ⨆ j, (SimpleGraph.cycleGraph (2 * r)).edist i j := rfl
              _ = ⨆ j, (cycleTailGraph r k).edist (.inl i) (.inl j) := by
                  refine iSup_congr fun j ↦ ?_
                  rw [SimpleGraph.edist_cycleGraph, edist_cycleTailGraph_inl_inl hr]
              _ ≤ (cycleTailGraph r k).eccent (.inl i) :=
                  iSup_le fun j ↦ (cycleTailGraph r k).edist_le_eccent
          · calc (r : ℕ∞) ≤ ((SimpleGraph.cycleDist (2 * r) cAnt c₀ + a.val + 1 : ℕ) : ℕ∞) := by
                  rw [Nat.cast_le]; omega
              _ = (cycleTailGraph r k).edist (.inl cAnt) (.inr a) :=
                  (edist_cycleTailGraph_inl_inr hr hk cAnt a).symm
              _ = (cycleTailGraph r k).edist (.inr a) (.inl cAnt) := SimpleGraph.edist_comm
              _ ≤ (cycleTailGraph r k).eccent (.inr a) := (cycleTailGraph r k).edist_le_eccent
      rw [hrad, ENat.toNat_natCast]
    · have hediam : (cycleTailGraph r k).ediam = (d : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · rw [SimpleGraph.ediam_le_iff]
          rintro (i | a) (j | b)
          · rw [edist_cycleTailGraph_inl_inl hr, Nat.cast_le]
            have hle := SimpleGraph.cycleDist_le_half i j
            omega
          · rw [edist_cycleTailGraph_inl_inr hr hk, Nat.cast_le]
            have hle := SimpleGraph.cycleDist_le_half i c₀
            change SimpleGraph.cycleDist (2 * r) i c₀ + b.val + 1 ≤ d
            omega
          · rw [SimpleGraph.edist_comm, edist_cycleTailGraph_inl_inr hr hk, Nat.cast_le]
            have hle := SimpleGraph.cycleDist_le_half j c₀
            change SimpleGraph.cycleDist (2 * r) j c₀ + a.val + 1 ≤ d
            omega
          · rw [edist_cycleTailGraph_inr_inr hr, Nat.cast_le]
            omega
        · let pLast : Fin k := ⟨k - 1, by omega⟩
          calc (d : ℕ∞) = ((SimpleGraph.cycleDist (2 * r) cAnt c₀ + pLast.val + 1 : ℕ) : ℕ∞) := by
                congr 1; dsimp [pLast]; omega
            _ = (cycleTailGraph r k).edist (.inl cAnt) (.inr pLast) :=
                (edist_cycleTailGraph_inl_inr hr hk cAnt pLast).symm
            _ ≤ (cycleTailGraph r k).ediam := SimpleGraph.edist_le_ediam
      rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

/-! ### Self-centered extreme: `r = d` -/

/-- In a finite connected simple graph `G`, every vertex is central (`G.center = Set.univ`) if and
only if `G.radius.toNat = G.diam`. -/
theorem center_eq_univ_iff_rad_eq_diam {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.center = Set.univ ↔ G.radius.toNat = G.diam := by
  have : Nonempty V := hG.nonempty
  rw [G.center_eq_univ_iff_radius_eq_ediam]
  refine ⟨fun h ↦ congrArg ENat.toNat h, fun h ↦ ?_⟩
  rw [← hG.coe_toNat_radius, ← ENat.natCast_toNat hG.ediam_ne_top]
  exact congrArg Nat.cast h

/-- Explicit graph isomorphism `G.induce G.center ≃g G` when `G.center = Set.univ`. -/
@[expose]
def centerIsoSelf {V : Type*} {G : SimpleGraph V} (h : G.center = Set.univ) :
    G.induce G.center ≃g G where
  toFun x := x.val
  invFun v := ⟨v, by rw [h]; trivial⟩
  left_inv x := by ext; rfl
  right_inv _ := by rfl
  map_rel_iff' := by exact Iff.rfl

/-- Applying `centerIsoSelf` extracts the underlying vertex in `V`. -/
@[simp, grind =]
theorem centerIsoSelf_apply {V : Type*} {G : SimpleGraph V} (h : G.center = Set.univ)
    (x : G.center) :
    centerIsoSelf h x = x.val := rfl

/-- Applying `(centerIsoSelf h).symm` views any vertex `v : V` as a member of `G.center`. -/
@[simp, grind =]
theorem centerIsoSelf_symm_apply {V : Type*} {G : SimpleGraph V} (h : G.center = Set.univ)
    (v : V) :
    (centerIsoSelf h).symm v = ⟨v, by rw [h]; trivial⟩ := rfl

/-- If a finite connected simple graph `G` satisfies `G.radius.toNat = G.diam`, then its induced
center `G.induce G.center` is isomorphic to `G`. -/
theorem nonempty_center_iso_self_of_rad_eq_diam {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (h : G.radius.toNat = G.diam) :
    Nonempty (G.induce G.center ≃g G) :=
  ⟨centerIsoSelf ((center_eq_univ_iff_rad_eq_diam hG).mpr h)⟩

/-- For a finite connected simple graph `G` and any simple graph `H`, the induced center of `G` is
isomorphic to `H` with `G.radius.toNat = G.diam` if and only if `H` is isomorphic to `G`,
connected, and satisfies `H.radius.toNat = H.diam`. -/
theorem center_iso_and_rad_eq_diam_iff {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) :
    (Nonempty (G.induce G.center ≃g H) ∧ G.radius.toNat = G.diam) ↔
      (Nonempty (H ≃g G) ∧ H.Connected ∧ H.radius.toNat = H.diam) := by
  refine ⟨fun ⟨⟨e⟩, hrad⟩ ↦ ?_, fun ⟨⟨iso⟩, _, hradH⟩ ↦ ?_⟩
  · let iso : H ≃g G := e.symm.trans (centerIsoSelf ((center_eq_univ_iff_rad_eq_diam hG).mpr hrad))
    refine ⟨⟨iso⟩, iso.connected_iff.mpr hG, ?_⟩
    rw [iso.symm.toNat_radius_eq, iso.symm.diam_eq, hrad]
  · have hradG : G.radius.toNat = G.diam := by
      rw [iso.toNat_radius_eq, iso.diam_eq, hradH]
    exact ⟨⟨(centerIsoSelf ((center_eq_univ_iff_rad_eq_diam hG).mpr hradG)).trans iso.symm⟩, hradG⟩

/-- A finite simple graph `H` is isomorphic to the center of some finite connected simple graph `G`
with `G.radius.toNat = r` and `G.diam = r` if and only if `H` is itself connected with
`H.radius.toNat = r` and `H.diam = r`. -/
theorem exists_connected_rad_eq_diam_center_iso_iff {W : Type u} [Finite W]
    (H : SimpleGraph W) (r : ℕ) :
    (∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
        G.Connected ∧ G.radius.toNat = r ∧ G.diam = r ∧
          Nonempty (G.induce G.center ≃g H)) ↔
      (H.Connected ∧ H.radius.toNat = r ∧ H.diam = r) := by
  refine ⟨fun ⟨V, hfinV, G, hG, hrad, hdiam, ⟨e⟩⟩ ↦ ?_, fun ⟨hH, hradH, hdiamH⟩ ↦ ?_⟩
  · have hEq : G.radius.toNat = G.diam := hrad.trans hdiam.symm
    obtain ⟨_, hHconn, hHrad⟩ := (center_iso_and_rad_eq_diam_iff hG).mp ⟨⟨e⟩, hEq⟩
    let iso : G ≃g H := (centerIsoSelf ((center_eq_univ_iff_rad_eq_diam hG).mpr hEq)).symm.trans e
    rw [← iso.toNat_radius_eq] at hrad
    rw [← iso.diam_eq] at hdiam
    exact ⟨hHconn, hrad, hdiam⟩
  · exact ⟨W, inferInstance, H, hH, hradH, hdiamH,
      nonempty_center_iso_self_of_rad_eq_diam hH (hradH.trans hdiamH.symm)⟩

/-! ### Radius-`1`, diameter-`2` extreme: `r = 1, d = 2` -/

private lemma radius_eq_one_and_nontrivial_of_rad_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hrad : G.radius.toNat = 1) :
    G.radius = 1 ∧ Nontrivial V := by
  have hrad' : G.radius = 1 := by
    rw [← hG.coe_toNat_radius, hrad, Nat.cast_one]
  refine ⟨hrad', not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_⟩
  have h0 : G.radius = 0 := G.radius_eq_zero_iff.mpr ⟨hG.nonempty, hsub⟩
  rw [h0] at hrad'
  exact zero_ne_one hrad'

/-- In a finite connected simple graph `G` with `G.radius.toNat = 1`, a vertex `u` is central if
and only if `u` is adjacent to every other vertex `v ≠ u`. -/
theorem mem_center_iff_forall_adj_of_rad_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius.toNat = 1) (u : V) :
    u ∈ G.center ↔ ∀ v : V, u ≠ v → G.Adj u v := by
  obtain ⟨hrad', hnt⟩ := radius_eq_one_and_nontrivial_of_rad_eq_one hG hrad
  rw [G.mem_center_iff, hrad', G.eccent_eq_one_iff u]

/-- In a finite connected simple graph `G` with `G.radius.toNat = 1`, the subgraph induced by
`G.center` is the complete graph `⊤`. -/
theorem induce_center_eq_top_of_rad_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius.toNat = 1) :
    G.induce G.center = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  exact ⟨SimpleGraph.Adj.ne, (mem_center_iff_forall_adj_of_rad_eq_one hG hrad u).mp hu v⟩

/-- If a finite connected simple graph `G` has `G.radius.toNat = 1` and `G.diam = 2`, then the
complement `G.centerᶜ` of its center is nonempty, has cardinality strictly greater than `1`, and
every vertex `v ∈ G.centerᶜ` has a non-neighbor `w ∈ G.centerᶜ` with `w ≠ v`. -/
theorem non_neighbor_outside_center_of_rad_one_diam_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius.toNat = 1) (hdiam : G.diam = 2) :
    (G.centerᶜ : Set V).Nonempty ∧
      1 < Nat.card ↥(G.centerᶜ : Set V) ∧
      ∀ v ∈ G.centerᶜ, ∃ w ∈ G.centerᶜ, w ≠ v ∧ ¬ G.Adj v w := by
  have hnon : ∀ v ∈ G.centerᶜ, ∃ w ∈ G.centerᶜ, w ≠ v ∧ ¬ G.Adj v w := by
    intro v hv
    have hv' : ¬ ∀ w : V, v ≠ w → G.Adj v w :=
      (mem_center_iff_forall_adj_of_rad_eq_one hG hrad v).not.mp hv
    push Not at hv'
    obtain ⟨w, hvw, hnadj⟩ := hv'
    refine ⟨w, fun hw ↦ hnadj ?_, hvw.symm, hnadj⟩
    exact ((mem_center_iff_forall_adj_of_rad_eq_one hG hrad w).mp hw v hvw.symm).symm
  have hne : (G.centerᶜ : Set V).Nonempty := by
    rw [Set.nonempty_compl]
    intro huniv
    have hEq := (center_eq_univ_iff_rad_eq_diam hG).mp huniv
    omega
  have hcard : 1 < Nat.card ↥(G.centerᶜ : Set V) := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, hw, hwv, -⟩ := hnon v hv
    have hnt : Nontrivial ↥(G.centerᶜ : Set V) :=
      ⟨⟨w, hw⟩, ⟨v, hv⟩, fun h ↦ hwv (congrArg Subtype.val h)⟩
    let _ : Fintype ↥(G.centerᶜ : Set V) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact ⟨hne, hcard, hnon⟩

/-- In a finite simple graph `Y` with decidable adjacency, a vertex `y` satisfies
`Y.degree y < Fintype.card W - 1` if and only if `y` has a non-neighbor `y' ≠ y` in `Y`. -/
theorem degree_lt_card_sub_one_iff_exists_non_neighbor {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (y : W) :
    Y.degree y < Fintype.card W - 1 ↔ ∃ y' : W, y' ≠ y ∧ ¬ Y.Adj y y' := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  have hle : Y.degree y ≤ Fintype.card W - 1 := by
    have hlt := Y.degree_lt_card_verts y
    omega
  have hlt_iff : Y.degree y < Fintype.card W - 1 ↔ Y.degree y ≠ Fintype.card W - 1 := by omega
  rw [hlt_iff, ne_eq, Y.degree_eq_card_sub_one_iff_isUniversal]
  unfold SimpleGraph.IsUniversal
  push Not
  exact ⟨fun ⟨y', hy', hn⟩ ↦ ⟨y', hy'.symm, hn⟩, fun ⟨y', hy', hn⟩ ↦ ⟨y', hy'.symm, hn⟩⟩

private lemma join_top_left_isUniversal {U W : Type*} (Y : SimpleGraph W) (u : U) :
    ((⊤ : SimpleGraph U).join Y).IsUniversal (.inl u) := by
  rintro (u' | y) hne
  · exact SimpleGraph.join_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne)
  · exact SimpleGraph.join_adj_inl_inr u y

private lemma join_top_left_eccent_inr {U W : Type*} [Nonempty U] {Y : SimpleGraph W}
    (hnon : ∀ y : W, ∃ y' : W, y' ≠ y ∧ ¬ Y.Adj y y') (y : W) :
    ((⊤ : SimpleGraph U).join Y).eccent (.inr y) = 2 := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let G := (⊤ : SimpleGraph U).join Y
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.eccent_le_iff]
    rintro (u | y')
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inr_inl y u)]
      decide
    · calc G.edist (.inr y) (.inr y')
          ≤ G.edist (.inr y) (.inl u₀) + G.edist (.inl u₀) (.inr y') := SimpleGraph.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inr_inl y u₀),
              SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl_inr u₀ y')]
        _ = 2 := rfl
  · obtain ⟨y', hy'y, hnadj⟩ := hnon y
    have hnot1 : ¬ G.edist (.inr y) (.inr y') ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, SimpleGraph.join_adj_inr]
      rintro (hadj | heq)
      · exact hnadj hadj
      · exact hy'y (Sum.inr_injective heq).symm
    have hge2 : (2 : ℕ∞) ≤ G.edist (.inr y) (.inr y') :=
      (ENat.add_one_le_iff ENat.one_ne_top).mpr (not_le.mp hnot1)
    exact hge2.trans G.edist_le_eccent

private lemma join_top_left_metrics {U W : Type*} [Nonempty U] [Finite W] (Y : SimpleGraph W)
    (hcard : 1 < Nat.card W) (hnon : ∀ y : W, ∃ y' : W, y' ≠ y ∧ ¬ Y.Adj y y') :
    let G := (⊤ : SimpleGraph U).join Y
    G.Connected ∧ G.radius.toNat = 1 ∧ G.diam = 2 ∧ G.center = Set.range Sum.inl := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let _ : Fintype W := Fintype.ofFinite W
  have hcard' : 1 < Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hcard'
  obtain ⟨y₀⟩ := hntW.to_nonempty
  have hnt : Nontrivial (U ⊕ W) := ⟨.inl u₀, .inr y₀, Sum.inl_ne_inr⟩
  let G := (⊤ : SimpleGraph U).join Y
  have hconn : G.Connected := SimpleGraph.Connected.of_isUniversal (join_top_left_isUniversal Y u₀)
  have hrad1 : G.radius = 1 := (join_top_left_isUniversal Y u₀).radius_eq_one
  have hradNat : G.radius.toNat = 1 := by rw [hrad1, ENat.toNat_one]
  have hediam : G.ediam = 2 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      rintro (u | y)
      · rw [(join_top_left_isUniversal Y u).eccent_eq_one]
        decide
      · rw [join_top_left_eccent_inr hnon y]
    · calc (2 : ℕ∞) = G.eccent (.inr y₀) := (join_top_left_eccent_inr hnon y₀).symm
        _ ≤ G.ediam := G.eccent_le_ediam
  have hdiam : G.diam = 2 := by rw [SimpleGraph.diam, hediam]; rfl
  have hcenter : G.center = Set.range Sum.inl := by
    ext z
    rw [G.mem_center_iff, hrad1]
    cases z with
    | inl u =>
      have hecc : G.eccent (.inl u) = 1 := (join_top_left_isUniversal Y u).eccent_eq_one
      rw [hecc]
      simp
    | inr y =>
      have hecc : G.eccent (.inr y) = 2 := join_top_left_eccent_inr hnon y
      rw [hecc]
      simp
  exact ⟨hconn, hradNat, hdiam, hcenter⟩

private def joinCenterIsoOfRangeInl {U W : Type*} {Y : SimpleGraph W}
    (hcenter : ((⊤ : SimpleGraph U).join Y).center = Set.range Sum.inl) :
    ((⊤ : SimpleGraph U).join Y).induce ((⊤ : SimpleGraph U).join Y).center ≃g
      (⊤ : SimpleGraph U) where
  toFun x :=
    match x with
    | ⟨.inl u, _⟩ => u
    | ⟨.inr y, hy⟩ => False.elim (by rw [hcenter] at hy; simp at hy)
  invFun u := ⟨.inl u, by rw [hcenter]; exact ⟨u, rfl⟩⟩
  left_inv := by
    rintro ⟨u | y, hx⟩
    · rfl
    · exact False.elim (by rw [hcenter] at hx; simp at hx)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨u₁ | y₁, h₁⟩ ⟨u₂ | y₂, h₂⟩
    · simp [SimpleGraph.top_adj]
    · exact False.elim (by rw [hcenter] at h₂; simp at h₂)
    · exact False.elim (by rw [hcenter] at h₁; simp at h₁)
    · exact False.elim (by rw [hcenter] at h₁; simp at h₁)

/-- In the complete join `(⊤ : SimpleGraph (Fin t)).join Y` with `0 < t`, `1 < Fintype.card W`,
and `Y.degree y < Fintype.card W - 1` for all `y : W`, the center equals `Set.range Sum.inl`. -/
theorem center_join_top_eq_range_inl {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) :
    ((⊤ : SimpleGraph (Fin t)).join Y).center = Set.range Sum.inl := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact (join_top_left_metrics (U := Fin t) Y (by rwa [Nat.card_eq_fintype_card])
    (fun y ↦ (degree_lt_card_sub_one_iff_exists_non_neighbor Y y).mp (hdeg y))).2.2.2

/-- Explicit graph isomorphism from the induced center of `(⊤ : SimpleGraph (Fin t)).join Y` to
`⊤ : SimpleGraph (Fin t)` when `0 < t`, `1 < Fintype.card W`, and every vertex of `Y` has degree
strictly less than `Fintype.card W - 1`. -/
@[expose]
def joinTopCenterIso {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W] (Y : SimpleGraph W)
    [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) :
    ((⊤ : SimpleGraph (Fin t)).join Y).induce ((⊤ : SimpleGraph (Fin t)).join Y).center ≃g
      (⊤ : SimpleGraph (Fin t)) where
  toFun x :=
    match x with
    | ⟨.inl i, _⟩ => i
    | ⟨.inr y, hy⟩ =>
      False.elim (by rw [center_join_top_eq_range_inl ht Y hcard hdeg] at hy; simp at hy)
  invFun i := ⟨.inl i, by rw [center_join_top_eq_range_inl ht Y hcard hdeg]; exact ⟨i, rfl⟩⟩
  left_inv := by
    rintro ⟨i | y, hx⟩
    · rfl
    · exact False.elim (by rw [center_join_top_eq_range_inl ht Y hcard hdeg] at hx; simp at hx)
  right_inv _ := by rfl
  map_rel_iff' := by
    rintro ⟨i₁ | y₁, h₁⟩ ⟨i₂ | y₂, h₂⟩
    · simp [SimpleGraph.top_adj]
    · exact False.elim (by rw [center_join_top_eq_range_inl ht Y hcard hdeg] at h₂; simp at h₂)
    · exact False.elim (by rw [center_join_top_eq_range_inl ht Y hcard hdeg] at h₁; simp at h₁)
    · exact False.elim (by rw [center_join_top_eq_range_inl ht Y hcard hdeg] at h₁; simp at h₁)

/-- Applying `joinTopCenterIso` to a left central vertex `⟨Sum.inl i, hi⟩` returns `i`. -/
@[simp, grind =]
theorem joinTopCenterIso_apply_inl {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) (i : Fin t)
    (hi : (Sum.inl i : Fin t ⊕ W) ∈ ((⊤ : SimpleGraph (Fin t)).join Y).center) :
    joinTopCenterIso ht Y hcard hdeg ⟨Sum.inl i, hi⟩ = i := rfl

/-- Applying `(joinTopCenterIso ...).symm` sends `i : Fin t` to the central vertex `Sum.inl i`. -/
@[simp, grind =]
theorem joinTopCenterIso_symm_apply {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) (i : Fin t) :
    (joinTopCenterIso ht Y hcard hdeg).symm i =
      ⟨Sum.inl i, by rw [center_join_top_eq_range_inl ht Y hcard hdeg]; exact ⟨i, rfl⟩⟩ := rfl

/-- Coercing `(joinTopCenterIso ...).symm i` to `Fin t ⊕ W` yields `Sum.inl i`. -/
theorem coe_joinTopCenterIso_symm_apply {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) (i : Fin t) :
    ((joinTopCenterIso ht Y hcard hdeg).symm i : Fin t ⊕ W) = Sum.inl i := rfl

/-- Non-decidable `[Finite W]` sufficiency for the complete join
`G = (⊤ : SimpleGraph (Fin t)).join Y`: if `0 < t`, `1 < Nat.card W`, and every vertex of `Y` has
a non-neighbor in `Y`, then `G` is connected with radius `1`, diameter `2`, center
`Set.range Sum.inl`, and induced center isomorphic to `⊤ : SimpleGraph (Fin t)`. -/
theorem rad_one_diam_two_join_spec_of_finite {t : ℕ} (ht : 0 < t) {W : Type*} [Finite W]
    (Y : SimpleGraph W) (hcard : 1 < Nat.card W)
    (hnon : ∀ y : W, ∃ y' : W, y' ≠ y ∧ ¬ Y.Adj y y') :
    ((⊤ : SimpleGraph (Fin t)).join Y).Connected ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).radius.toNat = 1 ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).diam = 2 ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).center = Set.range Sum.inl ∧
      Nonempty
        (((⊤ : SimpleGraph (Fin t)).join Y).induce ((⊤ : SimpleGraph (Fin t)).join Y).center ≃g
          (⊤ : SimpleGraph (Fin t))) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨hconn, hrad, hdiam, hcenter⟩ := join_top_left_metrics (U := Fin t) Y hcard hnon
  exact ⟨hconn, hrad, hdiam, hcenter, ⟨joinCenterIsoOfRangeInl hcenter⟩⟩

/-- Sufficiency for the complete join `G = (⊤ : SimpleGraph (Fin t)).join Y`: if `0 < t`,
`1 < Fintype.card W`, and `Y.degree y < Fintype.card W - 1` for every `y : W`, then `G` is
connected with radius `1`, diameter `2`, center `Set.range Sum.inl`, and induced center isomorphic
to `⊤ : SimpleGraph (Fin t)`. -/
theorem rad_one_diam_two_join_spec {t : ℕ} (ht : 0 < t) {W : Type*} [Fintype W]
    (Y : SimpleGraph W) [DecidableRel Y.Adj] (hcard : 1 < Fintype.card W)
    (hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1) :
    ((⊤ : SimpleGraph (Fin t)).join Y).Connected ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).radius.toNat = 1 ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).diam = 2 ∧
      ((⊤ : SimpleGraph (Fin t)).join Y).center = Set.range Sum.inl ∧
      Nonempty
        (((⊤ : SimpleGraph (Fin t)).join Y).induce ((⊤ : SimpleGraph (Fin t)).join Y).center ≃g
          (⊤ : SimpleGraph (Fin t))) := by
  obtain ⟨hconn, hrad, hdiam, hcenter, -⟩ :=
    rad_one_diam_two_join_spec_of_finite ht Y (by rwa [Nat.card_eq_fintype_card])
      (fun y ↦ (degree_lt_card_sub_one_iff_exists_non_neighbor Y y).mp (hdeg y))
  exact ⟨hconn, hrad, hdiam, hcenter, ⟨joinTopCenterIso ht Y hcard hdeg⟩⟩

private noncomputable def isoJoinCenterComplOfRadEqOne {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius.toNat = 1) :
    G ≃g (⊤ : SimpleGraph ↥G.center).join (G.induce (G.centerᶜ : Set V)) := by
  classical
  refine SimpleGraph.Iso.symm
    { toEquiv := Equiv.Set.sumCompl G.center
      map_rel_iff' := ?_ }
  rintro (⟨u, hu⟩ | ⟨w₁, hw₁⟩) (⟨v, hv⟩ | ⟨w₂, hw₂⟩)
  · simp only [Equiv.Set.sumCompl_apply_inl, SimpleGraph.join_adj_inl, SimpleGraph.top_adj, ne_eq,
      Subtype.mk.injEq]
    exact ⟨SimpleGraph.Adj.ne, (mem_center_iff_forall_adj_of_rad_eq_one hG hrad u).mp hu v⟩
  · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr,
      SimpleGraph.join_adj_inl_inr, iff_true]
    have hne : u ≠ w₂ := fun h ↦ hw₂ (h ▸ hu)
    exact (mem_center_iff_forall_adj_of_rad_eq_one hG hrad u).mp hu w₂ hne
  · simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl,
      SimpleGraph.join_adj_inr_inl, iff_true]
    have hne : v ≠ w₁ := fun h ↦ hw₁ (h ▸ hv)
    exact ((mem_center_iff_forall_adj_of_rad_eq_one hG hrad v).mp hv w₁ hne).symm
  · simp

/-- Necessity of the complete join decomposition: every finite connected simple graph `G` with
`G.radius.toNat = 1` and `G.diam = 2` is isomorphic to `(⊤ : SimpleGraph (Fin t)).join Y` for some
`t > 0` and some finite simple graph `Y` with `1 < Fintype.card W` and maximum degree strictly less
than `Fintype.card W - 1`. -/
theorem rad_one_diam_two_decomp_join {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius.toNat = 1) (hdiam : G.diam = 2) :
    ∃ (t : ℕ) (_ : 0 < t) (W : Type u) (_ : Fintype W) (Y : SimpleGraph W)
      (_ : DecidableRel Y.Adj),
      1 < Fintype.card W ∧
        (∀ y : W, Y.degree y < Fintype.card W - 1) ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin t)).join Y) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hG.nonempty
  let fC : Fintype ↥G.center := Subtype.fintype _
  let t : ℕ := Fintype.card ↥G.center
  have hneC : Nonempty ↥G.center := G.center_nonempty.to_subtype
  have ht : 0 < t := Fintype.card_pos
  let W : Type u := ↥(G.centerᶜ : Set V)
  let fW : Fintype W := Subtype.fintype _
  let Y : SimpleGraph W := G.induce (G.centerᶜ : Set V)
  let decY : DecidableRel Y.Adj := inferInstance
  obtain ⟨_, hcardNat, hnon⟩ := non_neighbor_outside_center_of_rad_one_diam_two hG hrad hdiam
  have hcard : 1 < Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  have hdeg : ∀ y : W, Y.degree y < Fintype.card W - 1 := by
    rintro ⟨v, hv⟩
    rw [degree_lt_card_sub_one_iff_exists_non_neighbor]
    obtain ⟨w, hw, hwv, hnadj⟩ := hnon v hv
    exact ⟨⟨w, hw⟩, fun h ↦ hwv (congrArg Subtype.val h), hnadj⟩
  let isoLeft : (⊤ : SimpleGraph ↥G.center) ≃g (⊤ : SimpleGraph (Fin t)) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivFin ↥G.center)
  let iso : G ≃g (⊤ : SimpleGraph (Fin t)).join Y :=
    (isoJoinCenterComplOfRadEqOne hG hrad).trans
      (SimpleGraph.Iso.joinCongr isoLeft SimpleGraph.Iso.refl)
  exact ⟨t, ht, W, fW, Y, decY, hcard, hdeg, ⟨iso⟩⟩

/-- Complete structural characterization of all finite graphs `G` with radius `1` and diameter `2`:
`G` is connected with `G.radius.toNat = 1` and `G.diam = 2` if and only if `G` is isomorphic to a
join `(⊤ : SimpleGraph (Fin t)).join Y` with `0 < t`, `1 < Fintype.card W`, and
`Y.degree y < Fintype.card W - 1` for every vertex `y` of `Y`. -/
theorem rad_one_diam_two_iff_exists_join {V : Type u} [Finite V] (G : SimpleGraph V) :
    (G.Connected ∧ G.radius.toNat = 1 ∧ G.diam = 2) ↔
      ∃ (t : ℕ) (_ : 0 < t) (W : Type u) (_ : Fintype W) (Y : SimpleGraph W)
        (_ : DecidableRel Y.Adj),
        1 < Fintype.card W ∧
          (∀ y : W, Y.degree y < Fintype.card W - 1) ∧
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin t)).join Y) := by
  refine ⟨fun ⟨hG, hrad, hdiam⟩ ↦ rad_one_diam_two_decomp_join hG hrad hdiam, ?_⟩
  rintro ⟨t, ht, W, hfinW, Y, hdecY, hcard, hdeg, ⟨iso⟩⟩
  obtain ⟨hconn, hrad, hdiam, -, -⟩ := rad_one_diam_two_join_spec ht Y hcard hdeg
  exact ⟨iso.connected_iff.mpr hconn, iso.toNat_radius_eq.symm.trans hrad,
    iso.diam_eq.symm.trans hdiam⟩

/-- Complete characterization of finite nonempty graphs `H` realizable as the center of a finite
connected graph `G` of radius `1` and diameter `2`: such a graph `G` exists if and only if
`H = ⊤`. -/
theorem exists_rad_one_diam_two_center_iso_iff {W : Type u} [Finite W] [Nonempty W]
    (H : SimpleGraph W) :
    (∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
        G.Connected ∧ G.radius.toNat = 1 ∧ G.diam = 2 ∧
          Nonempty (G.induce G.center ≃g H)) ↔
      H = ⊤ := by
  refine ⟨fun ⟨V, hfinV, G, hG, hrad, _, ⟨e⟩⟩ ↦ ?_, fun hH ↦ ?_⟩
  · have htop : G.induce G.center = ⊤ := induce_center_eq_top_of_rad_eq_one hG hrad
    have htop' : ∀ x y : ↥G.center, (G.induce G.center).Adj x y ↔ x ≠ y := fun x y ↦ by
      rw [htop, SimpleGraph.top_adj]
    ext w₁ w₂
    rw [← e.symm.map_adj_iff, htop', SimpleGraph.top_adj, e.symm.injective.ne_iff]
  · subst hH
    let Y : SimpleGraph (ULift.{u} (Fin 2)) := ⊥
    have hcard : 1 < Nat.card (ULift.{u} (Fin 2)) := by simp
    have hnon : ∀ y : ULift.{u} (Fin 2), ∃ y' : ULift.{u} (Fin 2), y' ≠ y ∧ ¬ Y.Adj y y' := by
      rintro ⟨i⟩
      fin_cases i
      · exact ⟨⟨1⟩, by decide, id⟩
      · exact ⟨⟨0⟩, by decide, id⟩
    obtain ⟨hconn, hrad, hdiam, hcenter⟩ := join_top_left_metrics (U := W) Y hcard hnon
    exact ⟨W ⊕ ULift.{u} (Fin 2), inferInstance, (⊤ : SimpleGraph W).join Y,
      hconn, hrad, hdiam, ⟨joinCenterIsoOfRangeInl hcenter⟩⟩

/-- On a nonempty finite vertex type `W`, a simple graph `H : SimpleGraph W` equals `⊤` if and only
if `H` is isomorphic to `⊤ : SimpleGraph (Fin t)` for some `t > 0`. -/
theorem eq_top_iff_exists_iso_complete_fin {W : Type u} [Finite W] [Nonempty W]
    (H : SimpleGraph W) :
    H = ⊤ ↔ ∃ t > 0, Nonempty (H ≃g (⊤ : SimpleGraph (Fin t))) := by
  let _ : Fintype W := Fintype.ofFinite W
  refine ⟨fun hH ↦ ?_, fun ⟨t, _, ⟨e⟩⟩ ↦ ?_⟩
  · subst hH
    exact ⟨Fintype.card W, Fintype.card_pos, ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin W)⟩⟩
  · ext w₁ w₂
    rw [← e.map_adj_iff, SimpleGraph.top_adj, SimpleGraph.top_adj, e.injective.ne_iff]

/-- Complete-graph `Fin t` formulation of the radius-`1`, diameter-`2` center characterization: a
nonempty finite graph `H` is isomorphic to the center of some finite connected graph `G` with
`G.radius.toNat = 1` and `G.diam = 2` if and only if `H` is isomorphic to `⊤ : SimpleGraph (Fin t)`
for some `t > 0`. -/
theorem exists_rad_one_diam_two_center_iso_iff_exists_iso_complete_fin
    {W : Type u} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    (∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
        G.Connected ∧ G.radius.toNat = 1 ∧ G.diam = 2 ∧
          Nonempty (G.induce G.center ≃g H)) ↔
      ∃ t > 0, Nonempty (H ≃g (⊤ : SimpleGraph (Fin t))) :=
  (exists_rad_one_diam_two_center_iso_iff H).trans (eq_top_iff_exists_iso_complete_fin H)

/-- Concrete benchmark instance of the `(r, d) = (1, 2)` join characterization on the non-edgeless
join $K_2 \vee C_4$, where every vertex of $C_4$ has degree $2 < 4 - 1$. -/
theorem join_complete_two_cycle_four_rad_one_diam_two :
    let G := (⊤ : SimpleGraph (Fin 2)).join (SimpleGraph.cycleGraph 4)
    G.Connected ∧ G.radius.toNat = 1 ∧ G.diam = 2 ∧
      Nonempty (G.induce G.center ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have hdeg : ∀ y : Fin 4, (SimpleGraph.cycleGraph 4).degree y < Fintype.card (Fin 4) - 1 := by
    intro y
    rw [degree_lt_card_sub_one_iff_exists_non_neighbor]
    fin_cases y
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨hconn, hrad, hdiam, -, hiso⟩ :=
    rad_one_diam_two_join_spec (by decide : 0 < 2) (SimpleGraph.cycleGraph 4)
      (by decide : 1 < Fintype.card (Fin 4)) hdeg
  exact ⟨hconn, hrad, hdiam, hiso⟩

end Papers.arxiv_2111_00415
