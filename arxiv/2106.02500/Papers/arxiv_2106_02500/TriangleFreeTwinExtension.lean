module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02500.TriangleFreeNecklace

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_02500.IntroductionAouchicheHansen
import Papers.arxiv_2106_02500.IntroductionBounds
import Papers.arxiv_2106_02500.IntroductionRadiusAH
import Papers.arxiv_2106_02500.RadiusProximity
import Papers.arxiv_2106_02500.RemotenessDiam

/-!
# False-Twin Necklace Extensions, General-Diameter Sharpness, and Joint Non-Vacuity

This module formalizes the general false-twin graph extension, the twin-extended triangle-free
necklace family $G^n_{\delta, k}$ for $d \equiv 7 \pmod{8}$, the modified necklace family of
arbitrary diameter $d \ge 5$ establishing universal additive-constant sharpness of the
diameter-based proximity lower bound across all diameters, and the joint intended-domain
non-vacuity witness from Dankelmann and Mafunda (`arXiv:2106.02500v1`) under standard Lean axioms.

## Main declarations
* General false-twin extension and twin-extended necklace family: `falseTwinExtension`,
  `falseTwinExtension_def`, `falseTwinExtension_adj`, `falseTwinExtension_adj_inl_inl`,
  `falseTwinExtension_adj_inl_inr`, `falseTwinExtension_adj_inr_inl`,
  `falseTwinExtension_adj_inr_inr`, `instDecidableRelFalseTwinExtensionAdj`,
  `falseTwinExtension_connected`, `falseTwinExtension_cliqueFree_three`,
  `falseTwinExtension_dist_inl_inl`, `falseTwinExtension_dist_inl_inr_self`,
  `falseTwinExtension_dist_inl_inr_of_ne`, `falseTwinExtension_dist_inl_inr`,
  `falseTwinExtension_dist_inr_inr`, `falseTwinExtension_diam`, `falseTwinExtension_graphRadius`,
  `falseTwinExtension_minDegree`, `transmission_falseTwinExtension_inl_median`,
  `isMedianVertex_falseTwinExtension_inl`, `falseTwinExtension_extremalNecklaceGraph_invariants`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_diam`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_radius`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_diam_sharpness`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_radius_sharpness`, `necklaceCenterVertex`,
  `necklaceCenterVertex_def`, `necklaceCenterNeighbor`, `necklaceCenterNeighbor_def`,
  `twinExtendedNecklaceGraph`, `twinExtendedNecklaceGraph_def`,
  `instDecidableRelTwinExtendedNecklaceGraphAdj`, `twinExtendedNecklaceGraph_sharpness_summary`.
* Modified general-diameter necklace family ($d \ge 5$ without congruence restrictions):
  `anyDiamBlockSize`, `anyDiamBlockSize_def`, `one_le_anyDiamBlockSize`, `anyDiamBaseGraph`,
  `anyDiamBaseGraph_def`, `instDecidableRelAnyDiamBaseGraphAdj`, `anyDiamBaseOrder`,
  `anyDiamBaseOrder_def`, `card_anyDiamBaseGraph_verts`, `anyDiamBaseOrder_bounds`,
  `anyDiamBaseGraph_invariants`, `anyDiamCenterVertex`, `anyDiamCenterVertex_def`,
  `anyDiamCenterNeighbor`, `anyDiamCenterNeighbor_def`, `anyDiamNecklaceGraph`,
  `anyDiamNecklaceGraph_def`, `instDecidableRelAnyDiamNecklaceGraphAdj`,
  `anyDiamNecklaceGraph_sharpness`.
* Joint intended-domain non-vacuity: `extremalNecklaceGraph_three_four_joint_nonvacuity`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2106.02500v1`):
* Section 4, Example 4.1 (``, lines 583–608):
  `falseTwinExtension`, `twinExtendedNecklaceGraph`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_diam`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_diam_sharpness`,
  `twinExtendedNecklaceGraph_sharpness_summary`.
* Section 4, Example 4.1 general-diameter modification remark (lines 609–613):
  `anyDiamBlockSize`, `anyDiamBaseGraph`, `anyDiamBaseOrder_bounds`, `anyDiamNecklaceGraph`,
  `anyDiamNecklaceGraph_sharpness`.
* Section 5, Theorem 5.1 sharpness remark (lines 859–866):
  `proximity_falseTwinExtension_extremalNecklaceGraph_radius`,
  `proximity_falseTwinExtension_extremalNecklaceGraph_radius_sharpness`.

## Formalization Notes
None in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. General False-Twin Extension and Twin-Extended Necklace Family -/
section FalseTwinExtension
/-- The false-twin extension of $G$ at vertex $w$ by $t$ pairwise non-adjacent false twins. -/
def falseTwinExtension {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ) :
    SimpleGraph (V ⊕ Fin t) where
  Adj | .inl x, .inl y => G.Adj x y | .inl x, .inr _ => G.Adj x w
      | .inr _, .inl y => G.Adj w y | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b; exacts [h.symm, h.symm, h.symm, h]⟩
  loopless := ⟨fun a h ↦ by cases a; exacts [G.loopless.irrefl _ h, h]⟩
/-- Definitional expansion of `falseTwinExtension`. -/
theorem falseTwinExtension_def {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ)
    (a b : V ⊕ Fin t) : (falseTwinExtension G w t).Adj a b ↔
      match a, b with
      | .inl x, .inl y => G.Adj x y | .inl x, .inr _ => G.Adj x w
      | .inr _, .inl y => G.Adj w y | .inr _, .inr _ => False := by rfl
/-- Characterization of adjacency in `falseTwinExtension G w t` across all `Sum` constructors. -/
@[grind =] theorem falseTwinExtension_adj {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ)
    (a b : V ⊕ Fin t) : (falseTwinExtension G w t).Adj a b ↔
      (∃ x y, a = .inl x ∧ b = .inl y ∧ G.Adj x y) ∨
        (∃ x z, a = .inl x ∧ b = .inr z ∧ G.Adj x w) ∨
        (∃ z y, a = .inr z ∧ b = .inl y ∧ G.Adj w y) := by
  cases a <;> cases b <;> simp [falseTwinExtension_def]
/-- Adjacency of two original vertices in `falseTwinExtension G w t`. -/
@[simp, grind =] theorem falseTwinExtension_adj_inl_inl {V : Type*} (G : SimpleGraph V) (w : V)
    (t : ℕ) (x y : V) : (falseTwinExtension G w t).Adj (.inl x) (.inl y) ↔ G.Adj x y := by rfl
/-- Adjacency of an original vertex and a twin vertex in `falseTwinExtension G w t`. -/
@[simp, grind =] theorem falseTwinExtension_adj_inl_inr {V : Type*} (G : SimpleGraph V) (w : V)
    (t : ℕ) (x : V) (z : Fin t) :
    (falseTwinExtension G w t).Adj (.inl x) (.inr z) ↔ G.Adj x w := by rfl
/-- Adjacency of a twin vertex and an original vertex in `falseTwinExtension G w t`. -/
@[simp, grind =] theorem falseTwinExtension_adj_inr_inl {V : Type*} (G : SimpleGraph V) (w : V)
    (t : ℕ) (z : Fin t) (y : V) :
    (falseTwinExtension G w t).Adj (.inr z) (.inl y) ↔ G.Adj w y := by rfl
/-- Non-adjacency of any two twin vertices in `falseTwinExtension G w t`. -/
@[simp] theorem falseTwinExtension_adj_inr_inr {V : Type*} (G : SimpleGraph V) (w : V)
    (t : ℕ) (z₁ z₂ : Fin t) : ¬ (falseTwinExtension G w t).Adj (.inr z₁) (.inr z₂) := by
  intro h; exact h
/-- Computable decidability of adjacency in `falseTwinExtension G w t`. -/
instance instDecidableRelFalseTwinExtensionAdj {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ)
    [DecidableRel G.Adj] : DecidableRel (falseTwinExtension G w t).Adj
  | .inl x, .inl y => decidable_of_iff _ (falseTwinExtension_adj_inl_inl G w t x y).symm
  | .inl x, .inr z => decidable_of_iff _ (falseTwinExtension_adj_inl_inr G w t x z).symm
  | .inr z, .inl y => decidable_of_iff _ (falseTwinExtension_adj_inr_inl G w t z y).symm
  | .inr z₁, .inr z₂ => isFalse (falseTwinExtension_adj_inr_inr G w t z₁ z₂)
private def falseTwinProjHom {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ) :
    falseTwinExtension G w t →g G where
  toFun | .inl x => x | .inr _ => w
  map_rel' {a b} h := by cases a <;> cases b; exacts [h, h, h, False.elim h]
private def falseTwinInlHom {V : Type*} (G : SimpleGraph V) (w : V) (t : ℕ) :
    G →g falseTwinExtension G w t where
  toFun := Sum.inl; map_rel' h := h
/-- If $G$ is connected and $w$ has a neighbor in $G$, then `falseTwinExtension G w t` is
connected. -/
theorem falseTwinExtension_connected {V : Type*} {G : SimpleGraph V} {w u₀ : V} (t : ℕ)
    (hconn : G.Connected) (hadj : G.Adj u₀ w) : (falseTwinExtension G w t).Connected := by
  have hreach_u₀ : ∀ a : V ⊕ Fin t, (falseTwinExtension G w t).Reachable (.inl u₀) a := by
    rintro (x | z)
    · obtain ⟨p⟩ := hconn u₀ x; exact (p.map (falseTwinInlHom G w t)).reachable
    · exact SimpleGraph.Adj.reachable hadj
  exact SimpleGraph.connected_iff _ |>.mpr
    ⟨fun a b ↦ (hreach_u₀ a).symm.trans (hreach_u₀ b), ⟨.inl u₀⟩⟩
/-- False-twin extensions preserve triangle-freeness (`CliqueFree 3`). -/
theorem falseTwinExtension_cliqueFree_three {V : Type*} {G : SimpleGraph V} (w : V) (t : ℕ)
    (htri : G.CliqueFree 3) : (falseTwinExtension G w t).CliqueFree 3 := by
  classical
  let f := falseTwinProjHom G w t; intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact htri {f a, f b, f c}
    (G.is3Clique_triple_iff.mpr ⟨f.map_rel hab, f.map_rel hac, f.map_rel hbc⟩)
/-- Distance between two original vertices in `falseTwinExtension G w t` equals $d_G(x, y)$. -/
theorem falseTwinExtension_dist_inl_inl {V : Type*} {G : SimpleGraph V} {w u₀ : V} (t : ℕ)
    (hconn : G.Connected) (hadj : G.Adj u₀ w) (x y : V) :
    (falseTwinExtension G w t).dist (.inl x) (.inl y) = G.dist x y := by
  have hHconn := falseTwinExtension_connected t hconn hadj
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    exact (SimpleGraph.dist_le (p.map (falseTwinInlHom G w t))).trans_eq (by simp [hp])
  · obtain ⟨q, hq⟩ := hHconn.exists_walk_length_eq_dist (.inl x) (.inl y)
    exact (SimpleGraph.dist_le (q.map (falseTwinProjHom G w t))).trans_eq (by simp [hq])
/-- Distance between `.inl w` and any twin `.inr z` in `falseTwinExtension G w t` is $2$. -/
theorem falseTwinExtension_dist_inl_inr_self {V : Type*} {G : SimpleGraph V} {w u₀ : V} (t : ℕ)
    (hconn : G.Connected) (hadj : G.Adj u₀ w) (z : Fin t) :
    (falseTwinExtension G w t).dist (.inl w) (.inr z) = 2 := by
  have hHconn := falseTwinExtension_connected t hconn hadj
  let hw : (falseTwinExtension G w t).Walk (.inl w) (.inr z) :=
    SimpleGraph.Walk.cons (show (falseTwinExtension G w t).Adj (.inl w) (.inl u₀) from hadj.symm)
      (SimpleGraph.Walk.cons (show (falseTwinExtension G w t).Adj (.inl u₀) (.inr z) from hadj)
        .nil)
  have hle : (falseTwinExtension G w t).dist (.inl w) (.inr z) ≤ 2 := SimpleGraph.dist_le hw
  have hpos := hHconn.pos_dist_of_ne (u := .inl w) (v := .inr z) (by simp)
  have hne1 : (falseTwinExtension G w t).dist (.inl w) (.inr z) ≠ 1 := fun h1 ↦
    G.loopless.irrefl w ((falseTwinExtension G w t).dist_eq_one_iff_adj.mp h1)
  omega
/-- Distance between `.inl x` ($x \ne w$) and `.inr z` in `falseTwinExtension G w t` equals
$d_G(x, w)$. -/
theorem falseTwinExtension_dist_inl_inr_of_ne {V : Type*} {G : SimpleGraph V} {w u₀ x : V}
    (t : ℕ) (hconn : G.Connected) (hadj : G.Adj u₀ w) (hxw : x ≠ w) (z : Fin t) :
    (falseTwinExtension G w t).dist (.inl x) (.inr z) = G.dist x w := by
  have hHconn := falseTwinExtension_connected t hconn hadj
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w x
    cases p with
    | nil => exact absurd rfl hxw.symm
    | @cons _ y _ hwy q =>
      have hyz : (falseTwinExtension G w t).Adj (falseTwinInlHom G w t y) (.inr z) := hwy.symm
      exact (SimpleGraph.dist_le ((q.reverse.map (falseTwinInlHom G w t)).concat hyz)).trans_eq
        (by rw [G.dist_comm, ← hp]; simp)
  · obtain ⟨q, hq⟩ := hHconn.exists_walk_length_eq_dist (.inl x) (.inr z)
    exact (SimpleGraph.dist_le (q.map (falseTwinProjHom G w t))).trans_eq (by simp [hq])
/-- Closed-form distance between `.inl x` and `.inr z` in `falseTwinExtension G w t`. -/
theorem falseTwinExtension_dist_inl_inr {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w u₀ : V} (t : ℕ) (hconn : G.Connected) (hadj : G.Adj u₀ w) (x : V) (z : Fin t) :
    (falseTwinExtension G w t).dist (.inl x) (.inr z) = if x = w then 2 else G.dist x w := by
  split_ifs with hxw
  · subst hxw; exact falseTwinExtension_dist_inl_inr_self t hconn hadj z
  · exact falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hxw z
/-- Distance between two twin vertices in `falseTwinExtension G w t`. -/
theorem falseTwinExtension_dist_inr_inr {V : Type*} {G : SimpleGraph V} {w u₀ : V} (t : ℕ)
    (hconn : G.Connected) (hadj : G.Adj u₀ w) (z₁ z₂ : Fin t) :
    (falseTwinExtension G w t).dist (.inr z₁) (.inr z₂) = if z₁ = z₂ then 0 else 2 := by
  have hHconn := falseTwinExtension_connected t hconn hadj
  split_ifs with hz
  · subst hz; exact SimpleGraph.dist_self
  · let hw : (falseTwinExtension G w t).Walk (.inr z₁) (.inr z₂) :=
      SimpleGraph.Walk.cons (show (falseTwinExtension G w t).Adj (.inr z₁) (.inl u₀) from hadj.symm)
        (SimpleGraph.Walk.cons (show (falseTwinExtension G w t).Adj (.inl u₀) (.inr z₂) from hadj)
          .nil)
    have hle : (falseTwinExtension G w t).dist (.inr z₁) (.inr z₂) ≤ 2 := SimpleGraph.dist_le hw
    have hpos := hHconn.pos_dist_of_ne (u := .inr z₁) (v := .inr z₂) (fun h ↦ hz (Sum.inr.inj h))
    have hne1 : (falseTwinExtension G w t).dist (.inr z₁) (.inr z₂) ≠ 1 := fun h1 ↦
      (falseTwinExtension G w t).dist_eq_one_iff_adj.mp h1
    omega
/-- Diameter preservation under `falseTwinExtension G w t` when $\mathrm{diam}(G) \ge 2$. -/
theorem falseTwinExtension_diam {V : Type*} [Finite V] {G : SimpleGraph V} {w u₀ : V} (t : ℕ)
    (hconn : G.Connected) (hadj : G.Adj u₀ w) (hdiam2 : 2 ≤ G.diam) :
    (falseTwinExtension G w t).diam = G.diam := by
  have hHconn := falseTwinExtension_connected t hconn hadj; have : Nonempty V := ⟨u₀⟩
  refine le_antisymm
    (ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.mpr fun a b ↦ ?_)) ?_
  · rw [← (hHconn a b).coe_dist_eq_edist, Nat.cast_le]
    rcases a with x | z₁ <;> rcases b with y | z₂
    · rw [falseTwinExtension_dist_inl_inl t hconn hadj]; exact G.dist_le_diam hconn.ediam_ne_top
    · by_cases hxw : x = w
      · subst hxw; rw [falseTwinExtension_dist_inl_inr_self t hconn hadj]; exact hdiam2
      · rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hxw]
        exact G.dist_le_diam hconn.ediam_ne_top
    · rw [SimpleGraph.dist_comm]; by_cases hyw : y = w
      · subst hyw; rw [falseTwinExtension_dist_inl_inr_self t hconn hadj]; exact hdiam2
      · rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hyw]
        exact G.dist_le_diam hconn.ediam_ne_top
    · rw [falseTwinExtension_dist_inr_inr t hconn hadj]; split_ifs <;> omega
  · obtain ⟨x₀, y₀, hxy₀⟩ := G.exists_dist_eq_diam
    have hd := falseTwinExtension_dist_inl_inl t hconn hadj x₀ y₀; rw [hxy₀] at hd
    exact hd ▸ (falseTwinExtension G w t).dist_le_diam hHconn.ediam_ne_top
/-- Radius preservation under `falseTwinExtension G w t` when $\mathrm{rad}(G) \ge 2$. -/
theorem falseTwinExtension_graphRadius {V : Type*} [Finite V] {G : SimpleGraph V} {w u₀ : V}
    (t : ℕ) (hconn : G.Connected) (hadj : G.Adj u₀ w) (hrad2 : 2 ≤ graphRadius G) :
    graphRadius (falseTwinExtension G w t) = graphRadius G := by
  have := Fintype.ofFinite V; have hHconn := falseTwinExtension_connected t hconn hadj
  obtain ⟨c, -, hc_ecc⟩ := exists_mem_center_eccent_eq_graphRadius hconn
  have hc_dist : ∀ y : V, G.dist c y ≤ graphRadius G := fun y ↦
    Nat.cast_le.mp (by rw [(hconn c y).coe_dist_eq_edist, ← hc_ecc]; exact G.edist_le_eccent)
  refine le_antisymm (graphRadius_le_of_forall_dist_le hHconn (u := .inl c) fun b ↦ ?_) ?_
  · rcases b with y | z
    · rw [falseTwinExtension_dist_inl_inl t hconn hadj]; exact hc_dist y
    · by_cases hcw : c = w
      · rw [hcw, falseTwinExtension_dist_inl_inr_self t hconn hadj]; exact hrad2
      · rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hcw]; exact hc_dist w
  · rw [le_graphRadius_iff_of_connected hHconn]; intro a
    let x : V := falseTwinProjHom G w t a
    obtain ⟨y, hy⟩ := hconn.exists_dist_eq_toNat_eccent x
    have hxy_ge : graphRadius G ≤ G.dist x y := by
      have hx_ecc := (le_graphRadius_iff_of_connected hconn).mp le_rfl x
      rw [hy]; exact Nat.cast_le.mp (by rwa [hconn.coe_toNat_eccent])
    have hH_ge : graphRadius G ≤ (falseTwinExtension G w t).dist a (.inl y) := by
      rcases a with x' | z
      · rw [falseTwinExtension_dist_inl_inl t hconn hadj]; exact hxy_ge
      · rw [SimpleGraph.dist_comm]
        have hyw : y ≠ w := fun heq ↦ by
          have hxw : x = w := rfl; rw [hxw, heq, G.dist_self] at hxy_ge; omega
        rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hyw, G.dist_comm]; exact hxy_ge
    exact (Nat.cast_le.mpr hH_ge).trans
      ((hHconn a (.inl y)).coe_dist_eq_edist.trans_le (falseTwinExtension G w t).edist_le_eccent)
/-- Minimum degree preservation under `falseTwinExtension G w t` when `G` has a minimum-degree
vertex `v₀` not adjacent to `w`. -/
theorem falseTwinExtension_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w v₀ : V} (t : ℕ) {δ : ℕ} (hmin : G.minDegree = δ)
    (hv₀ : G.degree v₀ = δ) (hnotAdj : ¬ G.Adj v₀ w) :
    (falseTwinExtension G w t).minDegree = δ := by
  classical
  let H := falseTwinExtension G w t; have : Nonempty (V ⊕ Fin t) := ⟨.inl v₀⟩
  have hdeg_inl : ∀ x : V, H.degree (.inl x) = G.degree x + (if G.Adj x w then t else 0) :=
      fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    let S₁ : Finset (V ⊕ Fin t) := (G.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (V ⊕ Fin t) :=
      if G.Adj x w then Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ else ∅
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hb₁; dsimp only [S₂] at hb₂; split_ifs at hb₂ <;>
        simp at hb₂
    have hnb : H.neighborFinset (.inl x) = S₁ ∪ S₂ := by
      ext (y | z) <;> by_cases hxw : G.Adj x w <;>
        simp [H, S₁, S₂, hxw, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    congr 1; dsimp only [S₂]; split_ifs <;> simp
  have hdeg_inr : ∀ z : Fin t, H.degree (.inr z) = G.degree w := fun z ↦ by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset (.inr z) =
        (G.neighborFinset w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (y | z') <;> simp [H, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_map]
  refine le_antisymm
    ((H.minDegree_le_degree (.inl v₀)).trans_eq (by simp [hdeg_inl v₀, hnotAdj, hv₀]))
    (H.le_minDegree_of_forall_le_degree δ fun a ↦ ?_)
  rcases a with x | z
  · rw [hdeg_inl x]; have := hmin ▸ G.minDegree_le_degree x; omega
  · rw [hdeg_inr z]; exact hmin ▸ G.minDegree_le_degree w
/-- Transmission of `.inl u` in `falseTwinExtension G w t` when `G.Adj u w`: $\sigma_H(u) =
\sigma_G(u) + t$. -/
theorem transmission_falseTwinExtension_inl_median {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} (t : ℕ) (hconn : G.Connected) (hadj : G.Adj u w) :
    (falseTwinExtension G w t).transmission (.inl u) = G.transmission u + t := by
  rw [(falseTwinExtension G w t).transmission_def, Fintype.sum_sum_type, G.transmission_def]
  congr 1
  · exact Finset.sum_congr rfl fun y _ ↦ falseTwinExtension_dist_inl_inl t hconn hadj u y
  · have hterm : ∀ z : Fin t, (falseTwinExtension G w t).dist (.inl u) (.inr z) = 1 := fun z ↦ by
      rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hadj.ne z]
      exact G.dist_eq_one_iff_adj.mpr hadj
    simp [hterm]
/-- If `u` is a median vertex of a connected finite graph `G` and `G.Adj u w`, then `.inl u`
remains a median vertex of `falseTwinExtension G w t`. -/
theorem isMedianVertex_falseTwinExtension_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} (t : ℕ) (hconn : G.Connected) (hmed : IsMedianVertex G u) (hadj : G.Adj u w) :
    IsMedianVertex (falseTwinExtension G w t) (.inl u) := by
  classical
  let H := falseTwinExtension G w t
  rw [isMedianVertex_iff] at hmed ⊢; intro b
  rw [transmission_falseTwinExtension_inl_median t hconn hadj]
  rcases b with x | z₀
  · rw [H.transmission_def, Fintype.sum_sum_type]
    have hleft : ∑ y : V, H.dist (.inl x) (.inl y) = G.transmission x := by
      rw [G.transmission_def]
      exact Finset.sum_congr rfl fun y _ ↦ falseTwinExtension_dist_inl_inl t hconn hadj x y
    have hright : t ≤ ∑ z : Fin t, H.dist (.inl x) (.inr z) := by
      have hge1 : ∀ z : Fin t, 1 ≤ H.dist (.inl x) (.inr z) := fun z ↦ by
        by_cases hxw : x = w
        · rw [hxw, falseTwinExtension_dist_inl_inr_self t hconn hadj]; omega
        · rw [falseTwinExtension_dist_inl_inr_of_ne t hconn hadj hxw]
          exact hconn.pos_dist_of_ne hxw
      calc t = ∑ _z : Fin t, 1 := by simp
        _ ≤ ∑ z : Fin t, H.dist (.inl x) (.inr z) := Finset.sum_le_sum fun z _ ↦ hge1 z
    have := hmed x; omega
  · have ht_pos : 1 ≤ t := Fin.pos z₀
    rw [H.transmission_def, Fintype.sum_sum_type]
    have hleft : G.transmission w + 2 = ∑ x : V, H.dist (.inr z₀) (.inl x) := by
      rw [G.transmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase (s := Finset.univ) (a := w)
          (f := fun x ↦ H.dist (.inr z₀) (.inl x)) (Finset.mem_univ w)]
      have hw0 : G.dist w w = 0 := G.dist_self
      have hw2 : H.dist (.inr z₀) (.inl w) = 2 := by
        rw [H.dist_comm]; exact falseTwinExtension_dist_inl_inr_self t hconn hadj z₀
      have hrest : ∑ x ∈ Finset.univ.erase w, G.dist w x =
          ∑ x ∈ Finset.univ.erase w, H.dist (.inr z₀) (.inl x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [H.dist_comm,
            falseTwinExtension_dist_inl_inr_of_ne t hconn hadj (Finset.ne_of_mem_erase hx),
            G.dist_comm]
      omega
    have hright : 2 * (t - 1) = ∑ z : Fin t, H.dist (.inr z₀) (.inr z) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have hz0 : H.dist (.inr z₀) (.inr z₀) = 0 := H.dist_self
      have hz2 : ∀ z ∈ Finset.univ.erase z₀, H.dist (.inr z₀) (.inr z) = 2 := fun z hz ↦ by
        rw [falseTwinExtension_dist_inr_inr t hconn hadj z₀ z]
        simp [(Finset.ne_of_mem_erase hz).symm]
      rw [hz0, zero_add, Finset.sum_congr rfl hz2, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have := hmed w; omega
private lemma necklace_mod8_seven_props {d k : ℕ} (hdmod : d % 8 = 7) (hk : k = (d + 1) / 4) :
    2 ≤ k ∧ Even k ∧ d = 4 * k - 1 := by
  have : d = 8 * (d / 8) + 7 := by have := Nat.div_add_mod d 8; omega
  exact ⟨by omega, ⟨d / 8 + 1, by omega⟩, by omega⟩
/-- Structural and metric invariants of the twin-extended necklace graph $G^n_{\delta, k}$ for any
median vertex $u$ of `extremalNecklaceGraph δ k` and neighbor $w$ of $u$. -/
theorem falseTwinExtension_extremalNecklaceGraph_invariants {δ d k n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    {u w : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hmed : IsMedianVertex (extremalNecklaceGraph δ k) u)
    (hadj : (extremalNecklaceGraph δ k).Adj u w) :
    let G := falseTwinExtension (extremalNecklaceGraph δ k) w t
    G.Connected ∧ G.CliqueFree 3 ∧
      Fintype.card ((Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) ⊕ Fin t) = n ∧
      G.minDegree = δ ∧ G.diam = d ∧ graphRadius G = 2 * k ∧ IsMedianVertex G (.inl u) ∧
      G.transmission (.inl u) = 2 * δ * k ^ 2 + 4 * k - 3 + (n - (2 * k * δ + 2)) := by
  obtain ⟨hk2, heven, hd_eq⟩ := necklace_mod8_seven_props hdmod hk_eq
  have hconn0 := extremalNecklaceGraph_connected hδ hk2
  let v₀ : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_necklaceBlockSize hδ _⟩⟩
  have hu_pos := (isMedianVertex_extremalNecklaceGraph_iff hδ hk2 heven u).mp hmed
  have hv₀_notAdj : ¬ (extremalNecklaceGraph δ k).Adj v₀ w := fun hvw ↦ by
    have hadj' := hadj; rw [extremalNecklaceGraph_def, seqSumBot_adj] at hadj' hvw
    dsimp only [v₀] at hvw; omega
  refine ⟨falseTwinExtension_connected t hconn0 hadj,
    falseTwinExtension_cliqueFree_three w t (extremalNecklaceGraph_cliqueFree_three δ k), ?_,
    falseTwinExtension_minDegree (extremalNecklaceGraph δ k) t
      (extremalNecklaceGraph_minDegree hδ hk2) (extremalNecklaceGraph_zero_degree hδ hk2)
      hv₀_notAdj, ?_, ?_, isMedianVertex_falseTwinExtension_inl t hconn0 hmed hadj, ?_⟩
  · rw [Fintype.card_sum, card_extremalNecklaceGraph_verts hδ hk2, Fintype.card_fin, ht]; omega
  · rw [falseTwinExtension_diam t hconn0 hadj (by rw [extremalNecklaceGraph_diam hδ hk2]; omega),
      extremalNecklaceGraph_diam hδ hk2, hd_eq]
  · rw [falseTwinExtension_graphRadius t hconn0 hadj
      (by rw [extremalNecklaceGraph_graphRadius hδ hk2]; omega),
      extremalNecklaceGraph_graphRadius hδ hk2]
  · rw [transmission_falseTwinExtension_inl_median t hconn0 hadj,
      transmission_median_extremalNecklaceGraph hδ hk2 heven hmed, ht]
/-- Exact proximity formula in terms of diameter $d$ for $G^n_{\delta, k}$. -/
theorem proximity_falseTwinExtension_extremalNecklaceGraph_diam {δ d k n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    {u w : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hmed : IsMedianVertex (extremalNecklaceGraph δ k) u)
    (hadj : (extremalNecklaceGraph δ k).Adj u w) :
    proximity (falseTwinExtension (extremalNecklaceGraph δ k) w t) =
      (((δ : ℝ) / 8) * ((d : ℝ) - 1) ^ 2 + (n : ℝ) + (d : ℝ) - (δ : ℝ) / 2 - 4) /
        ((n : ℝ) - 1) := by
  obtain ⟨hk2, -, hd_eq⟩ := necklace_mod8_seven_props hdmod hk_eq
  obtain ⟨-, -, hcard, -, -, -, hmedG, htrG⟩ :=
    falseTwinExtension_extremalNecklaceGraph_invariants hδ hdmod hk_eq hn ht hmed hadj
  have hprox := (isMedianVertex_iff_avgDist_eq_proximity
    (G := falseTwinExtension (extremalNecklaceGraph δ k) w t)
    (by rw [hcard]; nlinarith) (Sum.inl u)).mp hmedG
  rw [← hprox, avgDist_def, hcard, htrG, Nat.cast_add,
    Nat.cast_sub (by nlinarith : 3 ≤ 2 * δ * k ^ 2 + 4 * k), Nat.cast_sub hn]
  have hd_r : (d : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [hd_eq, Nat.cast_sub (by omega : 1 ≤ 4 * k)]; push_cast; rfl
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  push_cast; rw [hd_r]; field_simp [hn1_ne]; ring
/-- Exact proximity formula in terms of radius $r = 2k$ for $G^n_{\delta, k}$. -/
theorem proximity_falseTwinExtension_extremalNecklaceGraph_radius {δ d k r n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4) (hr_eq : r = 2 * k)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    {u w : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hmed : IsMedianVertex (extremalNecklaceGraph δ k) u)
    (hadj : (extremalNecklaceGraph δ k).Adj u w) :
    proximity (falseTwinExtension (extremalNecklaceGraph δ k) w t) =
      (((δ : ℝ) / 2) * (r : ℝ) ^ 2 - (δ : ℝ) * (r : ℝ) + (n : ℝ) - 5 + 2 * (r : ℝ)) /
        ((n : ℝ) - 1) := by
  obtain ⟨hk2, -, hd_eq⟩ := necklace_mod8_seven_props hdmod hk_eq
  rw [proximity_falseTwinExtension_extremalNecklaceGraph_diam hδ hdmod hk_eq hn ht hmed hadj]
  have hd_r : (d : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [hd_eq, Nat.cast_sub (by omega : 1 ≤ 4 * k)]; push_cast; rfl
  have hr_r : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hr_eq
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : n ≠ 1))
  rw [hd_r, hr_r]; field_simp [hn1_ne]; ring
/-- Additive-constant sharpness of the triangle-free diameter-based proximity lower bound on
$G^n_{\delta, k}$: the difference never exceeds $11 / 4$. -/
theorem proximity_falseTwinExtension_extremalNecklaceGraph_diam_sharpness {δ d k n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    {u w : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hmed : IsMedianVertex (extremalNecklaceGraph δ k) u)
    (hadj : (extremalNecklaceGraph δ k).Adj u w) :
    proximity (falseTwinExtension (extremalNecklaceGraph δ k) w t) -
        ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ 11 / 4 := by
  obtain ⟨hk2, -, hd_eq⟩ := necklace_mod8_seven_props hdmod hk_eq
  rw [proximity_falseTwinExtension_extremalNecklaceGraph_diam hδ hdmod hk_eq hn ht hmed hadj]
  have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hd_r : (d : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [hd_eq, Nat.cast_sub (by omega : 1 ≤ 4 * k)]; push_cast; rfl
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_r : 2 * (k : ℝ) * (δ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hrew : (((δ : ℝ) / 8) * ((d : ℝ) - 1) ^ 2 + (n : ℝ) + (d : ℝ) - (δ : ℝ) / 2 - 4) /
        ((n : ℝ) - 1) -
      ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) =
      (3 * (δ : ℝ) * (d : ℝ) + 8 * (n : ℝ) + 8 * (d : ℝ) - 7 * (δ : ℝ) - 32) /
        (8 * ((n : ℝ) - 1)) := by field_simp [hn1_pos.ne']; ring
  rw [hrew, div_le_iff₀ (by positivity), hd_r]
  nlinarith [mul_nonneg (show 0 ≤ (δ : ℝ) - 3 by linarith) (show 0 ≤ (k : ℝ) by linarith)]
/-- Additive-constant sharpness of the triangle-free radius-based proximity lower bound on
$G^n_{\delta, k}$: the difference never exceeds $10$. -/
theorem proximity_falseTwinExtension_extremalNecklaceGraph_radius_sharpness {δ d k r n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4) (hr_eq : r = 2 * k)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    {u w : Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)}
    (hmed : IsMedianVertex (extremalNecklaceGraph δ k) u)
    (hadj : (extremalNecklaceGraph δ k).Adj u w) :
    proximity (falseTwinExtension (extremalNecklaceGraph δ k) w t) -
        ((δ : ℝ) / (2 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤ 10 := by
  obtain ⟨hk2, -, -⟩ := necklace_mod8_seven_props hdmod hk_eq
  rw [proximity_falseTwinExtension_extremalNecklaceGraph_radius hδ hdmod hk_eq hr_eq hn ht hmed
    hadj]
  have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hr_r : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hr_eq
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_r : (r : ℝ) * (δ : ℝ) + 2 ≤ (n : ℝ) := by rw [hr_r]; exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hrew : (((δ : ℝ) / 2) * (r : ℝ) ^ 2 - (δ : ℝ) * (r : ℝ) + (n : ℝ) - 5 + 2 * (r : ℝ)) /
        ((n : ℝ) - 1) -
      ((δ : ℝ) / (2 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) =
      (40 * (δ : ℝ) * (r : ℝ) + 16 * (n : ℝ) + 32 * (r : ℝ) - 47 * (δ : ℝ) - 80) /
        (16 * ((n : ℝ) - 1)) := by field_simp [hn1_pos.ne']; ring
  rw [hrew, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (δ : ℝ) - 3 by linarith) (show 0 ≤ (r : ℝ) by linarith)]
/-- Canonical left center vertex in block $2k - 1$ of `extremalNecklaceGraph δ k`. -/
def necklaceCenterVertex (δ k : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
  ⟨⟨2 * k - 1, by omega⟩, ⟨0, by rw [necklaceBlockSize_center_left hk heven]; exact zero_lt_one⟩⟩
/-- Definitional expansion of `necklaceCenterVertex`. -/
theorem necklaceCenterVertex_def (δ k : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    necklaceCenterVertex δ k hk heven = ⟨⟨2 * k - 1, by omega⟩,
      ⟨0, by rw [necklaceBlockSize_center_left hk heven]; exact zero_lt_one⟩⟩ := by rfl
/-- Canonical right center vertex in block $2k$ of `extremalNecklaceGraph δ k`. -/
def necklaceCenterNeighbor (δ k : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i) :=
  ⟨⟨2 * k, by omega⟩, ⟨0, by rw [necklaceBlockSize_center_right hk heven]; exact zero_lt_one⟩⟩
/-- Definitional expansion of `necklaceCenterNeighbor`. -/
theorem necklaceCenterNeighbor_def (δ k : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    necklaceCenterNeighbor δ k hk heven = ⟨⟨2 * k, by omega⟩,
      ⟨0, by rw [necklaceBlockSize_center_right hk heven]; exact zero_lt_one⟩⟩ := by rfl
/-- Concrete canonical twin-extended necklace graph $G^n_{\delta, k}$. -/
def twinExtendedNecklaceGraph (δ k t : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    SimpleGraph ((Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) ⊕ Fin t) :=
  falseTwinExtension (extremalNecklaceGraph δ k) (necklaceCenterNeighbor δ k hk heven) t
/-- Definitional expansion of `twinExtendedNecklaceGraph`. -/
theorem twinExtendedNecklaceGraph_def (δ k t : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    twinExtendedNecklaceGraph δ k t hk heven =
      falseTwinExtension (extremalNecklaceGraph δ k) (necklaceCenterNeighbor δ k hk heven) t := by
  rfl
/-- Computable decidability of adjacency in `twinExtendedNecklaceGraph`. -/
instance instDecidableRelTwinExtendedNecklaceGraphAdj (δ k t : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    DecidableRel (twinExtendedNecklaceGraph δ k t hk heven).Adj := by
  rw [twinExtendedNecklaceGraph_def]; infer_instance
/-- Complete invariant and sharpness summary for `twinExtendedNecklaceGraph δ k t hk heven`. -/
theorem twinExtendedNecklaceGraph_sharpness_summary {δ d k r n t : ℕ}
    (hδ : 3 ≤ δ) (hdmod : d % 8 = 7) (hk_eq : k = (d + 1) / 4) (hr_eq : r = 2 * k)
    (hn : 2 * k * δ + 2 ≤ n) (ht : t = n - (2 * k * δ + 2))
    (hk : 1 ≤ k) (heven : Even k) :
    let G := twinExtendedNecklaceGraph δ k t hk heven
    G.Connected ∧ G.CliqueFree 3 ∧
      Fintype.card ((Σ i : Fin (4 * k), Fin (necklaceBlockSize δ k i)) ⊕ Fin t) = n ∧
      G.minDegree = δ ∧ G.diam = d ∧ graphRadius G = r ∧
      proximity G =
        (((δ : ℝ) / 8) * ((d : ℝ) - 1) ^ 2 + (n : ℝ) + (d : ℝ) - (δ : ℝ) / 2 - 4) /
          ((n : ℝ) - 1) ∧
      proximity G =
        (((δ : ℝ) / 2) * (r : ℝ) ^ 2 - (δ : ℝ) * (r : ℝ) + (n : ℝ) - 5 + 2 * (r : ℝ)) /
          ((n : ℝ) - 1) ∧
      proximity G - ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ 11 / 4 ∧
      proximity G - ((δ : ℝ) / (2 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤
        10 := by
  obtain ⟨hk2, -, -⟩ := necklace_mod8_seven_props hdmod hk_eq
  let u := necklaceCenterVertex δ k hk heven
  let w := necklaceCenterNeighbor δ k hk heven
  have hmed := (isMedianVertex_extremalNecklaceGraph_iff hδ hk2 heven u).mpr
    (by dsimp only [u]; rw [necklaceCenterVertex_def]; exact Or.inl rfl)
  have hadj : (extremalNecklaceGraph δ k).Adj u w := by
    dsimp only [u, w]
    rw [extremalNecklaceGraph_def, seqSumBot_adj, necklaceCenterVertex_def,
      necklaceCenterNeighbor_def]
    exact Or.inl (by dsimp only; omega)
  obtain ⟨hconn, htri, hcard, hmin, hdiam, hrad, -, -⟩ :=
    falseTwinExtension_extremalNecklaceGraph_invariants hδ hdmod hk_eq hn ht hmed hadj
  intro G; dsimp only [G]; simp only [twinExtendedNecklaceGraph_def]
  exact ⟨hconn, htri, hcard, hmin, hdiam, hr_eq ▸ hrad,
    proximity_falseTwinExtension_extremalNecklaceGraph_diam hδ hdmod hk_eq hn ht hmed hadj,
    proximity_falseTwinExtension_extremalNecklaceGraph_radius hδ hdmod hk_eq hr_eq hn ht hmed hadj,
    proximity_falseTwinExtension_extremalNecklaceGraph_diam_sharpness hδ hdmod hk_eq hn ht hmed
      hadj,
    proximity_falseTwinExtension_extremalNecklaceGraph_radius_sharpness hδ hdmod hk_eq hr_eq hn ht
      hmed hadj⟩
end FalseTwinExtension

/-! ### 2. Modified Necklace Construction for Arbitrary Diameter $d \ge 5$ -/
section AnyDiamNecklace
/-- Block sizes of the modified $(d + 1)$-block sequential-sum necklace graph for arbitrary
diameter $d \ge 5$. -/
def anyDiamBlockSize (δ d : ℕ) (i : Fin (d + 1)) : ℕ :=
  if i.val = 0 ∨ i.val = d then 1
  else if i.val = 1 ∨ d - 3 ≤ i.val then δ
  else periodicNecklaceBlock δ i.val
/-- Definitional expansion of `anyDiamBlockSize`. -/
theorem anyDiamBlockSize_def (δ d : ℕ) (i : Fin (d + 1)) :
    anyDiamBlockSize δ d i = if i.val = 0 ∨ i.val = d then 1
      else if i.val = 1 ∨ d - 3 ≤ i.val then δ else periodicNecklaceBlock δ i.val := by rfl
/-- For $\delta \ge 3$, every block of `anyDiamBlockSize δ d` is nonempty. -/
theorem one_le_anyDiamBlockSize {δ d : ℕ} (hδ : 3 ≤ δ) (i : Fin (d + 1)) :
    1 ≤ anyDiamBlockSize δ d i := by
  rw [anyDiamBlockSize_def, periodicNecklaceBlock_def]; split_ifs <;> omega
private lemma anyDiamBlockSize_le_delta {δ d : ℕ} (hδ : 3 ≤ δ) (i : Fin (d + 1)) :
    anyDiamBlockSize δ d i ≤ δ := by
  rw [anyDiamBlockSize_def, periodicNecklaceBlock_def]; split_ifs <;> omega
/-- Modified $(d + 1)$-block sequential-sum base graph of diameter $d$ and minimum degree
$\delta$. -/
def anyDiamBaseGraph (δ d : ℕ) :
    SimpleGraph (Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) :=
  seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (anyDiamBlockSize δ d i)))
/-- Definitional expansion of `anyDiamBaseGraph`. -/
theorem anyDiamBaseGraph_def (δ d : ℕ) : anyDiamBaseGraph δ d =
    seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (anyDiamBlockSize δ d i))) := by rfl
/-- Computable decidability of adjacency in `anyDiamBaseGraph δ d`. -/
instance instDecidableRelAnyDiamBaseGraphAdj (δ d : ℕ) :
    DecidableRel (anyDiamBaseGraph δ d).Adj := by rw [anyDiamBaseGraph_def]; infer_instance
/-- Base order $n_0 = \sum_{i = 0}^d b_i$ of `anyDiamBaseGraph δ d`. -/
def anyDiamBaseOrder (δ d : ℕ) : ℕ := ∑ i : Fin (d + 1), anyDiamBlockSize δ d i
/-- Definitional expansion of `anyDiamBaseOrder`. -/
theorem anyDiamBaseOrder_def (δ d : ℕ) :
    anyDiamBaseOrder δ d = ∑ i : Fin (d + 1), anyDiamBlockSize δ d i := by rfl
/-- The vertex cardinality of `anyDiamBaseGraph δ d` equals `anyDiamBaseOrder δ d`. -/
theorem card_anyDiamBaseGraph_verts (δ d : ℕ) :
    Fintype.card (Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) = anyDiamBaseOrder δ d := by
  rw [Fintype.card_sigma, anyDiamBaseOrder_def]; simp
private lemma anyDiamBaseOrder_eq_sum_periodic {δ d : ℕ} (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    anyDiamBaseOrder δ d =
      (∑ m ∈ Finset.range (d - 3), periodicNecklaceBlock δ m) + 3 * δ + 2 := by
  let f : ℕ → ℕ := fun m ↦ if m = 0 ∨ m = d then 1
    else if m = 1 ∨ d - 3 ≤ m then δ else periodicNecklaceBlock δ m
  rw [anyDiamBaseOrder_def, show (∑ i : Fin (d + 1), anyDiamBlockSize δ d i) =
      ∑ i : Fin (d + 1), f i.val from Finset.sum_congr rfl fun i _ ↦ rfl,
    Fin.sum_univ_eq_sum_range f (d + 1), show d + 1 = (d - 3) + 4 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hprefix : ∑ m ∈ Finset.range (d - 3), f m =
      (∑ m ∈ Finset.range (d - 3), periodicNecklaceBlock δ m) + 1 := by
    have hcongr : ∑ m ∈ Finset.range (d - 3), f m =
        ∑ m ∈ Finset.range (d - 3), (periodicNecklaceBlock δ m + if m = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have := Finset.mem_range.mp hm; dsimp only [f]; rw [periodicNecklaceBlock_def]
        split_ifs <;> omega
    rw [hcongr, Finset.sum_add_distrib]; congr 1
    simp [Finset.mem_range, show 1 < d - 3 by omega]
  have hf0 : f (d - 3) = δ := by
    simp only [f, show d - 3 ≠ 0 by omega, show d - 3 ≠ d by omega, le_refl, or_true, or_self,
      ↓reduceIte]
  have hf1 : f (d - 3 + 1) = δ := by
    simp only [f, show d - 3 + 1 ≠ 0 by omega, show d - 3 + 1 ≠ d by omega,
      show d - 3 ≤ d - 3 + 1 by omega, or_true, or_self, ↓reduceIte]
  have hf2 : f (d - 3 + 1 + 1) = δ := by
    simp only [f, show d - 3 + 1 + 1 ≠ 0 by omega, show d - 3 + 1 + 1 ≠ d by omega,
      show d - 3 ≤ d - 3 + 1 + 1 by omega, or_true, or_self, ↓reduceIte]
  have hf3 : f (d - 3 + 1 + 1 + 1) = 1 := by
    simp only [f, show d - 3 + 1 + 1 + 1 = d by omega, or_true, ↓reduceIte]
  rw [hprefix, hf0, hf1, hf2, hf3]; omega
/-- Tight two-sided linear bounds $\delta d + 2\delta + 6 \le 2 n_0 \le \delta d + 4\delta + 4$ on
`anyDiamBaseOrder δ d` ($\delta \ge 3$, $d \ge 5$). -/
theorem anyDiamBaseOrder_bounds {δ d : ℕ} (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    δ * d + 2 * δ + 6 ≤ 2 * anyDiamBaseOrder δ d ∧
      2 * anyDiamBaseOrder δ d ≤ δ * d + 4 * δ + 4 := by
  rw [anyDiamBaseOrder_eq_sum_periodic hδ hd]
  let L := d - 3; let q := L / 4
  have hdiv : L = 4 * q + L % 4 := (Nat.div_add_mod L 4).symm
  have hq_sum := sum_periodicNecklaceBlock δ (by omega) q
  have h0 : periodicNecklaceBlock δ (4 * q) = 1 := by rw [periodicNecklaceBlock_def]; simp
  have h1 : periodicNecklaceBlock δ (4 * q + 1) = δ - 1 := by
    rw [periodicNecklaceBlock_def]; split_ifs <;> omega
  have h2 : periodicNecklaceBlock δ (4 * q + 2) = δ - 1 := by
    rw [periodicNecklaceBlock_def]; split_ifs <;> omega
  have hper_bnd : δ * L + 2 ≤ 2 * (∑ m ∈ Finset.range L, periodicNecklaceBlock δ m) + δ ∧
      2 * (∑ m ∈ Finset.range L, periodicNecklaceBlock δ m) ≤ δ * L + δ := by
    rcases (show L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 by omega) with r0 | r1 | r2 | r3
    · rw [show L = 4 * q by omega, hq_sum]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [show L = 4 * q + 1 by omega, Finset.sum_range_succ, hq_sum, h0]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [show L = 4 * q + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hq_sum, h0, h1]
      exact ⟨by zify [show 1 ≤ δ by omega]; nlinarith, by zify [show 1 ≤ δ by omega]; nlinarith⟩
    · rw [show L = 4 * q + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, hq_sum, h0, h1, h2]
      exact ⟨by zify [show 1 ≤ δ by omega]; nlinarith, by zify [show 1 ≤ δ by omega]; nlinarith⟩
  have hdL : δ * d = δ * L + 3 * δ := by dsimp only [L]; zify [show 3 ≤ d by omega]; ring
  dsimp only [L] at hper_bnd hdL; omega
private lemma anyDiamBaseGraph_zero_degree {δ d : ℕ} (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    (anyDiamBaseGraph δ d).degree ⟨⟨0, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩ = δ := by
  change (seqSumGraph fun i ↦ (⊥ : SimpleGraph (Fin (anyDiamBlockSize δ d i)))).degree _ = δ
  rw [seqSumBot_degree]; dsimp only
  split_ifs <;> try omega
  rw [zero_add, anyDiamBlockSize_def]
  simp only [show (1 : ℕ) ≠ 0 by omega, show 1 ≠ d by omega, true_or, or_self, ↓reduceIte]
private lemma periodicNecklaceBlock_add_two {δ : ℕ} (hδ : 1 ≤ δ) (m : ℕ) :
    periodicNecklaceBlock δ m + periodicNecklaceBlock δ (m + 2) = δ := by
  rw [periodicNecklaceBlock_def, periodicNecklaceBlock_def]
  rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h
  · simp [h, show (m + 2) % 4 = 2 by omega]; omega
  · simp [h, show (m + 2) % 4 = 3 by omega]; omega
  · simp [h, show (m + 2) % 4 = 0 by omega]; omega
  · simp [h, show (m + 2) % 4 = 1 by omega]; omega
private lemma periodicNecklaceBlock_le_anyDiamBlockSize {δ d : ℕ} (hδ : 3 ≤ δ)
    (i : Fin (d + 1)) (hi : i.val < d) :
    periodicNecklaceBlock δ i.val ≤ anyDiamBlockSize δ d i := by
  rw [anyDiamBlockSize_def, periodicNecklaceBlock_def]
  rcases eq_or_ne i.val 0 with h0 | h0
  · simp [h0]
  · simp only [h0, ne_of_lt hi, or_self, ↓reduceIte]; split_ifs <;> omega
/-- Structural and metric invariants of `anyDiamBaseGraph δ d` ($\delta \ge 3$, $d \ge 5$). -/
theorem anyDiamBaseGraph_invariants {δ d : ℕ} (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    (anyDiamBaseGraph δ d).Connected ∧ (anyDiamBaseGraph δ d).CliqueFree 3 ∧
      (anyDiamBaseGraph δ d).minDegree = δ ∧ (anyDiamBaseGraph δ d).diam = d := by
  have hconn : (anyDiamBaseGraph δ d).Connected := by
    rw [anyDiamBaseGraph_def]; exact seqSumBot_connected (by omega) (one_le_anyDiamBlockSize hδ)
  have htri : (anyDiamBaseGraph δ d).CliqueFree 3 := by
    rw [anyDiamBaseGraph_def]; exact seqSumBot_cliqueFree_three
  let v₀ : Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩
  have : Nonempty (Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) := ⟨v₀⟩
  have hmin : (anyDiamBaseGraph δ d).minDegree = δ := by
    refine le_antisymm (((anyDiamBaseGraph δ d).minDegree_le_degree v₀).trans_eq
      (anyDiamBaseGraph_zero_degree hδ hd))
      ((anyDiamBaseGraph δ d).le_minDegree_of_forall_le_degree δ fun ⟨i, u⟩ ↦ ?_)
    change δ ≤ (seqSumGraph fun j ↦ (⊥ : SimpleGraph (Fin (anyDiamBlockSize δ d j)))).degree ⟨i, u⟩
    have hi_lt := i.isLt; rw [seqSumBot_degree]; dsimp only
    split_ifs with h0 hlast
    · rcases eq_or_lt_of_le (show i.val + 1 ≤ d by omega) with hpen | hint
      · rw [anyDiamBlockSize_def, anyDiamBlockSize_def]; dsimp only
        simp only [hpen, show i.val - 1 ≠ 0 by omega, show i.val - 1 ≠ d by omega,
          show d - 3 ≤ i.val - 1 by omega, or_true, or_self, ↓reduceIte]; omega
      · have hleft := periodicNecklaceBlock_le_anyDiamBlockSize hδ
          (⟨i.val - 1, by omega⟩ : Fin (d + 1)) (by dsimp only; omega)
        have hright := periodicNecklaceBlock_le_anyDiamBlockSize hδ ⟨i.val + 1, by omega⟩ hint
        have hsum := periodicNecklaceBlock_add_two (show 1 ≤ δ by omega) (i.val - 1)
        rw [show i.val - 1 + 2 = i.val + 1 by omega] at hsum
        dsimp only at hleft hright; omega
    · rw [add_zero, anyDiamBlockSize_def]; dsimp only
      have hi_eq : i.val = d := by omega
      simp only [hi_eq, show d - 1 ≠ 0 by omega, show d - 1 ≠ d by omega,
        show d - 3 ≤ d - 1 by omega, or_true, or_self, ↓reduceIte, le_refl]
    · rw [zero_add, anyDiamBlockSize_def]; dsimp only
      have hi_eq : i.val = 0 := by omega
      simp only [hi_eq, zero_add, show (1 : ℕ) ≠ 0 by omega, show 1 ≠ d by omega, true_or,
        or_self, ↓reduceIte, le_refl]
    · omega
  have hdiam : (anyDiamBaseGraph δ d).diam = d := by
    refine le_antisymm
      (ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.mpr fun x y ↦ ?_)) ?_
    · rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le, anyDiamBaseGraph_def,
        seqSumBot_dist (by omega) (one_le_anyDiamBlockSize hδ)]
      split_ifs <;> [omega; omega; (have := x.1.isLt; have := y.1.isLt; omega)]
    · let vEnd : Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i) :=
        ⟨⟨d, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩
      have hv : (anyDiamBaseGraph δ d).dist v₀ vEnd = d := by
        rw [anyDiamBaseGraph_def, seqSumBot_dist (by omega) (one_le_anyDiamBlockSize hδ)]
        have hfst : v₀.1 ≠ vEnd.1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [v₀, vEnd] at this; omega
        have hne : v₀ ≠ vEnd := fun h ↦ hfst (congrArg Sigma.fst h)
        simp only [hne, hfst, ↓reduceIte]; dsimp only [v₀, vEnd]; omega
      exact le_of_eq_of_le hv.symm ((anyDiamBaseGraph δ d).dist_le_diam hconn.ediam_ne_top)
  exact ⟨hconn, htri, hmin, hdiam⟩
private lemma sum_natAbs_quadruple_bound (c d : ℕ) (hc : c = d / 2) (hd : 5 ≤ d) :
    8 * (∑ p ∈ Finset.range (d / 4 + 1), Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3)) ≤
      d ^ 2 + 8 * d + 47 := by
  let A := (c + 2) / 4; let M := d / 4 + 1
  have hpref : ∀ a : ℕ, 4 * a ≤ c + 2 →
      (∑ p ∈ Finset.range a, (Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) : ℤ)) =
        (a : ℤ) * (2 * (c : ℤ) + 1 - 4 * (a : ℤ)) := fun a ha ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        show (Int.natAbs (2 * (c : ℤ) - 8 * (a : ℤ) - 3) : ℤ) =
          2 * (c : ℤ) - 8 * (a : ℤ) - 3 by omega]
      push_cast; ring
  have hsuff : ∀ b : ℕ,
      (∑ p ∈ Finset.range (A + b), (Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) : ℤ)) =
        (∑ p ∈ Finset.range A, (Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) : ℤ)) +
          (b : ℤ) * (8 * (A : ℤ) + 4 * (b : ℤ) - 1 - 2 * (c : ℤ)) := fun b ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      have hcA : c < 4 * A + 2 := by dsimp only [A]; omega
      rw [show A + (b + 1) = (A + b) + 1 by omega, Finset.sum_range_succ, ih,
        show (Int.natAbs (2 * (c : ℤ) - 8 * ((A + b : ℕ) : ℤ) - 3) : ℤ) =
          8 * ((A : ℤ) + (b : ℤ)) + 3 - 2 * (c : ℤ) by omega]
      push_cast; ring
  have hAM : A ≤ M := by dsimp only [A, M]; omega
  have htot : (∑ p ∈ Finset.range M, (Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) : ℤ)) =
      (A : ℤ) * (2 * (c : ℤ) + 1 - 4 * (A : ℤ)) +
        ((M : ℤ) - (A : ℤ)) * (4 * (M : ℤ) + 4 * (A : ℤ) - 1 - 2 * (c : ℤ)) := by
    have hs := hsuff (M - A)
    rw [show A + (M - A) = M by omega, hpref A (by dsimp only [A]; omega),
      Nat.cast_sub hAM] at hs
    linarith [hs, (by ring : ((M : ℤ) - (A : ℤ)) *
      (8 * (A : ℤ) + 4 * ((M : ℤ) - (A : ℤ)) - 1 - 2 * (c : ℤ)) =
      ((M : ℤ) - (A : ℤ)) * (4 * (M : ℤ) + 4 * (A : ℤ) - 1 - 2 * (c : ℤ)))]
  have hz : 8 * (∑ p ∈ Finset.range M, (Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) : ℤ)) ≤
      (d : ℤ) ^ 2 + 8 * (d : ℤ) + 47 := by
    rw [htot]
    have hid : 8 * ((A : ℤ) * (2 * (c : ℤ) + 1 - 4 * (A : ℤ)) +
          ((M : ℤ) - (A : ℤ)) * (4 * (M : ℤ) + 4 * (A : ℤ) - 1 - 2 * (c : ℤ))) =
        (4 * (M : ℤ)) ^ 2 + (4 * (M : ℤ) - 2 * (c : ℤ)) ^ 2 -
          4 * (4 * (A : ℤ) - (c : ℤ)) ^ 2 - 8 * (M : ℤ) + 16 * (A : ℤ) := by ring
    have hM_hi : 4 * (M : ℤ) ≤ (d : ℤ) + 4 := by exact_mod_cast (show 4 * M ≤ d + 4 by omega)
    have hM_lo : (d : ℤ) + 1 ≤ 4 * (M : ℤ) := by exact_mod_cast (show d + 1 ≤ 4 * M by omega)
    have hc_lo : (d : ℤ) - 1 ≤ 2 * (c : ℤ) := by omega
    have hc_hi : 2 * (c : ℤ) ≤ (d : ℤ) := by omega
    have hA_hi : 16 * (A : ℤ) ≤ 2 * (d : ℤ) + 8 := by
      exact_mod_cast (show 16 * A ≤ 2 * d + 8 by omega)
    have hdiff_sq : (4 * (M : ℤ) - 2 * (c : ℤ)) ^ 2 ≤ 25 := by nlinarith
    have hM_sq : (4 * (M : ℤ)) ^ 2 ≤ ((d : ℤ) + 4) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (4 * (A : ℤ) - (c : ℤ))]
  dsimp only [M] at hz; exact_mod_cast hz
private lemma anyDiamBaseGraph_center_transmission_le {δ d : ℕ} (hδ : 3 ≤ δ) (hd : 5 ≤ d)
    (u : Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) (hu : u.1.val = d / 2) :
    8 * (anyDiamBaseGraph δ d).transmission u ≤
      δ * d ^ 2 + 20 * δ * d + 63 * δ + 8 * d := by
  let c := d / 2
  have hc1 : 1 ≤ c := by dsimp only [c]; omega
  rw [anyDiamBaseGraph_def, seqSumBot_transmission (by omega) (one_le_anyDiamBlockSize hδ), hu]
  have hbc : anyDiamBlockSize δ d u.1 ≤ δ := anyDiamBlockSize_le_delta hδ u.1
  have hpt : ∀ i : Fin (d + 1), anyDiamBlockSize δ d i ≤
      periodicNecklaceBlock δ i.val + (if i.val = 1 then 1 else 0) +
        (if d - 3 ≤ i.val ∧ i.val < d then δ - 1 else 0) := fun i ↦ by
    rw [anyDiamBlockSize_def, periodicNecklaceBlock_def]; split_ifs <;> omega
  have hsum_le : ∑ i : Fin (d + 1), anyDiamBlockSize δ d i * Int.natAbs ((c : ℤ) - (i.val : ℤ)) ≤
      ∑ m ∈ Finset.range (d + 1),
        (periodicNecklaceBlock δ m + (if m = 1 then 1 else 0) +
          (if d - 3 ≤ m ∧ m < d then δ - 1 else 0)) * Int.natAbs ((c : ℤ) - (m : ℤ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦
      (periodicNecklaceBlock δ m + (if m = 1 then 1 else 0) +
        (if d - 3 ≤ m ∧ m < d then δ - 1 else 0)) * Int.natAbs ((c : ℤ) - (m : ℤ))) (d + 1)]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hpt i)
  simp_rw [Nat.add_mul] at hsum_le; rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  let M := d / 4 + 1
  have hper_quad : ∀ p : ℕ,
      ∑ m ∈ Finset.range (4 * p), periodicNecklaceBlock δ m * Int.natAbs ((c : ℤ) - (m : ℤ)) ≤
        (∑ q ∈ Finset.range p, if q = (c - 1) / 4 then 2 else 0) +
          δ * ∑ q ∈ Finset.range p, Int.natAbs (2 * (c : ℤ) - 8 * (q : ℤ) - 3) := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show 4 * (p + 1) = 4 * p + 4 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.mul_add]
      have h0 : periodicNecklaceBlock δ (4 * p) = 1 := by rw [periodicNecklaceBlock_def]; simp
      have h1 : periodicNecklaceBlock δ (4 * p + 1) = δ - 1 := by
        rw [periodicNecklaceBlock_def]; split_ifs <;> omega
      have h2 : periodicNecklaceBlock δ (4 * p + 2) = δ - 1 := by
        rw [periodicNecklaceBlock_def]; split_ifs <;> omega
      have h3 : periodicNecklaceBlock δ (4 * p + 3) = 1 := by
        rw [periodicNecklaceBlock_def]; split_ifs <;> omega
      rw [h0, h1, h2, h3]
      have hstep : 1 * Int.natAbs ((c : ℤ) - ((4 * p : ℕ) : ℤ)) +
            (δ - 1) * Int.natAbs ((c : ℤ) - ((4 * p + 1 : ℕ) : ℤ)) +
            (δ - 1) * Int.natAbs ((c : ℤ) - ((4 * p + 2 : ℕ) : ℤ)) +
            1 * Int.natAbs ((c : ℤ) - ((4 * p + 3 : ℕ) : ℤ)) ≤
          (if p = (c - 1) / 4 then 2 else 0) +
            δ * Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) := by
        rcases (show c ≤ 4 * p ∨ c = 4 * p + 1 ∨ c = 4 * p + 2 ∨ 4 * p + 3 ≤ c by omega) with
          hc0 | hc1' | hc2' | hc3
        · rw [show Int.natAbs ((c : ℤ) - ((4 * p : ℕ) : ℤ)) = 4 * p - c by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 1 : ℕ) : ℤ)) = 4 * p + 1 - c by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 2 : ℕ) : ℤ)) = 4 * p + 2 - c by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 3 : ℕ) : ℤ)) = 4 * p + 3 - c by push_cast; omega,
            show Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) = 8 * p + 3 - 2 * c by omega]
          have hmul : 1 * (4 * p - c) + (δ - 1) * (4 * p + 1 - c) +
              (δ - 1) * (4 * p + 2 - c) + 1 * (4 * p + 3 - c) = δ * (8 * p + 3 - 2 * c) := by
            zify [show 1 ≤ δ by omega, hc0, show c ≤ 4 * p + 1 by omega,
              show c ≤ 4 * p + 2 by omega, show c ≤ 4 * p + 3 by omega,
              show 2 * c ≤ 8 * p + 3 by omega]; ring
          rw [hmul]; omega
        · have hpq : p = (c - 1) / 4 := by omega
          rw [show Int.natAbs ((c : ℤ) - ((4 * p : ℕ) : ℤ)) = 1 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 1 : ℕ) : ℤ)) = 0 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 2 : ℕ) : ℤ)) = 1 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 3 : ℕ) : ℤ)) = 2 by push_cast; omega,
            show Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) = 1 by omega]
          simp only [hpq, ↓reduceIte]; omega
        · have hpq : p = (c - 1) / 4 := by omega
          rw [show Int.natAbs ((c : ℤ) - ((4 * p : ℕ) : ℤ)) = 2 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 1 : ℕ) : ℤ)) = 1 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 2 : ℕ) : ℤ)) = 0 by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 3 : ℕ) : ℤ)) = 1 by push_cast; omega,
            show Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) = 1 by omega]
          simp only [hpq, ↓reduceIte]; omega
        · rw [show Int.natAbs ((c : ℤ) - ((4 * p : ℕ) : ℤ)) = c - 4 * p by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 1 : ℕ) : ℤ)) = c - (4 * p + 1) by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 2 : ℕ) : ℤ)) = c - (4 * p + 2) by push_cast; omega,
            show Int.natAbs ((c : ℤ) - ((4 * p + 3 : ℕ) : ℤ)) = c - (4 * p + 3) by push_cast; omega,
            show Int.natAbs (2 * (c : ℤ) - 8 * (p : ℤ) - 3) = 2 * c - 8 * p - 3 by omega]
          have hmul : 1 * (c - 4 * p) + (δ - 1) * (c - (4 * p + 1)) +
              (δ - 1) * (c - (4 * p + 2)) + 1 * (c - (4 * p + 3)) = δ * (2 * c - 8 * p - 3) := by
            zify [show 1 ≤ δ by omega, hc3, show 4 * p + 2 ≤ c by omega,
              show 4 * p + 1 ≤ c by omega, show 4 * p ≤ c by omega,
              show 8 * p ≤ 2 * c by omega, show 3 ≤ 2 * c - 8 * p by omega]; ring
          rw [hmul]; omega
      linarith
  have hS1 : 8 * (∑ m ∈ Finset.range (d + 1),
      periodicNecklaceBlock δ m * Int.natAbs ((c : ℤ) - (m : ℤ))) ≤
      16 + δ * (d ^ 2 + 8 * d + 47) := by
    have hsub : Finset.range (d + 1) ⊆ Finset.range (4 * M) :=
      Finset.range_mono (by dsimp only [M]; omega)
    have h1 := (Finset.sum_le_sum_of_subset hsub).trans (hper_quad M)
    have hite : (∑ q ∈ Finset.range M, if q = (c - 1) / 4 then 2 else 0) ≤ 2 := by
      simp [Finset.sum_ite_eq']; split_ifs <;> omega
    have hquad := sum_natAbs_quadruple_bound c d rfl hd
    calc 8 * (∑ m ∈ Finset.range (d + 1),
          periodicNecklaceBlock δ m * Int.natAbs ((c : ℤ) - (m : ℤ)))
        ≤ 8 * ((∑ q ∈ Finset.range M, if q = (c - 1) / 4 then 2 else 0) +
            δ * ∑ q ∈ Finset.range M, Int.natAbs (2 * (c : ℤ) - 8 * (q : ℤ) - 3)) :=
          Nat.mul_le_mul_left 8 h1
      _ ≤ 16 + δ * (8 * ∑ q ∈ Finset.range M, Int.natAbs (2 * (c : ℤ) - 8 * (q : ℤ) - 3)) := by
          nlinarith
      _ ≤ 16 + δ * (d ^ 2 + 8 * d + 47) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left δ hquad) 16
  have hS2 : (∑ m ∈ Finset.range (d + 1),
      (if m = 1 then 1 else 0) * Int.natAbs ((c : ℤ) - (m : ℤ))) ≤ d := by
    have hcongr : ∑ m ∈ Finset.range (d + 1),
        (if m = 1 then 1 else 0) * Int.natAbs ((c : ℤ) - (m : ℤ)) =
        ∑ m ∈ Finset.range (d + 1), if m = 1 then Int.natAbs ((c : ℤ) - 1) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs with hm <;> simp [hm]
    rw [hcongr]; simp only [Finset.sum_ite_eq', Finset.mem_range]
    dsimp only [c]; split_ifs <;> omega
  have hS3 : 8 * (∑ m ∈ Finset.range (d + 1),
      (if d - 3 ≤ m ∧ m < d then δ - 1 else 0) * Int.natAbs ((c : ℤ) - (m : ℤ))) ≤
      12 * δ * d := by
    rw [show d + 1 = (d - 3) + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ m ∈ Finset.range (d - 3),
        (if d - 3 ≤ m ∧ m < d then δ - 1 else 0) * Int.natAbs ((c : ℤ) - (m : ℤ)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by have := Finset.mem_range.mp hm; split_ifs <;> omega
    rw [hzero, zero_add]; split_ifs <;> try omega
    have ha1 : Int.natAbs ((c : ℤ) - ((d - 3 : ℕ) : ℤ)) = d - 3 - c := by dsimp only [c]; omega
    have ha2 : Int.natAbs ((c : ℤ) - ((d - 3 + 1 : ℕ) : ℤ)) = d - 2 - c := by dsimp only [c]; omega
    have ha3 : Int.natAbs ((c : ℤ) - ((d - 3 + 1 + 1 : ℕ) : ℤ)) = d - 1 - c := by
      dsimp only [c]; omega
    rw [ha1, ha2, ha3, zero_mul, add_zero]
    have h2dc : 2 * (d - 2 - c) ≤ d := by dsimp only [c]; omega
    have hsum3 : (δ - 1) * (d - 3 - c) + (δ - 1) * (d - 2 - c) + (δ - 1) * (d - 1 - c) =
        3 * (δ - 1) * (d - 2 - c) := by
      zify [show 1 ≤ δ by omega, show 3 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ d by omega,
        show c ≤ d - 3 by dsimp only [c]; omega, show c ≤ d - 2 by dsimp only [c]; omega,
        show c ≤ d - 1 by dsimp only [c]; omega]; ring
    rw [hsum3]
    calc 8 * (3 * (δ - 1) * (d - 2 - c)) = 12 * (δ - 1) * (2 * (d - 2 - c)) := by ring
      _ ≤ 12 * δ * d := Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.sub_le δ 1)) h2dc
  have hbc_mul : 16 * (anyDiamBlockSize δ d u.1 - 1) + 16 ≤ 16 * δ := by omega
  dsimp only [c] at hsum_le hS1 hS2 hS3; nlinarith
/-- Canonical center vertex in block $\lfloor d / 2 \rfloor$ of `anyDiamBaseGraph δ d`. -/
def anyDiamCenterVertex (δ d : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i) :=
  ⟨⟨d / 2, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩
/-- Definitional expansion of `anyDiamCenterVertex`. -/
theorem anyDiamCenterVertex_def (δ d : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    anyDiamCenterVertex δ d hδ hd = ⟨⟨d / 2, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩ := by
  rfl
/-- Canonical neighbor in block $\lfloor d / 2 \rfloor + 1$ of `anyDiamCenterVertex δ d hδ hd`. -/
def anyDiamCenterNeighbor (δ d : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i) :=
  ⟨⟨d / 2 + 1, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩
/-- Definitional expansion of `anyDiamCenterNeighbor`. -/
theorem anyDiamCenterNeighbor_def (δ d : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    anyDiamCenterNeighbor δ d hδ hd =
      ⟨⟨d / 2 + 1, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩ := by rfl
/-- Twin-extended modified necklace graph of arbitrary diameter $d \ge 5$, minimum degree
$\delta \ge 3$, and order `anyDiamBaseOrder δ d + t`. -/
def anyDiamNecklaceGraph (δ d t : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    SimpleGraph ((Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) ⊕ Fin t) :=
  falseTwinExtension (anyDiamBaseGraph δ d) (anyDiamCenterNeighbor δ d hδ hd) t
/-- Definitional expansion of `anyDiamNecklaceGraph`. -/
theorem anyDiamNecklaceGraph_def (δ d t : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    anyDiamNecklaceGraph δ d t hδ hd =
      falseTwinExtension (anyDiamBaseGraph δ d) (anyDiamCenterNeighbor δ d hδ hd) t := by rfl
/-- Computable decidability of adjacency in `anyDiamNecklaceGraph`. -/
instance instDecidableRelAnyDiamNecklaceGraphAdj (δ d t : ℕ) (hδ : 3 ≤ δ) (hd : 5 ≤ d) :
    DecidableRel (anyDiamNecklaceGraph δ d t hδ hd).Adj := by
  rw [anyDiamNecklaceGraph_def]; infer_instance
/-- General-diameter sharpness construction: for every $\delta \ge 3$, every diameter $d \ge 5$,
and every order $n \ge \mathrm{anyDiamBaseOrder}\,\delta\,d$ (with
$t = n - \mathrm{anyDiamBaseOrder}\,\delta\,d$), `anyDiamNecklaceGraph δ d t hδ hd` is a connected
triangle-free graph of order $n$, minimum degree $\delta$, and diameter $d$ whose proximity differs
from $\frac{\delta(d - 4)(d - 1)}{8(n - 1)}$ by at most the universal constant $8$. -/
theorem anyDiamNecklaceGraph_sharpness {δ d n t : ℕ}
    (hδ : 3 ≤ δ) (hd : 5 ≤ d) (hn : anyDiamBaseOrder δ d ≤ n)
    (ht : t = n - anyDiamBaseOrder δ d) :
    let G := anyDiamNecklaceGraph δ d t hδ hd
    G.Connected ∧ G.CliqueFree 3 ∧
      Fintype.card ((Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) ⊕ Fin t) = n ∧
      G.minDegree = δ ∧ G.diam = d ∧
      ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ proximity G ∧
      proximity G - ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤ 8 := by
  obtain ⟨hconn0, htri0, hmin0, hdiam0⟩ := anyDiamBaseGraph_invariants hδ hd
  obtain ⟨hn0_lo, -⟩ := anyDiamBaseOrder_bounds hδ hd
  let u := anyDiamCenterVertex δ d hδ hd
  let w := anyDiamCenterNeighbor δ d hδ hd
  let v₀ : Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_anyDiamBlockSize hδ _⟩⟩
  have hadj : (anyDiamBaseGraph δ d).Adj u w := by
    dsimp only [u, w]
    rw [anyDiamBaseGraph_def, seqSumBot_adj, anyDiamCenterVertex_def, anyDiamCenterNeighbor_def]
    exact Or.inl rfl
  have hv₀_notAdj : ¬ (anyDiamBaseGraph δ d).Adj v₀ w := fun hvw ↦ by
    dsimp only [w] at hvw
    rw [anyDiamBaseGraph_def, seqSumBot_adj, anyDiamCenterNeighbor_def] at hvw
    dsimp only [v₀] at hvw; omega
  let G := anyDiamNecklaceGraph δ d t hδ hd
  have hconn : G.Connected := by
    dsimp only [G]; rw [anyDiamNecklaceGraph_def]; exact falseTwinExtension_connected t hconn0 hadj
  have htri : G.CliqueFree 3 := by
    dsimp only [G]; rw [anyDiamNecklaceGraph_def]
    exact falseTwinExtension_cliqueFree_three w t htri0
  have hcard : Fintype.card ((Σ i : Fin (d + 1), Fin (anyDiamBlockSize δ d i)) ⊕ Fin t) = n := by
    rw [Fintype.card_sum, card_anyDiamBaseGraph_verts, Fintype.card_fin, ht]; omega
  have hmin : G.minDegree = δ := by
    dsimp only [G]; simp only [anyDiamNecklaceGraph_def]
    exact falseTwinExtension_minDegree (anyDiamBaseGraph δ d) t hmin0
      (anyDiamBaseGraph_zero_degree hδ hd) hv₀_notAdj
  have hdiam : G.diam = d := by
    dsimp only [G]
    rw [anyDiamNecklaceGraph_def, falseTwinExtension_diam t hconn0 hadj (by omega), hdiam0]
  have hn8 : 8 ≤ n := by nlinarith
  have hlb := proximity_ge_of_cliqueFree_three_diam G hδ hn8 hconn htri hcard hmin hdiam
  have hprox_le : proximity G ≤ avgDist G (.inl u) := proximity_le_avgDist G (.inl u)
  have htr_u : G.transmission (.inl u) = (anyDiamBaseGraph δ d).transmission u + t := by
    change (falseTwinExtension (anyDiamBaseGraph δ d) w t).transmission (.inl u) = _
    exact transmission_falseTwinExtension_inl_median t hconn0 hadj
  have htr0_le := anyDiamBaseGraph_center_transmission_le hδ hd u
    (by dsimp only [u]; rw [anyDiamCenterVertex_def])
  have hub : proximity G - ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) ≤
      8 := by
    refine (sub_le_sub_right hprox_le _).trans ?_
    rw [avgDist_def, hcard, htr_u, ht, Nat.cast_add, Nat.cast_sub hn]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      linarith
    have hrew : (((anyDiamBaseGraph δ d).transmission u : ℝ) +
          ((n : ℝ) - (anyDiamBaseOrder δ d : ℝ))) / ((n : ℝ) - 1) -
        ((δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) / (8 * ((n : ℝ) - 1)) =
        (8 * ((anyDiamBaseGraph δ d).transmission u : ℝ) + 8 * (n : ℝ) -
          8 * (anyDiamBaseOrder δ d : ℝ) - (δ : ℝ) * ((d : ℝ) - 4) * ((d : ℝ) - 1)) /
          (8 * ((n : ℝ) - 1)) := by field_simp [hn1_pos.ne']; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    have htr0_r : 8 * ((anyDiamBaseGraph δ d).transmission u : ℝ) ≤
        (δ : ℝ) * (d : ℝ) ^ 2 + 20 * (δ : ℝ) * (d : ℝ) + 63 * (δ : ℝ) + 8 * (d : ℝ) := by
      exact_mod_cast htr0_le
    have hn0_lo_r : (δ : ℝ) * (d : ℝ) + 2 * (δ : ℝ) + 6 ≤ 2 * (anyDiamBaseOrder δ d : ℝ) := by
      exact_mod_cast hn0_lo
    have hn_r : (anyDiamBaseOrder δ d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hδ_r : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hd_r : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [mul_nonneg (show 0 ≤ (δ : ℝ) - 3 by linarith) (show 0 ≤ (d : ℝ) by linarith)]
  exact ⟨hconn, htri, hcard, hmin, hdiam, hlb, hub⟩
end AnyDiamNecklace

/-! ### 3. Joint Intended-Domain Non-Vacuity on `extremalNecklaceGraph 3 4` -/
section JointNonVacuity
/-- Explicit intended-domain joint non-vacuity witness: `extremalNecklaceGraph 3 4`
($n = 26 \ge 20$, $\delta = 3 < 26 / 4 - 1$, $\mathrm{diam} = 15$, $\mathrm{rad} = 8$)
simultaneously satisfies every hypothesis of all general, minimum-degree, and triangle-free bounds
formalized across the paper and instantiates their conclusions. -/
theorem extremalNecklaceGraph_three_four_joint_nonvacuity :
    let G := extremalNecklaceGraph 3 4
    G.Connected ∧ G.CliqueFree 3 ∧
      Fintype.card (Σ i : Fin (4 * 4), Fin (necklaceBlockSize 3 4 i)) = 26 ∧
      G.minDegree = 3 ∧ G.diam = 15 ∧ graphRadius G = 8 ∧
      remoteness G - proximity G ≤
        (if Odd 26 then ((26 : ℝ) - 1) / 4 else ((26 : ℝ) - 1) / 4 - 1 / (4 * (26 : ℝ) - 4)) ∧
      (G.diam : ℝ) - proximity G ≤
        (if Odd 26 then (3 * (26 : ℝ) - 5) / 4
         else (3 * (26 : ℝ) - 5) / 4 - 1 / (4 * (26 : ℝ) - 4)) ∧
      (graphRadius G : ℝ) - proximity G ≤
        (if Odd 26 then ((26 : ℝ) - 1) / 4 - 1 / ((26 : ℝ) - 1)
         else ((26 : ℝ) - 1) / 4 - 1 / (4 * (26 : ℝ) - 4)) ∧
      remoteness G - proximity G ≤ 3 * (26 : ℝ) / (4 * ((3 : ℝ) + 1)) + 3 ∧
      (G.diam : ℝ) - proximity G ≤
        9 / (4 * ((3 : ℝ) + 1)) * (26 : ℝ) + (3 / 4 : ℝ) * (3 : ℝ) ∧
      (graphRadius G : ℝ) - proximity G ≤
        3 / (4 * ((3 : ℝ) + 1)) * (26 : ℝ) + (8 * (3 : ℝ) + 5) / (4 * ((3 : ℝ) + 1)) ∧
      remoteness G - proximity G ≤ ((26 : ℝ) + 1) / (2 * (3 : ℝ)) + 4 ∧
      (G.diam : ℤ) ≤ 4 * ⌈((26 : ℝ) - (3 : ℝ) - 1) / (2 * (3 : ℝ))⌉ ∧
      ((3 : ℝ) * ((15 : ℝ) - 4) * ((15 : ℝ) - 1)) / (8 * ((26 : ℝ) - 1)) ≤ proximity G ∧
      (G.diam : ℝ) - proximity G ≤ (3 * ((26 : ℝ) - 1)) / (2 * (3 : ℝ)) + 5 / 2 ∧
      ((3 : ℝ) / (2 * ((26 : ℝ) - 1))) * ((8 : ℝ) ^ 2 - 7 * (8 : ℝ) + 47 / 8) ≤ proximity G ∧
      (graphRadius G : ℝ) - proximity G ≤ ((26 : ℝ) - 1) / (2 * (3 : ℝ)) + 11 / 2 := by
  let G := extremalNecklaceGraph 3 4
  have hδ3 : 3 ≤ 3 := le_rfl; have hδ2 : 2 ≤ 3 := (by decide); have hk2 : 2 ≤ 4 := (by decide)
  have hconn := extremalNecklaceGraph_connected hδ3 hk2
  have htri := extremalNecklaceGraph_cliqueFree_three 3 4
  have hcard := card_extremalNecklaceGraph_verts hδ3 hk2
  have hmin := extremalNecklaceGraph_minDegree hδ3 hk2
  have hdiam := extremalNecklaceGraph_diam hδ3 hk2
  have hrad := extremalNecklaceGraph_graphRadius hδ3 hk2
  exact ⟨hconn, htri, hcard, hmin, hdiam, hrad,
    remoteness_sub_proximity_le_aouchiche_hansen G (by decide) hconn hcard,
    diam_sub_proximity_le_aouchiche_hansen G (by decide) hconn hcard,
    radius_sub_proximity_le_aouchiche_hansen G (by decide) hconn hcard,
    remoteness_sub_proximity_le_dankelmann G hδ2 hconn hcard hmin,
    diam_sub_proximity_le_dankelmann G (by decide) hδ2 hconn hcard hmin,
    radius_sub_proximity_le_dankelmann G (by norm_num) hconn hcard hmin,
    remoteness_sub_proximity_le_of_cliqueFree_three G hδ3 (by decide) hconn htri hcard hmin,
    diam_le_of_cliqueFree_three G hconn htri hcard hmin hδ3,
    proximity_ge_of_cliqueFree_three_diam G hδ3 (by decide) hconn htri hcard hmin hdiam,
    diam_sub_proximity_le_of_cliqueFree_three G hδ3 (by decide) hconn htri hcard hmin,
    proximity_ge_of_cliqueFree_three_radius G hδ3 (by decide) (by decide) hconn htri hcard hmin
      hrad,
    radius_sub_proximity_le_of_cliqueFree_three G hδ3 (by decide) hconn htri hcard hmin⟩
end JointNonVacuity

end Papers.arxiv_2106_02500
