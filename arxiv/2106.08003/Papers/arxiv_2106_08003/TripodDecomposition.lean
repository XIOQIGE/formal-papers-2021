module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.HPartitionQueues
public import Papers.arxiv_2106_08003.TripodSubtree

import Mathlib.Tactic.FinCases

/-!
# Global Planar Tripod Decomposition and Properties `(P.6)`, `(P.8)`, `(P.11)`, `(P.12)`

This module bootstraps `exists_subtreeDecomp` from any finite `2`-connected Wagner-planar full
plane triangulation `(H, M)` to produce a complete `TripodDecomposition H root` over `stackGraph T`
with BFS layered width `≤ 3`, well-defined first-branch selector `firstBranch`, and Properties
`(P.6)`, `(P.8)`, `(P.11)`, `(P.12)` from Section 4.3 (`sec:planar-refine`) of Bekos, Gronemann,
and Raftopoulou, *On the Queue Number of Planar Graphs* (`arXiv:2106.08003`).

## Main definitions

* `Papers.arxiv_2106_08003.TripodDecomposition`: complete tripod-decomposition bundle over a
  `StackTree` carrying the `HPartition`, layered width `≤ 3`, branch assignment, `firstBranch`,
  and Properties `(P.6)`, `(P.8)`, `(P.11)`, `(P.12)`.

## Main results

* `Papers.arxiv_2106_08003.exists_tripodDecomposition`: existence of a `TripodDecomposition` for
  every finite `2`-connected Wagner-planar full plane triangulation.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

section GlobalDecomposition

/-- Complete tripod-decomposition data for a finite `2`-connected Wagner-planar full triangulation
`H` with BFS root `root`, exposing every property required by Section 5 (`lem:reduce_1`,
`lem:reduce_2`, `thm:main`). -/
structure TripodDecomposition {V : Type u} (H : SimpleGraph V) (root : V) where
  /-- The maximal plane `3`-tree `T` indexing the tripod bags. -/
  T : StackTree
  /-- The `H`-partition of `H` over `stackGraph T`. -/
  P : H.HPartition (stackGraph T)
  /-- Layered width `≤ 3` with respect to `bfsLayering H root`. -/
  width_three : HasLayeringWidth P (bfsLayering H root) 3
  /-- Outer level-`0` bags are singletons (`|A_x| = 1` for `x = Sum.inl s`). -/
  outer_singleton : ∀ (s : Fin 3) {u v : V}, P.part u = Sum.inl s → P.part v = Sum.inl s → u = v
  /-- Vertical-path branch index (`0, 1, 2`) within each tripod bag. -/
  branch : V → Fin 3
  /-- Within each `(bag, layer)`, `branch` is injective. -/
  branch_inj : ∀ {u v : V}, P.part u = P.part v → H.dist root u = H.dist root v →
    branch u = branch v → u = v
  /-- Property `(P.8)` (`prp:t_xing_edges`): no crossing inter-layer intra-bag edges. -/
  no_crossing : ∀ (x : StackVert T) (s t : Fin 3), s ≠ t →
    ∀ {u_s v_s u_t v_t : V},
      P.part u_s = x → branch u_s = s →
      P.part v_s = x → branch v_s = s →
      P.part u_t = x → branch u_t = t →
      P.part v_t = x → branch v_t = t →
      H.dist root v_s = H.dist root u_s + 1 →
      H.dist root u_t = H.dist root u_s →
      H.dist root v_t = H.dist root u_s + 1 →
      ¬ (H.Adj u_s v_t ∧ H.Adj u_t v_s)
  /-- Selected first vertical path of each tripod bag (`main.tex:536-549`). -/
  firstBranch : StackVert T → Fin 3
  /-- Property `(P.6)` (`prp:t_parent`): every next-level component `p` adjacent to bag `Sum.inr xu`
  misses at least one vertical path of `xu`. -/
  component_misses_branch : ∀ (xu : StackNode T) (p : FacePos T),
    p ∈ type3FacesAt T (stackLevel T (Sum.inr xu)) →
    memTriple (Sum.inr xu) (faceVerts T p) →
    ∃ b : Fin 3, ∀ (v w : V) (y : StackNode T),
      P.part w = Sum.inr xu → branch w = b → P.part v = Sum.inr y →
      nodeCompFace T y = p → ¬ H.Adj w v
  /-- Properties `(P.11)` and `(P.12)` (`prp:q2`, `prp:q3`, `main.tex:546-549`): for `role ∈ {0, 1}`
  (`Q_2` top or `Q_3` side), if two components `p₁ < p₂` at level `stackLevel T (Sum.inr xu)`
  both have `Sum.inr xu` in role `role` and together touch all three branches of `xu`, then no
  vertex in the later component `p₂` is adjacent in `H` to branch `firstBranch (Sum.inr xu)`. -/
  property_P11_P12 : ∀ (xu : StackNode T) (role : Fin 2) (p₁ p₂ : FacePos T),
    let j := stackLevel T (Sum.inr xu)
    p₁ ∈ type3FacesAt T j → p₂ ∈ type3FacesAt T j → type3FaceLt T j p₁ p₂ →
    Sum.inr xu = faceRoleVert T j p₁ (if role = 0 then 0 else 1) →
    Sum.inr xu = faceRoleVert T j p₂ (if role = 0 then 0 else 1) →
    (∀ b : Fin 3, ∃ (v w : V) (y : StackNode T),
      P.part w = Sum.inr xu ∧ branch w = b ∧ P.part v = Sum.inr y ∧
      (nodeCompFace T y = p₁ ∨ nodeCompFace T y = p₂) ∧ H.Adj w v) →
    ∀ (v w : V) (y : StackNode T),
      P.part w = Sum.inr xu → branch w = firstBranch (Sum.inr xu) →
      P.part v = Sum.inr y → nodeCompFace T y = p₂ → ¬ H.Adj w v

/-- Every `p ∈ type3FacesAt T (stackLevel T (Sum.inr xu))` with `Sum.inr xu = faceRoleVert` lifts
from a `q ∈ type3ChildFaces (subtreeAt (nodeCompFace T xu))` with matching top/mid role. -/
private lemma role_childFace_of_mem (T : StackTree) (xu : StackNode T) (role : Fin 2)
    {p : FacePos T} (hp : p ∈ type3FacesAt T (stackLevel T (Sum.inr xu)))
    (hrole : Sum.inr xu = faceRoleVert T (stackLevel T (Sum.inr xu)) p
      (if role = 0 then 0 else 1)) :
    let par := nodeCompFace T xu
    let u' := subNodeOfIn par xu (nodeCompFace_inSubFace T xu)
    ∃ (q : FacePos (subtreeAt par)), q ∈ type3ChildFaces (subtreeAt par) ∧
      p = liftPosAt par q ∧
      (if role = 0 then isTopChildFace T par u' q else isMidChildFace T par u' q) := by
  intro par u'
  have hge1 : 1 ≤ stackLevel T (Sum.inr xu) :=
    (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 xu trivial |>.2
  have hj_succ : stackLevel T (Sum.inr xu) = (stackLevel T (Sum.inr xu) - 1) + 1 := by omega
  have hp' : p ∈ type3FacesAt T ((stackLevel T (Sum.inr xu) - 1) + 1) := hj_succ ▸ hp
  simp only [type3FacesAt_succ, List.mem_flatMap, List.mem_map] at hp'
  obtain ⟨par', hpar'_m, q, hq_m, rfl⟩ := hp'
  rw [hj_succ, faceRoleVert_liftPosAt T hpar'_m hq_m] at hrole
  have hx_eq : xu = liftNodeAt par' ((type3Verts (subtreeAt par')).get _) := Sum.inr.inj hrole
  have hpar_eq : par = par' := by
    rw [show par = nodeCompFace T xu from rfl, hx_eq]
    exact nodeCompFace_eq_of_mem T hpar'_m (List.get_mem _ _)
  subst hpar_eq
  refine ⟨q, hq_m, rfl, ?_⟩
  have hu'_eq := liftNodeAt_injective par
    (hx_eq.symm.trans (liftNodeAt_subNodeOfIn par xu (nodeCompFace_inSubFace T xu)).symm)
  fin_cases role
  · dsimp only at hu'_eq ⊢; exact ⟨hq_m, hu'_eq⟩
  · dsimp only at hu'_eq ⊢; exact ⟨hq_m, hu'_eq⟩

/-- At most two `p ∈ type3FacesAt T j` have `Sum.inr xu` as their `topVertex` (role `0`) or
`midVertex` (role `1`). -/
private lemma at_most_two_role_faces (T : StackTree) (xu : StackNode T) (role : Fin 2) :
    ∃ p₁ p₂ : FacePos T, ∀ p : FacePos T,
      p ∈ type3FacesAt T (stackLevel T (Sum.inr xu)) →
      Sum.inr xu = faceRoleVert T (stackLevel T (Sum.inr xu)) p (if role = 0 then 0 else 1) →
      p = p₁ ∨ p = p₂ := by
  classical
  set par := nodeCompFace T xu
  let u' := subNodeOfIn par xu (nodeCompFace_inSubFace T xu)
  let iu := nodeCompIdx T xu
  have hget_iu : (type3Verts (subtreeAt par)).get iu = u' := type3Verts_get_nodeCompIdx T xu
  have hnd := nodup_type3Verts (subtreeAt par)
  have hget_inj : Function.Injective (type3Verts (subtreeAt par)).get := fun a b hab ↦ by
    have ha := List.Nodup.idxOf_getElem hnd a.val a.isLt
    have hb := List.Nodup.idxOf_getElem hnd b.val b.isLt
    exact Fin.ext (by rw [← ha, ← hb]; simpa using congrArg (type3Verts (subtreeAt par)).idxOf hab)
  by_cases hm : 3 ≤ (type3Verts (subtreeAt par)).length
  · let _ : Fintype (InnerTriangle (faceSupGraph T par hm)) := Fintype.ofFinite _
    let D := faceDrawing T par hm
    have hst := lemma_side_top (faceTriPoly T par hm) D iu
    let F_tri : Finset (InnerTriangle (faceSupGraph T par hm)) :=
      Finset.univ.filter fun t ↦ if role = 0 then D.topVertex t = iu else D.midVertex t = iu
    have hF_card : F_tri.card ≤ 2 := by
      fin_cases role
      · simpa [F_tri] using hst.1
      · simpa [F_tri] using hst.2
    let Q_fin : Finset (FacePos (subtreeAt par)) :=
      (type3ChildFaces (subtreeAt par)).toFinset.filter fun q ↦
        ∃ (hq : q ∈ type3ChildFaces (subtreeAt par)), innerTriOfChildFace T par q hq ∈ F_tri
    have hQ_card : Q_fin.card ≤ 2 := by
      let f : FacePos (subtreeAt par) → Option (InnerTriangle (faceSupGraph T par hm)) :=
        fun q ↦ if hq : q ∈ type3ChildFaces (subtreeAt par) then
          some (innerTriOfChildFace T par q hq) else none
      have hinj : Set.InjOn f (Q_fin : Set (FacePos (subtreeAt par))) := fun q₁ h1 q₂ h2 heq ↦ by
        have hm1 : q₁ ∈ type3ChildFaces (subtreeAt par) :=
          List.mem_toFinset.mp (Finset.mem_filter.mp h1).1
        have hm2 : q₂ ∈ type3ChildFaces (subtreeAt par) :=
          List.mem_toFinset.mp (Finset.mem_filter.mp h2).1
        simp only [f, hm1, hm2, ↓reduceDIte, Option.some.injEq] at heq
        exact innerTriOfChildFace_injective T par hm1 hm2 heq
      have hsub : Q_fin.image f ⊆ F_tri.image some := fun o ho ↦ by
        obtain ⟨q, hqm, rfl⟩ := Finset.mem_image.mp ho
        obtain ⟨hql, hq, ht⟩ := Finset.mem_filter.mp hqm
        have hqm' : q ∈ type3ChildFaces (subtreeAt par) := List.mem_toFinset.mp hql
        simp only [f, hqm', ↓reduceDIte]
        exact Finset.mem_image.mpr ⟨_, ht, rfl⟩
      calc Q_fin.card = (Q_fin.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (F_tri.image some).card := Finset.card_le_card hsub
        _ ≤ F_tri.card := Finset.card_image_le
        _ ≤ 2 := hF_card
    have hP_card : (Q_fin.image (liftPosAt par)).card ≤ 2 := Finset.card_image_le.trans hQ_card
    have hex2 : ∀ (S : Finset (FacePos T)), S.card ≤ 2 →
        ∃ a b : FacePos T, ∀ x ∈ S, x = a ∨ x = b := fun S hc ↦ by
      by_cases h0 : S = ∅
      · exact ⟨.here, .here, fun x hx ↦ (by simp [h0] at hx)⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        by_cases h1 : S.erase a = ∅
        · refine ⟨a, a, fun x hx ↦ Or.inl ?_⟩
          by_contra hne; have : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hx⟩; simp [h1] at this
        · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
          have hc' : (S.erase a).card ≤ 1 := by have := Finset.card_erase_of_mem ha; omega
          refine ⟨a, b, fun x hx ↦ ?_⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr (Finset.card_le_one.mp hc' x (Finset.mem_erase.mpr ⟨hxa, hx⟩) b hb)
    obtain ⟨p₁, p₂, hp12⟩ := hex2 (Q_fin.image (liftPosAt par)) hP_card
    refine ⟨p₁, p₂, fun p hpm hrole ↦ hp12 p ?_⟩
    obtain ⟨q, hqm, rfl, htm⟩ := role_childFace_of_mem T xu role hpm hrole
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hqm, hqm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
    fin_cases role
    · dsimp only at htm ⊢
      obtain ⟨_, ht⟩ := htm; exact hget_inj (ht.trans hget_iu.symm)
    · dsimp only at htm ⊢
      obtain ⟨_, ht⟩ := htm; exact hget_inj (ht.trans hget_iu.symm)
  · refine ⟨.here, .here, fun p hpm hrole ↦ ?_⟩
    obtain ⟨q, hqm, _, _⟩ := role_childFace_of_mem T xu role hpm hrole
    exact (hm (three_le_length_of_mem_type3ChildFaces T par hqm)).elim

/-- Construct the initial `RegionState` from a `2`-connected full plane triangulation `(H, M)`
with BFS spanning tree rooted at `d₀.fst`. -/
private noncomputable def initialRegionState {V : Type u} [Finite V] {H T_bfs : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    (d₀ : H.Dart) (hBFS : H.IsBFSTree T_bfs d₀.fst) : RegionState hBFS :=
  let d₁ := M.facePerm d₀
  let d₂ := (M.facePerm ^ 2) d₀
  have h1 : M.facePerm d₀ = d₁ := rfl
  have h2_f : M.facePerm d₁ = d₂ := by
    dsimp only [d₁, d₂]; rw [pow_two, Perm.mul_apply]
  have h3_f : M.facePerm d₂ = d₀ := by
    have := htri d₀; dsimp only [d₂]; rwa [pow_succ', Perm.mul_apply] at this
  have hd01 : d₀ ≠ d₁ := fun heq ↦ by
    have hs : d₀.snd = d₁.fst := (M.facePerm_fst d₀).symm
    rw [← heq] at hs; exact H.loopless.irrefl d₀.fst (hs ▸ d₀.adj)
  have hd12 : d₁ ≠ d₂ := fun heq ↦ by
    have hs : d₁.snd = d₂.fst := by rw [← h2_f]; exact (M.facePerm_fst d₁).symm
    rw [← heq] at hs; exact H.loopless.irrefl d₁.fst (hs ▸ d₁.adj)
  have hd20 : d₂ ≠ d₀ := fun heq ↦ by
    have hs : d₂.snd = d₀.fst := by rw [← h3_f]; exact (M.facePerm_fst d₂).symm
    rw [← heq] at hs; exact H.loopless.irrefl d₂.fst (hs ▸ d₂.adj)
  have hcyc : IsFaceCycle M d₀ [d₀, d₁, d₂] := by
    refine ⟨by simp, by simp [hd01, hd12, hd20.symm], ?_, ?_⟩
    · intro d; constructor
      · intro hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact M.sameFace_refl d
        · exact ⟨1, by simp [d₁]⟩
        · exact ⟨2, by simp [d₂]⟩
      · rintro ⟨k, rfl⟩
        have h3_one : M.facePerm ^ (3 : ℤ) = 1 := by
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
          exact Equiv.Perm.ext fun x ↦ htri x
        have hmod : (M.facePerm ^ k) d₀ = (M.facePerm ^ (k % 3 : ℤ)) d₀ := by
          have hk : k = 3 * (k / 3) + k % 3 := by omega
          conv_lhs => rw [hk, zpow_add, zpow_mul, h3_one, one_zpow, one_mul]
        rw [hmod]
        have hlt : (k % 3 : ℤ) = 0 ∨ (k % 3 : ℤ) = 1 ∨ (k % 3 : ℤ) = 2 := by omega
        rcases hlt with h | h | h <;> rw [h]
        · simp
        · simp [d₁]
        · simp [d₂]
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact h1
      · exact h2_f
      · simpa using h3_f
  have hon_iff : ∀ x : V, onOuter M d₀ x ↔ x = d₀.fst ∨ x = d₁.fst ∨ x = d₂.fst := fun x ↦ by
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hmem := (hcyc.2.2.1 d).mpr hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨d₀, (hcyc.2.2.1 d₀).mp (by simp), rfl⟩
      · exact ⟨d₁, (hcyc.2.2.1 d₁).mp (by simp), rfl⟩
      · exact ⟨d₂, (hcyc.2.2.1 d₂).mp (by simp), rfl⟩
  have hchain_sub : ∀ {x : V}, H.Adj d₀.fst x → ∀ z ∈ bfsChain hBFS x, z = x ∨ z = d₀.fst := by
    intro x hx z hz
    have hd1 : H.dist d₀.fst x = 1 := by
      have hpos : 0 < H.dist d₀.fst x := by
        by_contra h0
        have hEq : d₀.fst = x := (hBFS.connected d₀.fst x).dist_eq_zero_iff.mp (by omega)
        exact hx.ne hEq
      have hle : H.dist d₀.fst x ≤ 1 := H.dist_le hx.toWalk
      omega
    have hdz_le : H.dist d₀.fst z ≤ 1 := hd1 ▸ bfsChain_dist_le hBFS hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdz_le with h0 | h1'
    · exact Or.inr ((hBFS.connected d₀.fst z).dist_eq_zero_iff.mp h0).symm
    · exact Or.inl (bfsChain_dist_inj hBFS hz (self_mem_bfsChain hBFS x) (h1'.trans hd1.symm))
  { E :=
      { W := V
        finiteW := inferInstance
        G := H
        conn := h2
        M := M
        d_out := d₀
        L := [d₀, d₁, d₂]
        isFaceCycle := hcyc
        nearTri := fun d _ ↦ htri d
        φ := id
        φ_adj := fun _ _ h ↦ h
        dup_outer := fun _ _ hne h ↦ (hne h).elim
        adj_in := fun _ _ w hw ↦ ⟨w, rfl, hw⟩
        root_not_in := fun x hx heq ↦ hx ((hon_iff x).mpr (Or.inl heq))
        bfs_closed := fun x hx y hy hmem ↦ by
          rcases (hon_iff x).mp hx with rfl | rfl | rfl
          · have hd0 : H.dist d₀.fst y ≤ 0 := by simpa using bfsChain_dist_le hBFS hmem
            have heq : d₀.fst = y := (hBFS.connected d₀.fst y).dist_eq_zero_iff.mp (by omega)
            exact hy ((hon_iff y).mpr (Or.inl heq.symm))
          · have hadj1 : H.Adj d₀.fst d₁.fst := by
              have hs : d₀.snd = d₁.fst := (M.facePerm_fst d₀).symm
              exact hs ▸ d₀.adj
            rcases hchain_sub hadj1 y hmem with rfl | rfl
            · exact hy ((hon_iff _).mpr (Or.inr (Or.inl rfl)))
            · exact hy ((hon_iff _).mpr (Or.inl rfl))
          · have hadj2 : H.Adj d₀.fst d₂.fst := by
              have hs : d₂.snd = d₀.fst := by rw [← h3_f]; exact (M.facePerm_fst d₂).symm
              exact (hs ▸ d₂.adj).symm
            rcases hchain_sub hadj2 y hmem with rfl | rfl
            · exact hy ((hon_iff _).mpr (Or.inr (Or.inr rfl)))
            · exact hy ((hon_iff _).mpr (Or.inl rfl)) }
    φ_inj := Function.injective_id
    U := ![ [d₀.fst], [d₁.fst], [d₂.fst] ]
    outer_split := by simp }

/-- **Existence of a `TripodDecomposition`** for every finite `2`-connected Wagner-planar full
plane triangulation `(H, M)` with outer-face dart `d₀` (`root = d₀.fst`). -/
theorem exists_tripodDecomposition {V : Type u} [Finite V] {H : SimpleGraph V}
    (M : PlanarMap H) (h2 : H.IsVertexConnected 2) (hW : H.IsWagnerPlanar)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d) (d₀ : H.Dart) :
    Nonempty (TripodDecomposition H d₀.fst) := by
  classical
  obtain ⟨T_bfs, hBFS⟩ := exists_isBFSTree (h2.connected (by decide)) d₀.fst
  let R₀ : RegionState hBFS := initialRegionState M h2 htri d₀ hBFS
  obtain ⟨D⟩ := exists_subtreeDecomp hW (innerDartCount R₀.E.M R₀.E.d_out) R₀ le_rfl
  let d₁ := M.facePerm d₀
  let d₂ := (M.facePerm ^ 2) d₀
  have hU0 : R₀.U 0 = [d₀.fst] := rfl
  have hU1 : R₀.U 1 = [d₁.fst] := rfl
  have hU2 : R₀.U 2 = [d₂.fst] := rfl
  have hnd_out := R₀.outer_nodup
  have hne01 : d₀.fst ≠ d₁.fst := by
    have h := (List.nodup_append.mp (List.nodup_append.mp hnd_out).1).2.2
    exact h d₀.fst (by simp [hU0]) d₁.fst (by simp [hU1])
  have hne02 : d₀.fst ≠ d₂.fst := by
    have h := (List.nodup_append.mp hnd_out).2.2
    exact h d₀.fst (List.mem_append_left _ (by simp [hU0])) d₂.fst (by simp [hU2])
  have hne12 : d₁.fst ≠ d₂.fst := by
    have h := (List.nodup_append.mp hnd_out).2.2
    exact h d₁.fst (List.mem_append_right _ (by simp [hU1])) d₂.fst (by simp [hU2])
  have hnot_in : d₀.fst ∉ R₀.E.innerVerts ∧ d₁.fst ∉ R₀.E.innerVerts ∧ d₂.fst ∉ R₀.E.innerVerts :=
    ⟨R₀.not_mem_inner_of_mem_outer (by simp [hU0]),
     R₀.not_mem_inner_of_mem_outer (by simp [hU1]),
     R₀.not_mem_inner_of_mem_outer (by simp [hU2])⟩
  have hmem_or_in :
      ∀ v : V, v ∈ R₀.E.innerVerts ∨ v = d₀.fst ∨ v = d₁.fst ∨ v = d₂.fst := fun v ↦ by
    by_cases hv : onOuter R₀.E.M R₀.E.d_out v
    · have hm := (R₀.mem_outer_iff v).mp ⟨v, hv, rfl⟩
      simp only [hU0, hU1, hU2, List.mem_append, List.mem_singleton] at hm
      tauto
    · exact Or.inl ⟨v, hv, rfl⟩
  let partAll : V → StackVert D.T := fun v ↦
    if hv : v ∈ R₀.E.innerVerts then Sum.inr (D.part v hv)
    else if v = d₀.fst then Sum.inl 0
    else if v = d₁.fst then Sum.inl 1
    else Sum.inl 2
  let branchAll : V → Fin 3 := fun v ↦
    if hv : v ∈ R₀.E.innerVerts then D.branch v hv else 0
  have hpart_in : ∀ {v} (hv : v ∈ R₀.E.innerVerts), partAll v = Sum.inr (D.part v hv) :=
    fun hv ↦ dite_eq_left hv
  have hbranch_in : ∀ {v} (hv : v ∈ R₀.E.innerVerts), branchAll v = D.branch v hv :=
    fun hv ↦ dite_eq_left hv
  have hpart_out0 : partAll d₀.fst = Sum.inl 0 := by simp [partAll, hnot_in.1]
  have hpart_out1 : partAll d₁.fst = Sum.inl 1 := by simp [partAll, hnot_in.2.1, hne01.symm]
  have hpart_out2 : partAll d₂.fst = Sum.inl 2 := by
    simp [partAll, hnot_in.2.2, hne02.symm, hne12.symm]
  have hpart_eq_inr : ∀ {v : V} {x : StackNode D.T}, partAll v = Sum.inr x →
      ∃ hv : v ∈ R₀.E.innerVerts, D.part v hv = x := fun {v} {x} h ↦ by
    by_cases hv : v ∈ R₀.E.innerVerts
    · exact ⟨hv, Sum.inr.inj ((hpart_in hv).symm.trans h)⟩
    · simp only [partAll, hv, ↓reduceDIte] at h
      split_ifs at h
  have hpart_eq_inl :
      ∀ {v : V} {s : Fin 3}, partAll v = Sum.inl s → v ∈ R₀.U s := fun {v} {s} h ↦ by
    rcases hmem_or_in v with hv | rfl | rfl | rfl
    · rw [hpart_in hv] at h; cases h
    · rw [hpart_out0] at h; cases Sum.inl.inj h; simp [hU0]
    · rw [hpart_out1] at h; cases Sum.inl.inj h; simp [hU1]
    · rw [hpart_out2] at h; cases Sum.inl.inj h; simp [hU2]
  have htri_out := faceVerts_isTriangle D.T .here
  let P : H.HPartition (stackGraph D.T) :=
    { part := partAll
      adj_part := fun {u v} huv ↦ by
        rcases hmem_or_in u with hu | rfl | rfl | rfl <;>
          rcases hmem_or_in v with hv | rfl | rfl | rfl
        · rw [hpart_in hu, hpart_in hv]
          rcases D.adj_inner hu hv huv with h | h
          · exact Or.inl (congrArg Sum.inr h)
          · exact Or.inr h
        · rw [hpart_in hu, hpart_out0]; exact Or.inr (D.adj_outer hu 0 (by simp [hU0]) huv)
        · rw [hpart_in hu, hpart_out1]; exact Or.inr (D.adj_outer hu 1 (by simp [hU1]) huv)
        · rw [hpart_in hu, hpart_out2]; exact Or.inr (D.adj_outer hu 2 (by simp [hU2]) huv)
        · rw [hpart_out0, hpart_in hv]; exact Or.inr (D.adj_outer hv 0 (by simp [hU0]) huv.symm)
        · exact (H.loopless.irrefl _ huv).elim
        · rw [hpart_out0, hpart_out1]; exact Or.inr htri_out.1
        · rw [hpart_out0, hpart_out2]; exact Or.inr htri_out.2.2.symm
        · rw [hpart_out1, hpart_in hv]; exact Or.inr (D.adj_outer hv 1 (by simp [hU1]) huv.symm)
        · rw [hpart_out1, hpart_out0]; exact Or.inr htri_out.1.symm
        · exact (H.loopless.irrefl _ huv).elim
        · rw [hpart_out1, hpart_out2]; exact Or.inr htri_out.2.1
        · rw [hpart_out2, hpart_in hv]; exact Or.inr (D.adj_outer hv 2 (by simp [hU2]) huv.symm)
        · rw [hpart_out2, hpart_out0]; exact Or.inr htri_out.2.2
        · rw [hpart_out2, hpart_out1]; exact Or.inr htri_out.2.1.symm
        · exact (H.loopless.irrefl _ huv).elim }
  have houter_sing : ∀ (s : Fin 3) {u v : V}, P.part u = Sum.inl s → P.part v = Sum.inl s →
      u = v := fun s {u v} hu hv ↦ by
    have h1 := hpart_eq_inl hu; have h2 := hpart_eq_inl hv
    fin_cases s
    · change u ∈ [d₀.fst] at h1; change v ∈ [d₀.fst] at h2
      simp only [List.mem_singleton] at h1 h2; exact h1.trans h2.symm
    · change u ∈ [d₁.fst] at h1; change v ∈ [d₁.fst] at h2
      simp only [List.mem_singleton] at h1 h2; exact h1.trans h2.symm
    · change u ∈ [d₂.fst] at h1; change v ∈ [d₂.fst] at h2
      simp only [List.mem_singleton] at h1 h2; exact h1.trans h2.symm
  have hbranch_inj : ∀ {u v : V}, P.part u = P.part v → H.dist d₀.fst u = H.dist d₀.fst v →
      branchAll u = branchAll v → u = v := fun {u v} hp hd hb ↦ by
    cases hpu : P.part u with
    | inl s => exact houter_sing s hpu (hp.symm.trans hpu)
    | inr x =>
      obtain ⟨hu, hdu⟩ := hpart_eq_inr hpu
      obtain ⟨hv, hdv⟩ := hpart_eq_inr (hp.symm.trans hpu)
      rw [hbranch_in hu, hbranch_in hv] at hb
      exact D.dist_inj hu hv (hdu.trans hdv.symm) hb hd
  have hwidth3 : HasLayeringWidth P (bfsLayering H d₀.fst) 3 :=
    (hasLayeringWidth_bfsLayering_iff P d₀.fst 3).mpr fun x d ↦ by
      have hfin : (P.bagLayerSet d₀.fst x d).Finite := Set.toFinite _
      refine ⟨hfin, ?_⟩
      let S : Finset V := hfin.toFinset
      have hS : (S : Set V) = P.bagLayerSet d₀.fst x d := Set.Finite.coe_toFinset hfin
      rw [← hS, Set.ncard_coe_finset]
      have hinj : Set.InjOn branchAll (S : Set V) := fun u hu v hv hb ↦ by
        rw [hS] at hu hv
        exact hbranch_inj (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm) hb
      calc S.card = (S.image branchAll).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by decide
  let touchesComp (xu : StackNode D.T) (p : FacePos D.T) (b : Fin 3) : Prop :=
    ∃ (v w : V) (y : StackNode D.T),
      P.part w = Sum.inr xu ∧ branchAll w = b ∧ P.part v = Sum.inr y ∧
      nodeCompFace D.T y = p ∧ H.Adj w v
  have hcomp_sector_some : ∀ (xu : StackNode D.T) {p : FacePos D.T},
      p ∈ type3FacesAt D.T (stackLevel D.T (Sum.inr xu)) →
      memTriple (Sum.inr xu) (faceVerts D.T p) →
      ∃ s bits, sectorKeyAtNode xu p = some (s, bits) := fun xu {p} _ hmem ↦ by
    have h1 := (sectorKeyAtNode_isSome_iff_mem (t := D.T) Sum.inr (Sum.inl 0) (Sum.inl 1)
      (Sum.inl 2) Sum.inr_injective (by simp) (by simp) (by simp)
      (fun _ ↦ ⟨by simp, by simp, by simp⟩) xu p).mpr hmem
    obtain ⟨⟨s, bits⟩, hk⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨s, bits, hk⟩
  have hcomp_supp : ∀ (xu : StackNode D.T) {p : FacePos D.T} {s : Fin 3} {bits : List Bool},
      sectorKeyAtNode xu p = some (s, bits) →
      ∀ b, touchesComp xu p b → b = s ∨ b = s + 1 := fun xu {p} {s} {bits} hk b ht ↦ by
    obtain ⟨v, w, y, hpw, hbw, hpv, hpy, hadj⟩ := ht
    obtain ⟨hw, hdw⟩ := hpart_eq_inr hpw
    obtain ⟨hv, hdv⟩ := hpart_eq_inr hpv
    have hin : inSubFace p (D.part v hv) := hdv.symm ▸ hpy ▸ nodeCompFace_inSubFace D.T y
    rw [← hbw, hbranch_in hw]
    exact D.inner_sector_supp xu p s bits hk hv hw hin hdw hadj.symm
  have hcomp_mono : ∀ (xu : StackNode D.T) (q₁ q₂ : FacePos (subtreeAt (nodeCompFace D.T xu)))
      {s : Fin 3} {b₁ b₂ : List Bool},
      let par := nodeCompFace D.T xu
      let u' := subNodeOfIn par xu (nodeCompFace_inSubFace D.T xu)
      q₁ ∈ type3ChildFaces (subtreeAt par) → q₂ ∈ type3ChildFaces (subtreeAt par) →
      sectorKeyAtNode u' q₁ = some (s, b₁) → sectorKeyAtNode u' q₂ = some (s, b₂) →
      bitsLt b₁ b₂ →
      ¬ (touchesComp xu (liftPosAt par q₁) (s + 1) ∧ touchesComp xu (liftPosAt par q₂) s) := by
    intro xu q₁ q₂ s b₁ b₂ par u' hq1 hq2 hk1 hk2 hlt ⟨ht1, ht2⟩
    have hdiv := type3ChildFaces_sectorKey_bitsDivergeLt (subtreeAt par) u' s hq1 hq2 hk1 hk2 hlt
    have hlift_u : liftNodeAt par u' = xu := liftNodeAt_subNodeOfIn par xu _
    have hk1' : sectorKeyAtNode xu (liftPosAt par q₁) = some (s, b₁) := by
      rw [← hlift_u, sectorKeyAtNode_liftAt]; exact hk1
    have hk2' : sectorKeyAtNode xu (liftPosAt par q₂) = some (s, b₂) := by
      rw [← hlift_u, sectorKeyAtNode_liftAt]; exact hk2
    obtain ⟨v₁, w₁, y₁, hpw1, hbw1, hpv1, hpy1, hadj1⟩ := ht1
    obtain ⟨v₂, w₂, y₂, hpw2, hbw2, hpv2, hpy2, hadj2⟩ := ht2
    obtain ⟨hv1, hdv1⟩ := hpart_eq_inr hpv1; obtain ⟨hv2, hdv2⟩ := hpart_eq_inr hpv2
    obtain ⟨hw1, hdw1⟩ := hpart_eq_inr hpw1; obtain ⟨hw2, hdw2⟩ := hpart_eq_inr hpw2
    have hin1 : inSubFace (liftPosAt par q₁) (D.part v₁ hv1) :=
      hdv1.symm ▸ hpy1 ▸ nodeCompFace_inSubFace D.T y₁
    have hin2 : inSubFace (liftPosAt par q₂) (D.part v₂ hv2) :=
      hdv2.symm ▸ hpy2 ▸ nodeCompFace_inSubFace D.T y₂
    rw [hbranch_in hw1] at hbw1; rw [hbranch_in hw2] at hbw2
    exact D.inner_sector_mono xu hk1' hk2' hdiv hv1 hv2 hw1 hw2 hin1 hin2 hdw1 hdw2
      hadj1.symm hadj2.symm ⟨hbw1, hbw2⟩
  let HasFullTwoComp (xu : StackNode D.T) (role : Fin 2) : Prop :=
    let j := stackLevel D.T (Sum.inr xu)
    ∃ p₁ p₂ : FacePos D.T, p₁ ∈ type3FacesAt D.T j ∧ p₂ ∈ type3FacesAt D.T j ∧
      type3FaceLt D.T j p₁ p₂ ∧
      Sum.inr xu = faceRoleVert D.T j p₁ (if role = 0 then 0 else 1) ∧
      Sum.inr xu = faceRoleVert D.T j p₂ (if role = 0 then 0 else 1) ∧
      ∀ b : Fin 3, touchesComp xu p₁ b ∨ touchesComp xu p₂ b
  have hmut_excl : ∀ (xu : StackNode D.T), ¬ (HasFullTwoComp xu 0 ∧ HasFullTwoComp xu 1) := by
    rintro xu ⟨⟨pt1, pt2, hpt1, hpt2, hlt_t, hrt1, hrt2, hcov_t⟩,
      ⟨pm1, pm2, hpm1, hpm2, hlt_m, hrm1, hrm2, hcov_m⟩⟩
    set par := nodeCompFace D.T xu
    let u' := subNodeOfIn par xu (nodeCompFace_inSubFace D.T xu)
    have hu'_m : u' ∈ type3Verts (subtreeAt par) := nodeCompFace_mem_verts D.T xu
    obtain ⟨qt1, hqt1, rfl, ht1_top⟩ := role_childFace_of_mem D.T xu 0 hpt1 hrt1
    obtain ⟨qt2, hqt2, rfl, ht2_top⟩ := role_childFace_of_mem D.T xu 0 hpt2 hrt2
    obtain ⟨qm1, hqm1, rfl, hm1_mid⟩ := role_childFace_of_mem D.T xu 1 hpm1 hrm1
    obtain ⟨qm2, hqm2, rfl, hm2_mid⟩ := role_childFace_of_mem D.T xu 1 hpm2 hrm2
    simp only [↓reduceIte] at ht1_top ht2_top
    simp only [Fin.reduceEq, ↓reduceIte] at hm1_mid hm2_mid
    have hlift_u : liftNodeAt par u' = xu := liftNodeAt_subNodeOfIn par xu _
    have hget_k : ∀ {q : FacePos (subtreeAt par)},
        liftPosAt par q ∈ type3FacesAt D.T (stackLevel D.T (Sum.inr xu)) →
        memTriple (Sum.inr xu) (faceVerts D.T (liftPosAt par q)) →
        ∃ k, sectorKeyAtNode u' q = some k := fun {q} hqm hmem ↦ by
      obtain ⟨s, bits, hk⟩ := hcomp_sector_some xu hqm hmem
      rw [← hlift_u, sectorKeyAtNode_liftAt] at hk; exact ⟨(s, bits), hk⟩
    have hmem_of_role : ∀ {p : FacePos D.T} {r : Fin 3},
        p ∈ type3FacesAt D.T (stackLevel D.T (Sum.inr xu)) →
        Sum.inr xu = faceRoleVert D.T (stackLevel D.T (Sum.inr xu)) p r →
        memTriple (Sum.inr xu) (faceVerts D.T p) := fun hpm hr ↦
      (memTriple_faceVerts_iff_faceRoleVert D.T hpm _).mpr ⟨_, hr⟩
    obtain ⟨kt1, hkt1⟩ := hget_k hpt1 (hmem_of_role hpt1 hrt1)
    obtain ⟨kt2, hkt2⟩ := hget_k hpt2 (hmem_of_role hpt2 hrt2)
    obtain ⟨km1, hkm1⟩ := hget_k hpm1 (hmem_of_role hpm1 hrm1)
    obtain ⟨km2, hkm2⟩ := hget_k hpm2 (hmem_of_role hpm2 hrm2)
    obtain ⟨shift, hdisj_tm, hconv_tm⟩ := sectorKey_top_side_separation D.T par u' hu'_m
    let B_rel : (Fin 3 × List Bool) → Fin 3 → Prop := fun k b ↦
      ∃ q ∈ type3ChildFaces (subtreeAt par),
        sectorKeyAtNode u' q = some k ∧ touchesComp xu (liftPosAt par q) b
    have hB_supp : ∀ k b, B_rel k b → b = k.1 ∨ b = k.1 + 1 := fun ⟨s, bits⟩ b ⟨q, _, hkq, ht⟩ ↦ by
      have hk' : sectorKeyAtNode xu (liftPosAt par q) = some (s, bits) := by
        rw [← hlift_u, sectorKeyAtNode_liftAt]; exact hkq
      exact hcomp_supp xu hk' b ht
    have hB_mono : ∀ s b₁ b₂, bitsLt b₁ b₂ → ¬ (B_rel (s, b₁) (s + 1) ∧ B_rel (s, b₂) s) :=
      fun s b₁ b₂ hblt ⟨⟨q₁, hq1, hk1, ht1⟩, ⟨q₂, hq2, hk2, ht2⟩⟩ ↦
        hcomp_mono xu q₁ q₂ hq1 hq2 hk1 hk2 hblt ⟨ht1, ht2⟩
    have hneq_t : kt1 ≠ kt2 := fun heq ↦ by
      have hqeq : qt1 = qt2 := sectorKeyAtNode_injective u' hkt1 (heq ▸ hkt2)
      subst hqeq; exact type3FaceLt_irrefl D.T _ _ hlt_t
    have hneq_m : km1 ≠ km2 := fun heq ↦ by
      have hqeq : qm1 = qm2 := sectorKeyAtNode_injective u' hkm1 (heq ▸ hkm2)
      subst hqeq; exact type3FaceLt_irrefl D.T _ _ hlt_m
    have hdisj_k : ∀ {qt qm : FacePos (subtreeAt par)} {kt km},
        isTopChildFace D.T par u' qt → isMidChildFace D.T par u' qm →
        sectorKeyAtNode u' qt = some kt → sectorKeyAtNode u' qm = some km → kt ≠ km :=
      fun ht hm hkt hkm heq ↦
        hdisj_tm _ ht ((sectorKeyAtNode_injective u' hkt (heq ▸ hkm)) ▸ hm)
    have horder2 : ∀ {a b : Fin 3 × List Bool}, a ≠ b →
        ∃ lo hi, (lo = a ∧ hi = b ∨ lo = b ∧ hi = a) ∧
          sectorKeyLt (shiftSector shift lo) (shiftSector shift hi) := fun {a b} hab ↦ by
      rcases sectorKeyLt_trichotomy (shiftSector shift a) (shiftSector shift b) with h | heq | h
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact (hab (shiftSector_injective shift heq)).elim
      · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, h⟩
    obtain ⟨t_lo, t_hi, ht_sw, ht_lt⟩ := horder2 hneq_t
    obtain ⟨m_lo, m_hi, hm_sw, hm_lt⟩ := horder2 hneq_m
    have hsep_aux : ∀ {qm km}, qm ∈ type3ChildFaces (subtreeAt par) →
        isMidChildFace D.T par u' qm → sectorKeyAtNode u' qm = some km →
        ¬ (sectorKeyLt (shiftSector shift t_lo) (shiftSector shift km) ∧
           sectorKeyLt (shiftSector shift km) (shiftSector shift t_hi)) := by
      intro qm km hqm hmid hkm ⟨h1, h2⟩
      rcases ht_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hconv_tm qt1 qm qt2 t_lo km t_hi hqt1 hqm hqt2 hkt1 hkm hkt2 h1 h2
          ht1_top ht2_top hmid
      · exact hconv_tm qt2 qm qt1 t_lo km t_hi hqt2 hqm hqt1 hkt2 hkm hkt1 h1 h2
          ht2_top ht1_top hmid
    have hsep1 : ¬ (sectorKeyLt (shiftSector shift t_lo) (shiftSector shift m_lo) ∧
        sectorKeyLt (shiftSector shift m_lo) (shiftSector shift t_hi)) := by
      rcases hm_sw with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hsep_aux hqm1 hm1_mid hkm1
      · exact hsep_aux hqm2 hm2_mid hkm2
    have hsep2 : ¬ (sectorKeyLt (shiftSector shift t_lo) (shiftSector shift m_hi) ∧
        sectorKeyLt (shiftSector shift m_hi) (shiftSector shift t_hi)) := by
      rcases hm_sw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hsep_aux hqm2 hm2_mid hkm2
      · exact hsep_aux hqm1 hm1_mid hkm1
    have hdisj4 : t_lo ≠ m_lo ∧ t_lo ≠ m_hi ∧ t_hi ≠ m_lo ∧ t_hi ≠ m_hi := by
      rcases ht_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hdisj_k ht1_top hm1_mid hkt1 hkm1, hdisj_k ht1_top hm2_mid hkt1 hkm2,
          hdisj_k ht2_top hm1_mid hkt2 hkm1, hdisj_k ht2_top hm2_mid hkt2 hkm2⟩
      · exact ⟨hdisj_k ht1_top hm2_mid hkt1 hkm2, hdisj_k ht1_top hm1_mid hkt1 hkm1,
          hdisj_k ht2_top hm2_mid hkt2 hkm2, hdisj_k ht2_top hm1_mid hkt2 hkm1⟩
      · exact ⟨hdisj_k ht2_top hm1_mid hkt2 hkm1, hdisj_k ht2_top hm2_mid hkt2 hkm2,
          hdisj_k ht1_top hm1_mid hkt1 hkm1, hdisj_k ht1_top hm2_mid hkt1 hkm2⟩
      · exact ⟨hdisj_k ht2_top hm2_mid hkt2 hkm2, hdisj_k ht2_top hm1_mid hkt2 hkm1,
          hdisj_k ht1_top hm2_mid hkt1 hkm2, hdisj_k ht1_top hm1_mid hkt1 hkm1⟩
    have hB_t : ∀ b : Fin 3, B_rel t_lo b ∨ B_rel t_hi b := fun b ↦ by
      rcases ht_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcov_t b with h | h
        · exact Or.inl ⟨qt1, hqt1, hkt1, h⟩
        · exact Or.inr ⟨qt2, hqt2, hkt2, h⟩
      · rcases hcov_t b with h | h
        · exact Or.inr ⟨qt1, hqt1, hkt1, h⟩
        · exact Or.inl ⟨qt2, hqt2, hkt2, h⟩
    have hB_m : ∀ b : Fin 3, B_rel m_lo b ∨ B_rel m_hi b := fun b ↦ by
      rcases hm_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcov_m b with h | h
        · exact Or.inl ⟨qm1, hqm1, hkm1, h⟩
        · exact Or.inr ⟨qm2, hqm2, hkm2, h⟩
      · rcases hcov_m b with h | h
        · exact Or.inr ⟨qm1, hqm1, hkm1, h⟩
        · exact Or.inl ⟨qm2, hqm2, hkm2, h⟩
    exact no_simultaneous_full_branch_cover shift B_rel hB_supp hB_mono hdisj4
      ht_lt hm_lt hsep1 hsep2 hB_t hB_m
  let missBranchOf (xu : StackNode D.T) (p : FacePos D.T) : Fin 3 :=
    match sectorKeyAtNode xu p with
    | some (s, _) => s + 2
    | none => 0
  have hmiss_spec : ∀ (xu : StackNode D.T) {p : FacePos D.T},
      p ∈ type3FacesAt D.T (stackLevel D.T (Sum.inr xu)) →
      memTriple (Sum.inr xu) (faceVerts D.T p) →
      ¬ touchesComp xu p (missBranchOf xu p) := fun xu {p} hpm hmem ht ↦ by
    obtain ⟨s, bits, hk⟩ := hcomp_sector_some xu hpm hmem
    have hmb : missBranchOf xu p = s + 2 := by simp [missBranchOf, hk]
    rw [hmb] at ht
    have hs := hcomp_supp xu hk (s + 2) ht
    revert hs; fin_cases s <;> decide
  have huniq_pair : ∀ (xu : StackNode D.T) (role : Fin 2)
      {p₁ p₂ p₁' p₂' : FacePos D.T},
      let j := stackLevel D.T (Sum.inr xu)
      p₁ ∈ type3FacesAt D.T j → p₂ ∈ type3FacesAt D.T j → type3FaceLt D.T j p₁ p₂ →
      Sum.inr xu = faceRoleVert D.T j p₁ (if role = 0 then 0 else 1) →
      Sum.inr xu = faceRoleVert D.T j p₂ (if role = 0 then 0 else 1) →
      p₁' ∈ type3FacesAt D.T j → p₂' ∈ type3FacesAt D.T j → type3FaceLt D.T j p₁' p₂' →
      Sum.inr xu = faceRoleVert D.T j p₁' (if role = 0 then 0 else 1) →
      Sum.inr xu = faceRoleVert D.T j p₂' (if role = 0 then 0 else 1) →
      p₂ = p₂' := by
    intro xu role p₁ p₂ p₁' p₂' j hp1 hp2 hlt hr1 hr2 hp1' hp2' hlt' hr1' hr2'
    obtain ⟨a, b, hab⟩ := at_most_two_role_faces D.T xu role
    have h1 := hab p₁ hp1 hr1; have h2 := hab p₂ hp2 hr2
    have h1' := hab p₁' hp1' hr1'; have h2' := hab p₂' hp2' hr2'
    have hne12 : p₁ ≠ p₂ := fun h ↦ type3FaceLt_irrefl D.T j p₂ (h ▸ hlt)
    have hne12' : p₁' ≠ p₂' := fun h ↦ type3FaceLt_irrefl D.T j p₂' (h ▸ hlt')
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      rcases h1' with h1e | h1e <;> rcases h2' with h2e | h2e
    all_goals try exact (hne12 rfl).elim
    all_goals try exact (hne12' (h1e.trans h2e.symm)).elim
    all_goals try exact h2e.symm
    all_goals subst h1e; subst h2e
    · exact (type3FaceLt_irrefl D.T j _ (type3FaceLt_trans D.T hlt hlt')).elim
    · exact (type3FaceLt_irrefl D.T j _ (type3FaceLt_trans D.T hlt hlt')).elim
  let firstBranch : StackVert D.T → Fin 3 := fun x ↦
    match x with
    | Sum.inl _ => 0
    | Sum.inr xu =>
      if h0 : HasFullTwoComp xu 0 then missBranchOf xu (Classical.choose (Classical.choose_spec h0))
      else if h1 : HasFullTwoComp xu 1 then
        missBranchOf xu (Classical.choose (Classical.choose_spec h1))
      else 0
  refine ⟨{
    T := D.T
    P := P
    width_three := hwidth3
    outer_singleton := houter_sing
    branch := branchAll
    branch_inj := hbranch_inj
    no_crossing := fun x s t hst {u_s v_s u_t v_t} hpus hbus hpvs hbvs hput hbut hpvt hbvt
        hd1 hd2 hd3 ↦ by
      cases x with
      | inl i =>
        have heq := houter_sing i hpus hput
        rw [heq] at hbus; exact fun _ ↦ hst (hbus.symm.trans hbut)
      | inr xu =>
        obtain ⟨hus, hdus⟩ := hpart_eq_inr hpus; obtain ⟨hvs, hdvs⟩ := hpart_eq_inr hpvs
        obtain ⟨hut, hdut⟩ := hpart_eq_inr hput; obtain ⟨hvt, hdvt⟩ := hpart_eq_inr hpvt
        rw [hbranch_in hus] at hbus; rw [hbranch_in hvs] at hbvs
        rw [hbranch_in hut] at hbut; rw [hbranch_in hvt] at hbvt
        exact D.no_crossing xu s t hst hus hvs hut hvt hdus hbus hdvs hbvs hdut hbut hdvt hbvt
          hd1 hd2 hd3
    firstBranch := firstBranch
    component_misses_branch := fun xu p hpm hmem ↦
      ⟨missBranchOf xu p, fun v w y hpw hbw hpv hpy hadj ↦
        hmiss_spec xu hpm hmem ⟨v, w, y, hpw, hbw, hpv, hpy, hadj⟩⟩
    property_P11_P12 := fun xu role p₁ p₂ hpm1 hpm2 hlt hr1 hr2 hcov v w y hpw hbw hpv hpy hadj ↦ by
      have hfull : HasFullTwoComp xu role :=
        ⟨p₁, p₂, hpm1, hpm2, hlt, hr1, hr2, fun b ↦ by
          obtain ⟨v', w', y', h1, h2, h3, h4 | h4, h5⟩ := hcov b
          · exact Or.inl ⟨v', w', y', h1, h2, h3, h4, h5⟩
          · exact Or.inr ⟨v', w', y', h1, h2, h3, h4, h5⟩⟩
      have hfb_eq : firstBranch (Sum.inr xu) = missBranchOf xu p₂ := by
        fin_cases role
        · change HasFullTwoComp xu 0 at hfull
          change Sum.inr xu = faceRoleVert D.T _ p₁ (if (0 : Fin 2) = 0 then 0 else 1) at hr1
          change Sum.inr xu = faceRoleVert D.T _ p₂ (if (0 : Fin 2) = 0 then 0 else 1) at hr2
          dsimp only [firstBranch]
          rw [dite_eq_left hfull]
          have hsp := Classical.choose_spec (Classical.choose_spec hfull)
          have heq := huniq_pair xu 0 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
            hpm1 hpm2 hlt hr1 hr2
          rw [heq]
        · change HasFullTwoComp xu 1 at hfull
          change Sum.inr xu = faceRoleVert D.T _ p₁ (if (1 : Fin 2) = 0 then 0 else 1) at hr1
          change Sum.inr xu = faceRoleVert D.T _ p₂ (if (1 : Fin 2) = 0 then 0 else 1) at hr2
          dsimp only [firstBranch]
          have hn0 : ¬ HasFullTwoComp xu 0 := fun h0 ↦ hmut_excl xu ⟨h0, hfull⟩
          rw [dite_eq_right hn0, dite_eq_left hfull]
          have hsp := Classical.choose_spec (Classical.choose_spec hfull)
          have heq := huniq_pair xu 1 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
            hpm1 hpm2 hlt hr1 hr2
          rw [heq]
      rw [hfb_eq] at hbw
      have hmem2 : memTriple (Sum.inr xu) (faceVerts D.T p₂) :=
        (memTriple_faceVerts_iff_faceRoleVert D.T hpm2 _).mpr ⟨_, hr2⟩
      exact hmiss_spec xu hpm2 hmem2 ⟨v, w, y, hpw, hbw, hpv, hpy, hadj⟩
  }⟩

end GlobalDecomposition

end Papers.arxiv_2106_08003
