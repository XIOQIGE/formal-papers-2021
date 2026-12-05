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

public import Papers.arxiv_2106_08003.TripodExtract

import Mathlib.Tactic.FinCases

/-!
# Region States and the Unified 1- or 2-Arc Tripod Decomposition Step

This module defines the recursive region invariant `RegionState` and single-step output
`TripodStepResult` for the planar tripod decomposition in Section 4.3 (`sec:planar-refine`) of
Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs* (`arXiv:2106.08003`),
together with cyclic rotation equivariance and the unified step covering regions with `1` or `2`
nonempty boundary arcs.

## Main definitions

* `Papers.arxiv_2106_08003.RegionState`: an injectively embedded `2`-connected near-triangulation
  whose outer cycle is partitioned into `3` contiguous (possibly empty) vertex arcs
  `U : Fin 3 → List V`.
* `Papers.arxiv_2106_08003.TripodStepResult`: single recursive tripod decomposition step returning
  up to `3` pairwise-disjoint vertical BFS paths, boundary split indices, and up to `3` child
  `RegionState`s.

## Main results

* `Papers.arxiv_2106_08003.RegionState.rotateLeft`,
  `Papers.arxiv_2106_08003.TripodStepResult.unrotateLeft`: cyclic equivariance of `RegionState`
  and `TripodStepResult`.
* `Papers.arxiv_2106_08003.tripodStep_twoArc`: unified decomposition step when `R.U 2 = []`
  (covering both `1`-arc and `2`-arc regions).
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-- Recursive invariant of a `2`-connected near-triangulation region inside an ambient planar
triangulation `H` with BFS spanning tree `T_bfs` rooted at `root`: an injectively embedded
near-triangulation `E` whose outer-face vertex cycle is partitioned into `3` contiguous arcs
`U 0, U 1, U 2`. -/
structure RegionState {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    (hBFS : H.IsBFSTree T_bfs root) where
  /-- The underlying `2`-connected near-triangulation embedded into `H`. -/
  E : EmbedMap hBFS
  /-- `E.φ` is globally injective on `E.W`. -/
  φ_inj : Function.Injective E.φ
  /-- The `3` contiguous boundary-vertex arcs along the outer cycle. -/
  U : Fin 3 → List V
  /-- Exact outer-cycle vertex partition `E.L.map (E.φ ∘ ·.fst) = U 0 ++ U 1 ++ U 2`. -/
  outer_split : E.L.map (fun d ↦ E.φ d.fst) = U 0 ++ U 1 ++ U 2

namespace RegionState

variable {V : Type u} {H T_bfs : SimpleGraph V} {root : V} {hBFS : H.IsBFSTree T_bfs root}

/-- `root` never lies in the strictly interior vertex set of a `RegionState`. -/
theorem root_mem_compl_inner (R : RegionState hBFS) : root ∈ (R.E.innerVerts)ᶜ :=
  fun ⟨z, hz, hr⟩ ↦ R.E.root_not_in z hz hr

/-- The concatenated boundary vertex list `U 0 ++ U 1 ++ U 2` is `Nodup`. -/
theorem outer_nodup (R : RegionState hBFS) : (R.U 0 ++ R.U 1 ++ R.U 2).Nodup := by
  let _ : Finite R.E.W := R.E.finiteW
  rw [← R.outer_split]
  have h1 := R.E.isFaceCycle.fst_nodup R.E.conn
  have heq : R.E.L.map (fun d ↦ R.E.φ d.fst) = (R.E.L.map (·.fst)).map R.E.φ := by
    rw [List.map_map]; rfl
  rw [heq]
  exact h1.map R.φ_inj

/-- Every outer vertex belongs to `U 0 ++ U 1 ++ U 2` and conversely. -/
theorem mem_outer_iff (R : RegionState hBFS) (v : V) :
    (∃ x : R.E.W, onOuter R.E.M R.E.d_out x ∧ R.E.φ x = v) ↔
      v ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
  rw [← R.outer_split, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ((R.E.onOuter_iff_mem_L_fst x).mp hx)
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d.fst, (R.E.onOuter_iff_mem_L_fst d.fst).mpr (List.mem_map_of_mem hd), rfl⟩

/-- No boundary vertex in `U 0 ++ U 1 ++ U 2` lies in `R.E.innerVerts`. -/
theorem not_mem_inner_of_mem_outer (R : RegionState hBFS) {v : V}
    (hv : v ∈ R.U 0 ++ R.U 1 ++ R.U 2) : v ∉ R.E.innerVerts := by
  obtain ⟨x, hx_out, rfl⟩ := (R.mem_outer_iff v).mpr hv
  rintro ⟨y, hy_in, hy_eq⟩
  exact hy_in ((R.φ_inj hy_eq) ▸ hx_out)

/-- Every ambient `H`-edge incident to `v ∈ R.E.innerVerts` has its other endpoint in
`R.E.innerVerts ∪ (U 0 ++ U 1 ++ U 2)`. -/
theorem adj_mem_inner_or_outer (R : RegionState hBFS) {v w : V}
    (hv : v ∈ R.E.innerVerts) (hvw : H.Adj v w) :
    w ∈ R.E.innerVerts ∨ w ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
  obtain ⟨x, hx_in, rfl⟩ := hv
  obtain ⟨y, rfl, _⟩ := R.E.adj_in x hx_in w hvw
  by_cases hy : onOuter R.E.M R.E.d_out y
  · exact Or.inr ((R.mem_outer_iff _).mp ⟨y, hy, rfl⟩)
  · exact Or.inl ⟨y, hy, rfl⟩

/-- Cyclically rotate `(U 0, U 1, U 2)` left to `(U 1, U 2, U 0)`. -/
@[expose] def rotateLeft (R : RegionState hBFS) : RegionState hBFS :=
  let n0 := (R.U 0).length
  let D0 := R.E.L.take n0
  let D12 := R.E.L.drop n0
  have hsplit : R.E.L = D0 ++ D12 := (List.take_append_drop n0 R.E.L).symm
  have hrot : IsFaceCycle R.E.M R.E.d_out (D12 ++ D0) :=
    IsFaceCycle.rotate (hsplit ▸ R.E.isFaceCycle)
  { E := R.E.withCycle (R.E.M.sameFace_refl R.E.d_out) hrot
    φ_inj := R.φ_inj
    U := fun s ↦ R.U (s + 1)
    outer_split := by
      change (D12 ++ D0).map (fun d ↦ R.E.φ d.fst) = R.U 1 ++ R.U 2 ++ R.U 0
      have hmap := R.outer_split
      have htake : D0.map (fun d ↦ R.E.φ d.fst) = R.U 0 := by
        dsimp only [D0]
        rw [List.map_take, hmap, List.append_assoc, List.take_left]
      have hdrop : D12.map (fun d ↦ R.E.φ d.fst) = R.U 1 ++ R.U 2 := by
        dsimp only [D12]
        rw [List.map_drop, hmap, List.append_assoc, List.drop_left]
      rw [List.map_append, hdrop, htake] }

@[simp]
theorem rotateLeft_innerVerts (R : RegionState hBFS) :
    R.rotateLeft.E.innerVerts = R.E.innerVerts := rfl

@[simp]
theorem rotateLeft_dartCount (R : RegionState hBFS) :
    innerDartCount R.rotateLeft.E.M R.rotateLeft.E.d_out = innerDartCount R.E.M R.E.d_out := rfl

/-- Boundary arc assignment of `R.rotateLeft`. -/
theorem rotateLeft_U (R : RegionState hBFS) (s : Fin 3) : R.rotateLeft.U s = R.U (s + 1) := rfl

/-- Build a `RegionState` from a `PullbackRegion` equipped with `child_spec` and an outer-cycle
rotation splitting `R.L.map (·.fst.1)` into `U 0 ++ U 1 ++ U 2`. -/
@[expose] def ofPullbackRegion {outerVerts : List V} (R : PullbackRegion H outerVerts)
    (hroot : ∀ v : V, (∃ x : R.S, ¬ onOuter R.M R.d_out x ∧ x.1 = v) → v ≠ root)
    (hbfs : ∀ x : R.S, onOuter R.M R.d_out x →
      ∀ v : V, (∃ y : R.S, ¬ onOuter R.M R.d_out y ∧ y.1 = v) → v ∉ bfsChain hBFS x.1)
    (hadj : ∀ v : V, (∃ x : R.S, ¬ onOuter R.M R.d_out x ∧ x.1 = v) →
      ∀ w : V, H.Adj v w → ∃ (hv : v ∈ R.S) (hw : w ∈ R.S), R.G.Adj ⟨v, hv⟩ ⟨w, hw⟩)
    (k : ℕ) (U : Fin 3 → List V)
    (hU : (outerVerts.drop k ++ outerVerts.take k) = U 0 ++ U 1 ++ U 2)
    [Finite V] : RegionState hBFS :=
  let L_rot := R.L.drop k ++ R.L.take k
  have hcyc : IsFaceCycle R.M R.d_out L_rot :=
    IsFaceCycle.rotate (by simpa [List.take_append_drop] using R.isFaceCycle)
  { E :=
      { W := R.S
        finiteW := inferInstance
        G := R.G
        conn := R.conn
        M := R.M
        d_out := R.d_out
        L := L_rot
        isFaceCycle := hcyc
        nearTri := R.nearTri
        φ := Subtype.val
        φ_adj := fun _ _ h ↦ R.hle h
        dup_outer := fun _ _ hne hφ ↦ (hne (Subtype.ext hφ)).elim
        adj_in := fun x hx w hw ↦ by
          obtain ⟨_, hwS, hadj'⟩ := hadj x.1 ⟨x, hx, rfl⟩ w hw
          exact ⟨⟨w, hwS⟩, rfl, hadj'⟩
        root_not_in := fun x hx ↦ hroot x.1 ⟨x, hx, rfl⟩
        bfs_closed := fun x hx y hy ↦ hbfs x hx y.1 ⟨y, hy, rfl⟩ }
    φ_inj := Subtype.val_injective
    U := U
    outer_split := by
      change (R.L.drop k ++ R.L.take k).map (fun d ↦ d.fst.1) = U 0 ++ U 1 ++ U 2
      rw [List.map_append, List.map_drop, List.map_take, R.outer_fst]
      exact hU }

end RegionState

/-! ### Helper: Converting `ArcExtractResult` into an `Option (RegionState hBFS)` -/

namespace ArcExtractResult

variable {V : Type u} {H T_bfs : SimpleGraph V} {root : V} {hBFS : H.IsBFSTree T_bfs root}
variable {E : EmbedMap hBFS} {Arc Rest : List E.G.Dart} {e_back : E.G.Dart}

/-- Interior vertex set of the extracted child region (`∅` when `res.child = none`). -/
@[expose] def childInnerVerts (res : ArcExtractResult E Arc Rest e_back) : Set V :=
  match res.child with
  | none => ∅
  | some R_c => { v : V | ∃ x : R_c.S, ¬ onOuter R_c.M R_c.d_out x ∧ x.1 = v }

theorem childInnerVerts_disjoint_rem (res : ArcExtractResult E Arc Rest e_back) :
    Disjoint res.childInnerVerts res.rem.innerVerts := by
  have hsp := res.child_spec
  cases hc : res.child with
  | none => simp [childInnerVerts, hc]
  | some R_c =>
    simp only [childInnerVerts, hc] at hsp ⊢
    exact hsp.2.1

theorem childInnerVerts_union_rem (res : ArcExtractResult E Arc Rest e_back) :
    res.childInnerVerts ∪ res.rem.innerVerts = E.innerVerts := by
  have hsp := res.child_spec
  cases hc : res.child with
  | none =>
    simp only [childInnerVerts, hc, Set.empty_union] at hsp ⊢
    exact hsp
  | some R_c =>
    simp only [childInnerVerts, hc] at hsp ⊢
    exact hsp.2.2.1

/-- Convert `res.child` into an `Option (RegionState hBFS)` with rotation `k` and arcs `U`. -/
def toChildRegion [Finite V] (res : ArcExtractResult E Arc Rest e_back)
    (k : ℕ) (U : Fin 3 → List V)
    (hU : (E.φ e_back.fst :: Arc.map (fun d ↦ E.φ d.fst)).drop k ++
          (E.φ e_back.fst :: Arc.map (fun d ↦ E.φ d.fst)).take k = U 0 ++ U 1 ++ U 2) :
    Option (RegionState hBFS) :=
  match res.child, res.child_spec with
  | none, _ => none
  | some R_c, hsp =>
    some (RegionState.ofPullbackRegion R_c hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2 k U hU)

theorem toChildRegion_eq_some [Finite V] (res : ArcExtractResult E Arc Rest e_back)
    (k : ℕ) (U : Fin 3 → List V) (hU) {R_c : RegionState hBFS}
    (hEq : res.toChildRegion k U hU = some R_c) :
    R_c.U = U ∧
    innerDartCount R_c.E.M R_c.E.d_out + 3 ≤ innerDartCount E.M E.d_out ∧
    R_c.E.innerVerts = res.childInnerVerts := by
  unfold toChildRegion at hEq
  split at hEq
  · cases hEq
  · next RA hsp hc _ =>
    have hR := Option.some.inj hEq
    subst hR
    refine ⟨rfl, ?_, ?_⟩
    · have hd := hsp.1
      change innerDartCount RA.M RA.d_out + 3 ≤ innerDartCount E.M E.d_out
      rw [RA.innerDartCount_eq]; exact hd
    · simp only [childInnerVerts, hc]; rfl

theorem toChildRegion_eq_none [Finite V] (res : ArcExtractResult E Arc Rest e_back)
    (k : ℕ) (U : Fin 3 → List V) (hU)
    (hEq : res.toChildRegion k U hU = none) :
    res.childInnerVerts = ∅ := by
  unfold toChildRegion at hEq
  split at hEq
  · next hc _ => simp [childInnerVerts, hc]
  · cases hEq

end ArcExtractResult

/-- Output of a single recursive tripod decomposition step on a `RegionState R` with nonempty
interior `R.E.innerVerts`. -/
structure TripodStepResult {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  /-- The `3` pairwise-disjoint vertical BFS paths placed into the root tripod bag
  (each possibly empty). -/
  paths : Fin 3 → List V
  /-- Every vertex of `paths s` lies in `R.E.innerVerts`. -/
  paths_sub_in : ∀ (s : Fin 3) (v : V), v ∈ paths s → v ∈ R.E.innerVerts
  /-- Distinct vertical paths of the tripod are pairwise vertex-disjoint. -/
  paths_disjoint : ∀ s t : Fin 3, s ≠ t → ∀ v : V, v ∈ paths s → v ∉ paths t
  /-- Within each vertical path, `H.dist root` is injective (hence width `≤ 3` on every layer!). -/
  paths_dist_inj : ∀ (s : Fin 3) {u v : V}, u ∈ paths s → v ∈ paths s →
    H.dist root u = H.dist root v → u = v
  /-- Property `(P.8)`: no crossing inter-layer edges between distinct vertical paths of the bag. -/
  no_crossing : ∀ (s t : Fin 3), s ≠ t → ∀ {u_s v_s u_t v_t : V},
    u_s ∈ paths s → v_s ∈ paths s → u_t ∈ paths t → v_t ∈ paths t →
    H.dist root v_s = H.dist root u_s + 1 →
    H.dist root u_t = H.dist root u_s →
    H.dist root v_t = H.dist root u_s + 1 →
    ¬ (H.Adj u_s v_t ∧ H.Adj u_t v_s)
  /-- Boundary split indices along `R.U 0, R.U 1, R.U 2`. -/
  splitIdx : Fin 3 → ℕ
  /-- The up to `3` child `RegionState`s corresponding to `.go0, .go1, .go2`. -/
  child : Fin 3 → Option (RegionState hBFS)
  /-- Strict decrease of `innerDartCount` on every child region. -/
  child_dartCount : ∀ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    innerDartCount R_s.E.M R_s.E.d_out + 3 ≤ innerDartCount R.E.M R.E.d_out
  /-- Exact boundary arc inheritance (`U 0`, `U 1`, `U 2`) on every child region. -/
  child_U0 : ∀ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    R_s.U 0 = (R.U s).drop (splitIdx s)
  child_U1 : ∀ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    R_s.U 1 = (R.U (s + 1)).take (splitIdx (s + 1) + 1)
  child_U2 : ∀ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    R_s.U 2 = paths (s + 1) ++ (paths s).reverse
  /-- Exact disjoint partition of `R.E.innerVerts` into `paths` and child interiors. -/
  child_inner_sub : ∀ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    R_s.E.innerVerts ⊆ R.E.innerVerts
  child_inner_disj_paths : ∀ (s t : Fin 3) (R_s : RegionState hBFS), child s = some R_s →
    ∀ v ∈ R_s.E.innerVerts, v ∉ paths t
  child_inner_disj_child : ∀ (s t : Fin 3) (R_s R_t : RegionState hBFS),
    s ≠ t → child s = some R_s → child t = some R_t →
    Disjoint R_s.E.innerVerts R_t.E.innerVerts
  inner_cover : ∀ v ∈ R.E.innerVerts,
    (∃ s : Fin 3, v ∈ paths s) ∨
    (∃ (s : Fin 3) (R_s : RegionState hBFS), child s = some R_s ∧ v ∈ R_s.E.innerVerts)

/-- Unrotate a `TripodStepResult` on `R.rotateLeft` back to a `TripodStepResult` on `R`. -/
def TripodStepResult.unrotateLeft {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS}
    (res : TripodStepResult R.rotateLeft) : TripodStepResult R where
  paths s := res.paths (s - 1)
  paths_sub_in s v hv := res.paths_sub_in (s - 1) v hv
  paths_disjoint s t hst v hv :=
    res.paths_disjoint (s - 1) (t - 1) (fun h ↦ hst (by
      have := congrArg (· + 1) h; simpa using this)) v hv
  paths_dist_inj := fun s {_ _} hu hv hd ↦ res.paths_dist_inj (s - 1) hu hv hd
  no_crossing := fun s t hst {_ _ _ _} hus hvs hut hvt h1 h2 h3 ↦
    res.no_crossing (s - 1) (t - 1) (fun h ↦ hst (by
      have := congrArg (· + 1) h; simpa using this)) hus hvs hut hvt h1 h2 h3
  splitIdx s := res.splitIdx (s - 1)
  child s := res.child (s - 1)
  child_dartCount s R_s h := res.child_dartCount (s - 1) R_s h
  child_U0 s R_s h := by
    have h0 := res.child_U0 (s - 1) R_s h
    simpa [RegionState.rotateLeft] using h0
  child_U1 s R_s h := by
    have h1 := res.child_U1 (s - 1) R_s h
    have heq : (s - 1 : Fin 3) + 1 = s := sub_add_cancel s 1
    simpa [RegionState.rotateLeft, heq] using h1
  child_U2 s R_s h := by
    have h2 := res.child_U2 (s - 1) R_s h
    have heq : (s - 1 : Fin 3) + 1 = s := sub_add_cancel s 1
    simpa [heq] using h2
  child_inner_sub s R_s h := res.child_inner_sub (s - 1) R_s h
  child_inner_disj_paths s t R_s h v hv := res.child_inner_disj_paths (s - 1) (t - 1) R_s h v hv
  child_inner_disj_child s t R_s R_t hst hs ht :=
    res.child_inner_disj_child (s - 1) (t - 1) R_s R_t
      (fun h ↦ hst (by have := congrArg (· + 1) h; simpa using this)) hs ht
  inner_cover v hv := by
    rcases res.inner_cover v hv with ⟨s, hs⟩ | ⟨s, R_s, hcs, hv_s⟩
    · exact Or.inl ⟨s + 1, by simpa using hs⟩
    · exact Or.inr ⟨s + 1, R_s, by simpa using hcs, hv_s⟩

/-! ### Helper: `hbfs_P` verification for any downward BFS path inside `RegionState` -/

/-- For any downward BFS path `P_V = bfsDownPath hBFS B hrootB v₀` lifted to `P_W`, no strictly
interior vertex outside `P_W` can lie on `bfsChain hBFS (R.E.φ w)` for `w ∈ P_W`. -/
theorem bfs_closed_of_downPath {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (E : EmbedMap hBFS)
    {b_u : E.G.Dart} (hsf_bu : E.M.SameFace E.d_out b_u)
    {v₀ : V} {P_W : List E.W}
    (hrootB : root ∈ (E.innerVerts)ᶜ)
    (hmap : P_W.map E.φ = bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀) :
    ∀ w ∈ P_W, ∀ y : E.W, ¬ onOuter E.M b_u y → y ∉ P_W →
      E.φ y ∉ bfsChain hBFS (E.φ w) := by
  intro w hw y hy_out hy_notP hmem
  have hw_V : E.φ w ∈ bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀ :=
    hmap ▸ List.mem_map_of_mem hw
  have hw_ch : E.φ w ∈ bfsChain hBFS v₀ := bfsDownPath_subset_bfsChain hBFS _ hrootB hw_V
  have hy_ch : E.φ y ∈ bfsChain hBFS v₀ := bfsChain_subset_of_mem hBFS hw_ch hmem
  have hy_in : E.φ y ∈ E.innerVerts :=
    ⟨y, fun h ↦ hy_out ((onOuter_congr_sameFace hsf_bu y).mp h), rfl⟩
  -- `E.φ y` cannot be at or above `bfsExit v₀`, because `bfsExit v₀ ∈ onOuter` or `∉ E.innerVerts`!
  obtain ⟨iy, hiy, hy_eq⟩ := List.getElem_of_mem hy_ch
  by_cases hlt : iy < bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀
  · have hy_dp : E.φ y ∈ bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀ :=
      (mem_bfsDownPath_iff hBFS _ hrootB v₀ (E.φ y)).mpr ⟨iy, hlt, hy_eq⟩
    rw [← hmap, List.mem_map] at hy_dp
    obtain ⟨w', hw'_P, hw'_φ⟩ := hy_dp
    have hy_eq_w' : y = w' :=
      E.eq_of_not_onOuter_of_φ_eq (fun h ↦ hy_out ((onOuter_congr_sameFace hsf_bu y).mp h))
        hw'_φ.symm
    exact hy_notP (hy_eq_w' ▸ hw'_P)
  · have hge : bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀ ≤ iy := not_lt.mp hlt
    have hex_lt := bfsExitIdx_lt hBFS (E.innerVerts)ᶜ hrootB v₀
    have hdrop := bfsChain_drop_eq hBFS v₀ (bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀) hex_lt
    have hy_in_ex : E.φ y ∈ bfsChain hBFS (bfsExit hBFS (E.innerVerts)ᶜ hrootB v₀) := by
      rw [bfsExit_eq_getElem hBFS (E.innerVerts)ᶜ hrootB v₀, ← hdrop]
      have hidx : iy - bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀ <
          ((bfsChain hBFS v₀).drop (bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀)).length := by
        rw [List.length_drop]; omega
      refine List.mem_iff_getElem.mpr ⟨iy - bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀, hidx, ?_⟩
      simp only [List.getElem_drop]
      have hsum : bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀ +
          (iy - bfsExitIdx hBFS (E.innerVerts)ᶜ hrootB v₀) = iy := by omega
      simpa [hsum] using hy_eq
    -- Wait: `bfsExit v₀` is an outer vertex of `E` because `P_V ≠ []` (since `w ∈ P_V`)!
    have hP_ne : bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀ ≠ [] :=
      List.ne_nil_of_mem hw_V
    have h0_pos : 0 < (bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀).length :=
      List.length_pos_of_ne_nil hP_ne
    have hch := (bfsDownPath_isChain_adj hBFS (E.innerVerts)ᶜ hrootB v₀).imp (fun _ _ h ↦ hBFS.le h)
    have hadj0 : H.Adj (bfsExit hBFS (E.innerVerts)ᶜ hrootB v₀)
        ((bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀)[0]'h0_pos) :=
      (List.isChain_iff_getElem.mp hch) 0 (by simp; omega)
    have h0_mem : (bfsDownPath hBFS (E.innerVerts)ᶜ hrootB v₀)[0]'h0_pos ∈ E.innerVerts := by
      have hnot := bfsDownPath_not_mem_B hBFS (E.innerVerts)ᶜ hrootB (List.getElem_mem h0_pos)
      simpa using hnot
    obtain ⟨x0, hx0_in, hx0_φ⟩ := h0_mem
    obtain ⟨u_e, hu_e_φ, _⟩ := E.adj_in x0 hx0_in _ (hx0_φ.symm ▸ hadj0.symm)
    have hu_e_out : onOuter E.M E.d_out u_e := by
      by_contra hnot
      exact bfsExit_mem_B hBFS (E.innerVerts)ᶜ hrootB v₀ ⟨u_e, hnot, hu_e_φ⟩
    exact E.bfs_closed u_e hu_e_out y (fun h ↦ hy_out ((onOuter_congr_sameFace hsf_bu y).mp h))
      (hu_e_φ.symm ▸ hy_in_ex)

/-- Unified `1`-arc / `2`-arc decomposition step: given a `RegionState R` with `R.U 2 = []`,
peel the interior triangle on the last outer dart `d_last = R.E.L.getLast`, slit `bfsDownPath w`
(if `w` is interior), and extract its two child regions. -/
theorem tripodStep_twoArc {V : Type u} [Finite V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) (hU2 : R.U 2 = []) :
    Nonempty (TripodStepResult R) := by
  let _ : Finite R.E.W := R.E.finiteW
  let _ : Finite R.E.G.Dart := R.E.M.finite_dart
  have hL_ge3 : 3 ≤ R.E.L.length := R.E.isFaceCycle.1
  have hL_ne : R.E.L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_len : R.E.L.length = (R.U 0).length + (R.U 1).length := by
    have := congrArg List.length R.outer_split
    simpa [hU2] using this
  let d_last : R.E.G.Dart := R.E.L.getLast hL_ne
  have hd_last_mem : d_last ∈ R.E.L := List.getLast_mem hL_ne
  have hd_last_eq : R.E.L = R.E.L.dropLast ++ [d_last] := (List.dropLast_append_getLast hL_ne).symm
  -- Interior triangle on `d_last.symm`: `(d_last.snd → d_last.fst → w → d_last.snd)`.
  have hnot_symm : ¬ R.E.M.SameFace R.E.d_out d_last.symm :=
    R.E.isFaceCycle.not_sameFace_symm R.E.conn hd_last_mem
  have htri_last : (R.E.M.facePerm ^ 3) d_last.symm = d_last.symm :=
    R.E.nearTri d_last.symm (fun h ↦ hnot_symm h.symm)
  let f₁ : R.E.G.Dart := R.E.M.facePerm d_last.symm
  let f₂ : R.E.G.Dart := (R.E.M.facePerm ^ 2) d_last.symm
  let w : R.E.W := f₁.snd
  have hf₁_fst : f₁.fst = d_last.fst := by
    dsimp only [f₁]; rw [R.E.M.facePerm_fst]; rfl
  have hf₂_fst : f₂.fst = w := by
    dsimp only [f₂, w]; rw [pow_two, Perm.mul_apply, R.E.M.facePerm_fst]
  have hf₂_snd : f₂.snd = d_last.snd := by
    have h1 := R.E.M.facePerm_fst f₂
    have h2 : R.E.M.facePerm f₂ = d_last.symm := by
      dsimp only [f₂]; rw [← Perm.mul_apply, ← pow_succ', htri_last]
    rw [h2] at h1; exact h1.symm
  -- Construct `(b_e ∈ R.E.L, P_W)` for `w` (empty if `w` is outer, `bfsDownPath_lift` if interior).
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  let P_V : List V := bfsDownPath hBFS B hrootB (R.E.φ w)
  let e_V : V := bfsExit hBFS B hrootB (R.E.φ w)
  have hlift_w : ∃ (b_e : R.E.G.Dart) (P_W : List R.E.W),
      b_e ∈ R.E.L ∧ R.E.φ b_e.fst = e_V ∧
      P_W.map R.E.φ = P_V ∧ P_W.Nodup ∧
      (∀ u ∈ P_W, ¬ onOuter R.E.M R.E.d_out u) ∧
      List.IsChain R.E.G.Adj (b_e.fst :: P_W) ∧
      (P_W = [] → b_e.fst = w) ∧
      (P_W ≠ [] → P_W.getLast? = some w) := by
    by_cases hw_out : onOuter R.E.M R.E.d_out w
    · have hw_B : R.E.φ w ∈ B := by
        intro ⟨y, hy_in, hy_eq⟩
        exact hy_in (R.φ_inj hy_eq ▸ hw_out)
      have hP_nil : P_V = [] := (bfsDownPath_eq_nil_iff hBFS B hrootB (R.E.φ w)).mpr hw_B
      have he_eq : e_V = R.E.φ w := bfsExit_eq_self_of_mem hBFS B hrootB hw_B
      obtain ⟨b_e, hb_m, hb_fst⟩ := List.mem_map.mp ((R.E.onOuter_iff_mem_L_fst w).mp hw_out)
      exact ⟨b_e, [], hb_m, by rw [hb_fst, he_eq], by simp [hP_nil], List.nodup_nil,
        fun _ h ↦ by simp at h, List.isChain_singleton _, fun _ ↦ hb_fst, fun h ↦ (h rfl).elim⟩
    · obtain ⟨b_e, P_W, hb_m, hb_φ, hmap, hnd, hin, hch, hgl⟩ := R.E.bfsDownPath_lift hw_out
      have hne_PW : P_W ≠ [] := fun h ↦ by simp [h] at hgl
      exact ⟨b_e, P_W, hb_m, hb_φ, hmap, hnd, hin, hch, fun h ↦ (hne_PW h).elim, fun _ ↦ hgl⟩
  obtain ⟨b_e, P_W, hb_e_mem, hb_e_φ, hPW_map, hPW_nodup, hPW_in, hPW_chain, hPW_nil, hPW_last⟩ :=
    hlift_w
  -- Split `R.E.L` at `b_e`: `R.E.L = L_pre ++ L_suf` with `L_suf[0] = b_e` and `L_suf.getLast =
  -- d_last`.
  obtain ⟨idx, hidx_lt, hb_e_get⟩ := List.mem_iff_getElem.mp hb_e_mem
  let L_pre : List R.E.G.Dart := R.E.L.take idx
  let L_suf : List R.E.G.Dart := R.E.L.drop idx
  have hL_split : R.E.L = L_pre ++ L_suf := (List.take_append_drop idx R.E.L).symm
  have hL_pre_len : L_pre.length = idx := by simp [L_pre, Nat.min_eq_left (le_of_lt hidx_lt)]
  have hL_suf_len : L_suf.length = R.E.L.length - idx := by simp [L_suf]
  have hL_suf_ne : L_suf ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_suf_head : L_suf.head? = some b_e := by
    rw [List.head?_eq_some_head hL_suf_ne, List.head_eq_getElem_zero]
    simp [L_suf, hb_e_get]
  have hsf_be : R.E.M.SameFace R.E.d_out b_e := (R.E.isFaceCycle.2.2.1 b_e).mp hb_e_mem
  have hL_rot_cyc : IsFaceCycle R.E.M b_e (L_suf ++ L_pre) :=
    (IsFaceCycle.rotate (hL_split ▸ R.E.isFaceCycle)).change_base hsf_be
  have hL_rot_head : (L_suf ++ L_pre).head? = some b_e := by
    cases h : L_suf with
    | nil => exact (hL_suf_ne h).elim
    | cons d tl => simpa [h] using hL_suf_head
  -- Slit `P_W` at `b_e`!
  obtain ⟨S⟩ := slitPath R.E.conn R.E.M hL_rot_cyc hL_rot_head P_W hPW_nodup
    (fun u hu h ↦ hPW_in u hu ((onOuter_congr_sameFace hsf_be u).mpr h)) hPW_chain
  let _ : Finite S.V' := S.finite'
  let E₁ : EmbedMap hBFS := R.E.slitAlong hsf_be P_W S
    (bfs_closed_of_downPath R.E hsf_be hrootB hPW_map)
  have hE₁_dc : innerDartCount E₁.M E₁.d_out = innerDartCount R.E.M R.E.d_out := by
    change innerDartCount S.M' S.b_u' = _
    rw [innerDartCount_eq_natCard, S.innerDart_card]
    exact Nat.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_be.symm.trans h)⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_be.trans h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  -- Unpack `S.D_orig'` into `D_suf' ++ D_pre'`, and isolate `d_last'` (last dart of `D_suf'`).
  have hSD_len : S.D_orig'.length = R.E.L.length := by
    rw [S.D_orig'_len]; simp [hL_suf_len, hL_pre_len]; omega
  let D_suf' : List S.G'.Dart := S.D_orig'.take L_suf.length
  let D_pre' : List S.G'.Dart := S.D_orig'.drop L_suf.length
  have hSD_split : S.D_orig' = D_suf' ++ D_pre' := (List.take_append_drop _ _).symm
  have hDsuf'_len : D_suf'.length = L_suf.length := by
    simp [D_suf', Nat.min_eq_left (by omega : L_suf.length ≤ S.D_orig'.length)]
  have hDpre'_len : D_pre'.length = L_pre.length := by
    simp [D_pre', hSD_len, hL_suf_len, hL_pre_len]; omega
  have hDsuf'_ne : D_suf' ≠ [] := List.ne_nil_of_length_pos (by omega)
  let d_last' : S.G'.Dart := D_suf'.getLast hDsuf'_ne
  let D_suf'_init : List S.G'.Dart := D_suf'.dropLast
  have hDsuf'_eq : D_suf' = D_suf'_init ++ [d_last'] :=
    (List.dropLast_append_getLast hDsuf'_ne).symm
  have hDsuf'_init_len : D_suf'_init.length = L_suf.length - 1 := by simp [D_suf'_init, hDsuf'_len]
  -- Exact projection of `d_last'`, `D_suf'`, `D_pre'`, `S.D_down`, `S.D_up`.
  have hDsuf'_proj : ∀ (i : ℕ) (hi : i < L_suf.length),
      S.proj (D_suf'[i]'(hDsuf'_len ▸ hi)).fst = (L_suf[i]'hi).fst ∧
      S.proj (D_suf'[i]'(hDsuf'_len ▸ hi)).snd = (L_suf[i]'hi).snd := fun i hi ↦ by
    have hi' : i < (L_suf ++ L_pre).length := by simp; omega
    have h := S.D_orig'_proj i hi'
    simp only [D_suf', List.getElem_take, List.getElem_append_left hi] at h ⊢
    exact h
  have hDpre'_proj : ∀ (i : ℕ) (hi : i < L_pre.length),
      S.proj (D_pre'[i]'(hDpre'_len ▸ hi)).fst = (L_pre[i]'hi).fst ∧
      S.proj (D_pre'[i]'(hDpre'_len ▸ hi)).snd = (L_pre[i]'hi).snd := fun i hi ↦ by
    have hi' : L_suf.length + i < (L_suf ++ L_pre).length := by simp; omega
    have h := S.D_orig'_proj (L_suf.length + i) hi'
    simp only [D_pre', List.getElem_drop, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at h ⊢
    exact h
  have hLsuf_last : L_suf[L_suf.length - 1]'(by omega) = d_last := by
    simp only [L_suf, List.getElem_drop, d_last, List.getLast_eq_getElem]
    congr 1
    rw [show (R.E.L.drop idx).length = R.E.L.length - idx from List.length_drop]
    omega
  have hd_last'_proj : S.proj d_last'.fst = d_last.fst ∧ S.proj d_last'.snd = d_last.snd := by
    have h1 := hDsuf'_proj (L_suf.length - 1) (by omega)
    rw [hLsuf_last] at h1
    have hgl : d_last' = D_suf'[L_suf.length - 1]'(by omega) := by
      simp [d_last', List.getLast_eq_getElem, hDsuf'_len]
    simpa [hgl] using h1
  -- Rotate `E₁.L = D_suf'_init ++ [d_last'] ++ D_pre' ++ S.D_down ++ S.D_up` so `[d_last']` is
  -- last:
  -- `ArcA := D_pre' ++ S.D_down`, `ArcB := S.D_up ++ D_suf'_init`, cycle = `ArcA ++ ArcB ++
  -- [d_last']`!
  let ArcA : List S.G'.Dart := D_pre' ++ S.D_down
  let ArcB : List S.G'.Dart := S.D_up ++ D_suf'_init
  have hcyc_AB : IsFaceCycle S.M' S.b_u' (ArcA ++ (ArcB ++ [d_last'])) := by
    have h1 : S.D_orig' ++ S.D_down ++ S.D_up =
        (D_suf'_init ++ [d_last']) ++ (D_pre' ++ S.D_down ++ S.D_up) := by
      rw [hSD_split, hDsuf'_eq]; simp [List.append_assoc]
    have h2 : IsFaceCycle S.M' S.b_u' ((D_pre' ++ S.D_down ++ S.D_up) ++ (D_suf'_init ++ [d_last']))
      :=
      IsFaceCycle.rotate (h1 ▸ S.isFaceCycle)
    simpa [ArcA, ArcB, List.append_assoc] using h2
  -- Show `ArcA ≠ []` and `ArcB ≠ []`!
  have hArcA_ne : ArcA ≠ [] := by
    intro hnil
    have hpre0 : L_pre.length = 0 := by
      have : D_pre'.length = 0 := by
        simp only [ArcA, List.append_eq_nil_iff] at hnil
        exact List.length_eq_zero_iff.mpr hnil.1
      omega
    have hPW0 : P_W = [] := by
      have : S.D_down.length = 0 := by
        simp only [ArcA, List.append_eq_nil_iff] at hnil
        exact List.length_eq_zero_iff.mpr hnil.2
      rw [S.D_down_len] at this; exact List.eq_nil_of_length_eq_zero this
    have hidx0 : idx = 0 := by omega
    have hw_eq : w = d_last.snd := by
      have h0 := hPW_nil hPW0
      have hb0 : b_e = R.E.L[0]'(by omega) := by
        simpa [hidx0] using hb_e_get.symm
      have hdsnd : d_last.snd = (R.E.L[0]'(by omega)).fst := by
        have hstep := R.E.isFaceCycle.snd_eq_next_fst (R.E.L.length - 1) (by omega)
        have hmod : (R.E.L.length - 1 + 1) % R.E.L.length = 0 := by
          rw [show R.E.L.length - 1 + 1 = R.E.L.length by omega, Nat.mod_self]
        simp only [d_last, List.getLast_eq_getElem, hmod] at hstep ⊢
        exact hstep
      rw [← h0, hb0, hdsnd]
    exact f₂.adj.ne (hf₂_fst.trans (hw_eq.trans hf₂_snd.symm))
  have hArcB_ne : ArcB ≠ [] := by
    intro hnil
    have hsuf1 : L_suf.length = 1 := by
      have : D_suf'_init.length = 0 := by
        simp only [ArcB, List.append_eq_nil_iff] at hnil
        exact List.length_eq_zero_iff.mpr hnil.2
      omega
    have hPW0 : P_W = [] := by
      have : S.D_up.length = 0 := by
        simp only [ArcB, List.append_eq_nil_iff] at hnil
        exact List.length_eq_zero_iff.mpr hnil.1
      rw [S.D_up_len] at this; exact List.eq_nil_of_length_eq_zero this
    have hbe_last : b_e = d_last := by
      have h0 : L_suf[0]'(by omega) = b_e := by simp [L_suf, hb_e_get]
      have h1 : L_suf[0]'(by omega) = d_last := by
        have := hLsuf_last; simp only [hsuf1] at this; exact this
      exact h0.symm.trans h1
    have hw_eq : w = d_last.fst := by rw [← hPW_nil hPW0, hbe_last]
    exact f₁.adj.ne (hf₁_fst.trans hw_eq.symm)
  -- Identify the interior triangle on `d_last'.symm` in `S.M'`!
  have hd_last'_mem : d_last' ∈ ArcA ++ (ArcB ++ [d_last']) := by simp
  have hnot_symm' : ¬ S.M'.SameFace S.b_u' d_last'.symm :=
    hcyc_AB.not_sameFace_symm S.conn' hd_last'_mem
  have htri_last' : (S.M'.facePerm ^ 3) d_last'.symm = d_last'.symm :=
    E₁.nearTri d_last'.symm (fun h ↦ hnot_symm' h.symm)
  let f₁' : S.G'.Dart := S.M'.facePerm d_last'.symm
  let f₂' : S.G'.Dart := (S.M'.facePerm ^ 2) d_last'.symm
  have hf₁'_proj : S.proj f₁'.fst = f₁.fst ∧ S.proj f₁'.snd = f₁.snd := by
    obtain ⟨d, _, hdf, hds, hfp1, hfp2⟩ := S.inner_step_proj d_last'.symm hnot_symm'
    have hd_eq : d = d_last.symm := by
      apply Dart.ext; apply Prod.ext
      · exact hdf.symm.trans hd_last'_proj.2
      · exact hds.symm.trans hd_last'_proj.1
    rw [hd_eq] at hfp1 hfp2
    exact ⟨hfp1, hfp2⟩
  have hf₂'_proj : S.proj f₂'.fst = f₂.fst ∧ S.proj f₂'.snd = f₂.snd := by
    have hnot1 : ¬ S.M'.SameFace S.b_u' f₁' := fun h ↦
      hnot_symm' (h.trans (SameCycle.symm ⟨1, by simp [f₁']⟩))
    obtain ⟨d, _, hdf, hds, hfp1, hfp2⟩ := S.inner_step_proj f₁' hnot1
    have hd_eq : d = f₁ := by
      apply Dart.ext; apply Prod.ext
      · exact hdf.symm.trans hf₁'_proj.1
      · exact hds.symm.trans hf₁'_proj.2
    have hfp_eq : S.M'.facePerm f₁' = f₂' := by dsimp only [f₁', f₂']; rw [pow_two, Perm.mul_apply]
    have hM_eq : R.E.M.facePerm f₁ = f₂ := by dsimp only [f₁, f₂]; rw [pow_two, Perm.mul_apply]
    rw [hfp_eq, hd_eq, hM_eq] at hfp1 hfp2
    exact ⟨hfp1, hfp2⟩
  -- `w` has a UNIQUE preimage under `S.proj`!
  have hw_not_dup : P_W ≠ [] → w ∉ b_e.fst :: P_W.dropLast := by
    intro hne hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h1 | h2
    · exact hPW_in w (List.mem_of_getLast? (hPW_last hne))
        (h1 ▸ ⟨b_e, hsf_be, rfl⟩)
    · have hnd := hPW_nodup
      rw [← List.dropLast_append_getLast hne] at hnd
      have hgl : P_W.getLast hne = w := Option.some.inj
        ((List.getLast?_eq_some_getLast hne).symm.trans (hPW_last hne))
      rw [hgl, List.nodup_append] at hnd
      exact hnd.2.2 w h2 w (List.mem_singleton_self w) rfl
  have hf₁'_fst : f₁'.fst = d_last'.fst := by dsimp only [f₁']; rw [S.M'.facePerm_fst]; rfl
  have hf₂'_fst_eq : f₂'.fst = f₁'.snd := by
    dsimp only [f₂', f₁']; rw [pow_two, Perm.mul_apply, S.M'.facePerm_fst]
  have hf₂'_snd : f₂'.snd = d_last'.snd := by
    have h1 := S.M'.facePerm_fst f₂'
    have h2 : S.M'.facePerm f₂' = d_last'.symm := by
      dsimp only [f₂']; rw [← Perm.mul_apply, ← pow_succ', htri_last']
    rw [h2] at h1; exact h1.symm
  -- Endpoints of `ArcA` and `ArcB` match `d_last'.snd`, `f₂'.fst`, `d_last'.fst`!
  let dA0 : S.G'.Dart := ArcA[0]'(List.length_pos_of_ne_nil hArcA_ne)
  let dB0 : S.G'.Dart := ArcB[0]'(List.length_pos_of_ne_nil hArcB_ne)
  have hdA0_head : ArcA.head? = some dA0 := by
    rw [List.head?_eq_some_head hArcA_ne, List.head_eq_getElem_zero]
  have hdB0_head : (ArcB ++ [d_last']).head? = some dB0 := by
    cases h : ArcB with
    | nil => exact (hArcB_ne h).elim
    | cons d tl => simp [dB0, h]
  have hdA0_fst : dA0.fst = d_last'.snd := by
    have hlen : (ArcA ++ (ArcB ++ [d_last'])).length = ArcA.length + ArcB.length + 1 := by
      simp [Nat.add_assoc]
    have hstep := hcyc_AB.snd_eq_next_fst (ArcA.length + ArcB.length) (by omega)
    have hmod : (ArcA.length + ArcB.length + 1) % (ArcA ++ (ArcB ++ [d_last'])).length = 0 := by
      rw [← hlen, Nat.mod_self]
    have hlast_el : (ArcA ++ (ArcB ++ [d_last']))[ArcA.length + ArcB.length]'(by omega) =
      d_last' := by
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp
    have h0_el : (ArcA ++ (ArcB ++ [d_last']))[0]'(by omega) = dA0 := by
      rw [List.getElem_append_left (List.length_pos_of_ne_nil hArcA_ne)]
    simp only [hlast_el, hmod, h0_el] at hstep
    exact hstep.symm
  have hdB0_fst : dB0.fst = f₂'.fst := by
    have hproj_B0 : S.proj dB0.fst = w := by
      by_cases hPW0 : P_W = []
      · have hup0 : S.D_up = [] := List.eq_nil_of_length_eq_zero (by rw [S.D_up_len, hPW0]; rfl)
        have hB0_eq : dB0 = D_suf'_init[0]'(by
            have : D_suf'_init ≠ [] := fun h ↦ hArcB_ne (by simp [ArcB, hup0, h])
            exact List.length_pos_of_ne_nil this) := by
          simp [dB0, ArcB, hup0]
        have h0_eq : D_suf'_init[0]'(by
            have : D_suf'_init ≠ [] := fun h ↦ hArcB_ne (by simp [ArcB, hup0, h])
            exact List.length_pos_of_ne_nil this) = D_suf'[0]'(by omega) := by
          simp [D_suf'_init]
        rw [hB0_eq, h0_eq, (hDsuf'_proj 0 (by omega)).1]
        have hLs0 : L_suf[0]'(by omega) = b_e := by simp [L_suf, hb_e_get]
        rw [hLs0, hPW_nil hPW0]
      · have hup_pos : 0 < S.D_up.length := by
          rw [S.D_up_len]; exact List.length_pos_of_ne_nil hPW0
        have hB0_eq : dB0 = S.D_up[0]'hup_pos := by
          simp [dB0, ArcB, List.getElem_append_left hup_pos]
        rw [hB0_eq, (S.D_up_proj 0 (S.D_up_len ▸ hup_pos)).1]
        have hgl := hPW_last hPW0
        rw [List.getLast?_eq_some_getLast hPW0] at hgl
        rw [← Option.some.inj hgl, List.getLast_eq_getElem]
        simp
    have h1 := S.unique_preimage w hw_not_dup dB0.fst hproj_B0
    have h2 := S.unique_preimage w hw_not_dup f₂'.fst (hf₂'_proj.1.trans hf₂_fst)
    exact h1.trans h2.symm
  -- Exact vertex lists for `ArcA` and `ArcB` projected into `V`!
  have hLpre_fst : L_pre.map (fun d ↦ R.E.φ d.fst) = (R.U 0 ++ R.U 1).take idx := by
    dsimp only [L_pre]
    rw [List.map_take, R.outer_split, hU2, List.append_nil]
  have hLsuf_fst : L_suf.map (fun d ↦ R.E.φ d.fst) = (R.U 0 ++ R.U 1).drop idx := by
    dsimp only [L_suf]
    rw [List.map_drop, R.outer_split, hU2, List.append_nil]
  have hDpre'_fst : D_pre'.map (fun d ↦ E₁.φ d.fst) = (R.U 0 ++ R.U 1).take idx := by
    rw [← hLpre_fst]
    apply List.ext_getElem
    · simp [hDpre'_len]
    · intro i hi1 hi2
      have hi : i < L_pre.length := by simpa [hDpre'_len] using hi1
      simp only [List.getElem_map]
      exact congrArg R.E.φ (hDpre'_proj i hi).1
  have hDsuf'_fst : D_suf'.map (fun d ↦ E₁.φ d.fst) = (R.U 0 ++ R.U 1).drop idx := by
    rw [← hLsuf_fst]
    apply List.ext_getElem
    · simp [hDsuf'_len]
    · intro i hi1 hi2
      have hi : i < L_suf.length := by simpa [hDsuf'_len] using hi1
      simp only [List.getElem_map]
      exact congrArg R.E.φ (hDsuf'_proj i hi).1
  have hDdown_fst : S.D_down.map (fun d ↦ E₁.φ d.fst) ++ [R.E.φ w] = [e_V] ++ P_V := by
    by_cases hPW0 : P_W = []
    · have hdown0 : S.D_down = [] := List.eq_nil_of_length_eq_zero (by rw [S.D_down_len, hPW0]; rfl)
      have hPV0 : P_V = [] := by rw [← hPW_map, hPW0]; rfl
      have hew : e_V = R.E.φ w := by rw [← hb_e_φ, hPW_nil hPW0]
      simp [hdown0, hPV0, hew]
    · have hPV_ne : P_V ≠ [] := fun h ↦ hPW0 (by
        have hlen := congrArg List.length hPW_map
        simp only [List.length_map, h, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero hlen)
      have hPV_len : P_V.length = P_W.length := by rw [← hPW_map, List.length_map]
      apply List.ext_getElem
      · simp [S.D_down_len, hPV_len]
      · intro i hi1 hi2
        cases i with
        | zero =>
          have h0 : 0 < S.D_down.length := by
            rw [S.D_down_len]; exact List.length_pos_of_ne_nil hPW0
          rw [List.getElem_append_left (by simp [h0])]
          simp only [List.getElem_map, List.cons_append, List.nil_append, List.getElem_cons_zero]
          have := (S.D_down_proj 0 (S.D_down_len ▸ h0)).1
          simp only [List.getElem_cons_zero] at this
          exact (congrArg R.E.φ this).trans hb_e_φ
        | succ j =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
          by_cases hj : j + 1 < S.D_down.length
          · rw [List.getElem_append_left (by simp [hj])]
            simp only [List.getElem_map]
            have h1 := (S.D_down_proj (j + 1) (S.D_down_len ▸ hj)).1
            simp only [List.getElem_cons_succ] at h1
            have hlt_j : j < P_W.length := by rw [← S.D_down_len]; omega
            change R.E.φ (S.proj (S.D_down[j + 1]'hj).fst) = P_V[j]'(hPV_len.symm ▸ hlt_j)
            rw [h1]
            have hm := congrArg (fun l : List V ↦ l[j]?) hPW_map
            simp only [List.getElem?_eq_getElem hlt_j,
              List.getElem?_eq_getElem (hPV_len.symm ▸ hlt_j),
              List.getElem?_map, Option.map_some, Option.some.injEq] at hm
            exact hm
          · have hj_eq : j + 1 = S.D_down.length := by
              simp only [List.length_append, List.length_map, List.length_cons,
                List.length_nil] at hi1
              omega
            rw [List.getElem_append_right (by simp [hj_eq])]
            simp only [List.length_map, hj_eq, Nat.sub_self, List.getElem_cons_zero]
            have hj_last : j = P_V.length - 1 := by rw [hPV_len, ← S.D_down_len]; omega
            have hgl := hPW_last hPW0
            rw [List.getLast?_eq_some_getLast hPW0] at hgl
            have hgw := Option.some.inj hgl
            rw [← hgw, List.getLast_eq_getElem]
            have hm := congrArg (fun l : List V ↦ l[P_W.length - 1]?) hPW_map
            have hlt_l : P_W.length - 1 < P_W.length :=
              Nat.sub_lt (List.length_pos_of_ne_nil hPW0) (by omega)
            simp only [List.getElem?_map, List.getElem?_eq_getElem hlt_l, Option.map_some] at hm
            have hlt_v : P_W.length - 1 < P_V.length := by omega
            rw [List.getElem?_eq_getElem hlt_v] at hm
            have heq := Option.some.inj hm
            simpa [hj_last, hPV_len] using heq
  have hDup_fst : S.D_up.map (fun d ↦ E₁.φ d.fst) = P_V.reverse := by
    have hPV_len : P_V.length = P_W.length := by rw [← hPW_map, List.length_map]
    apply List.ext_getElem
    · simp [S.D_up_len, hPV_len]
    · intro i hi1 hi2
      have hi : i < P_W.length := by simpa [S.D_up_len] using hi1
      simp only [List.getElem_map, List.getElem_reverse]
      have h1 := (S.D_up_proj i hi).1
      change R.E.φ (S.proj (S.D_up[i]'(S.D_up_len.symm ▸ hi)).fst) =
        P_V[P_V.length - 1 - i]'(by omega)
      rw [h1]
      have hlt : P_W.length - 1 - i < P_W.length := by omega
      have hltv : P_V.length - 1 - i < P_V.length := by omega
      have hm := congrArg (fun l : List V ↦ l[P_W.length - 1 - i]?) hPW_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some] at hm
      rw [List.getElem?_eq_getElem (by omega : P_W.length - 1 - i < P_V.length)] at hm
      simpa [hPV_len] using Option.some.inj hm
  have hArcA_fst : ArcA.map (fun d ↦ E₁.φ d.fst) ++ [R.E.φ w] =
      (R.U 0 ++ R.U 1).take (idx + 1) ++ P_V := by
    have htake_succ : (R.U 0 ++ R.U 1).take idx ++ [e_V] = (R.U 0 ++ R.U 1).take (idx + 1) := by
      have hlt : idx < (R.U 0 ++ R.U 1).length := by simp only [List.length_append]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      congr 2
      have hget := congrArg (fun l : List V ↦ l[idx]?) R.outer_split
      rw [hU2, List.append_nil, List.getElem?_map, List.getElem?_eq_getElem hidx_lt,
        List.getElem?_eq_getElem hlt, Option.map_some] at hget
      rw [← hb_e_φ, ← hb_e_get]
      exact Option.some.inj hget
    calc ArcA.map (fun d ↦ E₁.φ d.fst) ++ [R.E.φ w]
        = D_pre'.map (fun d ↦ E₁.φ d.fst) ++ (S.D_down.map (fun d ↦ E₁.φ d.fst) ++ [R.E.φ w]) := by
          simp [ArcA, List.append_assoc]
      _ = (R.U 0 ++ R.U 1).take idx ++ ([e_V] ++ P_V) := by rw [hDpre'_fst, hDdown_fst]
      _ = ((R.U 0 ++ R.U 1).take idx ++ [e_V]) ++ P_V := by simp [List.append_assoc]
      _ = (R.U 0 ++ R.U 1).take (idx + 1) ++ P_V := by rw [htake_succ]
  have hArcB_fst : (ArcB.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst]) =
      P_V.reverse ++ (R.U 0 ++ R.U 1).drop idx := by
    have h1 : D_suf'_init.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst] =
        D_suf'.map (fun d ↦ E₁.φ d.fst) := by
      conv_rhs => rw [hDsuf'_eq]
      simp
    calc ArcB.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst]
        = S.D_up.map (fun d ↦ E₁.φ d.fst) ++
            (D_suf'_init.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst]) := by
          simp [ArcB, List.append_assoc]
      _ = P_V.reverse ++ (R.U 0 ++ R.U 1).drop idx := by rw [hDup_fst, h1, hDsuf'_fst]
  -- Both `ArcA` and `ArcB` have `Nodup` projections into `V`!
  have hnodup_outer : (R.U 0 ++ R.U 1).Nodup := by
    have := R.outer_nodup; simpa [hU2] using this
  have hPV_nodup : P_V.Nodup := bfsDownPath_nodup hBFS B hrootB (R.E.φ w)
  have hPV_disj_outer : ∀ u ∈ R.U 0 ++ R.U 1, ∀ v ∈ P_V, u ≠ v := by
    intro u hu v hv heq
    subst heq
    have hnotB := bfsDownPath_not_mem_B hBFS B hrootB hv
    exact R.not_mem_inner_of_mem_outer (by simpa [hU2] using hu) (by simpa [B] using hnotB)
  have hnodup_A : ((f₂'.fst :: ArcA.map (·.fst)).map E₁.φ).Nodup := by
    have heq : (f₂'.fst :: ArcA.map (·.fst)).map E₁.φ =
        R.E.φ w :: ArcA.map (fun d ↦ E₁.φ d.fst) := by
      refine congrArg₂ List.cons ?_ (List.map_map)
      change R.E.φ (S.proj f₂'.fst) = R.E.φ w
      rw [hf₂'_proj.1, hf₂_fst]
    rw [heq]
    have hperm : (R.E.φ w :: ArcA.map (fun d ↦ E₁.φ d.fst)).Perm
        (ArcA.map (fun d ↦ E₁.φ d.fst) ++ [R.E.φ w]) :=
      List.perm_append_singleton _ _ |>.symm
    rw [hperm.nodup_iff, hArcA_fst, List.nodup_append]
    exact ⟨hnodup_outer.take, hPV_nodup,
      fun u hu v hv ↦ hPV_disj_outer u (List.mem_of_mem_take hu) v hv⟩
  have hnodup_B : ((f₁'.fst :: ArcB.map (·.fst)).map E₁.φ).Nodup := by
    have heq : (f₁'.fst :: ArcB.map (·.fst)).map E₁.φ =
        E₁.φ d_last'.fst :: ArcB.map (fun d ↦ E₁.φ d.fst) := by
      refine congrArg₂ List.cons ?_ (List.map_map)
      change R.E.φ (S.proj f₁'.fst) = R.E.φ (S.proj d_last'.fst)
      exact congrArg (R.E.φ ∘ S.proj) hf₁'_fst
    rw [heq]
    have hperm : (E₁.φ d_last'.fst :: ArcB.map (fun d ↦ E₁.φ d.fst)).Perm
        (ArcB.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst]) :=
      List.perm_append_singleton _ _ |>.symm
    rw [hperm.nodup_iff, hArcB_fst, List.nodup_append]
    exact ⟨List.nodup_reverse.mpr hPV_nodup, hnodup_outer.drop,
      fun v hv u hu ↦ (hPV_disj_outer u (List.mem_of_mem_drop hu) v
        (List.mem_reverse.mp hv)).symm⟩
  -- Step 1: Extract `ArcA` via `extractArcChild` with `e_back = f₂'`!
  let E₁_AB : EmbedMap hBFS := E₁.withCycle (E₁.M.sameFace_refl E₁.d_out) hcyc_AB
  have hnot_f₂' : ¬ E₁_AB.M.SameFace E₁_AB.d_out f₂' := fun h ↦
    hnot_symm' (h.trans (SameCycle.symm ⟨2, by rfl⟩))
  obtain ⟨resA⟩ := extractArcChild E₁_AB (Arc := ArcA) (Rest := ArcB ++ [d_last'])
    (d_a := dA0) (d_b := dB0) (e_back := f₂') rfl hdA0_head hdB0_head hdB0_fst.symm
    (hf₂'_snd.trans hdA0_fst.symm) hnot_f₂' hnodup_A
  -- Step 2: Rotate `resA.rem` (`e_remA :: (ArcB' ++ [d_last''])`) to `ArcB' ++ [d_last'', e_remA]`,
  -- and extract `ArcB'` via `extractArcChild` with `e_back = (resA.rem.M.facePerm ^ 2)
  -- e_remA.symm`!
  let _ : Finite resA.rem.W := resA.rem.finiteW
  have hrestA_len : resA.rest_rem.length = ArcB.length + 1 := by
    rw [resA.rest_rem_len]
    change (ArcB ++ [d_last']).length = ArcB.length + 1
    simp
  let ArcB' : List resA.rem.G.Dart := resA.rest_rem.dropLast
  let d_last'' : resA.rem.G.Dart :=
    resA.rest_rem.getLast (List.ne_nil_of_length_pos (by omega))
  have hrestA_eq : resA.rest_rem = ArcB' ++ [d_last''] :=
    (List.dropLast_append_getLast _).symm
  have hArcB'_len : ArcB'.length = ArcB.length := by simp [ArcB', hrestA_len]
  have hArcB'_ne : ArcB' ≠ [] :=
    List.ne_nil_of_length_pos (by rw [hArcB'_len]; exact List.length_pos_of_ne_nil hArcB_ne)
  have hcyc_remA : IsFaceCycle resA.rem.M resA.rem.d_out (ArcB' ++ [d_last'', resA.e_rem]) := by
    have h1 : resA.rem.L = [resA.e_rem] ++ (ArcB' ++ [d_last'']) := by
      rw [resA.rem_cycle_eq, hrestA_eq]; rfl
    have h2 := IsFaceCycle.rotate (h1 ▸ resA.rem.isFaceCycle)
    simpa [List.append_assoc] using h2
  let E₂ : EmbedMap hBFS := resA.rem.withCycle (resA.rem.M.sameFace_refl _) hcyc_remA
  let e_backB : resA.rem.G.Dart := (resA.rem.M.facePerm ^ 2) resA.e_rem.symm
  have hnot_remA_symm : ¬ resA.rem.M.SameFace resA.rem.d_out resA.e_rem.symm :=
    resA.rem.isFaceCycle.not_sameFace_symm resA.rem.conn (by rw [resA.rem_cycle_eq]; simp)
  have hnot_ebB : ¬ E₂.M.SameFace E₂.d_out e_backB := fun h ↦
    hnot_remA_symm (h.trans (SameCycle.symm ⟨2, by rfl⟩))
  let dB0' : resA.rem.G.Dart := ArcB'[0]'(List.length_pos_of_ne_nil hArcB'_ne)
  have hdB0'_head : ArcB'.head? = some dB0' := by
    rw [List.head?_eq_some_head hArcB'_ne, List.head_eq_getElem_zero]
  have hd_last''_inj : resA.rem_inj d_last''.fst = d_last'.fst ∧
      resA.rem_inj d_last''.snd = d_last'.snd := by
    have hi : ArcB.length < (ArcB ++ [d_last'] : List E₁_AB.G.Dart).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have h := resA.rest_rem_inj ArcB.length hi
    have hl : resA.rest_rem[ArcB.length]'(resA.rest_rem_len ▸ hi) = d_last'' := by
      simp [d_last'', List.getLast_eq_getElem, hrestA_len]
    have hr : (ArcB ++ [d_last'])[ArcB.length]'(by simp) = d_last' := by simp
    rw [hl] at h
    exact ⟨h.1.trans (congrArg (·.fst) hr), h.2.trans (congrArg (·.snd) hr)⟩
  have hArcB'_inj : ∀ (i : ℕ) (hi : i < ArcB.length),
      resA.rem_inj (ArcB'[i]'(hArcB'_len ▸ hi)).fst = (ArcB[i]'hi).fst ∧
      resA.rem_inj (ArcB'[i]'(hArcB'_len ▸ hi)).snd = (ArcB[i]'hi).snd := fun i hi ↦ by
    have hi' : i < (ArcB ++ [d_last'] : List E₁_AB.G.Dart).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have h := resA.rest_rem_inj i hi'
    have hl : resA.rest_rem[i]'(resA.rest_rem_len ▸ hi') = ArcB'[i]'(hArcB'_len ▸ hi) := by
      simp [ArcB']
    have hr : (ArcB ++ [d_last'])[i]'(by simp; omega) = ArcB[i]'hi := List.getElem_append_left hi
    rw [hl] at h
    exact ⟨h.1.trans (congrArg (·.fst) hr), h.2.trans (congrArg (·.snd) hr)⟩
  have hE₁_fp1 : E₁_AB.M.facePerm f₂' = d_last'.symm := by
    change S.M'.facePerm ((S.M'.facePerm ^ 2) d_last'.symm) = d_last'.symm
    rw [← Perm.mul_apply, ← pow_succ', htri_last']
  have hE₁_fp2 : (E₁_AB.M.facePerm ^ 2) f₂' = f₁' := by
    change (E₁_AB.M.facePerm (E₁_AB.M.facePerm f₂')) = f₁'
    rw [hE₁_fp1]; rfl
  have hremA_fp1 : resA.rem.M.facePerm resA.e_rem.symm = d_last''.symm := by
    have h1 := resA.rem_face_inj 1
    simp only [pow_one, hE₁_fp1] at h1
    apply Dart.ext; apply Prod.ext
    · exact resA.rem_inj_injective (h1.1.trans hd_last''_inj.2.symm)
    · exact resA.rem_inj_injective (h1.2.trans hd_last''_inj.1.symm)
  have he_backB_fst : e_backB.fst = d_last''.fst := by
    have h2 := resA.rem_face_inj 2
    rw [hE₁_fp2, hf₁'_fst] at h2
    exact resA.rem_inj_injective (h2.1.trans hd_last''_inj.1.symm)
  have he_backB_snd : e_backB.snd = dB0'.fst := by
    have h2 := resA.rem_face_inj 2
    rw [hE₁_fp2] at h2
    have h0 := hArcB'_inj 0 (List.length_pos_of_ne_nil hArcB_ne)
    exact resA.rem_inj_injective
      (h2.2.trans (hf₂'_fst_eq.symm.trans (hdB0_fst.symm.trans h0.1.symm)))
  have hArcB'_φ_list : E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst) =
      E₁.φ d_last'.fst :: ArcB.map (fun d ↦ E₁.φ d.fst) := by
    congr 1
    · change resA.rem.φ e_backB.fst = E₁_AB.φ d_last'.fst
      rw [resA.rem_φ_eq, he_backB_fst, hd_last''_inj.1]
    · apply List.ext_getElem
      · simp [hArcB'_len]
      · intro i hi1 hi2
        have hi : i < ArcB.length := by simpa [hArcB'_len] using hi1
        simp only [List.getElem_map]
        change resA.rem.φ (ArcB'[i]'(hArcB'_len ▸ hi)).fst = E₁_AB.φ (ArcB[i]'hi).fst
        rw [resA.rem_φ_eq, (hArcB'_inj i hi).1]
  have hnodup_B' : ((e_backB.fst :: ArcB'.map (·.fst)).map E₂.φ).Nodup := by
    have heq : (e_backB.fst :: ArcB'.map (·.fst)).map E₂.φ =
        (f₁'.fst :: ArcB.map (·.fst)).map E₁.φ := by
      have h1 : E₂.φ e_backB.fst = E₁.φ f₁'.fst := by
        have h := congrArg List.head? hArcB'_φ_list
        simp only [List.head?_cons, Option.some.injEq] at h
        exact h.trans (by
          change R.E.φ (S.proj d_last'.fst) = R.E.φ (S.proj f₁'.fst)
          exact congrArg (R.E.φ ∘ S.proj) hf₁'_fst.symm)
      have h2 : ArcB'.map (fun d ↦ E₂.φ d.fst) = ArcB.map (fun d ↦ E₁.φ d.fst) :=
        congrArg List.tail hArcB'_φ_list
      calc (e_backB.fst :: ArcB'.map (·.fst)).map E₂.φ
          = E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst) :=
            congrArg₂ List.cons rfl List.map_map
        _ = E₁.φ f₁'.fst :: ArcB.map (fun d ↦ E₁.φ d.fst) := congrArg₂ List.cons h1 h2
        _ = (f₁'.fst :: ArcB.map (·.fst)).map E₁.φ :=
            (congrArg₂ List.cons rfl List.map_map).symm
    rw [heq]; exact hnodup_B
  obtain ⟨resB⟩ := extractArcChild E₂ (Arc := ArcB') (Rest := [d_last'', resA.e_rem])
    (d_a := dB0') (d_b := d_last'') (e_back := e_backB) rfl hdB0'_head rfl
    he_backB_fst he_backB_snd hnot_ebB hnodup_B'
  -- Step 3: `resB.rem` is a single triangle `[resB.e_rem, d_last''', e_remA']`, so its interior is
  -- `∅`!
  have hremB_empty : resB.rem.innerVerts = ∅ := by
    let _ : Finite resB.rem.W := resB.rem.finiteW
    have hlenB : resB.rest_rem.length = 2 := by rw [resB.rest_rem_len]; rfl
    let d_last''' : resB.rem.G.Dart := resB.rest_rem[0]'(by omega)
    let e_remA' : resB.rem.G.Dart := resB.rest_rem[1]'(by omega)
    have hrestB_eq : resB.rest_rem = [d_last''', e_remA'] := by
      apply List.ext_getElem
      · simp [hlenB]
      · intro i hi1 hi2
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    have hcycB : IsFaceCycle resB.rem.M resB.rem.d_out [resB.e_rem, d_last''', e_remA'] := by
      have := resB.rem.isFaceCycle
      rwa [resB.rem_cycle_eq, hrestB_eq] at this
    have hcycB' : IsFaceCycle resB.rem.M resB.e_rem [resB.e_rem, d_last''', e_remA'] := by
      rwa [resB.rem_d_out_eq] at hcycB
    have htriA : (resA.rem.M.facePerm ^ 3) resA.e_rem.symm = resA.e_rem.symm :=
      resA.rem.nearTri resA.e_rem.symm (fun h ↦ hnot_remA_symm h.symm)
    have hE₂_fp1 : E₂.M.facePerm e_backB = resA.e_rem.symm := by
      change resA.rem.M.facePerm ((resA.rem.M.facePerm ^ 2) resA.e_rem.symm) = resA.e_rem.symm
      rw [← Perm.mul_apply, ← pow_succ', htriA]
    have hE₂_fp2 : (E₂.M.facePerm ^ 2) e_backB = d_last''.symm := by
      change E₂.M.facePerm (E₂.M.facePerm e_backB) = d_last''.symm
      rw [hE₂_fp1]; exact hremA_fp1
    have hlt0 : 0 < ([d_last'', resA.e_rem] : List E₂.G.Dart).length := by change 0 < 2; omega
    have hlt1 : 1 < ([d_last'', resA.e_rem] : List E₂.G.Dart).length := by change 1 < 2; omega
    have hd_last'''_inj := resB.rest_rem_inj 0 hlt0
    have he_remA'_inj := resB.rest_rem_inj 1 hlt1
    have hfpB1 : resB.rem.M.facePerm resB.e_rem.symm = e_remA'.symm := by
      have h1 := resB.rem_face_inj 1
      simp only [pow_one, hE₂_fp1] at h1
      apply Dart.ext; apply Prod.ext
      · exact resB.rem_inj_injective (h1.1.trans he_remA'_inj.2.symm)
      · exact resB.rem_inj_injective (h1.2.trans he_remA'_inj.1.symm)
    have hfpB2 : resB.rem.M.facePerm e_remA'.symm = d_last'''.symm := by
      have h2 := resB.rem_face_inj 2
      rw [pow_two, Perm.mul_apply, hfpB1, hE₂_fp2] at h2
      apply Dart.ext; apply Prod.ext
      · exact resB.rem_inj_injective (h2.1.trans hd_last'''_inj.2.symm)
      · exact resB.rem_inj_injective (h2.2.trans hd_last'''_inj.1.symm)
    have hnot_remB : ¬ resB.rem.M.SameFace resB.rem.d_out resB.e_rem.symm :=
      resB.rem.isFaceCycle.not_sameFace_symm resB.rem.conn (by rw [resB.rem_cycle_eq]; simp)
    have htriB : (resB.rem.M.facePerm ^ 3) resB.e_rem.symm = resB.e_rem.symm :=
      resB.rem.nearTri resB.e_rem.symm (fun h ↦ hnot_remB h.symm)
    have hfpB3 : resB.rem.M.facePerm d_last'''.symm = resB.e_rem.symm := by
      rw [← hfpB2, ← hfpB1]
      change (resB.rem.M.facePerm ^ 3) resB.e_rem.symm = resB.e_rem.symm
      exact htriB
    have hall := onOuter_of_triangle_outer_eq_inner resB.rem.conn resB.rem.M hcycB'
      ⟨hfpB1, hfpB2, hfpB3⟩
    ext v
    simp only [EmbedMap.mem_innerVerts_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx
    exact (hx (resB.rem_d_out_eq.symm ▸ hall x)).elim
  -- Step 4: Exact interior-vertex partition `R.E.innerVerts = P_V ⊔ R_A_in ⊔ R_B_in`.
  have hPV_sub : ∀ v ∈ P_V, v ∈ R.E.innerVerts := fun v hv ↦ by
    have h := bfsDownPath_not_mem_B hBFS B hrootB hv
    simpa [B] using h
  have hE₁_in : E₁.innerVerts = R.E.innerVerts \ { v : V | v ∈ P_V } := by
    ext v
    simp only [EmbedMap.mem_innerVerts_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnot := (S.onOuter_proj x).not.mp hx
      push Not at hnot
      refine ⟨⟨S.proj x, fun h ↦ hnot.1 ((onOuter_congr_sameFace hsf_be _).mp h), rfl⟩, ?_⟩
      intro hvP
      simp only [Set.mem_ofPred_eq, ← hPW_map, List.mem_map] at hvP
      obtain ⟨z, hzP, hzφ⟩ := hvP
      exact hnot.2 (R.φ_inj hzφ ▸ hzP)
    · rintro ⟨⟨z, hz_in, rfl⟩, hz_notP⟩
      refine ⟨S.lift z, ?_, congrArg R.E.φ (S.proj_lift z)⟩
      intro ho
      rcases (S.onOuter_proj (S.lift z)).mp ho with h1 | h2
      · rw [S.proj_lift] at h1
        exact hz_in ((onOuter_congr_sameFace hsf_be z).mpr h1)
      · rw [S.proj_lift] at h2
        exact hz_notP (hPW_map ▸ List.mem_map_of_mem h2)
  have hRB_eq_remA : resB.childInnerVerts = resA.rem.innerVerts := by
    have h := resB.childInnerVerts_union_rem
    rw [hremB_empty, Set.union_empty] at h
    exact h
  have hAB_disj : Disjoint resA.childInnerVerts resB.childInnerVerts := by
    rw [hRB_eq_remA]; exact resA.childInnerVerts_disjoint_rem
  have hAB_union : resA.childInnerVerts ∪ resB.childInnerVerts = E₁.innerVerts := by
    rw [hRB_eq_remA]; exact resA.childInnerVerts_union_rem
  have hRA_sub : resA.childInnerVerts ⊆ R.E.innerVerts := by
    intro v hv; have := hAB_union ▸ Set.mem_union_left resB.childInnerVerts hv
    rw [hE₁_in] at this; exact this.1
  have hRB_sub : resB.childInnerVerts ⊆ R.E.innerVerts := by
    intro v hv; have := hAB_union ▸ Set.mem_union_right resA.childInnerVerts hv
    rw [hE₁_in] at this; exact this.1
  have hRA_disj_P : ∀ v ∈ resA.childInnerVerts, v ∉ P_V := by
    intro v hv; have := hAB_union ▸ Set.mem_union_left resB.childInnerVerts hv
    rw [hE₁_in] at this; exact this.2
  have hRB_disj_P : ∀ v ∈ resB.childInnerVerts, v ∉ P_V := by
    intro v hv; have := hAB_union ▸ Set.mem_union_right resA.childInnerVerts hv
    rw [hE₁_in] at this; exact this.2
  have hPV_dist_inj : ∀ {u v : V}, u ∈ P_V → v ∈ P_V → H.dist root u = H.dist root v → u = v :=
    fun hu hv hd ↦ bfsChain_dist_inj hBFS (bfsDownPath_subset_bfsChain hBFS B hrootB hu)
      (bfsDownPath_subset_bfsChain hBFS B hrootB hv) hd
  -- Rotated outer vertex lists for `resA.child` (`k = 1`) and `resB.child` (`k = P_V.length + 1`).
  have houterA_rot :
      (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).drop 1 ++
      (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).take 1 =
        (R.U 0 ++ R.U 1).take (idx + 1) ++ P_V := by
    have hf : E₁_AB.φ f₂'.fst = R.E.φ w := by
      change R.E.φ (S.proj f₂'.fst) = R.E.φ w; rw [hf₂'_proj.1, hf₂_fst]
    change ArcA.map (fun d ↦ E₁.φ d.fst) ++ [E₁_AB.φ f₂'.fst] = _
    rw [hf]; exact hArcA_fst
  have houterB_rot :
      (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).drop (P_V.length + 1) ++
      (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).take (P_V.length + 1) =
        (R.U 0 ++ R.U 1).drop idx ++ P_V.reverse := by
    rw [hArcB'_φ_list]
    have hArcB_decomp : ArcB.map (fun d ↦ E₁.φ d.fst) =
        P_V.reverse ++ D_suf'_init.map (fun d ↦ E₁.φ d.fst) := by
      simp [ArcB, hDup_fst]
    rw [hArcB_decomp]
    have hcons : E₁.φ d_last'.fst :: (P_V.reverse ++ D_suf'_init.map (fun d ↦ E₁.φ d.fst)) =
        (E₁.φ d_last'.fst :: P_V.reverse) ++ D_suf'_init.map (fun d ↦ E₁.φ d.fst) := rfl
    have hlenP : (E₁.φ d_last'.fst :: P_V.reverse).length = P_V.length + 1 := by simp
    rw [hcons, ← hlenP, List.drop_left, List.take_left]
    have h1 : D_suf'_init.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst] =
        (R.U 0 ++ R.U 1).drop idx := by
      rw [← hDsuf'_fst]
      conv_rhs => rw [hDsuf'_eq]
      simp
    calc D_suf'_init.map (fun d ↦ E₁.φ d.fst) ++ (E₁.φ d_last'.fst :: P_V.reverse)
        = (D_suf'_init.map (fun d ↦ E₁.φ d.fst) ++ [E₁.φ d_last'.fst]) ++ P_V.reverse := by
          simp [List.append_assoc]
      _ = (R.U 0 ++ R.U 1).drop idx ++ P_V.reverse := by rw [h1]
  -- Step 5: Split on `idx < (R.U 0).length` (Subcase A: `e_V ∈ U 0`) vs `e_V ∈ U 1` (Subcase B).
  by_cases hidx0 : idx < (R.U 0).length
  · -- Subcase A: `e_V ∈ R.U 0`; `paths = ![P_V, [], []]`, `child = ![childB, none, childA]`.
    let U_A : Fin 3 → List V := ![[], (R.U 0).take (idx + 1), P_V]
    let U_B : Fin 3 → List V := ![(R.U 0).drop idx, R.U 1, P_V.reverse]
    have hUA : (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).drop 1 ++
        (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).take 1 =
        U_A 0 ++ U_A 1 ++ U_A 2 := by
      rw [houterA_rot]
      simp [U_A, List.take_append_of_le_length (by omega : idx + 1 ≤ (R.U 0).length)]
    have hUB : (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).drop (P_V.length + 1) ++
        (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).take (P_V.length + 1) =
        U_B 0 ++ U_B 1 ++ U_B 2 := by
      rw [houterB_rot]
      simp [U_B, List.drop_append_of_le_length (by omega : idx ≤ (R.U 0).length)]
    let chA := resA.toChildRegion 1 U_A hUA
    let chB := resB.toChildRegion (P_V.length + 1) U_B hUB
    refine ⟨{
      paths := ![P_V, [], []]
      paths_sub_in := fun s v hv ↦ by
        fin_cases s
        · exact hPV_sub v hv
        · simp at hv
        · simp at hv
      paths_disjoint := fun s t hst v hs ht ↦ by
        fin_cases s <;> fin_cases t <;> simp at hst hs ht
      paths_dist_inj := fun s {_ _} hu hv hd ↦ by
        fin_cases s
        · exact hPV_dist_inj hu hv hd
        · simp at hu
        · simp at hu
      no_crossing := fun s t hst {_ _ _ _} hus _ hut _ _ _ _ ↦ by
        fin_cases s <;> fin_cases t <;> simp at hst hus hut
      splitIdx := ![idx, (R.U 1).length - 1, 0]
      child := ![chB, none, chA]
      child_dartCount := fun s R_s hcs ↦ by
        fin_cases s
        · exact (resB.toChildRegion_eq_some _ U_B hUB hcs).2.1.trans
            (resA.rem_dartCount_le.trans_eq hE₁_dc)
        · simp at hcs
        · exact (resA.toChildRegion_eq_some _ U_A hUA hcs).2.1.trans_eq hE₁_dc
      child_U0 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]; rfl
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; simp [U_A, hU2]
      child_U1 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]
          change R.U 1 = (R.U 1).take ((R.U 1).length - 1 + 1)
          rw [List.take_of_length_le (by omega)]
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; rfl
      child_U2 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]; simp [U_B]
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; simp [U_A]
      child_inner_sub := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2]; exact hRB_sub
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2]; exact hRA_sub
      child_inner_disj_paths := fun s t R_s hcs v hv ↦ by
        fin_cases s <;> fin_cases t
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2] at hv; exact hRB_disj_P v hv
        · simp
        · simp
        · simp at hcs
        · simp at hcs
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2] at hv; exact hRA_disj_P v hv
        · simp
        · simp
      child_inner_disj_child := fun s t R_s R_t hst hcs hct ↦ by
        fin_cases s <;> fin_cases t
        · exact (hst rfl).elim
        · simp at hct
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2,
            (resA.toChildRegion_eq_some _ U_A hUA hct).2.2]
          exact hAB_disj.symm
        · simp at hcs
        · exact (hst rfl).elim
        · simp at hcs
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2,
            (resB.toChildRegion_eq_some _ U_B hUB hct).2.2]
          exact hAB_disj
        · simp at hct
        · exact (hst rfl).elim
      inner_cover := fun v hv ↦ by
        by_cases hvP : v ∈ P_V
        · exact Or.inl ⟨0, hvP⟩
        · have hvE₁ : v ∈ E₁.innerVerts := by rw [hE₁_in]; exact ⟨hv, hvP⟩
          rw [← hAB_union] at hvE₁
          rcases hvE₁ with hvA | hvB
          · cases hchA : chA with
            | none => exact ((resA.toChildRegion_eq_none _ U_A hUA hchA) ▸ hvA).elim
            | some RA =>
              refine Or.inr ⟨2, RA, rfl, ?_⟩
              rwa [(resA.toChildRegion_eq_some _ U_A hUA hchA).2.2]
          · cases hchB : chB with
            | none => exact ((resB.toChildRegion_eq_none _ U_B hUB hchB) ▸ hvB).elim
            | some RB =>
              refine Or.inr ⟨0, RB, rfl, ?_⟩
              rwa [(resB.toChildRegion_eq_some _ U_B hUB hchB).2.2]
    }⟩
  · -- Subcase B: `e_V ∈ R.U 1`; `paths = ![[], P_V, []]`, `child = ![childA, childB, none]`.
    let idx₁ : ℕ := idx - (R.U 0).length
    let U_A : Fin 3 → List V := ![R.U 0, (R.U 1).take (idx₁ + 1), P_V]
    let U_B : Fin 3 → List V := ![(R.U 1).drop idx₁, [], P_V.reverse]
    have hUA : (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).drop 1 ++
        (E₁_AB.φ f₂'.fst :: ArcA.map (fun d ↦ E₁_AB.φ d.fst)).take 1 =
        U_A 0 ++ U_A 1 ++ U_A 2 := by
      rw [houterA_rot]
      have hge : (R.U 0).length ≤ idx := not_lt.mp hidx0
      have htake : (R.U 0 ++ R.U 1).take (idx + 1) = R.U 0 ++ (R.U 1).take (idx₁ + 1) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
        congr 2; omega
      simp [U_A, htake]
    have hUB : (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).drop (P_V.length + 1) ++
        (E₂.φ e_backB.fst :: ArcB'.map (fun d ↦ E₂.φ d.fst)).take (P_V.length + 1) =
        U_B 0 ++ U_B 1 ++ U_B 2 := by
      rw [houterB_rot]
      have hge : (R.U 0).length ≤ idx := not_lt.mp hidx0
      have hdrop : (R.U 0 ++ R.U 1).drop idx = (R.U 1).drop idx₁ := by
        rw [List.drop_append, List.drop_of_length_le hge, List.nil_append]
      simp [U_B, hdrop]
    let chA := resA.toChildRegion 1 U_A hUA
    let chB := resB.toChildRegion (P_V.length + 1) U_B hUB
    refine ⟨{
      paths := ![[], P_V, []]
      paths_sub_in := fun s v hv ↦ by
        fin_cases s
        · simp at hv
        · exact hPV_sub v hv
        · simp at hv
      paths_disjoint := fun s t hst v hs ht ↦ by
        fin_cases s <;> fin_cases t <;> simp at hst hs ht
      paths_dist_inj := fun s {_ _} hu hv hd ↦ by
        fin_cases s
        · simp at hu
        · exact hPV_dist_inj hu hv hd
        · simp at hu
      no_crossing := fun s t hst {_ _ _ _} hus _ hut _ _ _ _ ↦ by
        fin_cases s <;> fin_cases t <;> simp at hst hus hut
      splitIdx := ![0, idx₁, 0]
      child := ![chA, chB, none]
      child_dartCount := fun s R_s hcs ↦ by
        fin_cases s
        · exact (resA.toChildRegion_eq_some _ U_A hUA hcs).2.1.trans_eq hE₁_dc
        · exact (resB.toChildRegion_eq_some _ U_B hUB hcs).2.1.trans
            (resA.rem_dartCount_le.trans_eq hE₁_dc)
        · simp at hcs
      child_U0 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; simp [U_A]
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]; rfl
        · simp at hcs
      child_U1 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; rfl
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]; simp [U_B, hU2]
        · simp at hcs
      child_U2 := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).1]; simp [U_A]
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).1]; simp [U_B]
        · simp at hcs
      child_inner_sub := fun s R_s hcs ↦ by
        fin_cases s
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2]; exact hRA_sub
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2]; exact hRB_sub
        · simp at hcs
      child_inner_disj_paths := fun s t R_s hcs v hv ↦ by
        fin_cases s <;> fin_cases t
        · simp
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2] at hv; exact hRA_disj_P v hv
        · simp
        · simp
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2] at hv; exact hRB_disj_P v hv
        · simp
        · simp at hcs
        · simp at hcs
        · simp at hcs
      child_inner_disj_child := fun s t R_s R_t hst hcs hct ↦ by
        fin_cases s <;> fin_cases t
        · exact (hst rfl).elim
        · rw [(resA.toChildRegion_eq_some _ U_A hUA hcs).2.2,
            (resB.toChildRegion_eq_some _ U_B hUB hct).2.2]
          exact hAB_disj
        · simp at hct
        · rw [(resB.toChildRegion_eq_some _ U_B hUB hcs).2.2,
            (resA.toChildRegion_eq_some _ U_A hUA hct).2.2]
          exact hAB_disj.symm
        · exact (hst rfl).elim
        · simp at hct
        · simp at hcs
        · simp at hcs
        · exact (hst rfl).elim
      inner_cover := fun v hv ↦ by
        by_cases hvP : v ∈ P_V
        · exact Or.inl ⟨1, hvP⟩
        · have hvE₁ : v ∈ E₁.innerVerts := by rw [hE₁_in]; exact ⟨hv, hvP⟩
          rw [← hAB_union] at hvE₁
          rcases hvE₁ with hvA | hvB
          · cases hchA : chA with
            | none => exact ((resA.toChildRegion_eq_none _ U_A hUA hchA) ▸ hvA).elim
            | some RA =>
              refine Or.inr ⟨0, RA, rfl, ?_⟩
              rwa [(resA.toChildRegion_eq_some _ U_A hUA hchA).2.2]
          · cases hchB : chB with
            | none => exact ((resB.toChildRegion_eq_none _ U_B hUB hchB) ▸ hvB).elim
            | some RB =>
              refine Or.inr ⟨1, RB, rfl, ?_⟩
              rwa [(resB.toChildRegion_eq_some _ U_B hUB hchB).2.2]
    }⟩

end Papers.arxiv_2106_08003
