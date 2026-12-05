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

public import Papers.arxiv_2106_08003.TripodRegions
public import Papers.arxiv_2106_08003.TripodSplitting

/-!
# Embedded Near-Triangulations, Slit Updates, and Arc Extraction

This module packages an intermediate `2`-connected near-triangulation mapped into an ambient
planar triangulation `H` (`EmbedMap`), together with two atomic transformations:

1. `Papers.arxiv_2106_08003.EmbedMap.slitAlong`: slitting along a strictly interior path
   starting at an outer dart, preserving `hdup_outer` (all duplicate preimages lie on the outer
   face), `hadj_in` (every ambient `H`-edge from a strictly interior vertex lifts), and
   BFS-ancestor closure of the outer boundary.
2. `Papers.arxiv_2106_08003.extractArcChild`: extracting the region bounded by a contiguous
   outer arc `Arc` and a single interior dart `e_back` (either empty when `e_back.symm` is already
   outer, or via `PlanarMap.splitAlongChord` + `pullbackRegion`), simultaneously updating the
   remaining `EmbedMap` and carrying forward interior triangle darts.

## Main definitions

* `Papers.arxiv_2106_08003.EmbedMap`: `2`-connected near-triangulation mapped into `H`.
* `Papers.arxiv_2106_08003.ArcExtractResult`: output of `extractArcChild`.

## Main results

* `Papers.arxiv_2106_08003.EmbedMap.slitAlong`: updates an `EmbedMap` through a `SlitPath`.
* `Papers.arxiv_2106_08003.extractArcChild`: extracts an injective child `PullbackRegion` and
  an updated remaining `EmbedMap`, strictly decreasing `innerDartCount` on the child and preserving
  every interior vertex uniquely across `child ⊔ rem`.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-- A `2`-connected near-triangulation `(G, M)` on a finite carrier `W` equipped with a graph
homomorphism `φ : W → V` into an ambient triangulation `H`, whose duplicate preimages all lie on
the outer face, whose strictly interior vertices retain all ambient `H`-neighbors, and whose outer
face is BFS-ancestor-closed relative to the interior. -/
structure EmbedMap {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    (hBFS : H.IsBFSTree T_bfs root) where
  /-- Vertex carrier of the embedded near-triangulation. -/
  W : Type u
  finiteW : Finite W
  /-- Underlying `2`-connected simple graph on `W`. -/
  G : SimpleGraph W
  conn : G.IsVertexConnected 2
  /-- Planar map embedding of `G`. -/
  M : PlanarMap G
  /-- Distinguished outer-face dart of `M`. -/
  d_out : G.Dart
  /-- Oriented dart list traversing the outer face of `M` starting at `d_out`. -/
  L : List G.Dart
  isFaceCycle : IsFaceCycle M d_out L
  nearTri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d
  /-- Graph homomorphism into the ambient graph `H`. -/
  φ : W → V
  φ_adj : ∀ ⦃x y : W⦄, G.Adj x y → H.Adj (φ x) (φ y)
  /-- All collisions under `φ` occur exclusively among outer-face vertices. -/
  dup_outer : ∀ x₁ x₂ : W, x₁ ≠ x₂ → φ x₁ = φ x₂ → onOuter M d_out x₁ ∧ onOuter M d_out x₂
  /-- Strictly interior vertices preserve every ambient `H`-edge inside `G`. -/
  adj_in : ∀ x : W, ¬ onOuter M d_out x → ∀ v : V, H.Adj (φ x) v →
    ∃ y : W, φ y = v ∧ G.Adj x y
  /-- No vertex of `bfsChain hBFS (φ x)` for an outer vertex `x` projects to an interior vertex,
  and `root` itself never projects from an interior vertex. -/
  root_not_in : ∀ x : W, ¬ onOuter M d_out x → φ x ≠ root
  bfs_closed : ∀ x : W, onOuter M d_out x →
    ∀ y : W, ¬ onOuter M d_out y → φ y ∉ bfsChain hBFS (φ x)

namespace EmbedMap

variable {V : Type u} {H T_bfs : SimpleGraph V} {root : V} {hBFS : H.IsBFSTree T_bfs root}

/-- The set of ambient vertices appearing as projections of strictly interior vertices. -/
@[expose] def innerVerts (E : EmbedMap hBFS) : Set V :=
  { v : V | ∃ x : E.W, ¬ onOuter E.M E.d_out x ∧ E.φ x = v }

/-- Membership characterization for `EmbedMap.innerVerts`. -/
theorem mem_innerVerts_iff (E : EmbedMap hBFS) (v : V) :
    v ∈ E.innerVerts ↔ ∃ x : E.W, ¬ onOuter E.M E.d_out x ∧ E.φ x = v := Iff.rfl

/-- Every strictly interior vertex has a unique preimage under `E.φ`. -/
theorem eq_of_not_onOuter_of_φ_eq (E : EmbedMap hBFS) {x₁ x₂ : E.W}
    (hx₁ : ¬ onOuter E.M E.d_out x₁) (hφ : E.φ x₁ = E.φ x₂) : x₁ = x₂ := by
  by_contra hne
  exact hx₁ (E.dup_outer x₁ x₂ hne hφ).1

/-- Outer-face membership equals membership in `E.L.map (·.fst)`. -/
theorem onOuter_iff_mem_L_fst (E : EmbedMap hBFS) (x : E.W) :
    onOuter E.M E.d_out x ↔ x ∈ E.L.map (·.fst) := by
  constructor
  · rintro ⟨d, hsf, rfl⟩
    exact List.mem_map.mpr ⟨d, (E.isFaceCycle.2.2.1 d).mpr hsf, rfl⟩
  · intro hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact ⟨d, (E.isFaceCycle.2.2.1 d).mp hd, rfl⟩

/-- Changing the outer-face dart list (e.g. via rotation) and base dart preserves `EmbedMap`. -/
@[expose] def withCycle (E : EmbedMap hBFS) {d_out' : E.G.Dart} {L' : List E.G.Dart}
    (hsf : E.M.SameFace E.d_out d_out') (hL' : IsFaceCycle E.M d_out' L') : EmbedMap hBFS where
  W := E.W
  finiteW := E.finiteW
  G := E.G
  conn := E.conn
  M := E.M
  d_out := d_out'
  L := L'
  isFaceCycle := hL'
  nearTri := fun d hd ↦ E.nearTri d (fun h ↦ hd (h.trans hsf))
  φ := E.φ
  φ_adj := E.φ_adj
  dup_outer := fun x₁ x₂ hne hφ ↦ by
    have ⟨h1, h2⟩ := E.dup_outer x₁ x₂ hne hφ
    exact ⟨(onOuter_congr_sameFace hsf x₁).mp h1, (onOuter_congr_sameFace hsf x₂).mp h2⟩
  adj_in := fun x hx v hv ↦
    E.adj_in x (fun h ↦ hx ((onOuter_congr_sameFace hsf x).mp h)) v hv
  root_not_in := fun x hx ↦
    E.root_not_in x (fun h ↦ hx ((onOuter_congr_sameFace hsf x).mp h))
  bfs_closed := fun x hx y hy ↦
    E.bfs_closed x ((onOuter_congr_sameFace hsf x).mpr hx)
      y (fun h ↦ hy ((onOuter_congr_sameFace hsf y).mp h))

/-- Vertex projection of `E.withCycle` agrees with `E.φ`. -/
theorem withCycle_φ (E : EmbedMap hBFS) {d_out' : E.G.Dart} {L' : List E.G.Dart}
    (hsf : E.M.SameFace E.d_out d_out') (hL' : IsFaceCycle E.M d_out' L') :
    (E.withCycle hsf hL').φ = E.φ := rfl

/-- Every `v ∈ E.innerVerts` has its entire BFS downward path (relative to `B := (E.innerVerts)ᶜ`)
inside `E.innerVerts`, its `bfsExit` on the outer face of `E`, and every edge of `bfsExit :: P`
lifted to `E.G`! -/
theorem bfsDownPath_lift (E : EmbedMap hBFS) {x : E.W} (hx : ¬ onOuter E.M E.d_out x) :
    let B : Set V := (E.innerVerts)ᶜ
    have hrootB : root ∈ B := fun ⟨z, hz_in, hz_r⟩ ↦ E.root_not_in z hz_in hz_r
    let P_V : List V := bfsDownPath hBFS B hrootB (E.φ x)
    let e_V : V := bfsExit hBFS B hrootB (E.φ x)
    ∃ (b_e : E.G.Dart) (P_W : List E.W),
      b_e ∈ E.L ∧ E.φ b_e.fst = e_V ∧
      P_W.map E.φ = P_V ∧
      P_W.Nodup ∧
      (∀ w ∈ P_W, ¬ onOuter E.M E.d_out w) ∧
      List.IsChain E.G.Adj (b_e.fst :: P_W) ∧
      P_W.getLast? = some x := by
  intro B hrootB P_V e_V
  have hP_ne : P_V ≠ [] := fun h ↦ by
    have hm : E.φ x ∈ B := (bfsDownPath_eq_nil_iff hBFS B hrootB (E.φ x)).mp h
    exact hm ⟨x, hx, rfl⟩
  have hP_in : ∀ v ∈ P_V, v ∈ E.innerVerts := fun v hv ↦ by
    have hnotB := bfsDownPath_not_mem_B hBFS B hrootB hv
    simpa [B] using hnotB
  -- Lift each `v ∈ P_V` to its unique strictly interior preimage in `E.W`.
  let liftIn : ∀ v, v ∈ E.innerVerts → E.W := fun v hv ↦ Classical.choose hv
  have hliftIn_spec : ∀ v (hv : v ∈ E.innerVerts),
      ¬ onOuter E.M E.d_out (liftIn v hv) ∧ E.φ (liftIn v hv) = v := fun v hv ↦
    Classical.choose_spec hv
  let P_W : List E.W :=
    (List.finRange P_V.length).map fun i ↦ liftIn (P_V[i.1]'i.2) (hP_in _ (List.getElem_mem i.2))
  have hPW_len : P_W.length = P_V.length := by simp [P_W]
  have hPW_map : P_W.map E.φ = P_V := by
    apply List.ext_getElem
    · simp [hPW_len]
    · intro i hi1 hi2
      simp only [P_W, List.getElem_map, List.getElem_finRange]
      exact (hliftIn_spec _ _).2
  have hPW_nodup : P_W.Nodup :=
    List.Nodup.of_map E.φ (hPW_map.symm ▸ bfsDownPath_nodup hBFS B hrootB (E.φ x))
  have hPW_in : ∀ w ∈ P_W, ¬ onOuter E.M E.d_out w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < P_V.length := hPW_len ▸ hi
    simp only [P_W, List.getElem_map, List.getElem_finRange]
    exact (hliftIn_spec _ _).1
  have hPW_pos : 0 < P_W.length := by rw [hPW_len]; exact List.length_pos_of_ne_nil hP_ne
  have hP_pos : 0 < P_V.length := List.length_pos_of_ne_nil hP_ne
  -- Lift `e_V` via `E.adj_in` from `P_W[0]`, and verify it lies on `onOuter`.
  have hchain_V : List.IsChain H.Adj (e_V :: P_V) :=
    (bfsDownPath_isChain_adj hBFS B hrootB (E.φ x)).imp (fun _ _ h ↦ hBFS.le h)
  have hadj_e0 : H.Adj (E.φ (P_W[0]'hPW_pos)) e_V := by
    have h0 : E.φ (P_W[0]'hPW_pos) = P_V[0]'hP_pos := by
      simp only [P_W, List.getElem_map, List.getElem_finRange]
      exact (hliftIn_spec _ _).2
    rw [h0]
    exact ((List.isChain_iff_getElem.mp hchain_V) 0 (by simp; omega)).symm
  obtain ⟨u_e, hu_e_φ, hu_e_adj⟩ :=
    E.adj_in (P_W[0]'hPW_pos) (hPW_in _ (List.getElem_mem hPW_pos)) e_V hadj_e0
  have hu_e_outer : onOuter E.M E.d_out u_e := by
    by_contra hnot
    have he_in : e_V ∈ E.innerVerts := ⟨u_e, hnot, hu_e_φ⟩
    exact bfsExit_mem_B hBFS B hrootB (E.φ x) he_in
  obtain ⟨b_e, hb_e_mem, hb_e_fst⟩ := List.mem_map.mp ((E.onOuter_iff_mem_L_fst u_e).mp hu_e_outer)
  refine ⟨b_e, P_W, hb_e_mem, hb_e_fst ▸ hu_e_φ, hPW_map, hPW_nodup, hPW_in, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hb_e_fst]
      exact hu_e_adj.symm
    | succ j =>
      have hj : j + 1 < P_W.length := by simpa using hi
      have hjV : j + 1 < P_V.length := hPW_len ▸ hj
      simp only [List.getElem_cons_succ]
      have hV_adj : H.Adj (E.φ (P_W[j]'(by omega))) (E.φ (P_W[j + 1]'hj)) := by
        have hstep := (List.isChain_iff_getElem.mp hchain_V) (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hstep
        have hf1 : E.φ (P_W[j]'(by omega)) = P_V[j]'(by omega) := by
          simp only [P_W, List.getElem_map, List.getElem_finRange]; exact (hliftIn_spec _ _).2
        have hf2 : E.φ (P_W[j + 1]'hj) = P_V[j + 1]'hjV := by
          simp only [P_W, List.getElem_map, List.getElem_finRange]; exact (hliftIn_spec _ _).2
        rwa [hf1, hf2]
      obtain ⟨y, hy_φ, hy_adj⟩ :=
        E.adj_in (P_W[j]'(by omega)) (hPW_in _ (List.getElem_mem _)) _ hV_adj
      have hy_eq : y = P_W[j + 1]'hj :=
        (E.eq_of_not_onOuter_of_φ_eq (hPW_in _ (List.getElem_mem hj)) hy_φ.symm).symm
      exact hy_eq ▸ hy_adj
  · have hPW_ne : P_W ≠ [] := List.ne_nil_of_length_pos hPW_pos
    rw [List.getLast?_eq_some_getLast hPW_ne]
    congr 1
    apply E.eq_of_not_onOuter_of_φ_eq (hPW_in _ (List.getLast_mem hPW_ne))
    have h1 : E.φ (P_W.getLast hPW_ne) = P_V.getLast hP_ne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [P_W, List.getElem_map, List.getElem_finRange, hPW_len]
      exact (hliftIn_spec _ _).2
    exact h1.trans (bfsDownPath_getLast hBFS B hrootB (fun hm ↦ hm ⟨x, hx, rfl⟩))

/-- Slitting an `EmbedMap` along a strictly interior path `P_W` (whose projection `P_W.map E.φ`
is a downward BFS path from `E.φ b_u.fst`, hence preserves BFS-ancestor closure of the outer
boundary!) produces a new `EmbedMap` with exact outer cycle `S.D_orig' ++ S.D_down ++ S.D_up`. -/
@[expose] def slitAlong (E : EmbedMap hBFS) {b_u : E.G.Dart} {L_rot : List E.G.Dart}
    (hsf_bu : E.M.SameFace E.d_out b_u)
    (P_W : List E.W) (S : SlitPath E.M b_u L_rot P_W)
    (hbfs_P : ∀ w ∈ P_W, ∀ y : E.W, ¬ onOuter E.M b_u y → y ∉ P_W →
      E.φ y ∉ bfsChain hBFS (E.φ w)) :
    EmbedMap hBFS where
  W := S.V'
  finiteW := S.finite'
  G := S.G'
  conn := S.conn'
  M := S.M'
  d_out := S.b_u'
  L := S.D_orig' ++ S.D_down ++ S.D_up
  isFaceCycle := S.isFaceCycle
  nearTri := S.nearTri (fun d hd ↦ E.nearTri d (fun h ↦ hd (h.trans hsf_bu)))
  φ := fun x ↦ E.φ (S.proj x)
  φ_adj := fun _ _ h ↦ E.φ_adj (S.proj_adj h)
  dup_outer := fun x₁ x₂ hne hφ ↦ by
    by_cases hp : S.proj x₁ = S.proj x₂
    · have hds := S.dup_split x₁ x₂ hne hp
      have hmem_outer : ∀ x : S.V', x ∈ S.D_down.map (·.fst) ∨ x ∈ S.D_up.map (·.snd) →
          onOuter S.M' S.b_u' x := by
        intro x hx
        rcases hx with hx | hx
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          exact ⟨d, (S.isFaceCycle.2.2.1 d).mp (by simp [hd]), rfl⟩
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          have hsf := (S.isFaceCycle.2.2.1 d).mp (by simp [hd])
          exact (onOuter_congr_sameFace hsf d.snd).mpr (onOuter_snd S.M' d)
      rcases hds with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hmem_outer x₁ (Or.inl h1), hmem_outer x₂ (Or.inr h2)⟩
      · exact ⟨hmem_outer x₁ (Or.inr h2), hmem_outer x₂ (Or.inl h1)⟩
    · have ⟨h1, h2⟩ := E.dup_outer (S.proj x₁) (S.proj x₂) hp hφ
      exact ⟨(S.onOuter_proj x₁).mpr (Or.inl ((onOuter_congr_sameFace hsf_bu _).mp h1)),
        (S.onOuter_proj x₂).mpr (Or.inl ((onOuter_congr_sameFace hsf_bu _).mp h2))⟩
  adj_in := fun x hx v hv ↦ by
    have hnot_out_p : ¬ onOuter E.M b_u (S.proj x) ∧ S.proj x ∉ P_W := by
      have h := (S.onOuter_proj x).not.mp hx
      push Not at h
      exact h
    have hnot_out_E : ¬ onOuter E.M E.d_out (S.proj x) := fun h ↦
      hnot_out_p.1 ((onOuter_congr_sameFace hsf_bu _).mp h)
    have hnot_dup : P_W ≠ [] → S.proj x ∉ b_u.fst :: P_W.dropLast := by
      intro _ hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · exact hnot_out_p.1 (h1 ▸ ⟨b_u, E.M.sameFace_refl b_u, rfl⟩)
      · exact hnot_out_p.2 (List.dropLast_subset P_W h2)
    have hx_eq : x = S.lift (S.proj x) := S.unique_preimage (S.proj x) hnot_dup x rfl
    obtain ⟨w, hw_φ, hw_adj⟩ := E.adj_in (S.proj x) hnot_out_E v hv
    obtain ⟨y, hy_proj, hy_adj⟩ := S.adj_lift_of_not_dup (S.proj x) hnot_dup w hw_adj
    exact ⟨y, by rw [hy_proj, hw_φ], hx_eq ▸ hy_adj⟩
  root_not_in := fun x hx ↦ by
    have hnot : ¬ onOuter E.M b_u (S.proj x) := fun h ↦
      hx ((S.onOuter_proj x).mpr (Or.inl h))
    exact E.root_not_in (S.proj x) (fun h ↦ hnot ((onOuter_congr_sameFace hsf_bu _).mp h))
  bfs_closed := fun x hx y hy ↦ by
    have hy_not : ¬ onOuter E.M b_u (S.proj y) ∧ S.proj y ∉ P_W := by
      have h := (S.onOuter_proj y).not.mp hy; push Not at h; exact h
    rcases (S.onOuter_proj x).mp hx with hx_out | hx_P
    · exact E.bfs_closed (S.proj x) ((onOuter_congr_sameFace hsf_bu _).mpr hx_out)
        (S.proj y) (fun h ↦ hy_not.1 ((onOuter_congr_sameFace hsf_bu _).mp h))
    · exact hbfs_P (S.proj x) hx_P (S.proj y) hy_not.1 hy_not.2

/-- Vertex projection of `E.slitAlong` equals `E.φ ∘ S.proj`. -/
theorem slitAlong_φ (E : EmbedMap hBFS) {b_u : E.G.Dart} {L_rot : List E.G.Dart}
    (hsf_bu : E.M.SameFace E.d_out b_u) (P_W : List E.W) (S : SlitPath E.M b_u L_rot P_W)
    (hbfs_P : ∀ w ∈ P_W, ∀ y : E.W, ¬ onOuter E.M b_u y → y ∉ P_W →
      E.φ y ∉ bfsChain hBFS (E.φ w)) (x : S.V') :
    (E.slitAlong hsf_bu P_W S hbfs_P).φ x = E.φ (S.proj x) := rfl

/-- Membership in `(E.slitAlong ...).innerVerts` expressed on `S.V'`. -/
theorem mem_slitAlong_innerVerts_iff (E : EmbedMap hBFS) {b_u : E.G.Dart} {L_rot : List E.G.Dart}
    (hsf_bu : E.M.SameFace E.d_out b_u) (P_W : List E.W) (S : SlitPath E.M b_u L_rot P_W)
    (hbfs_P : ∀ w ∈ P_W, ∀ y : E.W, ¬ onOuter E.M b_u y → y ∉ P_W →
      E.φ y ∉ bfsChain hBFS (E.φ w)) (v : V) :
    v ∈ (E.slitAlong hsf_bu P_W S hbfs_P).innerVerts ↔
      ∃ x : S.V', ¬ onOuter S.M' S.b_u' x ∧ E.φ (S.proj x) = v := Iff.rfl

end EmbedMap

/-! ### 2. Extracting an Arc-Bounded Child Region via `ChordSplit` -/

/-- Result of extracting the child region bounded by an outer arc `Arc` (from `d_a.fst` to
`d_b.fst`) and an interior dart `e_back = (d_b.fst → d_a.fst)` from an `EmbedMap`. -/
structure ArcExtractResult {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (E : EmbedMap hBFS) (Arc Rest : List E.G.Dart)
    (e_back : E.G.Dart) where
  /-- Extracted child region (`none` iff `e_back.symm` is already an outer dart). -/
  child : Option (PullbackRegion H (E.φ e_back.fst :: Arc.map (fun d ↦ E.φ d.fst)))
  /-- Updated remaining `EmbedMap` after replacing `Arc` with the single outer edge
  `(e_back.snd → e_back.fst)` (or leaving `E` unchanged when `child = none`). -/
  rem : EmbedMap hBFS
  /-- The single outer dart `(e_back.snd → e_back.fst)` replacing `Arc` in `rem`. -/
  e_rem : rem.G.Dart
  /-- Lifted darts of `Rest` following `e_rem` around the outer cycle of `rem`. -/
  rest_rem : List rem.G.Dart
  rem_cycle_eq : rem.L = e_rem :: rest_rem
  rem_d_out_eq : rem.d_out = e_rem
  e_rem_fst : rem.φ e_rem.fst = E.φ e_back.snd
  e_rem_snd : rem.φ e_rem.snd = E.φ e_back.fst
  rest_rem_len : rest_rem.length = Rest.length
  rest_rem_proj : ∀ (i : ℕ) (hi : i < Rest.length),
    rem.φ (rest_rem[i]'(rest_rem_len ▸ hi)).fst = E.φ (Rest[i]'hi).fst ∧
    rem.φ (rest_rem[i]'(rest_rem_len ▸ hi)).snd = E.φ (Rest[i]'hi).snd
  /-- The interior face of `e_rem.symm` in `rem` projects identically to the interior face of
  `e_back` in `E`! -/
  rem_face_proj : ∀ n : ℕ,
    rem.φ ((rem.M.facePerm ^ n) e_rem.symm).fst = E.φ ((E.M.facePerm ^ n) e_back).fst ∧
    rem.φ ((rem.M.facePerm ^ n) e_rem.symm).snd = E.φ ((E.M.facePerm ^ n) e_back).snd
  /-- Canonical vertex injection from `rem.W` back into `E.W`, preserving `φ`, outer darts,
  and the interior face of `e_rem.symm`. -/
  rem_inj : rem.W → E.W
  rem_inj_injective : Function.Injective rem_inj
  rem_φ_eq : ∀ x, rem.φ x = E.φ (rem_inj x)
  e_rem_inj : rem_inj e_rem.fst = e_back.snd ∧ rem_inj e_rem.snd = e_back.fst
  rest_rem_inj : ∀ (i : ℕ) (hi : i < Rest.length),
    rem_inj (rest_rem[i]'(rest_rem_len ▸ hi)).fst = (Rest[i]'hi).fst ∧
    rem_inj (rest_rem[i]'(rest_rem_len ▸ hi)).snd = (Rest[i]'hi).snd
  rem_face_inj : ∀ n : ℕ,
    rem_inj ((rem.M.facePerm ^ n) e_rem.symm).fst = ((E.M.facePerm ^ n) e_back).fst ∧
    rem_inj ((rem.M.facePerm ^ n) e_rem.symm).snd = ((E.M.facePerm ^ n) e_back).snd
  /-- `rem` has `innerDartCount ≤ E.innerDartCount`, and any `some R` child strictly decreases
  `innerDartCount` by at least `3` and satisfies `bfs_closed`, `root_not_in`, `adj_in`, and
  exact interior-vertex partitioning. -/
  rem_dartCount_le : innerDartCount rem.M rem.d_out ≤ innerDartCount E.M E.d_out
  child_spec : match child with
    | none => rem.innerVerts = E.innerVerts
    | some R =>
      R.dartCount + 3 ≤ innerDartCount E.M E.d_out ∧
      (let R_in : Set V := { v : V | ∃ x : R.S, ¬ onOuter R.M R.d_out x ∧ x.1 = v }
       Disjoint R_in rem.innerVerts ∧
       R_in ∪ rem.innerVerts = E.innerVerts ∧
       (∀ v ∈ R_in, v ≠ root) ∧
       (∀ x : R.S, onOuter R.M R.d_out x → ∀ v ∈ R_in, v ∉ bfsChain hBFS x.1) ∧
       (∀ v ∈ R_in, ∀ w : V, H.Adj v w →
         ∃ (hv : v ∈ R.S) (hw : w ∈ R.S), R.G.Adj ⟨v, hv⟩ ⟨w, hw⟩))

/-- Extract the child region bounded by `Arc` and interior dart `e_back` from an `EmbedMap`. -/
theorem extractArcChild {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (E : EmbedMap hBFS)
    {Arc Rest : List E.G.Dart} {d_a d_b e_back : E.G.Dart}
    (hL_eq : E.L = Arc ++ Rest)
    (hArc_head : Arc.head? = some d_a) (hRest_head : Rest.head? = some d_b)
    (hfb : e_back.fst = d_b.fst) (hsb : e_back.snd = d_a.fst)
    (hnot_e : ¬ E.M.SameFace E.d_out e_back)
    (hnodup_φ : ((e_back.fst :: Arc.map (·.fst)).map E.φ).Nodup) :
    Nonempty (ArcExtractResult E Arc Rest e_back) := by
  let _ : Finite E.W := E.finiteW
  let _ : Finite E.G.Dart := E.M.finite_dart
  have hArc_ne : Arc ≠ [] := fun h ↦ by simp [h] at hArc_head
  have hRest_ne : Rest ≠ [] := fun h ↦ by simp [h] at hRest_head
  have hArc_pos : 0 < Arc.length := List.length_pos_of_ne_nil hArc_ne
  have hRest_pos : 0 < Rest.length := List.length_pos_of_ne_nil hRest_ne
  have hda_eq : Arc[0]'hArc_pos = d_a := by
    cases Arc with
    | nil => exact (hArc_ne rfl).elim
    | cons _ _ => exact Option.some.inj hArc_head
  have hdb_eq : Rest[0]'hRest_pos = d_b := by
    cases Rest with
    | nil => exact (hRest_ne rfl).elim
    | cons _ _ => exact Option.some.inj hRest_head
  have hcyc_ar : IsFaceCycle E.M E.d_out (Arc ++ Rest) := hL_eq ▸ E.isFaceCycle
  have hsf_da : E.M.SameFace E.d_out d_a :=
    (hcyc_ar.2.2.1 d_a).mp (List.mem_append_left _ (hda_eq ▸ List.getElem_mem hArc_pos))
  have hsf_db : E.M.SameFace E.d_out d_b :=
    (hcyc_ar.2.2.1 d_b).mp (List.mem_append_right _ (hdb_eq ▸ List.getElem_mem hRest_pos))
  by_cases hsym : E.M.SameFace E.d_out e_back.symm
  · -- Case 1: `e_back.symm` is ALREADY on the outer face, so `Arc = [e_back.symm]`!
    have hda_es : d_a = e_back.symm :=
      E.M.eq_of_sameFace_of_fst_eq E.conn (hsf_da.symm.trans hsym) hsb.symm
    have hArc_len1 : Arc.length = 1 := by
      by_contra hne1
      have hgt1 : 1 < Arc.length := by omega
      have hfp : E.M.facePerm d_a = Arc[1]'hgt1 := by
        have h1 := hcyc_ar.2.2.2 0 (by simp; omega)
        rw [List.getElem_append_left hArc_pos, hda_eq] at h1
        have hmod : (0 + 1) % (Arc ++ Rest).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
        simpa only [hmod, List.getElem_append_left hgt1] using h1
      have hfst1 : (Arc[1]'hgt1).fst = d_b.fst := by
        rw [← hfp, E.M.facePerm_fst, hda_es]; exact hfb
      have hnd := hcyc_ar.fst_nodup E.conn
      have ha1 : ((Arc ++ Rest).map (·.fst))[1]'(by simp; omega) = d_b.fst := by
        simp only [List.getElem_map, List.getElem_append_left hgt1, hfst1]
      have hb0 : ((Arc ++ Rest).map (·.fst))[Arc.length]'(by simp; omega) = d_b.fst := by
        simp only [List.getElem_map, List.getElem_append_right le_rfl, Nat.sub_self, hdb_eq]
      have := (List.Nodup.getElem_inj_iff hnd).mp (ha1.trans hb0.symm)
      omega
    have hArc_eq : Arc = [e_back.symm] := by
      cases h : Arc with
      | nil => exact (hArc_ne h).elim
      | cons x tl =>
        cases tl with
        | cons _ _ => simp [h] at hArc_len1
        | nil =>
          have hx : x = d_a := Option.some.inj (by simpa [h] using hArc_head)
          rw [hx, hda_es]
    let rem := E.withCycle hsym (by rw [hArc_eq] at hcyc_ar; exact hcyc_ar.change_base hsym)
    refine ⟨{
      child := none
      rem := rem
      e_rem := e_back.symm
      rest_rem := Rest
      rem_cycle_eq := rfl
      rem_d_out_eq := rfl
      e_rem_fst := rfl
      e_rem_snd := rfl
      rest_rem_len := rfl
      rest_rem_proj := fun _ _ ↦ ⟨rfl, rfl⟩
      rem_face_proj := fun n ↦ by
        simp only [rem, EmbedMap.withCycle, Dart.symm_symm]; exact ⟨rfl, rfl⟩
      rem_inj := id
      rem_inj_injective := Function.injective_id
      rem_φ_eq := fun _ ↦ rfl
      e_rem_inj := ⟨rfl, rfl⟩
      rest_rem_inj := fun _ _ ↦ ⟨rfl, rfl⟩
      rem_face_inj := fun n ↦ by
        simp only [rem, EmbedMap.withCycle, Dart.symm_symm, id_eq]; exact ⟨rfl, rfl⟩
      rem_dartCount_le := le_of_eq (Nat.card_congr
        { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsym.symm.trans h)⟩
          invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsym.trans h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      child_spec := by
        ext v
        simp only [EmbedMap.innerVerts, Set.mem_ofPred_eq, rem, EmbedMap.withCycle]
        constructor <;> rintro ⟨x, hx, rfl⟩
        · exact ⟨x, fun h ↦ hx ((onOuter_congr_sameFace hsym x).mp h), rfl⟩
        · exact ⟨x, fun h ↦ hx ((onOuter_congr_sameFace hsym x).mpr h), rfl⟩
    }⟩
  · -- Case 2: `e_back` is a genuine internal chord; split along `e_back`!
    have hcyc_ra : IsFaceCycle E.M d_b (Rest ++ Arc) :=
      (IsFaceCycle.rotate hcyc_ar).change_base hsf_db
    have hface_ba : E.M.SameFace d_b d_a := hsf_db.symm.trans hsf_da
    have hnot_e' : ¬ E.M.SameFace d_b e_back := fun h ↦ hnot_e (hsf_db.trans h)
    have hnot_es' : ¬ E.M.SameFace d_b e_back.symm := fun h ↦ hsym (hsf_db.trans h)
    obtain ⟨cs⟩ := E.M.splitAlongChord E.conn hface_ba hfb.symm hsb.symm hnot_e' hnot_es'
    let e₁ : (E.G.induce cs.V₁).Dart :=
      ⟨(⟨e_back.snd, cs.e_snd_mem₁⟩, ⟨e_back.fst, cs.e_fst_mem₁⟩), e_back.adj.symm⟩
    let e₂ : (E.G.induce cs.V₂).Dart :=
      ⟨(⟨e_back.fst, cs.e_fst_mem₂⟩, ⟨e_back.snd, cs.e_snd_mem₂⟩), e_back.adj⟩
    obtain ⟨⟨Rest', hRest'_map, hcyc₁⟩, ⟨Arc', hArc'_map, hcyc₂⟩, hcard₁, hcard₂⟩ :=
      chordSplit_outerCycles E.conn hcyc_ra hRest_head hArc_head hfb.symm hsb.symm cs
    have ⟨htri₁, htri₂⟩ := chordSplit_nearTri cs (fun d hd ↦
      E.nearTri d (fun h ↦ hd (h.trans hsf_db)))
    -- Build `rem : EmbedMap hBFS` on `cs.V₁`.
    have honOuter₁ : ∀ v : cs.V₁, onOuter cs.M₁ e₁ v ↔ onOuter E.M E.d_out v.1 := fun v ↦
      (chordSplit_onOuter_iff₁ hface_ba hfb.symm hsb.symm cs v).trans
        (onOuter_congr_sameFace hsf_db.symm v.1)
    have honOuter₂ : ∀ v : cs.V₂, onOuter cs.M₂ e₂ v ↔ onOuter E.M E.d_out v.1 := fun v ↦
      (chordSplit_onOuter_iff₂ hface_ba hfb.symm hsb.symm cs v).trans
        (onOuter_congr_sameFace hsf_db.symm v.1)
    have hnot_V₂_of_in₁ : ∀ v : cs.V₁, ¬ onOuter cs.M₁ e₁ v → v.1 ∉ cs.V₂ := by
      intro v hv hv2
      have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨v.2, hv2⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with h1 | h2
      · exact hv ((honOuter₁ v).mpr (h1.symm ▸ hfb ▸ ⟨d_b, hsf_db, rfl⟩))
      · exact hv ((honOuter₁ v).mpr (h2.symm ▸ hsb ▸ ⟨d_a, hsf_da, rfl⟩))
    have hnot_V₁_of_in₂ : ∀ v : cs.V₂, ¬ onOuter cs.M₂ e₂ v → v.1 ∉ cs.V₁ := by
      intro v hv hv1
      have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1, v.2⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with h1 | h2
      · exact hv ((honOuter₂ v).mpr (h1.symm ▸ hfb ▸ ⟨d_b, hsf_db, rfl⟩))
      · exact hv ((honOuter₂ v).mpr (h2.symm ▸ hsb ▸ ⟨d_a, hsf_da, rfl⟩))
    let rem : EmbedMap hBFS :=
      { W := cs.V₁
        finiteW := inferInstance
        G := E.G.induce cs.V₁
        conn := cs.conn₁
        M := cs.M₁
        d_out := e₁
        L := e₁ :: Rest'
        isFaceCycle := hcyc₁
        nearTri := htri₁
        φ := fun x ↦ E.φ x.1
        φ_adj := fun _ _ h ↦ E.φ_adj h
        dup_outer := fun x₁ x₂ hne hφ ↦ by
          have ⟨h1, h2⟩ := E.dup_outer x₁.1 x₂.1 (fun h ↦ hne (Subtype.ext h)) hφ
          exact ⟨(honOuter₁ x₁).mpr h1, (honOuter₁ x₂).mpr h2⟩
        adj_in := fun x hx v hv ↦ by
          have hx_out : ¬ onOuter E.M E.d_out x.1 := fun h ↦ hx ((honOuter₁ x).mpr h)
          obtain ⟨y, hy_φ, hy_adj⟩ := E.adj_in x.1 hx_out v hv
          rcases cs.adj_subset hy_adj with ⟨_, hy1⟩ | ⟨hx2, _⟩
          · exact ⟨⟨y, hy1⟩, hy_φ, hy_adj⟩
          · exact (hnot_V₂_of_in₁ x hx hx2).elim
        root_not_in := fun x hx ↦ E.root_not_in x.1 (fun h ↦ hx ((honOuter₁ x).mpr h))
        bfs_closed := fun x hx y hy ↦
          E.bfs_closed x.1 ((honOuter₁ x).mp hx) y.1 (fun h ↦ hy ((honOuter₁ y).mpr h)) }
    -- Prove `E.φ ∘ Subtype.val` is INJECTIVE on `cs.V₂` using `dup_outer` + `hnodup_φ`!
    have hφ₂_inj : Function.Injective (fun x : cs.V₂ ↦ E.φ x.1) := by
      intro x₁ x₂ hφ
      by_contra hne
      have ⟨h1, h2⟩ := E.dup_outer x₁.1 x₂.1 (fun h ↦ hne (Subtype.ext h)) hφ
      have ho1 : onOuter cs.M₂ e₂ x₁ := (honOuter₂ x₁).mpr h1
      have ho2 : onOuter cs.M₂ e₂ x₂ := (honOuter₂ x₂).mpr h2
      have hmem_list : ∀ z : cs.V₂, onOuter cs.M₂ e₂ z → z.1 ∈ e_back.fst :: Arc.map (·.fst) := by
        intro z ⟨d, hd, hfst⟩
        subst hfst
        have hd_m := (hcyc₂.2.2.1 d).mpr hd
        simp only [List.mem_cons] at hd_m
        rcases hd_m with rfl | hd'
        · exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨dartIncl E.G cs.V₂ d, ?_, rfl⟩)
          rw [← hArc'_map]
          exact List.mem_map_of_mem hd'
      have hx1_m := hmem_list x₁ ho1
      have hx2_m := hmem_list x₂ ho2
      have hinj_on := (List.nodup_map_iff_inj_on
        (List.Nodup.of_map E.φ hnodup_φ)).mp hnodup_φ
      exact hne (Subtype.ext (hinj_on x₁.1 hx1_m x₂.1 hx2_m hφ))
    -- Pull back `(cs.M₂, e₂ :: Arc')` to a `PullbackRegion`!
    have hmap_fst₂ : (e₂ :: Arc').map (fun d ↦ E.φ d.fst.1) =
        E.φ e_back.fst :: Arc.map (fun d ↦ E.φ d.fst) := by
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨rfl, ?_⟩
      rw [← hArc'_map, List.map_map]
      rfl
    let R_raw := pullbackRegion cs.conn₂ cs.M₂ hcyc₂ htri₂ (fun x : cs.V₂ ↦ E.φ x.1) hφ₂_inj
      (fun _ _ h ↦ E.φ_adj h)
    let R : PullbackRegion H (E.φ e_back.fst :: Arc.map (fun d ↦ E.φ d.fst)) :=
      { S := R_raw.S
        G := R_raw.G
        hle := R_raw.hle
        conn := R_raw.conn
        M := R_raw.M
        d_out := R_raw.d_out
        L := R_raw.L
        isFaceCycle := R_raw.isFaceCycle
        nearTri := R_raw.nearTri
        outer_fst := R_raw.outer_fst.trans hmap_fst₂
        dartCount := R_raw.dartCount
        innerDartCount_eq := R_raw.innerDartCount_eq }
    -- Exact `innerDartCount` equality between base `E.d_out` and `d_b`.
    have hdc_db : innerDartCount E.M d_b = innerDartCount E.M E.d_out :=
      Nat.card_congr
        { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_db.symm.trans h)⟩
          invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_db.trans h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hRest'_len : Rest'.length = Rest.length := by
      have := congrArg List.length hRest'_map; simpa using this
    have hcard_R : R.dartCount = innerDartCount cs.M₂ e₂ := rfl
    -- Characterize `R_in` directly in terms of `cs.V₂`.
    let eV : cs.V₂ ≃ R.S := Equiv.ofInjective (fun x : cs.V₂ ↦ E.φ x.1) hφ₂_inj
    let eG : E.G.induce cs.V₂ ≃g R.G :=
      { toEquiv := eV
        map_rel_iff' := fun {a b} ↦ by
          change (E.G.induce cs.V₂).Adj (eV.symm (eV a)) (eV.symm (eV b)) ↔ _
          simp }
    have ho_iff : ∀ y : cs.V₂,
        onOuter R.M R.d_out (eV y) ↔ onOuter cs.M₂ e₂ y := fun y ↦ by
      change onOuter (cs.M₂.ofIso eG) (PlanarMap.dartEquivOfIso eG e₂) (eV y) ↔ _
      constructor
      · rintro ⟨d, hd, hfst⟩
        obtain ⟨d₀, rfl⟩ := (PlanarMap.dartEquivOfIso eG).surjective d
        refine ⟨d₀, (PlanarMap.ofIso_sameFace_iff eG cs.M₂ e₂ d₀).mp hd, ?_⟩
        exact eV.injective hfst
      · rintro ⟨d₀, hd₀, rfl⟩
        exact ⟨PlanarMap.dartEquivOfIso eG d₀,
          (PlanarMap.ofIso_sameFace_iff eG cs.M₂ e₂ d₀).mpr hd₀, rfl⟩
    have hR_in_iff : ∀ v : V,
        (∃ x : R.S, ¬ onOuter R.M R.d_out x ∧ x.1 = v) ↔
          ∃ y : cs.V₂, ¬ onOuter cs.M₂ e₂ y ∧ E.φ y.1 = v := by
      intro v
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨eV.symm x, fun h ↦ hx ?_, congrArg Subtype.val (eV.apply_symm_apply x)⟩
        have h1 := (ho_iff (eV.symm x)).mpr h
        rwa [eV.apply_symm_apply] at h1
      · rintro ⟨y, hy, rfl⟩
        exact ⟨eV y, fun h ↦ hy ((ho_iff y).mp h), rfl⟩
    have hrem_face_inj : ∀ n : ℕ,
        ((rem.M.facePerm ^ n) e₁.symm).fst.1 = ((E.M.facePerm ^ n) e_back).fst ∧
        ((rem.M.facePerm ^ n) e₁.symm).snd.1 = ((E.M.facePerm ^ n) e_back).snd := by
      intro n
      have hnot_symm : ¬ cs.M₁.SameFace e₁.symm e₁ := fun h ↦
        hcyc₁.not_sameFace_symm cs.conn₁ (List.mem_cons_self ..) h.symm
      have hpow := (cs.inner₁_pow_eq e₁.symm hnot_symm).2 n
      have hdeq : dartIncl E.G cs.V₁ e₁.symm = e_back := by
        apply Dart.ext; apply Prod.ext <;> rfl
      rw [hdeq] at hpow
      exact ⟨congrArg (fun d : E.G.Dart ↦ d.fst) hpow,
        congrArg (fun d : E.G.Dart ↦ d.snd) hpow⟩
    have hrem_face : ∀ n : ℕ,
        rem.φ ((rem.M.facePerm ^ n) e₁.symm).fst = E.φ ((E.M.facePerm ^ n) e_back).fst ∧
        rem.φ ((rem.M.facePerm ^ n) e₁.symm).snd = E.φ ((E.M.facePerm ^ n) e_back).snd := fun n ↦
      ⟨congrArg E.φ (hrem_face_inj n).1, congrArg E.φ (hrem_face_inj n).2⟩
    have hrest_inj : ∀ (i : ℕ) (hi : i < Rest.length),
        (Rest'[i]'(hRest'_len ▸ hi)).fst.1 = (Rest[i]'hi).fst ∧
        (Rest'[i]'(hRest'_len ▸ hi)).snd.1 = (Rest[i]'hi).snd := fun i hi ↦ by
      have h1 : dartIncl E.G cs.V₁ (Rest'[i]'(hRest'_len ▸ hi)) = Rest[i]'hi := by
        have hm : (Rest'.map (dartIncl E.G cs.V₁))[i]'(by simp [hRest'_len, hi]) =
            dartIncl E.G cs.V₁ (Rest'[i]'(hRest'_len ▸ hi)) := List.getElem_map _
        rw [← hm]
        simp only [hRest'_map]
      exact ⟨congrArg (fun d : E.G.Dart ↦ d.fst) h1,
        congrArg (fun d : E.G.Dart ↦ d.snd) h1⟩
    refine ⟨{
      child := some R
      rem := rem
      e_rem := e₁
      rest_rem := Rest'
      rem_cycle_eq := rfl
      rem_d_out_eq := rfl
      e_rem_fst := rfl
      e_rem_snd := rfl
      rest_rem_len := hRest'_len
      rest_rem_proj := fun i hi ↦
        ⟨congrArg E.φ (hrest_inj i hi).1, congrArg E.φ (hrest_inj i hi).2⟩
      rem_face_proj := hrem_face
      rem_inj := Subtype.val
      rem_inj_injective := Subtype.val_injective
      rem_φ_eq := fun _ ↦ rfl
      e_rem_inj := ⟨rfl, rfl⟩
      rest_rem_inj := hrest_inj
      rem_face_inj := hrem_face_inj
      rem_dartCount_le := Nat.le_of_add_right_le (hcard₁.trans_eq hdc_db)
      child_spec := by
        refine ⟨hcard_R.symm ▸ (hcard₂.trans_eq hdc_db), ?_, ?_, ?_, ?_, ?_⟩
        · -- Disjointness of `R_in` and `rem.innerVerts`.
          rw [Set.disjoint_left]
          intro v hvR hvRem
          obtain ⟨y, hy_in, hy_φ⟩ := (hR_in_iff v).mp hvR
          obtain ⟨x, hx_in, hx_φ⟩ := hvRem
          have hxy : x.1 = y.1 :=
            E.eq_of_not_onOuter_of_φ_eq (fun h ↦ hx_in ((honOuter₁ x).mpr h)) (hx_φ.trans hy_φ.symm)
          exact hnot_V₂_of_in₁ x hx_in (hxy ▸ y.2)
        · -- Exact cover `R_in ∪ rem.innerVerts = E.innerVerts`.
          ext v
          simp only [Set.mem_union, Set.mem_ofPred_eq, hR_in_iff, EmbedMap.innerVerts]
          constructor
          · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
            · exact ⟨y.1, fun h ↦ hy ((honOuter₂ y).mpr h), rfl⟩
            · exact ⟨x.1, fun h ↦ hx ((honOuter₁ x).mpr h), rfl⟩
          · rintro ⟨z, hz, rfl⟩
            have hcov : z ∈ cs.V₁ ∪ cs.V₂ := cs.union_eq.symm ▸ Set.mem_univ z
            rcases hcov with hz1 | hz2
            · right; exact ⟨⟨z, hz1⟩, fun h ↦ hz ((honOuter₁ ⟨z, hz1⟩).mp h), rfl⟩
            · left; exact ⟨⟨z, hz2⟩, fun h ↦ hz ((honOuter₂ ⟨z, hz2⟩).mp h), rfl⟩
        · -- `v ≠ root` for `v ∈ R_in`.
          intro v hv
          obtain ⟨y, hy, rfl⟩ := (hR_in_iff v).mp hv
          exact E.root_not_in y.1 (fun h ↦ hy ((honOuter₂ y).mpr h))
        · -- `bfs_closed` on `R`.
          intro x hx v hv
          obtain ⟨y, hy, rfl⟩ := (hR_in_iff v).mp hv
          have hx' : onOuter R.M R.d_out (eV (eV.symm x)) := by rwa [eV.apply_symm_apply]
          have hz_out : onOuter cs.M₂ e₂ (eV.symm x) := (ho_iff (eV.symm x)).mp hx'
          have hz_eq : E.φ (eV.symm x).1 = x.1 := congrArg Subtype.val (eV.apply_symm_apply x)
          rw [← hz_eq]
          exact E.bfs_closed (eV.symm x).1 ((honOuter₂ _).mp hz_out)
            y.1 (fun h ↦ hy ((honOuter₂ y).mpr h))
        · -- `adj_in` on `R`.
          intro v hv w hvw
          obtain ⟨y, hy_in, rfl⟩ := (hR_in_iff v).mp hv
          have hy_outE : ¬ onOuter E.M E.d_out y.1 := fun h ↦ hy_in ((honOuter₂ y).mpr h)
          obtain ⟨z, hz_φ, hz_adj⟩ := E.adj_in y.1 hy_outE w hvw
          rcases cs.adj_subset hz_adj with ⟨hy1, _⟩ | ⟨_, hz2⟩
          · exact (hnot_V₁_of_in₂ y hy_in hy1).elim
          · refine ⟨⟨y, rfl⟩, ⟨⟨z, hz2⟩, hz_φ⟩, ?_⟩
            have hz_eq : (⟨w, ⟨⟨z, hz2⟩, hz_φ⟩⟩ : R.S) = eV ⟨z, hz2⟩ :=
              Subtype.ext hz_φ.symm
            change R.G.Adj (eV y) ⟨w, ⟨⟨z, hz2⟩, hz_φ⟩⟩
            rw [hz_eq]
            exact eG.map_rel_iff.mpr hz_adj
    }⟩

end Papers.arxiv_2106_08003
