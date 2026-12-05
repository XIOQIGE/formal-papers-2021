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


public import Papers.arxiv_2106_08003.PlanarThreeTreeFaces

/-!
# Five Queue Pages for Maximal Planar 3-Trees

This module defines the five queue pages `stackQueuePages` (`Q_0, …, Q_4`) for `stackGraph T`
under `stackLayoutOrder`, proves coverage (`stackGraph_le_iSup_stackQueuePages`), the queue-page
property (`stackQueuePages_isQueuePage`), the `5`-queue bound
(`stackGraph_hasQueueNumberLe_five`), and the unique-earlier-binding-neighbor property
(`unique_prev_neighbor_binding`, `main.tex:635`).
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

section QueuePages

/-- Role vertex index (`0` = top/`Q_2`, `1` = mid/`Q_3`, `2` = bot/`Q_4`) of a Type-3 child face
`q ∈ type3ChildFaces (subtreeAt par)` inside `faceDrawing T par`. -/
@[expose] noncomputable def faceRoleIdx (T : StackTree) (par : FacePos T)
    (q : FacePos (subtreeAt par)) (hq : q ∈ type3ChildFaces (subtreeAt par)) (s : Fin 3) :
    Fin (type3Verts (subtreeAt par)).length :=
  let hm := three_le_length_of_mem_type3ChildFaces T par hq
  let D := faceDrawing T par hm
  let tri := innerTriOfChildFace T par q hq
  match s with
  | 0 => D.topVertex tri
  | 1 => D.midVertex tri
  | 2 => D.botVertex tri

/-- Boundary vertex of a Type-3 face `p ∈ type3FacesAt T j` with role `s`
(`0` = top/`Q_2`, `1` = mid/`Q_3`, `2` = bot/`Q_4`). -/
@[expose] noncomputable def faceRoleVert (T : StackTree) : ℕ → FacePos T → Fin 3 → StackVert T
  | 0, _, s => Sum.inl s
  | j + 1, p, s =>
    let _ := Classical.dec
    if hp : p ∈ type3FacesAt T (j + 1) then
      have hex : ∃ par : FacePos T, par ∈ type3FacesAt T j ∧
          ∃ q : FacePos (subtreeAt par), q ∈ type3ChildFaces (subtreeAt par) ∧
            p = liftPosAt par q := by
        obtain ⟨par, hpar, q, hq, heq⟩ := by simpa [type3FacesAt_succ] using hp
        exact ⟨par, hpar, q, hq, heq.symm⟩
      let par := Classical.choose hex
      let hpar := Classical.choose_spec hex
      let q := Classical.choose hpar.2
      let hq := (Classical.choose_spec hpar.2).1
      Sum.inr (liftNodeAt par ((type3Verts (subtreeAt par)).get (faceRoleIdx T par q hq s)))
    else Sum.inl 0

theorem faceRoleVert_zero (T : StackTree) (p : FacePos T) (s : Fin 3) :
    faceRoleVert T 0 p s = Sum.inl s := rfl

/-- Explicit formula for `faceRoleVert T (j + 1) (liftPosAt par q) s`. -/
theorem faceRoleVert_liftPosAt (T : StackTree) {j : ℕ} {par : FacePos T}
    (hpar : par ∈ type3FacesAt T j) {q : FacePos (subtreeAt par)}
    (hq : q ∈ type3ChildFaces (subtreeAt par)) (s : Fin 3) :
    let hm := three_le_length_of_mem_type3ChildFaces T par hq
    let D := faceDrawing T par hm
    let tri := innerTriOfChildFace T par q hq
    faceRoleVert T (j + 1) (liftPosAt par q) s =
      Sum.inr (liftNodeAt par ((type3Verts (subtreeAt par)).get
        (match s with
        | 0 => D.topVertex tri
        | 1 => D.midVertex tri
        | 2 => D.botVertex tri))) := by
  have hp : liftPosAt par q ∈ type3FacesAt T (j + 1) := by
    simp only [type3FacesAt_succ, List.mem_flatMap, List.mem_map]
    exact ⟨par, hpar, q, hq, rfl⟩
  dsimp only [faceRoleVert]
  simp only [hp, ↓reduceDIte]
  set hex : ∃ par' : FacePos T, par' ∈ type3FacesAt T j ∧
      ∃ q' : FacePos (subtreeAt par'), q' ∈ type3ChildFaces (subtreeAt par') ∧
        liftPosAt par q = liftPosAt par' q' := by
    obtain ⟨par', hpar', q', hq', heq⟩ := by simpa [type3FacesAt_succ] using hp
    exact ⟨par', hpar', q', hq', heq.symm⟩
  set par' := Classical.choose hex
  have hpar' := Classical.choose_spec hex
  set q' := Classical.choose hpar'.2
  have hq' := Classical.choose_spec hpar'.2
  obtain ⟨hpeq, hqeq⟩ := type3FacesAt_parent_unique T hpar'.1 hpar hq'.2.symm
  have htr : ∀ (p₁ p₂ : FacePos T) (hp₁ : p₁ = p₂)
      (r₁ : FacePos (subtreeAt p₁)) (r₂ : FacePos (subtreeAt p₂))
      (hr₁ : r₁ ∈ type3ChildFaces (subtreeAt p₁)) (hr₂ : r₂ ∈ type3ChildFaces (subtreeAt p₂)),
      HEq r₁ r₂ →
      (Sum.inr (liftNodeAt p₁
        ((type3Verts (subtreeAt p₁)).get (faceRoleIdx T p₁ r₁ hr₁ s))) : StackVert T) =
      Sum.inr (liftNodeAt p₂
        ((type3Verts (subtreeAt p₂)).get (faceRoleIdx T p₂ r₂ hr₂ s))) := by
    intro p₁ p₂ hp₁ r₁ r₂ hr₁ hr₂ hre
    subst hp₁
    have hreq : r₁ = r₂ := eq_of_heq hre
    subst hreq
    rfl
  exact htr par' par hpeq q' q hq'.1 hq hqeq

/-- Every vertex of `faceVerts T p` for `p ∈ type3FacesAt T j` equals `faceRoleVert T j p s` for
some `s : Fin 3`. -/
theorem memTriple_faceVerts_iff_faceRoleVert (T : StackTree) {j : ℕ} {p : FacePos T}
    (hp : p ∈ type3FacesAt T j) (u : StackVert T) :
    memTriple u (faceVerts T p) ↔ ∃ s : Fin 3, u = faceRoleVert T j p s := by
  cases j with
  | zero =>
    simp only [type3FacesAt_zero, List.mem_singleton] at hp; subst hp
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨s, rfl⟩; fin_cases s <;> simp [faceRoleVert_zero, faceVerts_here, memTriple_mk]
  | succ j =>
    simp only [type3FacesAt_succ, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨par, hpar, q, hq, rfl⟩ := hp
    let hm := three_le_length_of_mem_type3ChildFaces T par hq
    let D := faceDrawing T par hm
    let tri := innerTriOfChildFace T par q hq
    have ⟨hset, _, _⟩ := D.top_mid_bot_spec tri
    constructor
    · intro hmem
      have hfv : faceVerts T (liftPosAt par q) =
          faceVertsAt (Sum.inr ∘ liftNodeAt par) (faceVerts T par).1
            (faceVerts T par).2.1 (faceVerts T par).2.2 q :=
        faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) par q
      have hvm := type3ChildFaces_verts_mem (subtreeAt par) (Sum.inr ∘ liftNodeAt par)
        (faceVerts T par).1 (faceVerts T par).2.1 (faceVerts T par).2.2 hq
      rw [← hfv] at hvm
      have ⟨w, hw, hwe⟩ : ∃ w ∈ type3Verts (subtreeAt par), Sum.inr (liftNodeAt par w) = u := by
        rcases hmem with rfl | rfl | rfl
        · exact hvm.1
        · exact hvm.2.1
        · exact hvm.2.2
      let i : Fin (type3Verts (subtreeAt par)).length :=
        ⟨(type3Verts (subtreeAt par)).idxOf w, List.idxOf_lt_length_iff.mpr hw⟩
      have hget : (type3Verts (subtreeAt par)).get i = w := by simp [i]
      have hi_mem : i = tri.a ∨ i = tri.b ∨ i = tri.c :=
        (innerTriOfChildFace_mem_iff T par q hq i).mpr (by rwa [hget, hwe])
      have hi_tmb : i = D.topVertex tri ∨ i = D.midVertex tri ∨ i = D.botVertex tri := by
        have h1 : i ∈ ({tri.a, tri.b, tri.c} : Set _) := by simpa using hi_mem
        rw [← hset] at h1; simpa using h1
      rcases hi_tmb with h | h | h
      · exact ⟨0, by rw [faceRoleVert_liftPosAt T hpar hq 0, ← h, hget, hwe]⟩
      · exact ⟨1, by rw [faceRoleVert_liftPosAt T hpar hq 1, ← h, hget, hwe]⟩
      · exact ⟨2, by rw [faceRoleVert_liftPosAt T hpar hq 2, ← h, hget, hwe]⟩
    · rintro ⟨s, rfl⟩
      rw [faceRoleVert_liftPosAt T hpar hq s]
      apply (innerTriOfChildFace_mem_iff T par q hq _).mp
      have hmem_s : (match s with
          | 0 => D.topVertex tri
          | 1 => D.midVertex tri
          | 2 => D.botVertex tri) ∈
            ({D.topVertex tri, D.midVertex tri, D.botVertex tri} : Set _) := by
        fin_cases s <;> simp
      rw [hset] at hmem_s; simpa using hmem_s

/-- Every edge of `stackGraph T` connecting a level-`j` vertex `u` to a level-`(j + 1)` vertex
`v = Sum.inr x` connects `u` to a boundary vertex `faceVerts T (nodeCompFace T x)`. -/
theorem memTriple_nodeCompFace_of_adj_level_lt (T : StackTree) {u : StackVert T}
    {x : StackNode T} (hadj : (stackGraph T).Adj u (Sum.inr x))
    (hlt : stackLevel T u < stackLevel T (Sum.inr x)) :
    memTriple u (faceVerts T (nodeCompFace T x)) := by
  have hnot_u : ∀ y : StackNode T, u = Sum.inr y → ¬ memTriple (Sum.inr x) (parentTri T y) := by
    rintro y rfl hmem
    have hle := lemma_parent_child T y hmem
    rw [← stackLevel_eq_peelingDist, ← stackLevel_eq_peelingDist] at hle
    omega
  have hmem_x : memTriple u (parentTri T x) := by
    cases u with
    | inl i => exact hadj
    | inr y =>
      rcases hadj with h | h
      · exact h
      · exact (hnot_u y rfl h).elim
  -- `parentTri T x` lies inside `faceVerts T p ∪ {Sum.inr (liftNodeAt p w) | w}`.
  -- Since `u` has level `< j + 1`, `u` cannot be inside `subtreeAt p` (all have level `≥ j + 1`).
  set p := nodeCompFace T x
  have hp_m := nodeCompFace_mem_faces T x
  have hx_in := nodeCompFace_inSubFace T x
  have hspec := type3FacesAt_level_spec T (stackLevel T (Sum.inr x) - 1) p hp_m
  have hparent_sub : ∀ {t : StackTree} (emb : StackNode t → StackVert T) (a b c : StackVert T)
      (q : FacePos t) (z : StackVert T),
      memTriple z (faceVertsAt emb a b c q) →
      (z = a ∨ z = b ∨ z = c ∨ ∃ w : StackNode t, emb w = z) := by
    intro t; induction t with
    | leaf =>
      intro _ a b c q z hz; cases q
      rcases hz with rfl | rfl | rfl <;> tauto
    | node t0 t1 t2 ih0 ih1 ih2 =>
      intro emb a b c q z hz
      cases q with
      | here => rcases hz with rfl | rfl | rfl <;> tauto
      | go0 q0 =>
        rcases ih0 (emb ∘ .child0) a b (emb .root) q0 z hz with
          rfl | rfl | rfl | ⟨w, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨.child0 w, rfl⟩))
      | go1 q1 =>
        rcases ih1 (emb ∘ .child1) b c (emb .root) q1 z hz with
          rfl | rfl | rfl | ⟨w, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨.child1 w, rfl⟩))
      | go2 q2 =>
        rcases ih2 (emb ∘ .child2) c a (emb .root) q2 z hz with
          rfl | rfl | rfl | ⟨w, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨.child2 w, rfl⟩))
  have hlift_x : liftNodeAt p (subNodeOfIn p x hx_in) = x := liftNodeAt_subNodeOfIn p x hx_in
  have hnp : nodePos x = liftPosAt p (nodePos (subNodeOfIn p x hx_in)) :=
    (congrArg nodePos hlift_x.symm).trans (liftPosAt_nodePos p (subNodeOfIn p x hx_in)).symm
  have hfv : faceVerts T (liftPosAt p (nodePos (subNodeOfIn p x hx_in))) =
      faceVertsAt (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
        (faceVerts T p).2.2 (nodePos (subNodeOfIn p x hx_in)) :=
    faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p
      (nodePos (subNodeOfIn p x hx_in))
  rw [← hnp] at hfv
  change memTriple u (faceVerts T (nodePos x)) at hmem_x
  rw [hfv] at hmem_x
  rcases hparent_sub (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
      (faceVerts T p).2.2 (nodePos (subNodeOfIn p x hx_in)) u hmem_x with
    rfl | rfl | rfl | ⟨w, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · have hge := (hspec.2 (liftNodeAt p w) (inSubFace_liftNodeAt p w)).2
    have hge1 : 1 ≤ stackLevel T (Sum.inr x) :=
      (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 x trivial |>.2
    dsimp only [Function.comp_apply] at hlt
    omega

/-- Helper: same-level adjacency inside `stackGraph T` stays inside the SAME Type-3 component. -/
theorem nodeCompFace_eq_of_adj_same_level (T : StackTree) {x y : StackNode T}
    (hadj : (stackGraph T).Adj (Sum.inr x) (Sum.inr y))
    (heq : stackLevel T (Sum.inr x) = stackLevel T (Sum.inr y)) :
    nodeCompFace T x = nodeCompFace T y := by
  have hsub_in : ∀ (a b : StackNode T),
      memTriple (Sum.inr a) (parentTri T b) →
      stackLevel T (Sum.inr a) = stackLevel T (Sum.inr b) →
      nodeCompFace T a = nodeCompFace T b := by
    intro a b hmem hlv
    set p := nodeCompFace T b
    have hp_m := nodeCompFace_mem_faces T b
    have hb_in := nodeCompFace_inSubFace T b
    have hspec := type3FacesAt_level_spec T (stackLevel T (Sum.inr b) - 1) p hp_m
    have hge1 : 1 ≤ stackLevel T (Sum.inr b) :=
      (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 b trivial |>.2
    have hlift_b : liftNodeAt p (subNodeOfIn p b hb_in) = b := liftNodeAt_subNodeOfIn p b hb_in
    have hnp : nodePos b = liftPosAt p (nodePos (subNodeOfIn p b hb_in)) :=
      (congrArg nodePos hlift_b.symm).trans (liftPosAt_nodePos p (subNodeOfIn p b hb_in)).symm
    have hfv : faceVerts T (liftPosAt p (nodePos (subNodeOfIn p b hb_in))) =
        faceVertsAt (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
          (faceVerts T p).2.2 (nodePos (subNodeOfIn p b hb_in)) :=
      faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p
        (nodePos (subNodeOfIn p b hb_in))
    rw [← hnp] at hfv
    change memTriple (Sum.inr a) (faceVerts T (nodePos b)) at hmem
    rw [hfv] at hmem
    have hparent_sub : ∀ {t : StackTree} (emb : StackNode t → StackVert T) (v1 v2 v3 : StackVert T)
        (q : FacePos t) (z : StackVert T),
        memTriple z (faceVertsAt emb v1 v2 v3 q) →
        (z = v1 ∨ z = v2 ∨ z = v3 ∨ ∃ w : StackNode t, emb w = z) := by
      intro t; induction t with
      | leaf => intro _ v1 v2 v3 q z hz; cases q; rcases hz with rfl | rfl | rfl <;> tauto
      | node t0 t1 t2 ih0 ih1 ih2 =>
        intro emb v1 v2 v3 q z hz; cases q with
        | here => rcases hz with rfl | rfl | rfl <;> tauto
        | go0 q0 =>
          rcases ih0 (emb ∘ .child0) v1 v2 (emb .root) q0 z hz with
            rfl | rfl | rfl | ⟨w, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
            exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩));
            exact Or.inr (Or.inr (Or.inr ⟨.child0 w, rfl⟩))]
        | go1 q1 =>
          rcases ih1 (emb ∘ .child1) v2 v3 (emb .root) q1 z hz with
            rfl | rfl | rfl | ⟨w, rfl⟩ <;> [exact Or.inr (Or.inl rfl);
            exact Or.inr (Or.inr (Or.inl rfl));
            exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩));
            exact Or.inr (Or.inr (Or.inr ⟨.child1 w, rfl⟩))]
        | go2 q2 =>
          rcases ih2 (emb ∘ .child2) v3 v1 (emb .root) q2 z hz with
            rfl | rfl | rfl | ⟨w, rfl⟩ <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl;
            exact Or.inr (Or.inr (Or.inr ⟨.root, rfl⟩));
            exact Or.inr (Or.inr (Or.inr ⟨.child2 w, rfl⟩))]
    rcases hparent_sub (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
        (faceVerts T p).2.2 (nodePos (subNodeOfIn p b hb_in)) (Sum.inr a) hmem with
      h1 | h2 | h3 | ⟨w, hw⟩
    · have := hspec.1.1; rw [← h1] at this; omega
    · have := hspec.1.2.1; rw [← h2] at this; omega
    · have := hspec.1.2.2; rw [← h3] at this; omega
    · have ha_eq : liftNodeAt p w = a := Sum.inr.inj hw
      subst ha_eq
      have hin := inSubFace_liftNodeAt p w
      have hsub : subNodeOfIn p (liftNodeAt p w) hin = w :=
        liftNodeAt_injective p (liftNodeAt_subNodeOfIn p (liftNodeAt p w) hin)
      have hw_mem : w ∈ type3Verts (subtreeAt p) := by
        rw [← hsub]; exact (hspec.2 (liftNodeAt p w) hin).1.mp (by omega)
      exact nodeCompFace_eq_of_mem T hp_m hw_mem
  rcases hadj with hmem | hmem
  · exact hsub_in x y hmem heq
  · exact (hsub_in y x hmem heq.symm).symm

/-- Helper: same-level intra-component edge belongs to `Q_0` (span 1) or `Q_1` (span 2). -/
@[expose] def isSameLevelQueue (T : StackTree) (span2 : Bool) (u v : StackVert T) : Prop :=
  (stackGraph T).Adj u v ∧ stackLevel T u = stackLevel T v ∧
  match u, v with
  | Sum.inl i, Sum.inl j =>
    if span2 then (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
    else (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  | Sum.inr x, Sum.inr y =>
    ∃ (hp : nodeCompFace T x = nodeCompFace T y),
      if hm : 3 ≤ (type3Verts (subtreeAt (nodeCompFace T x))).length then
        let D := faceDrawing T (nodeCompFace T x) hm
        let ix := nodeCompIdx T x
        let iy : Fin (type3Verts (subtreeAt (nodeCompFace T x))).length :=
          Fin.cast (by rw [hp]) (nodeCompIdx T y)
        |D.y ix - D.y iy| = if span2 then 2 else 1
      else ¬ span2
  | _, _ => False

/-- Binding edge in `Q_{2 + s}` (`s = 0` top/`Q_2`, `s = 1` mid/`Q_3`, `s = 2` bot/`Q_4`). -/
@[expose] def isBindingQueue (T : StackTree) (s : Fin 3) (u v : StackVert T) : Prop :=
  (stackGraph T).Adj u v ∧
  ((stackLevel T u < stackLevel T v ∧
    ∃ x : StackNode T, v = Sum.inr x ∧
      u = faceRoleVert T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) s) ∨
   (stackLevel T v < stackLevel T u ∧
    ∃ x : StackNode T, u = Sum.inr x ∧
      v = faceRoleVert T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) s))

private lemma symm_sameLevel_inr (T : StackTree) (span2 : Bool)
    {p₁ p₂ : FacePos T} (hp : p₁ = p₂)
    (i₁ : Fin (type3Verts (subtreeAt p₁)).length)
    (i₂ : Fin (type3Verts (subtreeAt p₂)).length)
    (h : if hm : 3 ≤ (type3Verts (subtreeAt p₁)).length then
        |(faceDrawing T p₁ hm).y i₁ - (faceDrawing T p₁ hm).y (Fin.cast (by rw [hp]) i₂)| =
          if span2 then 2 else 1
      else ¬ span2) :
    if hm : 3 ≤ (type3Verts (subtreeAt p₂)).length then
      |(faceDrawing T p₂ hm).y i₂ - (faceDrawing T p₂ hm).y (Fin.cast (by rw [hp.symm]) i₁)| =
        if span2 then 2 else 1
    else ¬ span2 := by
  subst hp
  by_cases hm : 3 ≤ (type3Verts (subtreeAt p₁)).length
  · simp only [hm, ↓reduceDIte, Fin.cast_refl, id_eq] at h ⊢
    simpa [abs_sub_comm] using h
  · simp only [hm, ↓reduceDIte] at h ⊢
    exact h

/-- The five queue pages `Q_0, Q_1, Q_2, Q_3, Q_4` of the refined `5`-queue layout of
`stackGraph T`. -/
@[expose] def stackQueuePages (T : StackTree) (q : Fin 5) : SimpleGraph (StackVert T) where
  Adj u v :=
    match q with
    | 0 => isSameLevelQueue T false u v
    | 1 => isSameLevelQueue T true u v
    | 2 => isBindingQueue T 0 u v
    | 3 => isBindingQueue T 1 u v
    | 4 => isBindingQueue T 2 u v
  symm := ⟨fun u v h ↦ by
    fin_cases q
    · rcases h with ⟨hadj, hlv, h⟩
      refine ⟨hadj.symm, hlv.symm, ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        | inr _ => exact h.elim
      | inr x =>
        cases v with
        | inl _ => exact h.elim
        | inr y =>
          obtain ⟨hp, hbody⟩ := h
          exact ⟨hp.symm, symm_sameLevel_inr T false hp (nodeCompIdx T x) (nodeCompIdx T y) hbody⟩
    · rcases h with ⟨hadj, hlv, h⟩
      refine ⟨hadj.symm, hlv.symm, ?_⟩
      cases u with
      | inl i =>
        cases v with
        | inl j => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        | inr _ => exact h.elim
      | inr x =>
        cases v with
        | inl _ => exact h.elim
        | inr y =>
          obtain ⟨hp, hbody⟩ := h
          exact ⟨hp.symm, symm_sameLevel_inr T true hp (nodeCompIdx T x) (nodeCompIdx T y) hbody⟩
    · rcases h with ⟨hadj, h | h⟩
      · exact ⟨hadj.symm, Or.inr h⟩
      · exact ⟨hadj.symm, Or.inl h⟩
    · rcases h with ⟨hadj, h | h⟩
      · exact ⟨hadj.symm, Or.inr h⟩
      · exact ⟨hadj.symm, Or.inl h⟩
    · rcases h with ⟨hadj, h | h⟩
      · exact ⟨hadj.symm, Or.inr h⟩
      · exact ⟨hadj.symm, Or.inl h⟩⟩
  loopless := ⟨fun u h ↦ by fin_cases q <;> exact (stackGraph T).loopless.irrefl u h.1⟩

theorem stackQueuePages_zero_adj (T : StackTree) (u v : StackVert T) :
    (stackQueuePages T 0).Adj u v ↔ isSameLevelQueue T false u v := Iff.rfl

theorem stackQueuePages_one_adj (T : StackTree) (u v : StackVert T) :
    (stackQueuePages T 1).Adj u v ↔ isSameLevelQueue T true u v := Iff.rfl

theorem stackQueuePages_two_adj (T : StackTree) (u v : StackVert T) :
    (stackQueuePages T 2).Adj u v ↔ isBindingQueue T 0 u v := Iff.rfl

theorem stackQueuePages_three_adj (T : StackTree) (u v : StackVert T) :
    (stackQueuePages T 3).Adj u v ↔ isBindingQueue T 1 u v := Iff.rfl

theorem stackQueuePages_four_adj (T : StackTree) (u v : StackVert T) :
    (stackQueuePages T 4).Adj u v ↔ isBindingQueue T 2 u v := Iff.rfl

/-- Every edge of `stackGraph T` is covered by one of the five queue pages `stackQueuePages T`. -/
theorem stackGraph_le_iSup_stackQueuePages (T : StackTree) :
    stackGraph T ≤ ⨆ q : Fin 5, stackQueuePages T q := by
  intro u v hadj
  rcases lt_trichotomy (stackLevel T u) (stackLevel T v) with hlt | heq | hgt
  · cases v with
    | inl j =>
      have : stackLevel T (Sum.inl j) = 0 := stackLevel_inl T j
      omega
    | inr x =>
      have hmem := memTriple_nodeCompFace_of_adj_level_lt T hadj hlt
      obtain ⟨s, hs⟩ :=
        (memTriple_faceVerts_iff_faceRoleVert T (nodeCompFace_mem_faces T x) u).mp hmem
      fin_cases s
      · exact iSup_adj.mpr ⟨2, hadj, Or.inl ⟨hlt, x, rfl, hs⟩⟩
      · exact iSup_adj.mpr ⟨3, hadj, Or.inl ⟨hlt, x, rfl, hs⟩⟩
      · exact iSup_adj.mpr ⟨4, hadj, Or.inl ⟨hlt, x, rfl, hs⟩⟩
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        have hne : i ≠ j := fun h ↦ (stackGraph T).loopless.irrefl _ (h ▸ hadj)
        fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · exact iSup_adj.mpr ⟨0, hadj, heq, by simp⟩
        · exact iSup_adj.mpr ⟨1, hadj, heq, by simp⟩
        · exact iSup_adj.mpr ⟨0, hadj, heq, by simp⟩
        · exact (hne rfl).elim
        · exact iSup_adj.mpr ⟨0, hadj, heq, by simp⟩
        · exact iSup_adj.mpr ⟨1, hadj, heq, by simp⟩
        · exact iSup_adj.mpr ⟨0, hadj, heq, by simp⟩
        · exact (hne rfl).elim
      | inr y =>
        have h1 : stackLevel T (Sum.inl i) = 0 := stackLevel_inl T i
        have h2 : 1 ≤ stackLevel T (Sum.inr y) :=
          (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 y trivial |>.2
        omega
    | inr x =>
      cases v with
      | inl j =>
        have h1 : stackLevel T (Sum.inl j) = 0 := stackLevel_inl T j
        have h2 : 1 ≤ stackLevel T (Sum.inr x) :=
          (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 x trivial |>.2
        omega
      | inr y =>
        have hp := nodeCompFace_eq_of_adj_same_level T hadj heq
        by_cases hm : 3 ≤ (type3Verts (subtreeAt (nodeCompFace T x))).length
        · let p := nodeCompFace T x
          let ix := nodeCompIdx T x
          let iy : Fin (type3Verts (subtreeAt p)).length :=
            Fin.cast (by dsimp only [p]; rw [hp]) (nodeCompIdx T y)
          have hget_x : liftNodeAt p ((type3Verts (subtreeAt p)).get ix) = x := by
            rw [type3Verts_get_nodeCompIdx T x]
            exact liftNodeAt_subNodeOfIn p x (nodeCompFace_inSubFace T x)
          have hget_y : liftNodeAt p ((type3Verts (subtreeAt p)).get iy) = y := by
            have h1 : ∀ (p₁ p₂ : FacePos T) (hpe : p₁ = p₂) (hy_in : inSubFace p₂ y)
                (hy_m : subNodeOfIn p₂ y hy_in ∈ type3Verts (subtreeAt p₂)),
                liftNodeAt p₁ ((type3Verts (subtreeAt p₁)).get
                  (Fin.cast (by rw [hpe])
                    ⟨(type3Verts (subtreeAt p₂)).idxOf (subNodeOfIn p₂ y hy_in),
                      List.idxOf_lt_length_iff.mpr hy_m⟩)) = y := by
              intro p₁ p₂ hpe hy_in hy_m; subst hpe
              have hg : (type3Verts (subtreeAt p₁)).get
                  ⟨(type3Verts (subtreeAt p₁)).idxOf (subNodeOfIn p₁ y hy_in),
                    List.idxOf_lt_length_iff.mpr hy_m⟩ = subNodeOfIn p₁ y hy_in := by simp
              simp only [Fin.cast_refl, id_eq, hg]
              exact liftNodeAt_subNodeOfIn p₁ y hy_in
            exact h1 p (nodeCompFace T y) hp (nodeCompFace_inSubFace T y)
              (nodeCompFace_mem_verts T y)
          have hadj_c : (compGraph T p).Adj ix iy := by
            change (stackGraph T).Adj (Sum.inr (liftNodeAt p _)) (Sum.inr (liftNodeAt p _))
            rwa [hget_x, hget_y]
          have hspan := (faceDrawing T p hm).edge_span (compGraph_le_faceSupGraph T p hm hadj_c)
          rcases hspan with h1 | h2
          · exact iSup_adj.mpr ⟨0, hadj, heq, hp, by
              simp only [hm, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              exact h1⟩
          · exact iSup_adj.mpr ⟨1, hadj, heq, hp, by
              simp only [hm, ↓reduceDIte, ↓reduceIte]
              exact h2⟩
        · exact iSup_adj.mpr ⟨0, hadj, heq, hp, by simp [hm]⟩
  · cases u with
    | inl i =>
      have : stackLevel T (Sum.inl i) = 0 := stackLevel_inl T i
      omega
    | inr x =>
      have hmem := memTriple_nodeCompFace_of_adj_level_lt T hadj.symm hgt
      obtain ⟨s, hs⟩ :=
        (memTriple_faceVerts_iff_faceRoleVert T (nodeCompFace_mem_faces T x) v).mp hmem
      fin_cases s
      · exact iSup_adj.mpr ⟨2, hadj, Or.inr ⟨hgt, x, rfl, hs⟩⟩
      · exact iSup_adj.mpr ⟨3, hadj, Or.inr ⟨hgt, x, rfl, hs⟩⟩
      · exact iSup_adj.mpr ⟨4, hadj, Or.inr ⟨hgt, x, rfl, hs⟩⟩

/-- Each page `stackQueuePages T q` is a valid queue page under `stackLayoutOrder T`. -/
theorem stackQueuePages_isQueuePage (T : StackTree) (q : Fin 5) :
    (stackQueuePages T q).IsQueuePage (stackLayoutOrder T) := by
  intro a b c d hab hcd hac hcd' hdb
  rw [stackLayoutOrder_lt_iff] at hac hcd' hdb
  have hab_lt := stackLayoutLt_trans T hac (stackLayoutLt_trans T hcd' hdb)
  have hlev_le : ∀ {u v : StackVert T}, stackLayoutLt T u v → stackLevel T u ≤ stackLevel T v :=
    fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega
  -- Helper for same-level pages `q = 0, 1`:
  have hsame : ∀ (span2 : Bool),
      isSameLevelQueue T span2 a b → isSameLevelQueue T span2 c d → False := by
    intro span2 ⟨hadj1, heq1, h1⟩ ⟨hadj2, heq2, h2⟩
    have ha_le_c := hlev_le hac
    have hd_le_b := hlev_le hdb
    have hlv_all : stackLevel T a = stackLevel T c := by omega
    have hlv_bd : stackLevel T b = stackLevel T d := by omega
    cases a with
    | inl ia =>
      cases b with
      | inr _ => exact h1.elim
      | inl ib =>
        cases c with
        | inr y =>
          have h0 : stackLevel T (Sum.inl ia) = 0 := stackLevel_inl T ia
          have hge :=
            (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 y trivial |>.2
          omega
        | inl ic =>
          cases d with
          | inr _ => exact h2.elim
          | inl id' =>
            have hlt1 : ia.val < ic.val := by rcases hac with h | ⟨_, h⟩ <;> [omega; exact h]
            have hlt2 : ic.val < id'.val := by rcases hcd' with h | ⟨_, h⟩ <;> [omega; exact h]
            have hlt3 : id'.val < ib.val := by rcases hdb with h | ⟨_, h⟩ <;> [omega; exact h]
            have := ib.isLt; omega
    | inr xa =>
      cases b with
      | inl _ => exact h1.elim
      | inr xb =>
        cases c with
        | inl ic =>
          have h0 : stackLevel T (Sum.inl ic) = 0 := stackLevel_inl T ic
          have hge :=
            (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 xa trivial |>.2
          omega
        | inr xc =>
          cases d with
          | inl _ => exact h2.elim
          | inr xd =>
            obtain ⟨hpab, hbody1⟩ := h1
            obtain ⟨hpcd, hbody2⟩ := h2
            -- `face(a) ≤ face(c) = face(d) ≤ face(b) = face(a)` forces all 4 into `p`.
            have hfc_ac : nodeCompFace T xa = nodeCompFace T xc ∨
                type3FaceLt T (stackLevel T (Sum.inr xa) - 1)
                  (nodeCompFace T xa) (nodeCompFace T xc) := by
              rcases hac with h | ⟨_, h | ⟨he, _⟩⟩
              · omega
              · exact Or.inr h
              · exact Or.inl he
            have hfc_db : nodeCompFace T xd = nodeCompFace T xb ∨
                type3FaceLt T (stackLevel T (Sum.inr xa) - 1)
                  (nodeCompFace T xd) (nodeCompFace T xb) := by
              rcases hdb with h | ⟨_, h | ⟨he, _⟩⟩
              · omega
              · rw [← hlv_bd, ← heq1] at h; exact Or.inr h
              · exact Or.inl he
            have hpac : nodeCompFace T xa = nodeCompFace T xc := by
              rcases hfc_ac with h | h1 <;> rcases hfc_db with h' | h2
              · exact h
              · rw [← hpab, ← hpcd, ← h] at h2; exact (type3FaceLt_irrefl T _ _ h2).elim
              · rw [← hpab, ← hpcd] at h'; rw [h'.symm] at h1
                exact (type3FaceLt_irrefl T _ _ h1).elim
              · rw [← hpab, ← hpcd] at h2
                exact (type3FaceLt_irrefl T _ _ (type3FaceLt_trans T h1 h2)).elim
            -- All four lie in `p := nodeCompFace T xa`.
            have hrank_ac : compLocalRank T (nodeCompFace T xa) (nodeCompIdx T xa) <
                compLocalRank T (nodeCompFace T xc) (nodeCompIdx T xc) := by
              rcases hac with h | ⟨_, h | ⟨_, hr⟩⟩
              · omega
              · rw [hpac] at h; exact (type3FaceLt_irrefl T _ _ h).elim
              · exact hr
            have hrank_cd : compLocalRank T (nodeCompFace T xc) (nodeCompIdx T xc) <
                compLocalRank T (nodeCompFace T xd) (nodeCompIdx T xd) := by
              rcases hcd' with h | ⟨_, h | ⟨_, hr⟩⟩
              · omega
              · rw [hpcd] at h; exact (type3FaceLt_irrefl T _ _ h).elim
              · exact hr
            have hrank_db : compLocalRank T (nodeCompFace T xd) (nodeCompIdx T xd) <
                compLocalRank T (nodeCompFace T xb) (nodeCompIdx T xb) := by
              rcases hdb with h | ⟨_, h | ⟨_, hr⟩⟩
              · omega
              · rw [← hpcd, ← hpac, hpab] at h; exact (type3FaceLt_irrefl T _ _ h).elim
              · exact hr
            -- Transport indices into `p := nodeCompFace T xa`.
            set p := nodeCompFace T xa
            let ia := nodeCompIdx T xa
            let ib : Fin (type3Verts (subtreeAt p)).length :=
              Fin.cast (by rw [hpab]) (nodeCompIdx T xb)
            let ic : Fin (type3Verts (subtreeAt p)).length :=
              Fin.cast (by rw [hpac]) (nodeCompIdx T xc)
            let id' : Fin (type3Verts (subtreeAt p)).length :=
              Fin.cast (by rw [hpac, hpcd]) (nodeCompIdx T xd)
            have hcr_eq : ∀ (p₁ p₂ : FacePos T) (hp : p₁ = p₂)
                (i : Fin (type3Verts (subtreeAt p₂)).length),
                compLocalRank T p₁ (Fin.cast (by rw [hp]) i) = compLocalRank T p₂ i := by
              intro p₁ p₂ hp i; subst hp; rfl
            have hlt1 : compLocalRank T p ia < compLocalRank T p ic := by
              rwa [hcr_eq p (nodeCompFace T xc) hpac (nodeCompIdx T xc)]
            have hlt2 : compLocalRank T p ic < compLocalRank T p id' := by
              rw [hcr_eq p (nodeCompFace T xc) hpac (nodeCompIdx T xc),
                hcr_eq p (nodeCompFace T xd) (hpac.trans hpcd) (nodeCompIdx T xd)]
              exact hrank_cd
            have hlt3 : compLocalRank T p id' < compLocalRank T p ib := by
              rw [hcr_eq p (nodeCompFace T xd) (hpac.trans hpcd) (nodeCompIdx T xd),
                hcr_eq p (nodeCompFace T xb) hpab (nodeCompIdx T xb)]
              exact hrank_db
            by_cases hm : 3 ≤ (type3Verts (subtreeAt p)).length
            · -- Use `spanGraph_isQueuePage` on `faceDrawing T p hm`!
              let D := faceDrawing T p hm
              have hpage := D.spanGraph_isQueuePage (faceTriPoly T p hm)
                (s := if span2 then 2 else 1) (by cases span2 <;> norm_num)
              have hget_any : ∀ (z : StackNode T) (hpz : p = nodeCompFace T z),
                  liftNodeAt p ((type3Verts (subtreeAt p)).get
                    (Fin.cast (by rw [hpz]) (nodeCompIdx T z))) = z := by
                intro z hpz
                have h1 : ∀ (p₁ p₂ : FacePos T) (hpe : p₁ = p₂)
                    (hz_in : inSubFace p₂ z)
                    (hz_m : subNodeOfIn p₂ z hz_in ∈ type3Verts (subtreeAt p₂)),
                    liftNodeAt p₁ ((type3Verts (subtreeAt p₁)).get
                      (Fin.cast (by rw [hpe])
                        ⟨(type3Verts (subtreeAt p₂)).idxOf (subNodeOfIn p₂ z hz_in),
                          List.idxOf_lt_length_iff.mpr hz_m⟩)) = z := by
                  intro p₁ p₂ hpe hz_in hz_m; subst hpe
                  have hg : (type3Verts (subtreeAt p₁)).get
                      ⟨(type3Verts (subtreeAt p₁)).idxOf (subNodeOfIn p₁ z hz_in),
                        List.idxOf_lt_length_iff.mpr hz_m⟩ = subNodeOfIn p₁ z hz_in := by simp
                  simp only [Fin.cast_refl, id_eq, hg]
                  exact liftNodeAt_subNodeOfIn p₁ z hz_in
                exact h1 p (nodeCompFace T z) hpz (nodeCompFace_inSubFace T z)
                  (nodeCompFace_mem_verts T z)
              have hadj_ab_g : (faceSupGraph T p hm).Adj ia ib := by
                apply compGraph_le_faceSupGraph T p hm
                change (stackGraph T).Adj (Sum.inr (liftNodeAt p _)) (Sum.inr (liftNodeAt p _))
                rw [show ia = Fin.cast rfl (nodeCompIdx T xa) from rfl, hget_any xa rfl,
                  hget_any xb hpab]
                exact hadj1
              have hadj_cd_g : (faceSupGraph T p hm).Adj ic id' := by
                apply compGraph_le_faceSupGraph T p hm
                change (stackGraph T).Adj (Sum.inr (liftNodeAt p _)) (Sum.inr (liftNodeAt p _))
                rw [hget_any xc hpac, hget_any xd (hpac.trans hpcd)]
                exact hadj2
              have hspan_ab : |D.y ia - D.y ib| = if span2 then 2 else 1 := by
                simpa [p, D, ia, ib, hm] using hbody1
              have hspan_cd : |D.y ic - D.y id'| = if span2 then 2 else 1 := by
                have htr : ∀ (p₁ p₂ : FacePos T) (hpe : p₁ = p₂)
                    (hm₁ : 3 ≤ (type3Verts (subtreeAt p₁)).length)
                    (hm₂ : 3 ≤ (type3Verts (subtreeAt p₂)).length)
                    (i₁ : Fin (type3Verts (subtreeAt p₂)).length)
                    (i₂ : Fin (type3Verts (subtreeAt p₂)).length),
                    |(faceDrawing T p₂ hm₂).y i₁ - (faceDrawing T p₂ hm₂).y i₂| =
                      |(faceDrawing T p₁ hm₁).y (Fin.cast (by rw [hpe]) i₁) -
                       (faceDrawing T p₁ hm₁).y (Fin.cast (by rw [hpe]) i₂)| := by
                  intro p₁ p₂ hpe hm₁ hm₂ i₁ i₂; subst hpe; rfl
                have hm_c : 3 ≤ (type3Verts (subtreeAt (nodeCompFace T xc))).length := by
                  rwa [← hpac]
                have hb2 : |(faceDrawing T (nodeCompFace T xc) hm_c).y (nodeCompIdx T xc) -
                    (faceDrawing T (nodeCompFace T xc) hm_c).y
                      (Fin.cast (by rw [hpcd]) (nodeCompIdx T xd))| =
                    if span2 then 2 else 1 := by
                  simpa [hm_c] using hbody2
                rw [htr p (nodeCompFace T xc) hpac hm hm_c _ _] at hb2
                simpa [D, ic, id'] using hb2
              simp only [compLocalRank_of_three_le T p hm] at hlt1 hlt2 hlt3
              exact hpage ⟨hadj_ab_g, hspan_ab⟩ ⟨hadj_cd_g, hspan_cd⟩ hlt1 hlt2 hlt3
            · -- `length < 3`, impossible to have `ia < ic < id' < ib`!
              simp only [compLocalRank_of_lt_three T p (Nat.lt_of_not_ge hm)] at hlt1 hlt2 hlt3
              have := ib.isLt; omega
  -- Helper for binding pages `q = 2, 3, 4` (`s = 0, 1, 2`):
  have hbind : ∀ (s : Fin 3),
      isBindingQueue T s a b → isBindingQueue T s c d → False := by
    intro s ⟨hadj1, h1⟩ ⟨hadj2, h2⟩
    have hdir : ∀ {u v : StackVert T}, stackLayoutLt T u v → isBindingQueue T s u v →
        stackLevel T u < stackLevel T v ∧
        ∃ x : StackNode T, v = Sum.inr x ∧
          u = faceRoleVert T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) s := by
      intro u v huv hb
      rcases hb with ⟨_, h | h⟩
      · exact h
      · have := hlev_le huv; omega
    obtain ⟨hlt1, xb, rfl, ha_eq⟩ := hdir hab_lt ⟨hadj1, h1⟩
    obtain ⟨hlt2, xd, rfl, hc_eq⟩ := hdir hcd' ⟨hadj2, h2⟩
    have hlv_a : stackLevel T a = stackLevel T (Sum.inr xb) - 1 := by
      have hmem := (memTriple_faceVerts_iff_faceRoleVert T (nodeCompFace_mem_faces T xb) a).mpr
        ⟨s, ha_eq⟩
      have hspec := (type3FacesAt_level_spec T _ _ (nodeCompFace_mem_faces T xb)).1
      rcases hmem with h | h | h <;> rw [h]
      · exact hspec.1
      · exact hspec.2.1
      · exact hspec.2.2
    have hlv_c : stackLevel T c = stackLevel T (Sum.inr xd) - 1 := by
      have hmem := (memTriple_faceVerts_iff_faceRoleVert T (nodeCompFace_mem_faces T xd) c).mpr
        ⟨s, hc_eq⟩
      have hspec := (type3FacesAt_level_spec T _ _ (nodeCompFace_mem_faces T xd)).1
      rcases hmem with h | h | h <;> rw [h]
      · exact hspec.1
      · exact hspec.2.1
      · exact hspec.2.2
    have ha_le_c := hlev_le hac
    have hd_le_b := hlev_le hdb
    have hge1_b : 1 ≤ stackLevel T (Sum.inr xb) :=
      (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 xb trivial |>.2
    have hge1_d : 1 ≤ stackLevel T (Sum.inr xd) :=
      (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 xd trivial |>.2
    have hlv_bd : stackLevel T (Sum.inr xd) = stackLevel T (Sum.inr xb) := by omega
    have hlv_ac : stackLevel T a = stackLevel T c := by omega
    set j := stackLevel T (Sum.inr xb) - 1
    have hj_d : stackLevel T (Sum.inr xd) - 1 = j := by omega
    -- If `j = 0`, then `a = Sum.inl s = c`, contradicting `hac`.
    cases hj0 : j with
    | zero =>
      rw [hj0] at ha_eq; rw [hj_d, hj0] at hc_eq
      rw [ha_eq, hc_eq] at hac
      exact stackLayoutLt_irrefl T _ hac
    | succ k =>
      -- `nodeCompFace T xd ≤ nodeCompFace T xb` in `type3FaceLt T (k + 1)`.
      have hpb_m : nodeCompFace T xb ∈ type3FacesAt T (k + 1) := by
        rw [← hj0]; exact nodeCompFace_mem_faces T xb
      have hpd_m : nodeCompFace T xd ∈ type3FacesAt T (k + 1) := by
        rw [← hj0, ← hj_d]; exact nodeCompFace_mem_faces T xd
      simp only [type3FacesAt_succ, List.mem_flatMap, List.mem_map] at hpb_m hpd_m
      obtain ⟨parB, hparB_m, qB, hqB_m, hpb_eq⟩ := hpb_m
      obtain ⟨parD, hparD_m, qD, hqD_m, hpd_eq⟩ := hpd_m
      have ha_val : a = Sum.inr (liftNodeAt parB
          ((type3Verts (subtreeAt parB)).get (faceRoleIdx T parB qB hqB_m s))) := by
        rw [ha_eq, hj0, ← hpb_eq]; exact faceRoleVert_liftPosAt T hparB_m hqB_m s
      have hc_val : c = Sum.inr (liftNodeAt parD
          ((type3Verts (subtreeAt parD)).get (faceRoleIdx T parD qD hqD_m s))) := by
        rw [hc_eq, hj_d, hj0, ← hpd_eq]; exact faceRoleVert_liftPosAt T hparD_m hqD_m s
      -- From `hdb`: `nodeCompFace T xd = nodeCompFace T xb` or `type3FaceLt T (k+1) pD pB`.
      have hface_le : nodeCompFace T xd = nodeCompFace T xb ∨
          type3FaceLt T (k + 1) (nodeCompFace T xd) (nodeCompFace T xb) := by
        rcases hdb with h | ⟨_, h | ⟨he, _⟩⟩
        · omega
        · rw [hj_d, hj0] at h; exact Or.inr h
        · exact Or.inl he
      -- From `hac`: `parB ≤ parD` in `type3FaceLt T k`!
      set ua := liftNodeAt parB ((type3Verts (subtreeAt parB)).get (faceRoleIdx T parB qB hqB_m s))
      set uc := liftNodeAt parD ((type3Verts (subtreeAt parD)).get (faceRoleIdx T parD qD hqD_m s))
      have hfa : nodeCompFace T ua = parB :=
        nodeCompFace_eq_of_mem T hparB_m (List.get_mem _ _)
      have hfc : nodeCompFace T uc = parD :=
        nodeCompFace_eq_of_mem T hparD_m (List.get_mem _ _)
      have hlv_ua : stackLevel T (Sum.inr ua) - 1 = k := by
        rw [← ha_val, hlv_a, hj0]; omega
      -- Deduce `parD = parB` and `qD = qB ∨ childFaceLt qD qB`.
      rcases hface_le with hpeq | hplt
      · rw [ha_eq, hc_eq, hj_d, hpeq] at hac
        exact stackLayoutLt_irrefl T _ hac
      · obtain ⟨p1, r1, p2, r2, hp1, hr1, he1, hp2, hr2, he2, hor⟩ := hplt
        obtain ⟨rfl, hr1_eq⟩ :=
          type3FacesAt_parent_unique T hp1 hparD_m (he1.symm.trans hpd_eq.symm)
        obtain ⟨rfl, hr2_eq⟩ :=
          type3FacesAt_parent_unique T hp2 hparB_m (he2.symm.trans hpb_eq.symm)
        have h1e : r1 = qD := eq_of_heq hr1_eq
        have h2e : r2 = qB := eq_of_heq hr2_eq
        subst h1e; subst h2e
        -- Also from `hac`: `type3FaceLt T k parB parD ∨ (parB = parD ∧ rank ua < rank uc)`.
        rw [ha_val, hc_val] at hac
        rcases hac with h | ⟨_, h_ac⟩
        · rw [← ha_val, ← hc_val] at h; omega
        · dsimp only at h_ac
          rw [hlv_ua] at h_ac
          rcases hor with hpar_lt | ⟨hpar_eq, _, _, htri_lt⟩
          · rcases h_ac with hpar_gt | ⟨hpar_eq, _⟩
            · rw [hfa, hfc] at hpar_gt
              exact type3FaceLt_irrefl T k _ (type3FaceLt_trans T hpar_lt hpar_gt)
            · rw [hfa, hfc] at hpar_eq
              rw [hpar_eq] at hpar_lt; exact type3FaceLt_irrefl T k _ hpar_lt
          · subst hpar_eq
            rcases h_ac with hloop | ⟨_, hrank_lt⟩
            · rw [hfa, hfc] at hloop
              exact type3FaceLt_irrefl T k _ hloop
            · -- In `p1`, `D.triLt triD triB` implies `outerVertexOrder` monotonicity.
              let hm := three_le_length_of_mem_type3ChildFaces T p1 hqD_m
              have hmono :=
                (faceDrawing T p1 hm).triLt_mono_top_mid_bot (faceTriPoly T p1 hm) htri_lt
              have hidx_get : ∀ (i : Fin (type3Verts (subtreeAt p1)).length),
                  compLocalRank T
                    (nodeCompFace T (liftNodeAt p1 ((type3Verts (subtreeAt p1)).get i)))
                    (nodeCompIdx T (liftNodeAt p1 ((type3Verts (subtreeAt p1)).get i))) =
                    (faceDrawing T p1 hm).outerVertexOrder i := by
                intro i
                have hnf := nodeCompFace_eq_of_mem T hp1 (List.get_mem _ i)
                have hnd := nodup_type3Verts (subtreeAt p1)
                have htr : ∀ (p' : FacePos T) (hpe : p' = p1)
                    (hz_in : inSubFace p' (liftNodeAt p1 ((type3Verts (subtreeAt p1)).get i)))
                    (hz_m : subNodeOfIn p'
                        (liftNodeAt p1 ((type3Verts (subtreeAt p1)).get i)) hz_in ∈
                      type3Verts (subtreeAt p')),
                    compLocalRank T p'
                      ⟨(type3Verts (subtreeAt p')).idxOf _, List.idxOf_lt_length_iff.mpr hz_m⟩ =
                      (faceDrawing T p1 hm).outerVertexOrder i := by
                  intro p' hpe hz_in hz_m; subst hpe
                  have hsub : subNodeOfIn p'
                      (liftNodeAt p' ((type3Verts (subtreeAt p')).get i)) hz_in =
                      (type3Verts (subtreeAt p')).get i :=
                    liftNodeAt_injective p' (liftNodeAt_subNodeOfIn p' _ hz_in)
                  have hidx : (type3Verts (subtreeAt p')).idxOf
                      ((type3Verts (subtreeAt p')).get i) = i.val := by
                    simpa using List.Nodup.idxOf_getElem hnd i.val i.isLt
                  have hfin : (⟨(type3Verts (subtreeAt p')).idxOf
                      (subNodeOfIn p' (liftNodeAt p' ((type3Verts (subtreeAt p')).get i)) hz_in),
                      List.idxOf_lt_length_iff.mpr hz_m⟩ :
                      Fin (type3Verts (subtreeAt p')).length) = i :=
                    Fin.ext (by dsimp only; rw [hsub, hidx])
                  rw [hfin]; exact compLocalRank_of_three_le T p' hm i
                exact htr _ hnf (nodeCompFace_inSubFace T _) (nodeCompFace_mem_verts T _)
              have hr1 := hidx_get (faceRoleIdx T p1 r2 hqB_m s)
              have hr2 := hidx_get (faceRoleIdx T p1 r1 hqD_m s)
              dsimp only [ua, uc] at hrank_lt
              rw [hr1, hr2] at hrank_lt
              fin_cases s
              · exact not_lt_of_ge hmono.1 hrank_lt
              · exact not_lt_of_ge hmono.2.1 hrank_lt
              · exact not_lt_of_ge hmono.2.2 hrank_lt
  fin_cases q
  · exact hsame false hab hcd
  · exact hsame true hab hcd
  · exact hbind 0 hab hcd
  · exact hbind 1 hab hcd
  · exact hbind 2 hab hcd

/-- Every maximal planar 3-tree `stackGraph T` has queue number at most `5` under
`stackLayoutOrder T` and `stackQueuePages T`. -/
theorem stackGraph_hasQueueNumberLe_five (T : StackTree) :
    (stackGraph T).HasQueueNumberLe 5 :=
  ⟨stackLayoutOrder T, stackLayoutOrder_injective T, stackQueuePages T,
    stackQueuePages_isQueuePage T, stackGraph_le_iSup_stackQueuePages T⟩

/-- **Unique earlier binding neighbor (`main.tex:635`)**: for each binding queue `q ∈ {2, 3, 4}`,
every vertex `v` of `stackGraph T` has at most one neighbor `u` with `π_H u < π_H v` in `Q_q`. -/
theorem unique_prev_neighbor_binding (T : StackTree) {q : Fin 5} (hq : q = 2 ∨ q = 3 ∨ q = 4)
    {u₁ u₂ v : StackVert T}
    (h1 : (stackQueuePages T q).Adj u₁ v) (h2 : (stackQueuePages T q).Adj u₂ v)
    (hlt1 : stackLayoutOrder T u₁ < stackLayoutOrder T v)
    (hlt2 : stackLayoutOrder T u₂ < stackLayoutOrder T v) :
    u₁ = u₂ := by
  rw [stackLayoutOrder_lt_iff] at hlt1 hlt2
  have hle : ∀ {a b : StackVert T}, stackLayoutLt T a b → stackLevel T a ≤ stackLevel T b :=
    fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega
  have hstep : ∀ (s : Fin 3), isBindingQueue T s u₁ v → isBindingQueue T s u₂ v → u₁ = u₂ := by
    intro s ⟨_, h1'⟩ ⟨_, h2'⟩
    have h1l : ∃ x, v = Sum.inr x ∧
        u₁ = faceRoleVert T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) s := by
      rcases h1' with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · have := hle hlt1; omega
    have h2l : ∃ x, v = Sum.inr x ∧
        u₂ = faceRoleVert T (stackLevel T (Sum.inr x) - 1) (nodeCompFace T x) s := by
      rcases h2' with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · have := hle hlt2; omega
    obtain ⟨x1, rfl, hu1⟩ := h1l
    obtain ⟨x2, hx, hu2⟩ := h2l
    cases hx; rw [hu1, hu2]
  rcases hq with rfl | rfl | rfl
  · exact hstep 0 h1 h2
  · exact hstep 1 h1 h2
  · exact hstep 2 h1 h2



end QueuePages

end Papers.arxiv_2106_08003
