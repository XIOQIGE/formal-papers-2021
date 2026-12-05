module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.ChargingAndReservation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Left-Shape Edge Reservation (`lem:conditioning_left`)

Split-vertex residual-graph proof of `lem:conditioning_left` (`appendix-norm-bounds.tex:304-324`):
every left ribbon `G` admits a reserved edge subset `E_res ⊆ G.edgeSupport` of size at most
`2 |V(G)|` whose retention preserves `IsLeft`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph

/-! ### Left-Shape Reservation (`lem:conditioning_left`, `appendix-norm-bounds.tex:304-324`) -/

/-- Helper: directed reachability in a relation `Rel : α → α → Prop` via finite vertex lists. -/
private def DirWalk {α : Type*} (Rel : α → α → Prop) : α → α → List α → Prop
  | u, v, [] => u = v
  | u, v, [x] => u = x ∧ x = v
  | u, v, x :: y :: rest => u = x ∧ Rel x y ∧ DirWalk Rel y v (y :: rest)

private lemma dirWalk_singleton {α : Type*} {Rel : α → α → Prop} (u : α) :
    DirWalk Rel u u [u] := ⟨rfl, rfl⟩

private lemma dirWalk_cons {α : Type*} {Rel : α → α → Prop} {u y v : α} {rest : List α}
    (huy : Rel u y) (hw : DirWalk Rel y v (y :: rest)) :
    DirWalk Rel u v (u :: y :: rest) := ⟨rfl, huy, hw⟩

private lemma dirWalk_append {α : Type*} {Rel : α → α → Prop} {u v w : α} {L₁ L₂ : List α}
    (h1 : DirWalk Rel u v (u :: L₁)) (h2 : DirWalk Rel v w (v :: L₂)) :
    DirWalk Rel u w (u :: L₁ ++ L₂) := by
  induction L₁ generalizing u with
  | nil =>
    obtain ⟨_, rfl⟩ := h1
    simpa using h2
  | cons y rest ih =>
    obtain ⟨_, huy, hrest⟩ := h1
    exact dirWalk_cons huy (ih hrest)

/-- Every directed walk contains a duplicate-free (`Nodup`) directed walk with the same endpoints
using a subset of the original consecutive transitions. -/
private lemma dirWalk_to_nodup {α : Type*} {Rel : α → α → Prop}
    {u v : α} {L : List α} (h : DirWalk Rel u v (u :: L)) :
    ∃ L' : List α, DirWalk Rel u v (u :: L') ∧ (u :: L').Nodup := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ u v : α, ∀ L : List α, L.length = m →
      DirWalk Rel u v (u :: L) → ∃ L' : List α, DirWalk Rel u v (u :: L') ∧ (u :: L').Nodup by
    exact hmain L.length u v L rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v L hm hwalk
    cases L with
    | nil => exact ⟨[], hwalk, List.nodup_singleton u⟩
    | cons y rest =>
      obtain ⟨_, huy, hrest⟩ := hwalk
      obtain ⟨L₁, hL₁, hnd₁⟩ := ih rest.length (by simp [← hm]) y v rest rfl hrest
      by_cases hu_mem : u ∈ y :: L₁
      · -- Drop prefix up to `u` inside `y :: L₁`!
        have hdrop : ∀ {z : α} {M : List α}, DirWalk Rel z v (z :: M) → (z :: M).Nodup →
            u ∈ z :: M → ∃ M' : List α, DirWalk Rel u v (u :: M') ∧ (u :: M').Nodup := by
          intro z M
          induction M generalizing z with
          | nil =>
            intro hM hnd huM
            have hzu : u = z := List.mem_singleton.mp huM
            subst hzu
            exact ⟨[], hM, hnd⟩
          | cons w tail ihM =>
            intro hM hnd huM
            rcases List.mem_cons.mp huM with rfl | hu_tail
            · exact ⟨w :: tail, hM, hnd⟩
            · exact ihM hM.2.2 (List.nodup_cons.mp hnd).2 hu_tail
        exact hdrop hL₁ hnd₁ hu_mem
      · exact ⟨y :: L₁, dirWalk_cons huy hL₁, List.nodup_cons.mpr ⟨hu_mem, hnd₁⟩⟩

/-- Directed spanning tree selector: from a source set `Src` in a finite digraph `Rel`, choose at
most one incoming arc `parent(q) → q` for each reachable node `q ∉ Src` so that every reachable
node remains reachable from `Src` using only the chosen arcs. -/
private lemma exists_dir_bfs_tree {α : Type*} [Fintype α] [DecidableEq α]
    (Rel : α → α → Prop) (Src : Finset α) :
    let Reach : Finset α := by
      classical
      exact Finset.univ.filter fun q ↦ ∃ s ∈ Src, ∃ L, DirWalk Rel s q (s :: L)
    ∃ parent : α → Option α,
      (∀ q, ∀ p, parent q = some p → q ∈ Reach \ Src ∧ Rel p q) ∧
      ∀ q ∈ Reach, ∃ s ∈ Src, ∃ L,
        DirWalk (fun a b ↦ parent b = some a) s q (s :: L) := by
  classical
  intro Reach
  have hSrc_sub : Src ⊆ Reach := fun s hs ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, [], dirWalk_singleton s⟩
  -- Inductively grow the tree `T` from `Src` to `Reach`, picking 1 parent per newly added node!
  suffices hgrow : ∀ m : ℕ, ∀ T : Finset α, Src ⊆ T → T ⊆ Reach → (Reach \ T).card = m →
      (∃ par : α → Option α,
        (∀ q p, par q = some p → q ∈ T \ Src ∧ Rel p q) ∧
        ∀ q ∈ T, ∃ s ∈ Src, ∃ L, DirWalk (fun a b ↦ par b = some a) s q (s :: L)) →
      ∃ par : α → Option α,
        (∀ q p, par q = some p → q ∈ Reach \ Src ∧ Rel p q) ∧
        ∀ q ∈ Reach, ∃ s ∈ Src, ∃ L, DirWalk (fun a b ↦ par b = some a) s q (s :: L) by
    refine hgrow (Reach \ Src).card Src (Finset.Subset.refl _) hSrc_sub rfl ⟨fun _ ↦ none, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro s hs; exact ⟨s, hs, [], dirWalk_singleton s⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hSrcT hTReach hm ⟨par, hpar_ok, hpar_reach⟩
    by_cases hempty : Reach \ T = ∅
    · have hTEq : T = Reach := Finset.eq_of_subset_of_card_le hTReach (by
        have := Finset.card_sdiff_add_card_eq_card hTReach
        rw [hempty, Finset.card_empty] at this; omega)
      subst hTEq
      exact ⟨par, hpar_ok, hpar_reach⟩
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hq₀R, hq₀notT⟩ := Finset.mem_sdiff.mp hq₀
      obtain ⟨s₀, hs₀, L₀, hL₀⟩ := (Finset.mem_filter.mp hq₀R).2
      -- Find an edge `a → b` along `(s₀ :: L₀)` with `a ∈ T` and `b ∉ T`
      have hcross : ∀ {x : α} {M : List α}, DirWalk Rel x q₀ (x :: M) → x ∈ T → q₀ ∉ T →
          ∃ a ∈ T, ∃ b ∈ Reach \ T, Rel a b := by
        intro x M
        induction M generalizing x with
        | nil =>
          intro hM hxT hqnot
          obtain ⟨_, rfl⟩ := hM
          exact (hqnot hxT).elim
        | cons y tail ihM =>
          intro hM hxT hqnot
          obtain ⟨_, hxy, hrest⟩ := hM
          by_cases hyT : y ∈ T
          · exact ihM hrest hyT hqnot
          · have hyR : y ∈ Reach := by
              obtain ⟨s₁, hs₁, L₁, hL₁⟩ := (Finset.mem_filter.mp (hTReach hxT)).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₁, hs₁, L₁ ++ [y],
                dirWalk_append hL₁ (dirWalk_cons hxy (dirWalk_singleton y))⟩
            exact ⟨x, hxT, y, Finset.mem_sdiff.mpr ⟨hyR, hyT⟩, hxy⟩
      obtain ⟨a, haT, b, hb, hab⟩ := hcross hL₀ (hSrcT hs₀) hq₀notT
      obtain ⟨hbR, hbnotT⟩ := Finset.mem_sdiff.mp hb
      let T' : Finset α := insert b T
      let par' : α → Option α := fun z ↦ if z = b then some a else par z
      have hpar'_old : ∀ {u v : α}, par v = some u → par' v = some u := fun {u v} h ↦ by
        have hvb : v ≠ b := fun hEq ↦ hbnotT (hEq ▸ (Finset.mem_sdiff.mp (hpar_ok v u h).1).1)
        simp [par', hvb, h]
      have hcard' : (Reach \ T').card + 1 = m := by
        have hsdiff : Reach \ T = insert b (Reach \ T') := by
          ext z; simp only [T', Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · intro ⟨hzR, hzT⟩
            by_cases hzb : z = b
            · exact Or.inl hzb
            · exact Or.inr ⟨hzR, fun h ↦ h.elim hzb hzT⟩
          · rintro (rfl | ⟨hzR, hzT'⟩)
            · exact ⟨hbR, hbnotT⟩
            · exact ⟨hzR, fun h ↦ hzT' (Or.inr h)⟩
        have hbnot : b ∉ Reach \ T' := by simp [T']
        rw [← hm, hsdiff, Finset.card_insert_of_notMem hbnot]
      refine ih (Reach \ T').card (by omega) T' (hSrcT.trans (Finset.subset_insert b T))
        (Finset.insert_subset hbR hTReach) rfl ⟨par', ?_, ?_⟩
      · intro q p hqp
        by_cases hqb : q = b
        · subst hqb
          simp only [par', ↓reduceIte, Option.some.injEq] at hqp
          subst hqp
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h ↦ hbnotT (hSrcT h)⟩, hab⟩
        · simp only [par', hqb, ↓reduceIte] at hqp
          obtain ⟨hqT, hpq⟩ := hpar_ok q p hqp
          exact ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hqT).1, (Finset.mem_sdiff.mp hqT).2⟩,
            hpq⟩
      · intro q hqT'
        have hlift : ∀ {u v : α} {L : List α},
            DirWalk (fun x y ↦ par y = some x) u v (u :: L) →
            DirWalk (fun x y ↦ par' y = some x) u v (u :: L) := by
          intro u v L
          induction L generalizing u with
          | nil => exact id
          | cons y tail ihL =>
            rintro ⟨_, h1, h2⟩
            exact dirWalk_cons (hpar'_old h1) (ihL h2)
        rcases Finset.mem_insert.mp hqT' with hqb | hqT
        · rw [hqb]
          obtain ⟨s, hs, L, hL⟩ := hpar_reach a haT
          exact ⟨s, hs, L ++ [b],
            dirWalk_append (hlift hL)
              (dirWalk_cons (by simp [par']) (dirWalk_singleton b))⟩
        · obtain ⟨s, hs, L, hL⟩ := hpar_reach q hqT
          exact ⟨s, hs, L, hlift hL⟩

/-- Helper: directed edge membership on a walk in a ribbon `R`. -/
private def walkUsesDirEdge {n : ℕ} (R : Ribbon n) :
    ∀ {u v : Fin n}, R.simpleGraph.Walk u v → Fin n → Fin n → Prop
  | _, _, .nil, _, _ => False
  | a, _, .cons (v := b) _ p, x, y => (a = x ∧ b = y) ∨ walkUsesDirEdge R p x y

private lemma walkUsesDirEdge_adj {n : ℕ} (R : Ribbon n) {u v x y : Fin n}
    (p : R.simpleGraph.Walk u v) (h : walkUsesDirEdge R p x y) : R.simpleGraph.Adj x y := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab _ ih =>
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact hab
    · exact ih h'

private lemma walkUsesDirEdge_mem_walkEdges {n : ℕ} (R : Ribbon n) {u v x y : Fin n}
    (p : R.simpleGraph.Walk u v) (h : walkUsesDirEdge R p x y) :
    ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr (walkUsesDirEdge_adj R p h).ne⟩ ∈ walkEdges R p := by
  classical
  induction p with
  | nil => exact h.elim
  | @cons a b c hab p' ih =>
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih h')

private lemma walkUsesDirEdge_mem_support {n : ℕ} (R : Ribbon n) {u v x y : Fin n}
    (p : R.simpleGraph.Walk u v) (h : walkUsesDirEdge R p x y) :
    x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact h.elim
  | @cons a b c hab p' ih =>
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨SimpleGraph.Walk.start_mem_support _, by simp [SimpleGraph.Walk.support_cons]⟩
    · obtain ⟨hx, hy⟩ := ih h'
      exact ⟨List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy⟩

private lemma walkUsesDirEdge_append_left {n : ℕ} (R : Ribbon n) {u v w x y : Fin n}
    (p₁ : R.simpleGraph.Walk u v) (p₂ : R.simpleGraph.Walk v w) :
    walkUsesDirEdge R p₁ x y → walkUsesDirEdge R (p₁.append p₂) x y := by
  induction p₁ with
  | nil => exact False.elim
  | @cons a b c hab q ih =>
    rintro (⟨rfl, rfl⟩ | h')
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (ih p₂ h')

private lemma walkUsesDirEdge_append_right {n : ℕ} (R : Ribbon n) {u v w x y : Fin n}
    (p₁ : R.simpleGraph.Walk u v) (p₂ : R.simpleGraph.Walk v w)
    (h : walkUsesDirEdge R p₂ x y) : walkUsesDirEdge R (p₁.append p₂) x y := by
  induction p₁ with
  | nil => exact h
  | @cons a b c hab q ih => exact Or.inr (ih p₂ h)

private noncomputable def walkSplitArcs {n : ℕ} (R : Ribbon n) :
    ∀ {u w : Fin n}, R.simpleGraph.Walk u w → Finset ((Fin n × Bool) × (Fin n × Bool))
  | u, _, .nil => {((u, false), (u, true))}
  | u, _, .cons (v := z) _ p => by
    classical
    exact insert ((u, false), (u, true)) (insert ((u, true), (z, false)) (walkSplitArcs R p))

/-- Telescoping sum along a `DirWalk` of a function `f : α → ℤ` equals `f u - f v`. -/
private def dirWalkArcs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: dirWalkArcs (y :: rest)

private lemma dirWalk_telescope {α : Type*} {Rel : α → α → Prop} (f : α → ℤ)
    {u v : α} {L : List α} (h : DirWalk Rel u v (u :: L)) :
    ((dirWalkArcs (u :: L)).map fun e ↦ f e.1 - f e.2).sum = f u - f v := by
  induction L generalizing u with
  | nil =>
    obtain ⟨_, rfl⟩ := h
    simp [dirWalkArcs]
  | cons y rest ih =>
    obtain ⟨_, _, hrest⟩ := h
    simp only [dirWalkArcs, List.map_cons, List.sum_cons]
    rw [ih hrest]
    ring

private lemma dirWalkArcs_mem_rel {α : Type*} {Rel : α → α → Prop}
    {u v : α} {L : List α} (h : DirWalk Rel u v (u :: L)) {p q : α}
    (he : (p, q) ∈ dirWalkArcs (u :: L)) : Rel p q := by
  induction L generalizing u with
  | nil => simp [dirWalkArcs] at he
  | cons y rest ih =>
    obtain ⟨_, huy, hrest⟩ := h
    simp only [dirWalkArcs, List.mem_cons, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | he'
    · exact huy
    · exact ih hrest he'

private lemma dirWalkArcs_nodup {α : Type*} {L : List α} (hnd : L.Nodup) :
    (dirWalkArcs L).Nodup := by
  induction L with
  | nil => simp [dirWalkArcs]
  | cons x tail ih =>
    cases tail with
    | nil => simp [dirWalkArcs]
    | cons y rest =>
      have hnd_tail : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      rw [dirWalkArcs, List.nodup_cons]
      refine ⟨?_, ih hnd_tail⟩
      intro hmem
      have hfsts : ∀ {M : List α} {a b : α}, (a, b) ∈ dirWalkArcs M → a ∈ M := by
        intro M
        induction M with
        | nil => intro _ _ h; simp [dirWalkArcs] at h
        | cons u t ihM =>
          cases t with
          | nil => intro _ _ h; simp [dirWalkArcs] at h
          | cons w r =>
            intro a b h
            simp only [dirWalkArcs, List.mem_cons, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩ | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u (ihM h')
      exact hxnot (hfsts hmem)

private lemma dirWalkArcs_not_rev {α : Type*} {L : List α} (hnd : L.Nodup) {p q : α}
    (h1 : (p, q) ∈ dirWalkArcs L) (h2 : (q, p) ∈ dirWalkArcs L) : False := by
  have hmem_pair : ∀ {M : List α} {a b : α}, (a, b) ∈ dirWalkArcs M → a ∈ M ∧ b ∈ M := by
    intro M
    induction M with
    | nil => intro _ _ h; simp [dirWalkArcs] at h
    | cons u t ihM =>
      cases t with
      | nil => intro _ _ h; simp [dirWalkArcs] at h
      | cons w r =>
        intro a b h
        simp only [dirWalkArcs, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h'
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨ha, hb⟩ := ihM h'
          exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
  induction L with
  | nil => simp [dirWalkArcs] at h1
  | cons x tail ih =>
    cases tail with
    | nil => simp [dirWalkArcs] at h1
    | cons y rest =>
      have hnd_tail := (List.nodup_cons.mp hnd).2
      have hxnot := (List.nodup_cons.mp hnd).1
      simp only [dirWalkArcs, List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · rcases h2 with ⟨hqp, _⟩ | h2'
        · exact hxnot (hqp ▸ List.mem_cons_self)
        · exact hxnot (hmem_pair h2').2
      · rcases h2 with ⟨rfl, rfl⟩ | h2'
        · exact hxnot (hmem_pair h1').2
        · exact ih hnd_tail h1' h2'

/-- **Proposition (`lem:conditioning_left`, `appendix-norm-bounds.tex:304-324`)**:
for any left ribbon `G`, there exists a reserved edge set `E_res ⊆ G.edgeSupport` with
`|E_res| ≤ 2 |G.V|` such that keeping any superset `E_res ⊆ E' ⊆ G.edgeSupport` preserves `IsLeft`.
-/
theorem left_reservation_exists {n : ℕ} (G : Ribbon n) (hL : G.IsLeft) :
    ∃ E_res : Finset (NonDiagEdge n), E_res ⊆ G.edgeSupport ∧
      E_res.card ≤ 2 * G.V.card ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ G.edgeSupport), E_res ⊆ E' →
        (G.withEdges E' hE').IsLeft := by
  classical
  -- Step 1: `k = |G.B| = mvsCard G.simpleGraph G.A G.B` vertex-disjoint paths from `G.A` to `G.B`
  have hmvs_eq : mvsCard G.simpleGraph G.A G.B = G.B.card :=
    ((hL.2.1 G.B G.hB).mpr rfl).2.symm
  set k := G.B.card
  obtain ⟨a₀, b₀, P₀, ha₀, hb₀, hpath₀, hint₀, hdisj₀⟩ := mvsCard_eq_menger G.simpleGraph G.A G.B
  let eFin : Fin k ≃ Fin (mvsCard G.simpleGraph G.A G.B) := finCongr hmvs_eq.symm
  let a₁ : Fin k → Fin n := fun i ↦ a₀ (eFin i)
  let b : Fin k → Fin n := fun i ↦ b₀ (eFin i)
  -- Trim `P₀ (eFin i)` to `Walk.nil` whenever `b i ∈ G.A` (preserving `b i` and disjointness!)
  have htrim : ∀ i : Fin k, ∃ a' : Fin n, ∃ p : G.simpleGraph.Walk a' (b i),
      a' ∈ G.A ∧
      (∀ x ∈ p.support, x ∈ (P₀ (eFin i)).support) ∧
      p.IsPath ∧
      (∀ v ∈ p.support, v ≠ a' → v ≠ b i → v ∉ G.A ∧ v ∉ G.B) ∧
      (walkEdges G p).card ≤ (p.support.toFinset \ G.A).card := by
    intro i
    by_cases h1 : b i ∈ G.A
    · refine ⟨b i, SimpleGraph.Walk.nil, h1, ?_, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro x hx
        have : x = b i := by simpa using hx
        exact this ▸ (P₀ (eFin i)).end_mem_support
      · intro v hv _ hvb
        exact (hvb (by simpa using hv)).elim
      · simp
    · refine ⟨a₁ i, P₀ (eFin i), ha₀ (eFin i), fun _ h ↦ h, hpath₀ (eFin i),
        hint₀ (eFin i), ?_⟩
      have hsub_eq : (P₀ (eFin i)).support.toFinset ∩ G.A = {a₁ i} := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hxA⟩
          by_contra hxa
          have hxb : x ≠ b i := fun h ↦ h1 (h ▸ hxA)
          exact (hint₀ (eFin i) x hxP hxa hxb).1 hxA
        · rintro rfl; exact ⟨(P₀ (eFin i)).start_mem_support, ha₀ (eFin i)⟩
      have hlen := walkEdges_card_le G (P₀ (eFin i))
      have hnd : (P₀ (eFin i)).support.toFinset.card = (P₀ (eFin i)).support.length :=
        List.toFinset_card_of_nodup (hpath₀ (eFin i)).support_nodup
      have hsplit := Finset.card_inter_add_card_sdiff (P₀ (eFin i)).support.toFinset G.A
      rw [hsub_eq, Finset.card_singleton] at hsplit
      omega
  let a : Fin k → Fin n := fun i ↦ Classical.choose (htrim i)
  let P : ∀ i : Fin k, G.simpleGraph.Walk (a i) (b i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (htrim i))
  have hPspec : ∀ i, a i ∈ G.A ∧
      (∀ x ∈ (P i).support, x ∈ (P₀ (eFin i)).support) ∧
      (P i).IsPath ∧
      (∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ G.A ∧ v ∉ G.B) ∧
      (walkEdges G (P i)).card ≤ ((P i).support.toFinset \ G.A).card :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (htrim i))
  have ha : ∀ i, a i ∈ G.A := fun i ↦ (hPspec i).1
  have hb : ∀ i, b i ∈ G.B := fun i ↦ hb₀ (eFin i)
  have hP_sub_P₀ : ∀ i x, x ∈ (P i).support → x ∈ (P₀ (eFin i)).support := fun i ↦ (hPspec i).2.1
  have hP_disj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := fun i j hij ↦
    List.disjoint_left.mpr fun x hxi hxj ↦
      List.disjoint_left.mp (hdisj₀ (eFin.injective.ne hij))
        (hP_sub_P₀ i x hxi) (hP_sub_P₀ j x hxj)
  have hP_path : ∀ i, (P i).IsPath := fun i ↦ (hPspec i).2.2.1
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne
    have hmem : b i ∈ (P j).support := by rw [hij]; exact (P j).end_mem_support
    exact List.disjoint_left.mp (hP_disj hne) (P i).end_mem_support hmem
  have hb_surj : ∀ v ∈ G.B, ∃ i : Fin k, b i = v := by
    have himg : Finset.univ.image b = G.B :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hb i)
        (by rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin])
    intro v hv
    rw [← himg] at hv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  -- Also no vertex of `P i` other than `b i` is in `G.B` (since `b` is surjective onto `G.B` and
  -- paths are pairwise vertex-disjoint!)
  have hP_only_b_in_B : ∀ i, ∀ x ∈ (P i).support, x ∈ G.B → x = b i := by
    intro i x hx hxB
    obtain ⟨j, rfl⟩ := hb_surj x hxB
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (congrArg b h.symm)
    exact List.disjoint_left.mp (hP_disj hij) hx (P j).end_mem_support
  -- Edge set `E₁` of all `P i` has `|E₁| ≤ |VP \ G.A|`
  let E₁ : Finset (NonDiagEdge n) := Finset.univ.biUnion fun i : Fin k ↦ walkEdges G (P i)
  let VP : Finset (Fin n) := Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset
  have hE₁sub : E₁ ⊆ G.edgeSupport := Finset.biUnion_subset.mpr fun i _ ↦ walkEdges_subset G (P i)
  have hVP_sub : VP ⊆ G.V := Finset.biUnion_subset.mpr fun i _ x hx ↦
    Ribbon.walk_mem_V G (G.hA (ha i)) (P i) x (List.mem_toFinset.mp hx)
  have hE₁card : E₁.card ≤ (VP \ G.A).card := by
    have hPi_le : ∀ i, (walkEdges G (P i)).card ≤ ((P i).support.toFinset \ G.A).card :=
      fun i ↦ (hPspec i).2.2.2.2
    calc E₁.card ≤ ∑ i : Fin k, (walkEdges G (P i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, ((P i).support.toFinset \ G.A).card :=
            Finset.sum_le_sum fun i _ ↦ hPi_le i
      _ = (Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset \ G.A).card := by
            symm
            refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            exact List.disjoint_left.mp (hP_disj hij)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxi).1)
              (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxj).1)
      _ = (VP \ G.A).card := by
            congr 1; ext x
            simp only [VP, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hx, hnot⟩ ↦ ⟨⟨i, hx⟩, hnot⟩, fun ⟨⟨i, hx⟩, hnot⟩ ↦ ⟨i, hx, hnot⟩⟩
  -- Step 2: Spanning forest `E₂` on `W = G.V \ G.B` rooted at `R_root = (VP ∪ G.A) \ G.B`
  let W : Finset (Fin n) := G.V \ G.B
  let R_root : Finset (Fin n) := (VP ∪ G.A) \ G.B
  have hRW : R_root ⊆ W := Finset.sdiff_subset_sdiff (Finset.union_subset hVP_sub G.hA)
    (Finset.Subset.refl _)
  have hreach_W : ∀ v ∈ W, ∃ r ∈ R_root, ∃ p : G.simpleGraph.Walk v r,
      ∀ x ∈ p.support, x ∈ W := by
    intro v hv
    obtain ⟨hvV, hvnotB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, huA, w, hw⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hvV hvnotB)
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huA, hw u w.start_mem_support⟩,
      w.reverse, fun x hx ↦ ?_⟩
    have hxw : x ∈ w.support := by simpa [SimpleGraph.Walk.support_reverse] using hx
    exact Finset.mem_sdiff.mpr ⟨Ribbon.walk_mem_V G (G.hA huA) w x hxw, hw x hxw⟩
  obtain ⟨F₂, hF₂prop, hF₂card, hF₂reach⟩ :=
    exists_bfs_forest_edges G.simpleGraph W R_root hRW hreach_W
  let E₂ : Finset (NonDiagEdge n) := G.edgeSupport.filter fun e ↦ e.1 ∈ F₂
  have hE₂sub : E₂ ⊆ G.edgeSupport := Finset.filter_subset _ _
  have hE₂card : E₂.card ≤ (W \ R_root).card := by
    have hinj : E₂.card ≤ F₂.card := by
      have hsub : E₂.image Subtype.val ⊆ F₂ := by
        intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      calc E₂.card = (E₂.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ F₂.card := Finset.card_le_card hsub
    exact hinj.trans hF₂card
  have hE₁₂card : (E₁ ∪ E₂).card ≤ G.V.card := by
    have hdisj12 : Disjoint (VP \ G.A) (W \ R_root) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hxVP, _⟩ := Finset.mem_sdiff.mp hx1
      obtain ⟨hxW, hxnotR⟩ := Finset.mem_sdiff.mp hx2
      exact hxnotR (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxVP,
        (Finset.mem_sdiff.mp hxW).2⟩)
    have hsubV : (VP \ G.A) ∪ (W \ R_root) ⊆ G.V := Finset.union_subset
      (Finset.sdiff_subset.trans hVP_sub) (Finset.sdiff_subset.trans Finset.sdiff_subset)
    calc (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
      _ ≤ (VP \ G.A).card + (W \ R_root).card := Nat.add_le_add hE₁card hE₂card
      _ = ((VP \ G.A) ∪ (W \ R_root)).card := (Finset.card_union_of_disjoint hdisj12).symm
      _ ≤ G.V.card := Finset.card_le_card hsubV
  -- Step 3: Split-vertex residual digraph `ResAdj` on `Fin n × Bool` (`false = in`, `true = out`)
  let NetArc : (Fin n × Bool) → (Fin n × Bool) → Prop := fun p q ↦
    (p.1 ∈ G.V ∧ p.2 = false ∧ q = (p.1, true)) ∨
    (p.2 = true ∧ q.2 = false ∧ G.simpleGraph.Adj p.1 q.1)
  let inFlow : (Fin n × Bool) → (Fin n × Bool) → Prop := fun p q ↦
    (p.1 ∈ VP ∧ p.2 = false ∧ q = (p.1, true)) ∨
    (p.2 = true ∧ q.2 = false ∧ ∃ i : Fin k, walkUsesDirEdge G (P i) p.1 q.1)
  have hinFlow_net : ∀ p q, inFlow p q → NetArc p q := fun p q h ↦ by
    rcases h with ⟨hpV, hpf, rfl⟩ | ⟨hpt, hqf, i, hi⟩
    · exact Or.inl ⟨hVP_sub hpV, hpf, rfl⟩
    · exact Or.inr ⟨hpt, hqf, walkUsesDirEdge_adj G (P i) hi⟩
  let ResAdj : (Fin n × Bool) → (Fin n × Bool) → Prop := fun p q ↦
    (NetArc p q ∧ ¬ inFlow p q) ∨ inFlow q p
  let Src : Finset (Fin n × Bool) :=
    (G.A.filter fun u ↦ ¬ ∃ i : Fin k, a i = u).image fun u ↦ (u, false)
  let Reach : Finset (Fin n × Bool) :=
    Finset.univ.filter fun q ↦ ∃ s ∈ Src, ∃ L, DirWalk ResAdj s q (s :: L)
  -- Claim A: for every `v ∈ G.B \ G.A`, `(v, false) ∈ Reach`!
  have hClaimA : ∀ v ∈ G.B \ G.A, (v, false) ∈ Reach := by
    intro v hv
    obtain ⟨hvB, hvnotA⟩ := Finset.mem_sdiff.mp hv
    by_contra hvnotR
    -- Helper: `Reach` is closed under `ResAdj`
    have hR_closed : ∀ {p q : Fin n × Bool}, p ∈ Reach → ResAdj p q → q ∈ Reach := by
      intro p q hp hpq
      obtain ⟨s, hs, L, hL⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, L ++ [q],
        dirWalk_append hL (dirWalk_cons hpq (dirWalk_singleton q))⟩
    -- No `inFlow` arc enters `Reach` from outside `Reach` (else its reverse is in `ResAdj`)
    have hno_enter : ∀ {p q : Fin n × Bool}, inFlow p q → q ∈ Reach → p ∈ Reach :=
      fun hflow hqR ↦ hR_closed hqR (Or.inr hflow)
    -- Walk-level consequence: if `(b i, false) ∈ Reach`, then `(a i, false) ∈ Reach`; more
    -- generally along `P i`, `Reach` is downward-closed!
    have hPi_down : ∀ i : Fin k, ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w),
        (∀ x y, walkUsesDirEdge G p x y → walkUsesDirEdge G (P i) x y) →
        (∀ x ∈ p.support, x ∈ VP) →
        (w, false) ∈ Reach → (u, false) ∈ Reach := by
      intro i u w p
      induction p with
      | nil => intro _ _ h; exact h
      | @cons x y z hxy p' ih =>
        intro hdir hmem hz
        have hyF : (y, false) ∈ Reach := ih
          (fun a' b' h ↦ hdir a' b' (Or.inr h))
          (fun t ht ↦ hmem t (List.mem_cons_of_mem x ht)) hz
        have hflow_xy : inFlow (x, true) (y, false) :=
          Or.inr ⟨rfl, rfl, i, hdir x y (Or.inl ⟨rfl, rfl⟩)⟩
        have hxT : (x, true) ∈ Reach := hno_enter hflow_xy hyF
        have hflow_x : inFlow (x, false) (x, true) :=
          Or.inl ⟨hmem x (SimpleGraph.Walk.start_mem_support _), rfl, rfl⟩
        exact hno_enter hflow_x hxT
    -- Pick at most one vertex `sOf i ∈ (P i).support` per path `P i`!
    have hPi_exit : ∀ i : Fin k, (a i, false) ∈ Reach → (b i, false) ∉ Reach →
        ∃ x ∈ (P i).support, (x, false) ∈ Reach ∧
          ((x, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G (P i) x y ∧ (y, false) ∉ Reach) := by
      intro i haR hbnotR
      have haux : ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w),
          (∀ x y, walkUsesDirEdge G p x y → walkUsesDirEdge G (P i) x y) →
          (u, false) ∈ Reach → (w, false) ∉ Reach →
          ∃ x ∈ p.support, (x, false) ∈ Reach ∧
            ((x, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G (P i) x y ∧ (y, false) ∉ Reach) := by
        intro u w p
        induction p with
        | nil => intro _ hu hw; exact (hw hu).elim
        | @cons x y z hxy p' ih =>
          intro hdir hxF hznot
          by_cases hxT : (x, true) ∈ Reach
          · by_cases hyF : (y, false) ∈ Reach
            · obtain ⟨t, ht, h1, h2⟩ := ih (fun a' b' h ↦ hdir a' b' (Or.inr h)) hyF hznot
              exact ⟨t, List.mem_cons_of_mem x ht, h1, h2⟩
            · exact ⟨x, SimpleGraph.Walk.start_mem_support _, hxF,
                Or.inr ⟨y, hdir x y (Or.inl ⟨rfl, rfl⟩), hyF⟩⟩
          · exact ⟨x, SimpleGraph.Walk.start_mem_support _, hxF, Or.inl hxT⟩
      exact haux (P i) (fun _ _ h ↦ h) haR hbnotR
    let sOf : Fin k → Fin n := fun i ↦
      if haR : (a i, false) ∈ Reach then
        if hbR : (b i, false) ∈ Reach then b i
        else Classical.choose (hPi_exit i haR hbR)
      else a i
    have hsOf_mem : ∀ i, sOf i ∈ (P i).support := fun i ↦ by
      dsimp only [sOf]; split_ifs with haR hbR
      · exact (P i).end_mem_support
      · exact (Classical.choose_spec (hPi_exit i haR hbR)).1
      · exact (P i).start_mem_support
    let S : Finset (Fin n) := Finset.univ.image sOf
    have hS_sub : S ⊆ G.V := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Ribbon.walk_mem_V G (G.hA (ha i)) (P i) _ (hsOf_mem i)
    have hS_card : S.card ≤ k :=
      Finset.card_image_le.trans_eq (by simp)
    -- Every exit vertex along `P i` equals `sOf i` (because `Reach` is downward-closed along `P i`,
    -- there is at most ONE node where `P i` leaves `Reach`!)
    have hPi_unique_exit : ∀ i x, x ∈ (P i).support → (x, false) ∈ Reach →
        ((x, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G (P i) x y ∧ (y, false) ∉ Reach) →
        x = sOf i := by
      intro i x hxP hxF hexit
      have haR : (a i, false) ∈ Reach :=
        hPi_down i ((P i).takeUntil x hxP)
          (fun u w h ↦ by
            have hspec := (P i).take_spec hxP
            have h1 := walkUsesDirEdge_append_left G ((P i).takeUntil x hxP)
              ((P i).dropUntil x hxP) h
            simpa [hspec] using h1)
          (fun t ht ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support _ hxP ht)⟩)
          hxF
      -- If `(b i, false) ∈ Reach`, then every vertex of `P i` has `(x, true) ∈ Reach` and every
      -- successor `(y, false) ∈ Reach`!
      have hPi_all_in : ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w),
          (∀ r t, walkUsesDirEdge G p r t → walkUsesDirEdge G (P i) r t) →
          (∀ t ∈ p.support, t ∈ VP) → (w, false) ∈ Reach →
          (∀ t ∈ p.support, (t, false) ∈ Reach) ∧
          (∀ r t, walkUsesDirEdge G p r t → (r, true) ∈ Reach ∧ (t, false) ∈ Reach) := by
        intro u w p
        induction p with
        | @nil u =>
          intro _ _ hw
          exact ⟨fun t ht ↦ (by simpa using ht : t = u) ▸ hw, fun _ _ h ↦ h.elim⟩
        | @cons c d e hcd q ihq =>
          intro hdir hmem heR
          obtain ⟨h1, h2⟩ := ihq (fun r t h ↦ hdir r t (Or.inr h))
            (fun t ht ↦ hmem t (List.mem_cons_of_mem c ht)) heR
          have hdF : (d, false) ∈ Reach := h1 d (SimpleGraph.Walk.start_mem_support _)
          have hcT : (c, true) ∈ Reach :=
            hno_enter (Or.inr ⟨rfl, rfl, i, hdir c d (Or.inl ⟨rfl, rfl⟩)⟩) hdF
          have hcF : (c, false) ∈ Reach :=
            hno_enter (Or.inl ⟨hmem c (SimpleGraph.Walk.start_mem_support _), rfl, rfl⟩) hcT
          refine ⟨fun t ht ↦ ?_, fun r t hrt ↦ ?_⟩
          · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact hcF
            · exact h1 t ht'
          · rcases hrt with ⟨rfl, rfl⟩ | h'
            · exact ⟨hcT, hdF⟩
            · exact h2 r t h'
      by_cases hbR : (b i, false) ∈ Reach
      · obtain ⟨_, h2⟩ := hPi_all_in (P i) (fun _ _ h ↦ h)
          (fun t ht ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ht⟩) hbR
        by_cases hxb : x = b i
        · simp [sOf, haR, hbR, hxb]
        · exfalso
          rcases hexit with hxnotT | ⟨y, hxy, hynotF⟩
          · have hsucc : ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w),
                x ∈ p.support → x ≠ w → ∃ y, walkUsesDirEdge G p x y := by
              intro u w p
              induction p with
              | nil => intro hx hne; exact (hne (by simpa using hx)).elim
              | @cons c d e _ q ihq =>
                intro hx hne
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact ⟨d, Or.inl ⟨rfl, rfl⟩⟩
                · obtain ⟨y, hy⟩ := ihq hx' hne
                  exact ⟨y, Or.inr hy⟩
            obtain ⟨y, hxy⟩ := hsucc (P i) hxP hxb
            exact hxnotT (h2 x y hxy).1
          · exact hynotF (h2 x y hxy).2
      · -- Uniqueness of exit vertex along simple path `P i`:
        have hspec := Classical.choose_spec (hPi_exit i haR hbR)
        set x' := Classical.choose (hPi_exit i haR hbR)
        have hsOf_eq : sOf i = x' := by simp [sOf, haR, hbR, x']
        rw [hsOf_eq]
        -- Along any simple path `p`, two vertices `x, x'` both having `(·, false) ∈ Reach` and
        -- exiting `Reach` must be equal (because the earlier one's exit prevents the later one from
        -- having `(·, false) ∈ Reach`!)
        have huniq_walk : ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w),
            p.IsPath →
            (∀ r t, walkUsesDirEdge G p r t → walkUsesDirEdge G (P i) r t) →
            (∀ t ∈ p.support, t ∈ VP) →
            ∀ x₁ ∈ p.support, ∀ x₂ ∈ p.support,
              (x₁, false) ∈ Reach →
              ((x₁, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G p x₁ y ∧ (y, false) ∉ Reach) →
              (x₂, false) ∈ Reach →
              ((x₂, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G p x₂ y ∧ (y, false) ∉ Reach) →
              x₁ = x₂ := by
          intro u w p
          induction p with
          | @nil u =>
            intro _ _ _ x₁ h1 x₂ h2 _ _ _ _
            exact (by simpa using h1 : x₁ = u).trans (by simpa using h2 : x₂ = u).symm
          | @cons c d e hcd q ihq =>
            intro hp hdir hmem x₁ h1 x₂ h2 h1F h1ex h2F h2ex
            have hqpath : q.IsPath := hp.of_cons
            have hcnotq : c ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
            have hdir_q : ∀ r t, walkUsesDirEdge G q r t → walkUsesDirEdge G (P i) r t :=
              fun r t h ↦ hdir r t (Or.inr h)
            have hmem_q : ∀ t ∈ q.support, t ∈ VP :=
              fun t ht ↦ hmem t (List.mem_cons_of_mem c ht)
            have hno_c_q : ∀ y, ¬ walkUsesDirEdge G q c y := fun y h ↦
              hcnotq (walkUsesDirEdge_mem_support G q h).1
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1 h2
            rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
            · rfl
            · exfalso
              have hdF : (d, false) ∈ Reach :=
                hPi_down i (q.takeUntil x₂ h2')
                  (fun r t h ↦ hdir_q r t (by
                    have hspec_q := q.take_spec h2'
                    simpa [hspec_q] using walkUsesDirEdge_append_left G
                      (q.takeUntil x₂ h2') (q.dropUntil x₂ h2') h))
                  (fun t ht ↦ hmem_q t (SimpleGraph.Walk.support_takeUntil_subset_support _ h2' ht))
                  h2F
              have hcT : (x₁, true) ∈ Reach :=
                hno_enter (Or.inr ⟨rfl, rfl, i, hdir x₁ d (Or.inl ⟨rfl, rfl⟩)⟩) hdF
              rcases h1ex with hcnotT | ⟨y, hcy, hynotF⟩
              · exact hcnotT hcT
              · rcases hcy with ⟨_, rfl⟩ | hcy'
                · exact hynotF hdF
                · exact hno_c_q y hcy'
            · exfalso
              have hdF : (d, false) ∈ Reach :=
                hPi_down i (q.takeUntil x₁ h1')
                  (fun r t h ↦ hdir_q r t (by
                    have hspec_q := q.take_spec h1'
                    simpa [hspec_q] using walkUsesDirEdge_append_left G
                      (q.takeUntil x₁ h1') (q.dropUntil x₁ h1') h))
                  (fun t ht ↦ hmem_q t (SimpleGraph.Walk.support_takeUntil_subset_support _ h1' ht))
                  h1F
              have hcT : (x₂, true) ∈ Reach :=
                hno_enter (Or.inr ⟨rfl, rfl, i, hdir x₂ d (Or.inl ⟨rfl, rfl⟩)⟩) hdF
              rcases h2ex with hcnotT | ⟨y, hcy, hynotF⟩
              · exact hcnotT hcT
              · rcases hcy with ⟨_, rfl⟩ | hcy'
                · exact hynotF hdF
                · exact hno_c_q y hcy'
            · have h1ex' : (x₁, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G q x₁ y ∧
              (y, false) ∉ Reach :=
                h1ex.imp_right fun ⟨y, hxy, hy⟩ ↦
                  ⟨y, hxy.resolve_left fun ⟨hx1c, _⟩ ↦ hcnotq (hx1c ▸ h1'), hy⟩
              have h2ex' : (x₂, true) ∉ Reach ∨ ∃ y, walkUsesDirEdge G q x₂ y ∧
                (y, false) ∉ Reach :=
                h2ex.imp_right fun ⟨y, hxy, hy⟩ ↦
                  ⟨y, hxy.resolve_left fun ⟨hx2c, _⟩ ↦ hcnotq (hx2c ▸ h2'), hy⟩
              exact ihq hqpath hdir_q hmem_q x₁ h1' x₂ h2' h1F h1ex' h2F h2ex'
        exact huniq_walk (P i) (hP_path i) (fun _ _ h ↦ h)
          (fun t ht ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ht⟩)
          x hxP x' hspec.1 hxF hexit hspec.2.1 hspec.2.2
    -- Wait: cleanly cover `x = sOf i` including when `(b i, false) ∈ Reach` and `x = b i`:
    have hS_sep : IsVertexSep G.simpleGraph G.A G.B S := by
      intro u huA w hwB walk
      by_contra hnoS
      push Not at hnoS
      -- Every vertex `z` along `walk` has `(z, false) ∈ Reach`!
      have hstart : (u, false) ∈ Reach := by
        by_cases hex : ∃ i : Fin k, a i = u
        · obtain ⟨i, rfl⟩ := hex
          by_contra hanot
          have hsEq : sOf i = a i := by simp [sOf, hanot]
          exact hnoS (a i) walk.start_mem_support
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hsEq⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (u, false),
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huA, hex⟩, rfl⟩, [],
            dirWalk_singleton _⟩
      have hwalk_in_R : ∀ {x y : Fin n} (p : G.simpleGraph.Walk x y),
          x ∈ G.V → (∀ z ∈ p.support, z ∉ S) → (x, false) ∈ Reach → (y, false) ∈ Reach := by
        intro x y p
        induction p with
        | nil => intro _ _ h; exact h
        | @cons x z y hxz _ ih =>
          intro hxV hno hxF
          have hxnotS : x ∉ S := hno x (SimpleGraph.Walk.start_mem_support _)
          have hxT : (x, true) ∈ Reach := by
            by_contra hxnotT
            by_cases hfl : inFlow (x, false) (x, true)
            · rcases hfl with ⟨hxVP, _, _⟩ | ⟨h, _, _⟩
              · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxVP
                by_cases hbiR : (b i, false) ∈ Reach
                · -- If `x = b i` then `sOf i = b i = x ∈ S`; else `hPi_unique_exit` fails?
                  by_cases hxb : x = b i
                  · have haR : (a i, false) ∈ Reach := hPi_down i (P i) (fun _ _ h ↦ h)
                      (fun t ht ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                        List.mem_toFinset.mpr ht⟩) hbiR
                    have hsEq : sOf i = x := by simp [sOf, haR, hbiR, hxb]
                    exact hxnotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hsEq⟩)
                  · -- Since `x ≠ b i` and `(b i, false) ∈ Reach`, `(x, true) ∈ Reach`
                    have hsucc : ∀ {r t : Fin n} (q : G.simpleGraph.Walk r t),
                        x ∈ q.support → x ≠ t → ∃ y', walkUsesDirEdge G q x y' := by
                      intro r t q
                      induction q with
                      | nil => intro hx hne; exact (hne (by simpa using hx)).elim
                      | @cons c d e _ q' ihq' =>
                        intro hx hne
                        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
                        rcases hx with rfl | hx'
                        · exact ⟨d, Or.inl ⟨rfl, rfl⟩⟩
                        · obtain ⟨y', hy'⟩ := ihq' hx' hne
                          exact ⟨y', Or.inr hy'⟩
                    obtain ⟨y', hxy'⟩ := hsucc (P i) (List.mem_toFinset.mp hxi) hxb
                    have hy'P : y' ∈ (P i).support := (walkUsesDirEdge_mem_support G (P i) hxy').2
                    have hy'F : (y', false) ∈ Reach := hPi_down i ((P i).dropUntil y' hy'P)
                      (fun r t h ↦ by
                        have hspec := (P i).take_spec hy'P
                        simpa [hspec] using walkUsesDirEdge_append_right G
                          ((P i).takeUntil y' hy'P) ((P i).dropUntil y' hy'P) h)
                      (fun t ht ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                        List.mem_toFinset.mpr
                          (SimpleGraph.Walk.support_dropUntil_subset_support _ hy'P ht)⟩) hbiR
                    exact hxnotT (hno_enter (Or.inr ⟨rfl, rfl, i, hxy'⟩) hy'F)
                · -- `(b i, false) ∉ Reach`
                  by_cases hxb : x = b i
                  · exact hbiR (hxb ▸ hxF)
                  · have hEq := hPi_unique_exit i x (List.mem_toFinset.mp hxi) hxF (Or.inl hxnotT)
                    exact hxnotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq.symm⟩)
              · exact Bool.noConfusion h
            · exact hxnotT (hR_closed hxF (Or.inl ⟨Or.inl ⟨hxV, rfl, rfl⟩, hfl⟩))
          have hzF : (z, false) ∈ Reach := by
            by_contra hznotF
            by_cases hfl : inFlow (x, true) (z, false)
            · rcases hfl with ⟨_, h, _⟩ | ⟨_, _, i, hxz_i⟩
              · exact Bool.noConfusion h
              · have hxP : x ∈ (P i).support := (walkUsesDirEdge_mem_support G (P i) hxz_i).1
                have hEq := hPi_unique_exit i x hxP hxF (Or.inr ⟨z, hxz_i, hznotF⟩)
                exact hxnotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq.symm⟩)
            · exact hznotF (hR_closed hxT (Or.inl ⟨Or.inr ⟨rfl, rfl, hxz⟩, hfl⟩))
          have hzV : z ∈ G.V := G.hE _ (Ribbon.simpleGraph_adj.mp hxz).2 z (Sym2.mem_mk_right x z)
          exact ih hzV (fun t ht ↦ hno t (List.mem_cons_of_mem x ht)) hzF
      have hwR : (w, false) ∈ Reach := hwalk_in_R walk (G.hA huA) hnoS hstart
      obtain ⟨j, rfl⟩ := hb_surj w hwB
      have haR : (a j, false) ∈ Reach := hPi_down j (P j) (fun _ _ h ↦ h)
        (fun t ht ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, List.mem_toFinset.mpr ht⟩) hwR
      have hsEq : sOf j = b j := by simp [sOf, haR, hwR]
      exact hnoS (b j) walk.end_mem_support
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hsEq⟩)
    -- `S` is an MVS of `G` (since `|S| ≤ |G.B| = mvsCard`), so `S = G.B`, contradicting `v ∉ S`!
    have hS_mvs : IsMinVertexSep G.simpleGraph G.A G.B S :=
      ⟨hS_sep, le_antisymm (hS_card.trans hmvs_eq.symm.le) (mvsCard_le_card hS_sep)⟩
    have hS_eq : S = G.B := (hL.2.1 S hS_sub).mp hS_mvs
    have hvS : v ∈ S := hS_eq ▸ hvB
    obtain ⟨j, _, hjv⟩ := Finset.mem_image.mp hvS
    obtain ⟨i₀, rfl⟩ := hb_surj v hvB
    have hji₀ : j = i₀ := by
      by_contra hne
      exact List.disjoint_left.mp (hP_disj hne) (hsOf_mem j) (hjv.symm ▸ (P i₀).end_mem_support)
    subst hji₀
    by_cases haR : (a j, false) ∈ Reach
    · simp only [sOf, haR, hvnotR, ↓reduceDIte] at hjv
      have hspec := Classical.choose_spec (hPi_exit j haR hvnotR)
      exact hvnotR (hjv ▸ hspec.2.1)
    · simp only [sOf, haR, ↓reduceDIte] at hjv
      exact hvnotA (hjv ▸ ha j)
  -- Step 4: Extract directed spanning tree `parent` in `ResAdj` and collect type-4 edges `E₃`
  obtain ⟨parent, hpar_ok, hpar_reach⟩ := exists_dir_bfs_tree ResAdj Src
  -- For each `y ∈ G.V`, if `parent (y, false) = some (x, true)` with `G.Adj x y`, add `{x, y}`!
  let optEdge : Fin n → Option (NonDiagEdge n) := fun y ↦
    match parent (y, false) with
    | some (x, true) =>
        if h : G.simpleGraph.Adj x y then
          some ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h.ne⟩
        else none
    | _ => none
  let E₃ : Finset (NonDiagEdge n) :=
    G.V.biUnion fun y ↦ (optEdge y).toFinset
  have hE₃sub : E₃ ⊆ G.edgeSupport := by
    intro e he
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp he
    simp only [Option.mem_toFinset, optEdge] at hy
    cases hp : parent (y, false) with
    | none => simp [hp] at hy
    | some p =>
      rcases p with ⟨x, b'⟩
      cases b' with
      | false => simp [hp] at hy
      | true =>
        simp only [hp] at hy
        split_ifs at hy with hadj
        · have hy' : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hadj.ne⟩ = e := by
            simpa using hy
          rw [← hy']
          exact Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadj).2
        · simp at hy
  have hE₃card : E₃.card ≤ G.V.card := by
    calc E₃.card ≤ ∑ y ∈ G.V, (optEdge y).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.V, 1 := Finset.sum_le_sum fun y _ ↦ by
            cases optEdge y <;> simp
      _ = G.V.card := by simp
  refine ⟨(E₁ ∪ E₂) ∪ E₃, Finset.union_subset (Finset.union_subset hE₁sub hE₂sub) hE₃sub, ?_, ?_⟩
  · calc ((E₁ ∪ E₂) ∪ E₃).card ≤ (E₁ ∪ E₂).card + E₃.card := Finset.card_union_le _ _
      _ ≤ G.V.card + G.V.card := Nat.add_le_add hE₁₂card hE₃card
      _ = 2 * G.V.card := by omega
  · intro E' hE' hsub
    let G' := G.withEdges E' hE'
    have hE₁' : E₁ ⊆ E' := (Finset.subset_union_left.trans Finset.subset_union_left).trans hsub
    have hE₂' : E₂ ⊆ E' := (Finset.subset_union_right.trans Finset.subset_union_left).trans hsub
    have hE₃' : E₃ ⊆ E' := Finset.subset_union_right.trans hsub
    have hG'_le_G : ∀ {x y : Fin n}, G'.simpleGraph.Adj x y → G.simpleGraph.Adj x y := by
      intro x y h
      rw [Ribbon.simpleGraph_adj] at h ⊢
      exact ⟨h.1, Multiset.mem_toFinset.mp (hE' (by simpa [G'] using h.2))⟩
    have hP_lift : ∀ i, ∃ q : G'.simpleGraph.Walk (a i) (b i), q.support = (P i).support :=
      fun i ↦ walk_lift_withEdges G hE' (P i)
        ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)).trans hE₁')
    have hmvs' : mvsCard G'.simpleGraph G.A G.B = k := by
      apply le_antisymm
      · exact mvsCard_le_right _ _ _
      · obtain ⟨S, hSsep, hScard⟩ := exists_mvs G'.simpleGraph G.A G.B
        let Q : ∀ i : Fin k, G'.simpleGraph.Walk (a i) (b i) := fun i ↦
          Classical.choose (hP_lift i)
        have hQ_supp : ∀ i, (Q i).support = (P i).support := fun i ↦
          Classical.choose_spec (hP_lift i)
        have hQ_disj : Pairwise fun i j ↦ (Q i).support.Disjoint (Q j).support := fun i j hij ↦ by
          dsimp only; rw [hQ_supp i, hQ_supp j]; exact hP_disj hij
        have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support ha hb hQ_disj hSsep
        simpa [hScard] using hle
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Condition 1: `G'.IsProper` (edges are a `Finset.val`, hence `Nodup`!)
      rw [Ribbon.isProper_iff]
      exact E'.nodup
    · -- Condition 2: `G.B` is the UNIQUE MVS of `G'` between `G.A` and `G.B`
      intro S hSV
      change IsMinVertexSep G'.simpleGraph G.A G.B S ↔ S = G.B
      constructor
      · intro ⟨hSsep, hScard⟩
        rw [hmvs'] at hScard
        by_contra hne
        -- Since `|S| = |G.B|` and `S ≠ G.B`, there exists `v ∈ G.B \ S`!
        have hex_v : ∃ v ∈ G.B, v ∉ S := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall hScard.le).symm
        obtain ⟨v, hvB, hvnotS⟩ := hex_v
        have hvnotA : v ∉ G.A := fun hvA ↦
          hvnotS (inter_subset_of_isVertexSep hSsep (Finset.mem_inter.mpr ⟨hvA, hvB⟩))
        have hvReach : (v, false) ∈ Reach := hClaimA v (Finset.mem_sdiff.mpr ⟨hvB, hvnotA⟩)
        obtain ⟨s₀, hs₀, L₀, hL₀⟩ := hpar_reach (v, false) hvReach
        obtain ⟨L, hLwalk, hLnd⟩ := dirWalk_to_nodup hL₀
        -- Cut `Y`: `(x, false) ∈ Y ↔ x ∈ R_S ∪ S`, `(x, true) ∈ Y ↔ x ∈ R_S`
        let R_S : Finset (Fin n) := reachableAvoiding G'.simpleGraph G.A S
        let fY : (Fin n × Bool) → ℤ := fun p ↦
          if p.2 then (if p.1 ∈ R_S then 1 else 0)
          else (if p.1 ∈ R_S ∪ S then 1 else 0)
        -- Every forward graph arc `(x, true) → (y, false)` in `G'` satisfies `fY(x, true) - fY(y,
        -- false) ≤ 0`!
        have hgraph_nonpos : ∀ {x y : Fin n}, G'.simpleGraph.Adj x y →
            fY (x, true) - fY (y, false) ≤ 0 := by
          intro x y hxy
          simp only [fY, ↓reduceIte, Bool.false_eq_true]
          by_cases hxR : x ∈ R_S
          · have hyRS : y ∈ R_S ∪ S := by
              by_cases hyS : y ∈ S
              · exact Finset.mem_union_right _ hyS
              · exact Finset.mem_union_left _ (mem_reachableAvoiding_of_adj hxR hxy hyS)
            simp [hxR, hyRS]
          · simp only [hxR, ↓reduceIte]
            split_ifs <;> omega
        -- Every arc of `L` satisfies `ResAdj`, and every forward graph arc of `L` is in `G'`!
        have hL_res : ∀ {p q : Fin n × Bool}, (p, q) ∈ dirWalkArcs (s₀ :: L) →
            ResAdj p q ∧
              (¬ inFlow q p → p.2 = true ∧ q.2 = false → G'.simpleGraph.Adj p.1 q.1) := by
          intro p q hpq
          have hpar : parent q = some p := dirWalkArcs_mem_rel hLwalk hpq
          have hres : ResAdj p q := (hpar_ok q p hpar).2
          refine ⟨hres, fun hnotback ⟨hpt, hqf⟩ ↦ ?_⟩
          rcases p with ⟨x, bp⟩; rcases q with ⟨y, bq⟩
          dsimp only at hpt hqf; subst hpt; subst hqf
          have hadjG : G.simpleGraph.Adj x y := by
            have hnet : NetArc (x, true) (y, false) := (hres.resolve_right hnotback).1
            rcases hnet with ⟨_, h, _⟩ | ⟨_, _, h⟩
            · exact Bool.noConfusion h
            · exact h
          have hyV : y ∈ G.V := G.hE _ (Ribbon.simpleGraph_adj.mp hadjG).2 y (Sym2.mem_mk_right x y)
          have he₃ : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hadjG.ne⟩ ∈ E₃ := by
            refine Finset.mem_biUnion.mpr ⟨y, hyV, ?_⟩
            simp only [Option.mem_toFinset, optEdge, hpar, hadjG, ↓reduceDIte, Option.mem_def]
          rw [Ribbon.simpleGraph_adj]
          exact ⟨hadjG.ne, by simpa [G'] using hE₃' he₃⟩
        -- Telescoping sum for each `P i` (represented as a `DirWalk` from `(a i, false)` to `(b i,
        -- true)`)
        -- equals `1`, and telescoping sum for `L` equals `1`, so total sum is `k + 1`!
        let δ : (Fin n × Bool) × (Fin n × Bool) → ℤ := fun e ↦ fY e.1 - fY e.2
        have hQ_sum : ((dirWalkArcs (s₀ :: L)).map δ).sum = 1 := by
          rw [dirWalk_telescope fY hLwalk]
          have hs₀A : s₀.1 ∈ G.A ∧ s₀.2 = false := by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs₀
            exact ⟨(Finset.mem_filter.mp hu).1, rfl⟩
          have hs₀RS : s₀.1 ∈ R_S ∪ S := by
            by_cases hS : s₀.1 ∈ S
            · exact Finset.mem_union_right _ hS
            · exact Finset.mem_union_left _
                (sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨hs₀A.1, hS⟩))
          have hvnotR' : v ∉ R_S :=
            Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep hSsep).symm hvB
          have hvnotRS : v ∉ R_S ∪ S := by
            simp [Finset.mem_union, hvnotR', hvnotS]
          simp only [fY, hs₀A.2, Bool.false_eq_true, ↓reduceIte, hs₀RS, hvnotRS]
          norm_num
        -- Convert `Q`-arcs to a Finset (since `dirWalkArcs (s₀ :: L)` is `Nodup`!)
        let Qarcs : Finset ((Fin n × Bool) × (Fin n × Bool)) := (dirWalkArcs (s₀ :: L)).toFinset
        have hQ_sum_fin : ∑ e ∈ Qarcs, δ e = 1 := by
          rw [← hQ_sum]
          exact List.sum_toFinset _ (dirWalkArcs_nodup hLnd)
        -- Collect all `inFlow` arcs as a Finset `Farcs`:
        have hwalkSplit_sum : ∀ {u w : Fin n} (p : G.simpleGraph.Walk u w), p.IsPath →
            ∑ e ∈ walkSplitArcs G p, δ e = fY (u, false) - fY (w, true) := by
          intro u w p
          induction p with
          | nil => intro _; simp [walkSplitArcs, δ]
          | @cons u z w huz p' ih =>
            intro hp
            have hunot : u ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
            have hmem_supp : ∀ {r t : Fin n} (q : G.simpleGraph.Walk r t)
                {e : (Fin n × Bool) × (Fin n × Bool)},
                e ∈ walkSplitArcs G q → e.1.1 ∈ q.support := by
              intro r t q
              induction q with
              | nil =>
                intro e he
                simp only [walkSplitArcs, Finset.mem_singleton] at he
                subst he; exact SimpleGraph.Walk.start_mem_support _
              | @cons a' b' c' _ q' ihq' =>
                intro e he
                simp only [walkSplitArcs, Finset.mem_insert] at he
                rcases he with rfl | rfl | he'
                · exact SimpleGraph.Walk.start_mem_support _
                · exact SimpleGraph.Walk.start_mem_support _
                · exact List.mem_cons_of_mem a' (ihq' he')
            have hnot1 : ((u, true), (z, false)) ∉ walkSplitArcs G p' := fun h ↦
              hunot (hmem_supp p' h)
            have hnot2 : ((u, false), (u, true)) ∉
                insert ((u, true), (z, false)) (walkSplitArcs G p') := fun h ↦ by
              rcases Finset.mem_insert.mp h with hEq | h'
              · exact Bool.noConfusion (congrArg (fun x ↦ x.1.2) hEq)
              · exact hunot (hmem_supp p' h')
            simp only [walkSplitArcs]
            rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih hp.of_cons]
            simp only [δ]; ring
        have hPi_sum : ∀ i : Fin k, ∑ e ∈ walkSplitArcs G (P i), δ e = 1 := fun i ↦ by
          rw [hwalkSplit_sum (P i) (hP_path i)]
          have haRS : a i ∈ R_S ∪ S := by
            by_cases hS : a i ∈ S
            · exact Finset.mem_union_right _ hS
            · exact Finset.mem_union_left _
                (sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨ha i, hS⟩))
          have hbnotR : b i ∉ R_S :=
            Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep hSsep).symm (hb i)
          simp only [fY, Bool.false_eq_true, ↓reduceIte, haRS, hbnotR]
          norm_num
        let Farcs : Finset ((Fin n × Bool) × (Fin n × Bool)) :=
          Finset.univ.biUnion fun i : Fin k ↦ walkSplitArcs G (P i)
        have hwalkSplit_supp : ∀ i, ∀ e ∈ walkSplitArcs G (P i), e.1.1 ∈ (P i).support := by
          intro i
          have haux : ∀ {r t : Fin n} (q : G.simpleGraph.Walk r t)
              {e : (Fin n × Bool) × (Fin n × Bool)},
              e ∈ walkSplitArcs G q → e.1.1 ∈ q.support := by
            intro r t q
            induction q with
            | nil =>
              intro e he
              simp only [walkSplitArcs, Finset.mem_singleton] at he
              subst he; exact SimpleGraph.Walk.start_mem_support _
            | @cons a' b' c' _ q' ihq' =>
              intro e he
              simp only [walkSplitArcs, Finset.mem_insert] at he
              rcases he with rfl | rfl | he'
              · exact SimpleGraph.Walk.start_mem_support _
              · exact SimpleGraph.Walk.start_mem_support _
              · exact List.mem_cons_of_mem a' (ihq' he')
          exact fun e he ↦ haux (P i) he
        have hF_sum : ∑ e ∈ Farcs, δ e = (k : ℤ) := by
          rw [Finset.sum_biUnion]
          · simp [hPi_sum]
          · intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e hei hej
            exact List.disjoint_left.mp (hP_disj hij)
              (hwalkSplit_supp i e hei) (hwalkSplit_supp j e hej)
        have hFarcs_iff : ∀ e : (Fin n × Bool) × (Fin n × Bool), e ∈ Farcs ↔ inFlow e.1 e.2 := by
          intro ⟨p, q⟩
          have haux : ∀ {r t : Fin n} (w : G.simpleGraph.Walk r t),
              (p, q) ∈ walkSplitArcs G w ↔
                (p.1 ∈ w.support ∧ p.2 = false ∧ q = (p.1, true)) ∨
                (p.2 = true ∧ q.2 = false ∧ walkUsesDirEdge G w p.1 q.1) := by
            intro r t w
            induction w with
            | nil =>
              simp only [walkSplitArcs, Finset.mem_singleton, SimpleGraph.Walk.support_nil,
                List.mem_singleton, walkUsesDirEdge, and_false, or_false, Prod.mk.injEq]
              rcases p with ⟨x, bp⟩; rcases q with ⟨y, bq⟩
              simp only [Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
              · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            | @cons a' b' c' _ w' ihw =>
              simp only [walkSplitArcs, Finset.mem_insert, ihw, SimpleGraph.Walk.support_cons,
                List.mem_cons, walkUsesDirEdge, Prod.mk.injEq]
              rcases p with ⟨x, bp⟩; rcases q with ⟨y, bq⟩
              simp only [Prod.mk.injEq]
              constructor
              · rintro (⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
                  ⟨hx, rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
                · exact Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
                · exact Or.inl ⟨Or.inr hx, rfl, rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl, Or.inr h⟩
              · rintro (⟨rfl | hx, rfl, rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | h⟩)
                · exact Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                · exact Or.inr (Or.inr (Or.inl ⟨hx, rfl, rfl, rfl⟩))
                · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩))
          simp only [Farcs, Finset.mem_biUnion, Finset.mem_univ, true_and, haux, inFlow, VP,
            List.mem_toFinset]
          constructor
          · rintro ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
            · exact Or.inl ⟨⟨i, h1⟩, h2, h3⟩
            · exact Or.inr ⟨h1, h2, i, h3⟩
          · rintro (⟨⟨i, h1⟩, h2, h3⟩ | ⟨h1, h2, i, h3⟩)
            · exact ⟨i, Or.inl ⟨h1, h2, h3⟩⟩
            · exact ⟨i, Or.inr ⟨h1, h2, h3⟩⟩
        -- Split `Qarcs` into forward arcs `Qfwd = Qarcs.filter (fun e ↦ ¬ inFlow e.2 e.1)` and
        -- backward arcs `Qbwd = Qarcs.filter (fun e ↦ inFlow e.2 e.1)`.
        let Qfwd := Qarcs.filter fun e ↦ ¬ inFlow e.2 e.1
        let Qbwd := Qarcs.filter fun e ↦ inFlow e.2 e.1
        have hQ_split : ∑ e ∈ Qarcs, δ e = (∑ e ∈ Qfwd, δ e) + ∑ e ∈ Qbwd, δ e := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
          congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        -- Backward arcs of `Q` cancel with their reverses in `Farcs`!
        let QbwdRev := Qbwd.image Prod.swap
        have hQbwdRev_sub : QbwdRev ⊆ Farcs := fun e he ↦ by
          obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
          exact (hFarcs_iff (q, p)).mpr (Finset.mem_filter.mp hpq).2
        have hcancel : (∑ e ∈ Farcs, δ e) + ∑ e ∈ Qbwd, δ e =
            ∑ e ∈ Farcs \ QbwdRev, δ e := by
          have hrev_sum : ∑ e ∈ Qbwd, δ e = - ∑ e ∈ QbwdRev, δ e := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h), ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ⟨p, q⟩ _ ↦ ?_
            simp [δ]
          have hFsplit := Finset.sum_sdiff hQbwdRev_sub (f := δ)
          linarith
        -- `Qfwd` and `Farcs \ QbwdRev` are DISJOINT!
        have hdisj_QF : Disjoint Qfwd (Farcs \ QbwdRev) := by
          rw [Finset.disjoint_left]
          intro ⟨p, q⟩ h1 h2
          obtain ⟨h1Q, h1not⟩ := Finset.mem_filter.mp h1
          have hfl : inFlow p q := (hFarcs_iff (p, q)).mp (Finset.mem_sdiff.mp h2).1
          have hres := (hL_res (List.mem_toFinset.mp h1Q)).1
          rcases hres with ⟨_, hnotfl⟩ | hback
          · exact hnotfl hfl
          · exact h1not hback
        -- Every arc `e ∈ Qfwd ∪ (Farcs \ QbwdRev)` is a forward arc of `Net(G')`, so:
        -- - graph arcs have `δ e ≤ 0`
        -- - internal arcs `(x, false) → (x, true)` have `δ e = 1` if `x ∈ S`, else `0`!
        let AllPos := Qfwd ∪ (Farcs \ QbwdRev)
        have hAllPos_sum : ∑ e ∈ AllPos, δ e = (k : ℤ) + 1 := by
          rw [Finset.sum_union hdisj_QF]
          linarith [hF_sum, hQ_sum_fin, hQ_split, hcancel]
        have hAllPos_le : ∑ e ∈ AllPos, δ e ≤
            ∑ e ∈ S.image (fun x ↦ ((x, false), (x, true))), (1 : ℤ) := by
          let S_arcs : Finset ((Fin n × Bool) × (Fin n × Bool)) :=
            S.image fun x ↦ ((x, false), (x, true))
          have h1 : ∑ e ∈ AllPos, δ e ≤ ∑ e ∈ AllPos ∩ S_arcs, (1 : ℤ) := by
            have hsplit : AllPos = (AllPos ∩ S_arcs) ∪ (AllPos \ S_arcs) := by
              ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hdisj_AS : Disjoint (AllPos ∩ S_arcs) (AllPos \ S_arcs) :=
              Finset.disjoint_left.mpr fun e h1 h2 ↦
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            conv_lhs => rw [hsplit]
            rw [Finset.sum_union hdisj_AS]
            have hpart1 : ∑ e ∈ AllPos ∩ S_arcs, δ e ≤ ∑ e ∈ AllPos ∩ S_arcs, (1 : ℤ) := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).2
              have hxnotR : x ∉ R_S := fun h ↦ notMem_of_mem_reachableAvoiding h hxS
              simp [δ, fY, hxS, hxnotR]
            have hpart2 : ∑ e ∈ AllPos \ S_arcs, δ e ≤ 0 := by
              refine Finset.sum_nonpos fun ⟨p, q⟩ he ↦ ?_
              obtain ⟨heAll, henotS⟩ := Finset.mem_sdiff.mp he
              have hnet_G' : (p.2 = false ∧ q = (p.1, true)) ∨
                  (p.2 = true ∧ q.2 = false ∧ G'.simpleGraph.Adj p.1 q.1) := by
                rcases Finset.mem_union.mp heAll with hQ | hF
                · obtain ⟨hQmem, hnotback⟩ := Finset.mem_filter.mp hQ
                  obtain ⟨hres, hG'⟩ := hL_res (List.mem_toFinset.mp hQmem)
                  have hnet : NetArc p q := hres.resolve_right hnotback |>.1
                  rcases hnet with ⟨_, hpf, hq⟩ | ⟨hpt, hqf, _⟩
                  · exact Or.inl ⟨hpf, hq⟩
                  · exact Or.inr ⟨hpt, hqf, hG' hnotback ⟨hpt, hqf⟩⟩
                · have hfl := (hFarcs_iff (p, q)).mp (Finset.mem_sdiff.mp hF).1
                  rcases hfl with ⟨_, hpf, hq⟩ | ⟨hpt, hqf, i, hdir⟩
                  · exact Or.inl ⟨hpf, hq⟩
                  · refine Or.inr ⟨hpt, hqf, ?_⟩
                    have hmemE₁ : ⟨s(p.1, q.1),
                        Sym2.mk_isDiag_iff.not.mpr (walkUsesDirEdge_adj G (P i) hdir).ne⟩ ∈ E₁ :=
                      Finset.mem_biUnion.mpr
                        ⟨i, Finset.mem_univ _, walkUsesDirEdge_mem_walkEdges G (P i) hdir⟩
                    rw [Ribbon.simpleGraph_adj]
                    exact ⟨(walkUsesDirEdge_adj G (P i) hdir).ne,
                      by simpa [G'] using hE₁' hmemE₁⟩
              rcases hnet_G' with ⟨hpf, rfl⟩ | ⟨hpt, hqf, hadj'⟩
              · rcases p with ⟨x, bp⟩
                dsimp only at hpf; subst hpf
                have hxnotS : x ∉ S := fun hxS ↦
                  henotS (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
                by_cases hxR : x ∈ R_S <;> simp [δ, fY, hxR, hxnotS]
              · rcases p with ⟨x, bp⟩; rcases q with ⟨y, bq⟩
                dsimp only at hpt hqf; subst hpt; subst hqf
                exact hgraph_nonpos hadj'
            linarith
          exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ ↦ by norm_num))
        have hS_arcs_sum : ∑ _e ∈ S.image (fun x ↦ ((x, false), (x, true))), (1 : ℤ) ≤ (k : ℤ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_le : (S.image fun x ↦ ((x, false), (x, true))).card ≤ S.card :=
            Finset.card_image_le
          have : (S.image fun x ↦ ((x, false), (x, true))).card ≤ k := hcard_le.trans hScard.le
          exact_mod_cast this
        linarith
      · rintro rfl
        exact ⟨isVertexSep_right _ _ _, hmvs'.symm⟩
    · -- Condition 3: no edges inside `G.B`
      intro e he hall
      have heG : e ∈ G.E :=
        Multiset.mem_toFinset.mp (hE' (by simpa [G'] using he))
      exact hL.2.2.1 e heG hall
    · -- Condition 4: every `x ∈ G.V \ G.B` is in `reachableAvoiding G'.simpleGraph G.A G.B`
      intro x hxV hxnotB
      have hF₂_in_G' : ∀ {u v : Fin n},
          (SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 (Fin n)))).Adj u v → G'.simpleGraph.Adj u v := by
        intro u v ⟨hmem, hne⟩
        have hadjG : G.simpleGraph.Adj u v := (hF₂prop s(u, v) hmem).1
        have heG : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ G.edgeSupport :=
          Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadjG).2
        have heE' : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ E' :=
          hE₂' (Finset.mem_filter.mpr ⟨heG, hmem⟩)
        rw [Ribbon.simpleGraph_adj]
        exact ⟨hne, by simpa [G'] using heE'⟩
      obtain ⟨r, hrR, p₂, hp₂W⟩ := hF₂reach x (Finset.mem_sdiff.mpr ⟨hxV, hxnotB⟩)
      let p₂' : G'.simpleGraph.Walk x r := p₂.map ⟨id, fun h ↦ hF₂_in_G' h⟩
      have hp₂'_av : ∀ z ∈ p₂'.support, z ∉ G.B := fun z hz ↦
        (Finset.mem_sdiff.mp (hp₂W z (by simpa [p₂', SimpleGraph.Walk.support_map] using hz))).2
      obtain ⟨hrU, hrnotB⟩ := Finset.mem_sdiff.mp hrR
      rcases Finset.mem_union.mp hrU with hrVP | hrA
      · obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hrVP
        obtain ⟨q, hq⟩ := hP_lift i
        have hrq : r ∈ q.support := hq ▸ List.mem_toFinset.mp hri
        let pref := q.takeUntil r hrq
        refine mem_reachableAvoiding.mpr ⟨a i, ha i, pref.append p₂'.reverse, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · intro hzB
          have hzP : z ∈ (P i).support :=
            hq ▸ SimpleGraph.Walk.support_takeUntil_subset_support q hrq hz1
          have hzb : z = b i := hP_only_b_in_B i z hzP hzB
          -- Wait: `b i` is the END of `q`, while `r ≠ b i` (`hrnotB`), so `b i` cannot lie in
          -- `q.takeUntil r`!
          have hqnd : q.support.Nodup := hq ▸ (hP_path i).support_nodup
          have hspec := q.take_spec hrq
          have hrb : r ≠ b i := fun hEq ↦ hrnotB (hEq ▸ hb i)
          have hb_tail : b i ∈ (q.dropUntil r hrq).support.tail := by
            cases hd : q.dropUntil r hrq with
            | nil => exact (hrb rfl).elim
            | cons _ d' =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
              exact d'.end_mem_support
          have hsupp : q.support = pref.support ++ (q.dropUntil r hrq).support.tail := by
            have h1 := congrArg SimpleGraph.Walk.support hspec
            rw [SimpleGraph.Walk.support_append] at h1
            exact h1.symm
          rw [hsupp, List.nodup_append] at hqnd
          exact hqnd.2.2 z hz1 (b i) hb_tail hzb
        · exact hp₂'_av z
            (by simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hz2)
      · exact mem_reachableAvoiding.mpr ⟨r, hrA, p₂'.reverse, fun z hz ↦
          hp₂'_av z (by simpa [SimpleGraph.Walk.support_reverse] using hz)⟩

end Papers.arxiv_2111_09250
