module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Active-Subgraph Breadth-First Shortest Walks and Sensor Coverage

Supporting graph algorithms for the Section 5.3 successive shortest path (`SSP`) heuristic of
J. E. Beasley, *A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, June 2021, rev. September 2021):

- Sensor coverage cardinality at a vertex (`Papers.arxiv_2106_08826.sensorCoverCount`) and greedy
  maximum-coverage vertex selection (`Papers.arxiv_2106_08826.maxSensorVertex`).
- Breadth-first shortest walk search restricted to an active vertex subset `active : Finset V`
  (`Papers.arxiv_2106_08826.shortestActiveWalk`), returning a walk `w : G.Walk s target`
  certified to stay within `active`, together with optimality
  (`Papers.arxiv_2106_08826.shortestActiveWalk_optimal`), completeness
  (`Papers.arxiv_2106_08826.shortestActiveWalk_complete`), and intermediate-vertex avoidance
  (`Papers.arxiv_2106_08826.shortestActiveWalk_getVert_ne_target`).

## Main declarations

- `Papers.arxiv_2106_08826.sensorCoverCount`,
  `Papers.arxiv_2106_08826.maxSensorVertex`,
  `Papers.arxiv_2106_08826.maxSensorVertex_mem`,
  `Papers.arxiv_2106_08826.le_sensorCoverCount_maxSensorVertex`.
- `Papers.arxiv_2106_08826.shortestActiveWalk`,
  `Papers.arxiv_2106_08826.shortestActiveWalk_optimal`,
  `Papers.arxiv_2106_08826.shortestActiveWalk_complete`,
  `Papers.arxiv_2106_08826.shortestActiveWalk_getVert_ne_target`.

## Source correspondence

Corresponds to Section 5.3 (`report.tex`, lines 1644–1651) of `arXiv:2106.08826`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08826

/-! ### Sensor coverage selection -/

section SensorCoverage

variable {V σ : Type*} [Fintype σ]

/-- Number of sensors capable of detecting an agent at vertex `v`. -/
@[expose] def sensorCoverCount (d : σ → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun s ↦ d s v = true)).card

lemma sensorCoverCount_def (d : σ → V → Bool) (v : V) :
    sensorCoverCount d v = (Finset.univ.filter (fun s ↦ d s v = true)).card := rfl

private def maxSensorVertexAux (d : σ → V → Bool) (best : V) : List V → V
  | [] => best
  | v :: vs =>
    if sensorCoverCount d best < sensorCoverCount d v then maxSensorVertexAux d v vs
    else maxSensorVertexAux d best vs

private lemma maxSensorVertexAux_mem (d : σ → V → Bool) (best : V) (vs : List V) :
    maxSensorVertexAux d best vs = best ∨ maxSensorVertexAux d best vs ∈ vs := by
  induction vs generalizing best with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    dsimp only [maxSensorVertexAux]
    split_ifs
    · rcases ih v with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem v h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem v h)

private lemma le_maxSensorVertexAux (d : σ → V → Bool) (best : V) (vs : List V) :
    sensorCoverCount d best ≤ sensorCoverCount d (maxSensorVertexAux d best vs) ∧
      ∀ v ∈ vs, sensorCoverCount d v ≤ sensorCoverCount d (maxSensorVertexAux d best vs) := by
  induction vs generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons v vs ih =>
    dsimp only [maxSensorVertexAux]
    split_ifs with hlt
    · obtain ⟨hv, hrest⟩ := ih v
      refine ⟨hlt.le.trans hv, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hrest x hx
    · obtain ⟨hb, hrest⟩ := ih best
      refine ⟨hb, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_of_not_gt hlt).trans hb
      · exact hrest x hx

/-- Vertex in a nonempty list `vs` maximizing `sensorCoverCount d`. -/
def maxSensorVertex (d : σ → V → Bool) : (vs : List V) → vs ≠ [] → V
  | [], hne => absurd rfl hne
  | v :: rest, _ => maxSensorVertexAux d v rest

theorem maxSensorVertex_mem (d : σ → V → Bool) (vs : List V) (hne : vs ≠ []) :
    maxSensorVertex d vs hne ∈ vs := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v rest =>
    dsimp only [maxSensorVertex]
    rcases maxSensorVertexAux_mem d v rest with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem v h

theorem le_sensorCoverCount_maxSensorVertex (d : σ → V → Bool) (vs : List V)
    (hne : vs ≠ []) {v : V} (hv : v ∈ vs) :
    sensorCoverCount d v ≤ sensorCoverCount d (maxSensorVertex d vs hne) := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons hd rest =>
    dsimp only [maxSensorVertex]
    obtain ⟨hhd, hrest⟩ := le_maxSensorVertexAux d hd rest
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hhd
    · exact hrest v hv

end SensorCoverage

/-! ### Breadth-first shortest walks on an active vertex subset -/

section ActiveBFS

variable {V : Type*} (G : SimpleGraph V)

private noncomputable def bfsInnerStep (active : Finset V) (s : V) (hs : s ∈ active)
    (u : active) (w : (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) :
    List active →
    Finset V × List (Σ x : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ x) →
    Finset V × List (Σ x : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ x)
  | [], st => st
  | v :: vs, (vis, nxt) =>
    @dite _ (G.Adj u.1 v.1 ∧ v.1 ∉ vis) (Classical.propDecidable _)
      (fun hadj ↦ bfsInnerStep active s hs u w vs
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) v.1 vis,
          ⟨v, w.concat (SimpleGraph.induce_adj.mpr hadj.1)⟩ :: nxt))
      (fun _ ↦ bfsInnerStep active s hs u w vs (vis, nxt))

private noncomputable def bfsOuterStep (active : Finset V) (s : V) (hs : s ∈ active)
    (cand : List active) :
    List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) →
    Finset V × List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) →
    Finset V × List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u)
  | [], st => st
  | ⟨u, w⟩ :: rest, st =>
    bfsOuterStep active s hs cand rest (bfsInnerStep G active s hs u w cand st)

private noncomputable def bfsStep (active : Finset V) (s : V) (hs : s ∈ active)
    (st : Finset V × List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u)) :
    Finset V × List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) :=
  bfsOuterStep G active s hs active.attach.toList st.2 (st.1, [])

private lemma bfsInnerStep_props (active : Finset V) (s : V) (hs : s ∈ active) (k : ℕ)
    (u : active) (w : (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) (hw : w.length = k)
    (cand : List active) (vis : Finset V)
    (nxt : List (Σ x : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ x))
    (hnxt : ∀ p ∈ nxt, p.2.length = k + 1 ∧ p.1.1 ∈ vis) :
    let res := bfsInnerStep G active s hs u w cand (vis, nxt)
    vis ⊆ res.1 ∧
    (∀ p ∈ nxt, p ∈ res.2) ∧
    (∀ p ∈ res.2, p.2.length = k + 1 ∧ p.1.1 ∈ res.1) ∧
    (∀ x ∈ res.1, x ∈ vis ∨ ∃ p ∈ res.2, p.1.1 = x) ∧
    (∀ v ∈ cand, G.Adj u.1 v.1 → v.1 ∈ res.1) := by
  classical
  induction cand generalizing vis nxt with
  | nil =>
    exact ⟨Finset.Subset.rfl, fun _ h ↦ h, hnxt, fun _ h ↦ Or.inl h, fun _ h ↦ by simp at h⟩
  | cons v vs ih =>
    dsimp only [bfsInnerStep]
    split_ifs with hadj
    · have hnxt' : ∀ p ∈ (⟨v, w.concat (SimpleGraph.induce_adj.mpr hadj.1)⟩ :: nxt),
          p.2.length = k + 1 ∧
          p.1.1 ∈ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) v.1 vis := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by simp [SimpleGraph.Walk.length_concat, hw],
            @Finset.mem_insert_self V (Classical.decEq V) _ _⟩
        · exact ⟨(hnxt p hp).1, @Finset.mem_insert_of_mem V (Classical.decEq V) _ _ _ (hnxt p hp).2⟩
      obtain ⟨hsub, hkeep, hout, hdiff, hnbr⟩ :=
        ih (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) v.1 vis)
          (⟨v, w.concat (SimpleGraph.induce_adj.mpr hadj.1)⟩ :: nxt) hnxt'
      refine ⟨(@Finset.subset_insert V (Classical.decEq V) _ _).trans hsub,
        fun p hp ↦ hkeep p (List.mem_cons_of_mem _ hp), hout, fun x hx ↦ ?_, fun v' hv' ha' ↦ ?_⟩
      · rcases hdiff x hx with hx' | ⟨p, hp, hpx⟩
        · rcases (@Finset.mem_insert V (Classical.decEq V) _ _ _).mp hx' with rfl | hx''
          · exact Or.inr ⟨⟨v, w.concat (SimpleGraph.induce_adj.mpr hadj.1)⟩,
              hkeep _ List.mem_cons_self, rfl⟩
          · exact Or.inl hx''
        · exact Or.inr ⟨p, hp, hpx⟩
      · rcases List.mem_cons.mp hv' with rfl | hv'
        · exact hsub (@Finset.mem_insert_self V (Classical.decEq V) _ _)
        · exact hnbr v' hv' ha'
    · obtain ⟨hsub, hkeep, hout, hdiff, hnbr⟩ := ih vis nxt hnxt
      refine ⟨hsub, hkeep, hout, hdiff, fun v' hv' ha' ↦ ?_⟩
      rcases List.mem_cons.mp hv' with rfl | hv'
      · exact hsub (by_contra fun hn ↦ hadj ⟨ha', hn⟩)
      · exact hnbr v' hv' ha'

private lemma bfsOuterStep_props (active : Finset V) (s : V) (hs : s ∈ active) (k : ℕ)
    (cand : List active)
    (layer : List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u))
    (hlayer : ∀ p ∈ layer, p.2.length = k)
    (vis : Finset V) (nxt : List (Σ x : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ x))
    (hnxt : ∀ p ∈ nxt, p.2.length = k + 1 ∧ p.1.1 ∈ vis) :
    let res := bfsOuterStep G active s hs cand layer (vis, nxt)
    vis ⊆ res.1 ∧
    (∀ p ∈ nxt, p ∈ res.2) ∧
    (∀ p ∈ res.2, p.2.length = k + 1 ∧ p.1.1 ∈ res.1) ∧
    (∀ x ∈ res.1, x ∈ vis ∨ ∃ p ∈ res.2, p.1.1 = x) ∧
    (∀ p ∈ layer, ∀ v ∈ cand, G.Adj p.1.1 v.1 → v.1 ∈ res.1) := by
  classical
  induction layer generalizing vis nxt with
  | nil =>
    exact ⟨Finset.Subset.rfl, fun _ h ↦ h, hnxt, fun _ h ↦ Or.inl h, fun _ h ↦ by simp at h⟩
  | cons p rest ih =>
    rcases p with ⟨u, w⟩
    have hw : w.length = k := hlayer ⟨u, w⟩ List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2.length = k := fun q hq ↦ hlayer q (List.mem_cons_of_mem _ hq)
    obtain ⟨hsub1, hkeep1, hout1, hdiff1, hnbr1⟩ :=
      bfsInnerStep_props G active s hs k u w hw cand vis nxt hnxt
    obtain ⟨hsub2, hkeep2, hout2, hdiff2, hnbr2⟩ :=
      ih hrest (bfsInnerStep G active s hs u w cand (vis, nxt)).1
        (bfsInnerStep G active s hs u w cand (vis, nxt)).2 hout1
    refine ⟨hsub1.trans hsub2, fun q hq ↦ hkeep2 q (hkeep1 q hq), hout2, fun x hx ↦ ?_,
      fun q hq v hv ha ↦ ?_⟩
    · rcases hdiff2 x hx with hx1 | ⟨q, hq, hqx⟩
      · rcases hdiff1 x hx1 with hx0 | ⟨q, hq, hqx⟩
        · exact Or.inl hx0
        · exact Or.inr ⟨q, hkeep2 q hq, hqx⟩
      · exact Or.inr ⟨q, hq, hqx⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hsub2 (hnbr1 v hv ha)
      · exact hnbr2 q hq v hv ha

private noncomputable def bfsLayers (active : Finset V) (s : V) (hs : s ∈ active) (target : V)
    (ht : target ∈ active) :
    ℕ → Finset V → List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u) →
    Option ((G.induce (active : Set V)).Walk ⟨s, hs⟩ ⟨target, ht⟩)
  | 0, _, _ => none
  | fuel + 1, vis, layer =>
    match layer.find? (fun p ↦ @decide (p.1.1 = target) (Classical.propDecidable _)) with
    | some ⟨u, w⟩ =>
      @dite _ (u = ⟨target, ht⟩) (Classical.propDecidable _)
        (fun h ↦ some (w.copy rfl h)) (fun _ ↦ none)
    | none =>
      let next := bfsStep G active s hs (vis, layer)
      if next.2.isEmpty then none else bfsLayers active s hs target ht fuel next.1 next.2

private def BfsInv (active : Finset V) (s : V) (hs : s ∈ active) (target : V)
    (ht : target ∈ active) (k : ℕ) (vis : Finset V)
    (layer : List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u)) : Prop :=
  (∀ p ∈ layer, p.2.length = k) ∧
  (∀ p ∈ layer, p.1.1 ∈ vis) ∧
  (∀ x ∈ vis, (∀ v : active, G.Adj x v.1 → v.1 ∈ vis) ∨ ∃ p ∈ layer, p.1.1 = x) ∧
  (target ∈ vis → ∃ p ∈ layer, p.1.1 = target) ∧
  (∀ (z : active) (q : (G.induce (active : Set V)).Walk ⟨s, hs⟩ z), q.length ≤ k → z.1 ∈ vis) ∧
  (∀ q : (G.induce (active : Set V)).Walk ⟨s, hs⟩ ⟨target, ht⟩, k ≤ q.length)

private lemma walk_last_step {W : Type*} {H : SimpleGraph W} {a z : W} (q : H.Walk a z)
    (hq : 0 < q.length) : ∃ (y : W) (q' : H.Walk a y), H.Adj y z ∧ q'.length + 1 = q.length := by
  cases hrev : q.reverse with
  | nil =>
    have hlen : q.reverse.length = 0 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse] at hlen
    omega
  | @cons _ y _ hadj r =>
    refine ⟨y, r.reverse, hadj.symm, ?_⟩
    have hlen : q.reverse.length = r.length + 1 := by rw [hrev, SimpleGraph.Walk.length_cons]
    rw [SimpleGraph.Walk.length_reverse] at hlen ⊢
    omega

private lemma bfsInv_step {active : Finset V} {s : V} {hs : s ∈ active} {target : V}
    {ht : target ∈ active} {k : ℕ} {vis : Finset V}
    {layer : List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u)}
    (hinv : BfsInv G active s hs target ht k vis layer)
    (hfind : layer.find? (fun p ↦ @decide (p.1.1 = target) (Classical.propDecidable _)) = none) :
    let next := bfsStep G active s hs (vis, layer)
    BfsInv G active s hs target ht (k + 1) next.1 next.2 := by
  classical
  obtain ⟨hlen_eq, _, hvis_closed, htarget_vis, hreach_le, hno_short⟩ := hinv
  obtain ⟨hsub, _, hout, hdiff, hnbr⟩ :=
    bfsOuterStep_props G active s hs k active.attach.toList layer hlen_eq vis []
      fun _ h ↦ by simp at h
  change vis ⊆ (bfsStep G active s hs (vis, layer)).1 at hsub
  change (∀ p ∈ (bfsStep G active s hs (vis, layer)).2,
    p.2.length = k + 1 ∧ p.1.1 ∈ (bfsStep G active s hs (vis, layer)).1) at hout
  change (∀ x ∈ (bfsStep G active s hs (vis, layer)).1,
    x ∈ vis ∨ ∃ p ∈ (bfsStep G active s hs (vis, layer)).2, p.1.1 = x) at hdiff
  change (∀ p ∈ layer, ∀ v ∈ active.attach.toList,
    G.Adj p.1.1 v.1 → v.1 ∈ (bfsStep G active s hs (vis, layer)).1) at hnbr
  have hnot_layer : ∀ p ∈ layer, p.1.1 ≠ target := fun p hp hpt ↦ by
    have hmem := List.find?_eq_none.mp hfind p hp
    simp [hpt] at hmem
  have htarget_not_vis : target ∉ vis := fun htv ↦ by
    obtain ⟨p, hp, hpt⟩ := htarget_vis htv
    exact hnot_layer p hp hpt
  refine ⟨fun p hp ↦ (hout p hp).1, fun p hp ↦ (hout p hp).2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hdiff x hx with hxv | ⟨p, hp, hpx⟩
    · left; intro v hv
      rcases hvis_closed x hxv with hcl | ⟨p, hp, hpx⟩
      · exact hsub (hcl v hv)
      · rw [← hpx] at hv
        exact hnbr p hp v (Finset.mem_toList.mpr (Finset.mem_attach _ v)) hv
    · exact Or.inr ⟨p, hp, hpx⟩
  · intro htv
    rcases hdiff target htv with htv0 | hret
    · exact absurd htv0 htarget_not_vis
    · exact hret
  · intro z q hq
    rcases Nat.lt_or_eq_of_le hq with hlt | heq
    · exact hsub (hreach_le z q (Nat.lt_succ_iff.mp hlt))
    · have hpos : 0 < q.length := by omega
      obtain ⟨y, q', hadj, hlen⟩ := walk_last_step q hpos
      have hy_vis : y.1 ∈ vis := hreach_le y q' (by omega)
      rcases hvis_closed y.1 hy_vis with hcl | ⟨p, hp, hpy⟩
      · exact hsub (hcl z (SimpleGraph.induce_adj.mp hadj))
      · have hadj' : G.Adj y.1 z.1 := SimpleGraph.induce_adj.mp hadj
        rw [← hpy] at hadj'
        exact hnbr p hp z (Finset.mem_toList.mpr (Finset.mem_attach _ z)) hadj'
  · intro q
    have hge := hno_short q
    by_contra hlt
    have hle : q.length ≤ k := by omega
    have htv : target ∈ vis := hreach_le ⟨target, ht⟩ q hle
    obtain ⟨p, hp, hpt⟩ := htarget_vis htv
    exact hnot_layer p hp hpt

private lemma bfsLayers_spec {active : Finset V} {s : V} {hs : s ∈ active} {target : V}
    {ht : target ∈ active} (fuel : ℕ) :
    ∀ (k : ℕ) (vis : Finset V)
      (layer : List (Σ u : active, (G.induce (active : Set V)).Walk ⟨s, hs⟩ u)),
      BfsInv G active s hs target ht k vis layer →
      (∀ w, bfsLayers G active s hs target ht fuel vis layer = some w →
        ∀ q : (G.induce (active : Set V)).Walk ⟨s, hs⟩ ⟨target, ht⟩, w.length ≤ q.length) ∧
      (∀ q : (G.induce (active : Set V)).Walk ⟨s, hs⟩ ⟨target, ht⟩, q.length < k + fuel →
        (bfsLayers G active s hs target ht fuel vis layer).isSome = true) := by
  classical
  induction fuel with
  | zero =>
    intro k vis layer hinv
    refine ⟨fun w hw ↦ by simp [bfsLayers] at hw, fun q hq ↦ ?_⟩
    have := hinv.2.2.2.2.2 q
    omega
  | succ fuel ih =>
    intro k vis layer hinv
    dsimp only [bfsLayers]
    cases hfind : layer.find? (fun p ↦ @decide (p.1.1 = target) (Classical.propDecidable _)) with
    | some p =>
      rcases p with ⟨u, w⟩
      have hut : u.1 = target := by
        have hp := List.find?_some hfind
        simpa using hp
      have heq : u = ⟨target, ht⟩ := Subtype.ext hut
      dsimp only
      refine ⟨fun w' hw' q ↦ ?_, fun q _ ↦ ?_⟩
      · simp only [heq, ↓reduceDIte] at hw'
        injection hw' with hw'
        subst hw'
        have hmem := List.mem_of_find?_eq_some hfind
        have hlen := hinv.1 ⟨u, w⟩ hmem
        rw [SimpleGraph.Walk.length_copy, hlen]
        exact hinv.2.2.2.2.2 q
      · simp only [heq, ↓reduceDIte]; rfl
    | none =>
      have hinv' := bfsInv_step G hinv hfind
      dsimp only
      set next := bfsStep G active s hs (vis, layer)
      by_cases hemp : next.2.isEmpty
      · have hnil : next.2 = [] := List.isEmpty_iff.mp hemp
        refine ⟨fun w hw ↦ by simp [hemp] at hw, fun q _ ↦ ?_⟩
        exfalso
        have hcl : ∀ x ∈ next.1, ∀ v : active, G.Adj x v.1 → v.1 ∈ next.1 := fun x hx v ha ↦ by
          rcases hinv'.2.2.1 x hx with h | ⟨p, hp, _⟩
          · exact h v ha
          · rw [hnil] at hp; simp at hp
        have hwalk_vis : ∀ (n : ℕ) {z : active} (r : (G.induce (active : Set V)).Walk ⟨s, hs⟩ z),
            r.length = n → z.1 ∈ next.1 := by
          intro n
          induction n with
          | zero =>
            intro z r hr
            exact hinv'.2.2.2.2.1 z r (hr ▸ Nat.zero_le _)
          | succ n ihr =>
            intro z r hr
            obtain ⟨y, r', hadj, hlen⟩ := walk_last_step r (by omega)
            exact hcl y.1 (ihr r' (by omega)) z (SimpleGraph.induce_adj.mp hadj)
        have htv := hwalk_vis q.length q rfl
        obtain ⟨p, hp, _⟩ := hinv'.2.2.2.1 htv
        rw [hnil] at hp; simp at hp
      · obtain ⟨ih_opt, ih_comp⟩ := ih (k + 1) next.1 next.2 hinv'
        rw [ite_eq_right (fun h ↦ by simp [h] at hemp)]
        exact ⟨ih_opt, fun q hq ↦ ih_comp q (by omega)⟩

private lemma bfsInv_init (active : Finset V) (s : V) (hs : s ∈ active) (target : V)
    (ht : target ∈ active) :
    BfsInv G active s hs target ht 0 {s} [⟨⟨s, hs⟩, .nil⟩] := by
  classical
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun x hx ↦ ?_, fun htv ↦ ?_, fun z q hq ↦ ?_,
    fun _ ↦ Nat.zero_le _⟩
  · simp only [List.mem_singleton] at hp; subst hp; rfl
  · simp only [List.mem_singleton] at hp; subst hp; exact Finset.mem_singleton_self s
  · have hxs : x = s := Finset.mem_singleton.mp hx
    rw [hxs]
    exact Or.inr ⟨⟨⟨s, hs⟩, .nil⟩, List.mem_singleton_self _, rfl⟩
  · simp only [Finset.mem_singleton] at htv
    exact ⟨⟨⟨s, hs⟩, .nil⟩, List.mem_singleton_self _, htv.symm⟩
  · have hq0 : q.length = 0 := Nat.le_zero.mp hq
    have hzs : z = ⟨s, hs⟩ := by
      cases q with
      | nil => rfl
      | cons _ _ => simp at hq0
    rw [hzs]; exact Finset.mem_singleton_self s

private def induceHom (active : Finset V) : G.induce (active : Set V) →g G :=
  ⟨Subtype.val, fun h ↦ h⟩

private lemma support_map_induceHom {active : Finset V} {s target : V}
    {hs : s ∈ active} {ht : target ∈ active}
    (w : (G.induce (active : Set V)).Walk ⟨s, hs⟩ ⟨target, ht⟩) :
    ∀ v ∈ (w.map (induceHom G active)).support, v ∈ active := by
  intro v hv
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
  obtain ⟨u, _, rfl⟩ := hv
  exact u.2

private def liftWalk (active : Finset V) :
    ∀ {u v : V} (q : G.Walk u v), (∀ x ∈ q.support, x ∈ active) →
      ∀ (hu : u ∈ active) (hv : v ∈ active),
        { r : (G.induce (active : Set V)).Walk ⟨u, hu⟩ ⟨v, hv⟩ // r.length = q.length }
  | _, _, .nil, _, hu, hv => ⟨.nil, rfl⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ a _ hadj q', hq, hu, hv =>
    let ha : a ∈ active := hq a (by simp)
    let hq' : ∀ x ∈ q'.support, x ∈ active := fun x hx ↦ hq x (by simp [hx])
    let ⟨r', hr'⟩ := liftWalk active q' hq' ha hv
    ⟨.cons (SimpleGraph.induce_adj.mpr hadj) r', by simp [hr']⟩

/-- Breadth-first shortest walk from `s` to `target` in the active vertex induced subgraph,
returned as a walk in `G` whose support is contained in `active`. -/
noncomputable def shortestActiveWalk (active : Finset V) (s target : V) :
    Option { w : G.Walk s target // ∀ v ∈ w.support, v ∈ active } :=
  @dite _ (s ∈ active) (Classical.propDecidable _)
    (fun hs ↦ @dite _ (target ∈ active) (Classical.propDecidable _)
      (fun ht ↦
        match bfsLayers G active s hs target ht active.card {s} [⟨⟨s, hs⟩, .nil⟩] with
        | some w => some ⟨w.map (induceHom G active), support_map_induceHom G w⟩
        | none => none)
      (fun _ ↦ none))
    (fun _ ↦ none)

/-- Length optimality of `shortestActiveWalk`: any walk returned by `shortestActiveWalk` is no
longer than every walk in `G` from `s` to `target` whose vertices stay in `active`. -/
theorem shortestActiveWalk_optimal {active : Finset V} {s target : V}
    {w : G.Walk s target} {hw : ∀ v ∈ w.support, v ∈ active}
    (hres : shortestActiveWalk G active s target = some ⟨w, hw⟩) :
    ∀ q : G.Walk s target, (∀ v ∈ q.support, v ∈ active) → w.length ≤ q.length := by
  classical
  intro q hq
  by_cases hs : s ∈ active
  · by_cases ht : target ∈ active
    · simp only [shortestActiveWalk, hs, ht, ↓reduceDIte] at hres
      cases hbfs : bfsLayers G active s hs target ht active.card {s} [⟨⟨s, hs⟩, .nil⟩] with
      | none => simp [hbfs] at hres
      | some w' =>
        rw [hbfs] at hres
        injection hres with hsub
        have hw_eq : w'.map (induceHom G active) = w := congrArg Subtype.val hsub
        obtain ⟨q', hq'len⟩ := liftWalk G active q hq hs ht
        have hle := (bfsLayers_spec G active.card 0 {s} [⟨⟨s, hs⟩, .nil⟩]
          (bfsInv_init G active s hs target ht)).1 w' hbfs q'
        have hlen_w : w.length = w'.length :=
          (congrArg SimpleGraph.Walk.length hw_eq.symm).trans (w'.length_map (induceHom G active))
        omega
    · simp [shortestActiveWalk, hs, ht] at hres
  · simp [shortestActiveWalk, hs] at hres

/-- Completeness of `shortestActiveWalk`: whenever there exists a walk from `s` to `target` in
`G` with all vertices in `active`, `shortestActiveWalk` returns `some`. -/
theorem shortestActiveWalk_complete {active : Finset V} {s target : V}
    (q : G.Walk s target) (hq : ∀ v ∈ q.support, v ∈ active) :
    (shortestActiveWalk G active s target).isSome = true := by
  classical
  have hs : s ∈ active := hq s (SimpleGraph.Walk.start_mem_support q)
  have ht : target ∈ active := hq target (SimpleGraph.Walk.end_mem_support q)
  obtain ⟨q', _⟩ := liftWalk G active q hq hs ht
  let p := q'.toPath
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hlen_lt : p.1.length < active.card := by
    have hcard_supp : p.1.support.length ≤ Fintype.card active := hnodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_coe] at hcard_supp
    omega
  have hcomp := (bfsLayers_spec G active.card 0 {s} [⟨⟨s, hs⟩, .nil⟩]
    (bfsInv_init G active s hs target ht)).2 p.1 (by simpa using hlen_lt)
  simp only [shortestActiveWalk, hs, ht, ↓reduceDIte]
  cases hbfs : bfsLayers G active s hs target ht active.card {s} [⟨⟨s, hs⟩, .nil⟩] with
  | none => simp [hbfs] at hcomp
  | some _ => rfl

/-- Every walk returned by `shortestActiveWalk` avoids `target` at all strictly earlier indices
`i < w.length`. -/
theorem shortestActiveWalk_getVert_ne_target {active : Finset V} {s target : V}
    {w : G.Walk s target} {hw : ∀ v ∈ w.support, v ∈ active}
    (hres : shortestActiveWalk G active s target = some ⟨w, hw⟩)
    {i : ℕ} (hi : i < w.length) : w.getVert i ≠ target := by
  classical
  let q := w.takeUntil target w.end_mem_support
  have hq_sub : q.support ⊆ w.support := SimpleGraph.Walk.support_takeUntil_subset_support _ _
  have hq_act : ∀ v ∈ q.support, v ∈ active := fun v hv ↦ hw v (hq_sub hv)
  have hle := shortestActiveWalk_optimal G hres q hq_act
  exact w.getVert_lt_length_takeUntil_ne w.end_mem_support (hi.trans_le hle)

end ActiveBFS

end Papers.arxiv_2106_08826
