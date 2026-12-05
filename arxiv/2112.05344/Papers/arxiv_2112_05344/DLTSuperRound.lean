module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.OrientedCycle.ColeVishkin
public import Papers.arxiv_2112_05344.DLTPrimitives
public import Papers.arxiv_2112_05344.TradeOffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contracted-Graph Super-Rounds, Cole–Vishkin Star Merging, and Path Reversal

Formalizes the core building blocks of one DLT merging phase (`arXiv:2112.05344`, Section 6,
`main.tex:299–306`, after [BM21]) unconditionally under standard Lean axioms:

1. **Contracted-graph super-round (`dltSuperRound`)**: composes `dltBroadcastProtocol`
   (`≤ 2` awake, `L` clock), one global boundary exchange round (`1` awake, `1` clock), and
   `dltGatherProtocol` (`≤ 2` awake, `L + 1` clock) so every sub-DLT root `r` learns all
   inter-tree edges incident to its sub-DLT together with the current state of every neighboring
   sub-DLT root in `2 * L + 2` clock rounds and at most `5` awake rounds per vertex.
2. **Outgoing target selection and Cole–Vishkin 6-coloring (`dltCVIter`)**: each non-isolated
   sub-DLT selects a canonical minimum-key outgoing inter-tree edge `(u_r, v_q)` to a distinct
   sub-DLT `q`, and runs `Nat.logStar M` super-rounds of
   `Cslib.Distributed.OrientedCycle.cvColor` from distinct root tags `< M` to obtain a proper
   `6`-coloring of the directed out-degree-`≤ 1` functional graph (`iterate_cvBound_logStar_le`).
3. **Depth-`≤ 2` star decomposition (`dltStarStagesIter`)**: `6` color-staged super-rounds plus
   local cleanup partition all non-isolated sub-DLTs into vertex-disjoint rooted trees of height
   `≤ 2` (`grandchild → child → center`) in which every `center` has at least one `child`.
4. **Pure path reversal and re-layering (`rerootNode`)**: reverses the unique root-to-attachment
   path in an attaching sub-DLT and computes exact shifted layers for every vertex in the sub-DLT.

## Main definitions

* `Papers.arxiv_2112_05344.DLTNodeData`: per-vertex DLT state `(uid, parentUID, layer, rootTag)`.
* `Papers.arxiv_2112_05344.dltSuperRound`: 1 contracted-graph communication super-round.
* `Papers.arxiv_2112_05344.dltCVIter`: iterated Cole–Vishkin color-reduction super-rounds.
* `Papers.arxiv_2112_05344.dltStarStagesIter`: 6-stage star-merging protocol.
* `Papers.arxiv_2112_05344.rerootNode`: pure path-reversal and re-layering map.

## Main results

* `Papers.arxiv_2112_05344.dltSuperRound_spec`: exact inter-tree edge visibility at every root
  in `2 * L + 2` clock rounds and `≤ 5` awake rounds.
* `Papers.arxiv_2112_05344.dltCVIter_spec`: proper `cvBound^[s] M`-coloring in `≤ 5 * s` awake
  rounds.
* `Papers.arxiv_2112_05344.dltStarStagesIter_spec`: height-`≤ 2` star decomposition invariants.
* `Papers.arxiv_2112_05344.rerootNode_spec`: exact parent adjacency and layer shifts after
  re-rooting an attaching sub-DLT.
-/

public section

namespace Papers.arxiv_2112_05344

open Cslib.Distributed.OrientedCycle

/-! ### Per-Vertex DLT Representation and Inter-Tree Edge Records -/

/-- Local DLT state maintained at each vertex between merging phases. -/
@[ext] structure DLTNodeData where
  /-- Unique vertex identifier. -/
  uid : ℕ
  /-- Identifier of the vertex's parent in the current `DLTForest` (`none` at roots). -/
  parentUID : Option ℕ
  /-- Exact layer (depth from the sub-DLT root). -/
  layer : ℕ
  /-- Tag `< M` used to seed Cole–Vishkin coloring (meaningful at sub-DLT roots). -/
  rootTag : ℕ
  deriving DecidableEq

/-- Canonical vertex input corresponding to a `DLTForest G`, injective `uid`, and root tags. -/
def mkDLTNodeData {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid rootTag : V → ℕ) (v : V) : DLTNodeData :=
  ⟨uid v, (F.parent v).map uid, F.layer v, rootTag v⟩

/-- `uid` field of `mkDLTNodeData`. -/
@[simp] theorem mkDLTNodeData_uid {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid rootTag : V → ℕ) (v : V) : (mkDLTNodeData F uid rootTag v).uid = uid v := by rfl

/-- `parentUID` field of `mkDLTNodeData`. -/
@[simp] theorem mkDLTNodeData_parentUID {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid rootTag : V → ℕ) (v : V) :
    (mkDLTNodeData F uid rootTag v).parentUID = (F.parent v).map uid := by rfl

/-- `layer` field of `mkDLTNodeData`. -/
@[simp] theorem mkDLTNodeData_layer {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid rootTag : V → ℕ) (v : V) : (mkDLTNodeData F uid rootTag v).layer = F.layer v := by rfl

/-- `rootTag` field of `mkDLTNodeData`. -/
@[simp] theorem mkDLTNodeData_rootTag {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid rootTag : V → ℕ) (v : V) :
    (mkDLTNodeData F uid rootTag v).rootTag = rootTag v := by rfl

/-- Inter-tree boundary record observed by a vertex `u` across an edge to `v` in another sub-DLT:
`(uid u, uid v, uid (rootOf v), layer v, rootInfo (rootOf v))`. -/
abbrev ExtEdgeRec (α : Type*) := ℕ × ℕ × ℕ × ℕ × α

/-! ### Contracted-Graph Super-Round (`2 * L + 2` Clock Rounds, `≤ 5` Awake Rounds) -/

/-- Round-0 global inter-tree boundary exchange: given `(myRootUID, uid v, layer v, myRootInfo)`,
every vertex broadcasts this tuple in round `0` and outputs the `Finset` of `ExtEdgeRec`s from
neighbors belonging to a different sub-DLT (`nbRootUID ≠ myRootUID`). -/
def boundaryEdgeExchange (α : Type*) [DecidableEq α] :
    SleepingProtocol (ℕ × ℕ × ℕ × α) (ℕ × ℕ × ℕ × α × Finset (ExtEdgeRec α))
      (ℕ × ℕ × ℕ × α) (Finset (ExtEdgeRec α)) where
  init p := (p.1, p.2.1, p.2.2.1, p.2.2.2, ∅)
  isAwake r _ := r == 0
  send _ s := (s.1, s.2.1, s.2.2.1, s.2.2.2.1)
  recv _ s ms :=
    let recs := ms.filterMap fun m ↦
      if m.1 ≠ s.1 then some (s.2.1, m.2.1, m.1, m.2.2.1, m.2.2.2) else none
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, recs.toFinset)
  output s := s.2.2.2.2

private theorem boundaryEdgeExchange_run_one {V α : Type*} [DecidableEq α]
    (G : SimpleGraph V) [G.LocallyFinite]
    (rUID uid lay : V → ℕ) (rInfo : V → α) (u : V) (e : ExtEdgeRec α) :
    e ∈ (boundaryEdgeExchange α).run G (fun w ↦ (rUID w, uid w, lay w, rInfo w)) 1 u ↔
      ∃ v : V, G.Adj u v ∧ rUID v ≠ rUID u ∧
        e = (uid u, uid v, rUID v, lay v, rInfo v) := by
  rw [SleepingProtocol.run_eq_output_state, SleepingProtocol.state_succ]
  change e ∈ ((((G.neighborFinset u).filter fun _ ↦ true).val.map
      fun v ↦ (rUID v, uid v, lay v, rInfo v)).filterMap
      fun m ↦ if m.1 ≠ rUID u then
        some (uid u, m.2.1, m.1, m.2.2.1, m.2.2.2) else none).toFinset ↔ _
  have hfilt : (G.neighborFinset u).filter (fun _ ↦ true) = G.neighborFinset u := by
    ext w; simp
  rw [hfilt, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro ⟨m, hm, hme⟩
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hm
    dsimp only at hme
    split_ifs at hme with hne
    cases hme
    exact ⟨v, (G.mem_neighborFinset u v).1 hv, hne, rfl⟩
  · rintro ⟨v, hadj, hne, rfl⟩
    refine ⟨(rUID v, uid v, lay v, rInfo v), ?_, ?_⟩
    · exact Multiset.mem_map.2 ⟨v, (G.mem_neighborFinset u v).2 hadj, rfl⟩
    · simp [hne]

private theorem boundaryEdgeExchange_awakeComplexity_le {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [G.LocallyFinite] (inp : V → ℕ × ℕ × ℕ × α) :
    (boundaryEdgeExchange α).awakeComplexity G inp 1 ≤ 1 :=
  (boundaryEdgeExchange α).awakeComplexity_le_clock G inp 1

/-- Clock-round budget of one contracted-graph super-round (`2 * L + 2`). -/
abbrev superRoundClock (L : ℕ) : ℕ := L + 1 + (L + 1)

/-- Explicit arithmetic form of `superRoundClock`. -/
theorem superRoundClock_eq (L : ℕ) : superRoundClock L = 2 * L + 2 := by
  unfold superRoundClock
  ring

/-- **Contracted-graph super-round**: given `(uid, parentUID, layer, rootInfo)` at each vertex,
1. broadcasts `(uid r, rootInfo r)` from every sub-DLT root `r` to its sub-DLT (`L` clock,
   `≤ 2` awake);
2. executes 1 global boundary-exchange round (`1` clock, `1` awake);
3. gathers all incident inter-tree boundary records back to each root (`L + 1` clock,
   `≤ 2` awake).
Total: `2 * L + 2` clock rounds, `≤ 5` awake rounds per vertex. -/
noncomputable def dltSuperRound (α : Type*) [DecidableEq α] (L : ℕ) :
    SleepingProtocol (ℕ × Option ℕ × ℕ × α)
      ((((ℕ × Option ℕ × ℕ × α) × (ℕ × Option ℕ × ℕ × (ℕ × α))) ×
          (((ℕ × Option ℕ × ℕ × α) × (ℕ × α)) ×
            (ℕ × ℕ × ℕ × α × Finset (ExtEdgeRec α)))) ×
        (ℕ × Option ℕ × ℕ × Finset (ExtEdgeRec α)))
      (((ℕ × (ℕ × α)) ⊕ (ℕ × ℕ × ℕ × α)) ⊕
        (Option ℕ × Finset (ExtEdgeRec α)))
      (Finset (ExtEdgeRec α)) :=
  let step1 := ((dltBroadcastProtocol (ℕ × α)).comapInput
    fun p : ℕ × Option ℕ × ℕ × α ↦ (p.1, p.2.1, p.2.2.1, (p.1, p.2.2.2))).keepInput
  let step2 := ((boundaryEdgeExchange α).comapInput
    fun q : (ℕ × Option ℕ × ℕ × α) × (ℕ × α) ↦
      (q.2.1, q.1.1, q.1.2.2.1, q.2.2)).keepInput
  let step3 := (dltGatherProtocol (ExtEdgeRec α) L).comapInput
    fun r : ((ℕ × Option ℕ × ℕ × α) × (ℕ × α)) × Finset (ExtEdgeRec α) ↦
      (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.2)
  (step1.seq L step2).seq (L + 1) step3

/-- Exact specification of `dltSuperRound`: every root `r` receives the exact `Finset` of all
inter-tree boundary edges leaving its sub-DLT, with worst-case awake complexity `≤ 5`. -/
theorem dltSuperRound_spec {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [G.LocallyFinite] (F : DLTForest G)
    {uid : V → ℕ} (huid : Function.Injective uid) (rootInfo : V → α)
    {L : ℕ} (hL : ∀ v, F.layer v < L) :
    let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, rootInfo w)
    (∀ r, F.parent r = none → ∀ e : ExtEdgeRec α,
      e ∈ (dltSuperRound α L).run G inp (superRoundClock L) r ↔
        ∃ u v : V, F.rootOf u = r ∧ G.Adj u v ∧ F.rootOf v ≠ r ∧
          e = (uid u, uid v, uid (F.rootOf v), F.layer v, rootInfo (F.rootOf v))) ∧
    (dltSuperRound α L).awakeComplexity G inp (superRoundClock L) ≤ 5 := by
  let inp := fun w ↦ (uid w, (F.parent w).map uid, F.layer w, rootInfo w)
  let step1 := ((dltBroadcastProtocol (ℕ × α)).comapInput
    fun p : ℕ × Option ℕ × ℕ × α ↦ (p.1, p.2.1, p.2.2.1, (p.1, p.2.2.2))).keepInput
  let step2 := ((boundaryEdgeExchange α).comapInput
    fun q : (ℕ × Option ℕ × ℕ × α) × (ℕ × α) ↦
      (q.2.1, q.1.1, q.1.2.2.1, q.2.2)).keepInput
  let step3 := (dltGatherProtocol (ExtEdgeRec α) L).comapInput
    fun r : ((ℕ × Option ℕ × ℕ × α) × (ℕ × α)) × Finset (ExtEdgeRec α) ↦
      (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.2)
  have hbc := dltBroadcastProtocol_spec G F huid (fun w ↦ (uid w, rootInfo w)) hL
  let mid1 := fun w ↦ (inp w, (uid (F.rootOf w), rootInfo (F.rootOf w)))
  have h1_run : step1.run G inp L = mid1 := by
    funext w
    simp only [step1, SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    exact Prod.ext rfl (hbc.1 w)
  have h1_aw : step1.awakeComplexity G inp L ≤ 2 := by
    rw [SleepingProtocol.keepInput_awakeComplexity, SleepingProtocol.comapInput_awakeComplexity]
    exact hbc.2
  let localExt : V → Finset (ExtEdgeRec α) := fun w ↦
    (boundaryEdgeExchange α).run G
      (fun z ↦ (uid (F.rootOf z), uid z, F.layer z, rootInfo (F.rootOf z))) 1 w
  have h2_run : (step1.seq L step2).run G inp (L + 1) = fun w ↦ (mid1 w, localExt w) := by
    funext w
    rw [SleepingProtocol.seq_run, h1_run]
    simp only [step2, SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    rfl
  have h2_aw : (step1.seq L step2).awakeComplexity G inp (L + 1) ≤ 3 := by
    have hseq := SleepingProtocol.seq_awakeComplexity_le step1 L step2 G inp 1
    rw [h1_run] at hseq
    have hstep2_aw : step2.awakeComplexity G mid1 1 ≤ 1 := by
      rw [SleepingProtocol.keepInput_awakeComplexity, SleepingProtocol.comapInput_awakeComplexity]
      exact boundaryEdgeExchange_awakeComplexity_le G _
    exact hseq.trans (by omega)
  have hgat := dltGatherProtocol_spec G F huid localExt hL
  refine ⟨fun r hr e ↦ ?_, ?_⟩
  · unfold dltSuperRound superRoundClock
    rw [SleepingProtocol.seq_run, h2_run]
    simp only [SleepingProtocol.comapInput_run]
    change e ∈ (dltGatherProtocol (ExtEdgeRec α) L).run G
      (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, localExt w)) (L + 1) r ↔ _
    rw [hgat.1 r hr e]
    constructor
    · rintro ⟨u, hur, he⟩
      rw [boundaryEdgeExchange_run_one] at he
      obtain ⟨v, huv, hne_uid, rfl⟩ := he
      refine ⟨u, v, hur, huv, ?_, rfl⟩
      intro hv_eq
      exact hne_uid (by rw [hv_eq, hur])
    · rintro ⟨u, v, hur, huv, hvr, rfl⟩
      refine ⟨u, hur, ?_⟩
      rw [boundaryEdgeExchange_run_one]
      refine ⟨v, huv, ?_, rfl⟩
      intro heq
      exact hvr ((huid heq).trans hur)
  · unfold dltSuperRound superRoundClock
    have hseq := SleepingProtocol.seq_awakeComplexity_le (step1.seq L step2) (L + 1) step3 G inp
      (L + 1)
    rw [h2_run] at hseq
    have hstep3_aw : step3.awakeComplexity G (fun w ↦ (mid1 w, localExt w)) (L + 1) ≤ 2 := by
      rw [SleepingProtocol.comapInput_awakeComplexity]
      exact hgat.2
    exact hseq.trans (by omega)

/-! ### Canonical Outgoing Target Selection -/

/-- Selected outgoing inter-tree attachment edge for a sub-DLT root:
`(targetRootUID, myAttachUID, targetAttachUID, targetAttachLayer)`. -/
abbrev TargetChoice := Option (ℕ × ℕ × ℕ × ℕ)

/-- Deterministically select the lexicographically minimum outgoing inter-tree edge `(r', u, v)`
from a `Finset` of `ExtEdgeRec α` (returning `none` iff the set is empty). -/
noncomputable def selectMinTarget {α : Type*} (s : Finset (ExtEdgeRec α)) : TargetChoice :=
  if h1 : s.Nonempty then
    let rMin : ℕ := (s.image fun e ↦ e.2.2.1).min' (h1.image _)
    let s1 := s.filter fun e ↦ e.2.2.1 = rMin
    have hs1 : s1.Nonempty := by
      have hmem : rMin ∈ s.image (fun e ↦ e.2.2.1) := Finset.min'_mem _ _
      obtain ⟨e, he, her⟩ := Finset.mem_image.1 hmem
      exact ⟨e, Finset.mem_filter.2 ⟨he, her⟩⟩
    let uMin : ℕ := (s1.image fun e ↦ e.1).min' (hs1.image _)
    let s2 := s1.filter fun e ↦ e.1 = uMin
    have hs2 : s2.Nonempty := by
      have hmem : uMin ∈ s1.image (fun e ↦ e.1) := Finset.min'_mem _ _
      obtain ⟨e, he, heu⟩ := Finset.mem_image.1 hmem
      exact ⟨e, Finset.mem_filter.2 ⟨he, heu⟩⟩
    let vMin : ℕ := (s2.image fun e ↦ e.2.1).min' (hs2.image _)
    let s3 := s2.filter fun e ↦ e.2.1 = vMin
    let lay := pickFromMultiset 0 (s3.val.map fun e ↦ e.2.2.2.1)
    some (rMin, uMin, vMin, lay)
  else none

/-- `selectMinTarget` returns `none` on the empty edge set. -/
@[simp] theorem selectMinTarget_empty {α : Type*} :
    selectMinTarget (∅ : Finset (ExtEdgeRec α)) = none := by
  simp [selectMinTarget]

/-- Whenever `s` is nonempty, `selectMinTarget s` returns a tuple matching an actual edge in `s`. -/
theorem selectMinTarget_eq_some {α : Type*} {s : Finset (ExtEdgeRec α)}
    (hs : s.Nonempty) :
    ∃ (r' u' v' lay : ℕ), selectMinTarget s = some (r', u', v', lay) ∧
      ∃ a : α, (u', v', r', lay, a) ∈ s := by
  classical
  unfold selectMinTarget
  simp only [hs, ↓reduceDIte]
  set rMin : ℕ := (s.image fun e : ExtEdgeRec α ↦ e.2.2.1).min'
    (hs.image fun e : ExtEdgeRec α ↦ e.2.2.1)
  set s1 := s.filter fun e ↦ e.2.2.1 = rMin
  have hs1 : s1.Nonempty := by
    obtain ⟨e, he, her⟩ := Finset.mem_image.1
      (Finset.min'_mem _ (hs.image fun e : ExtEdgeRec α ↦ e.2.2.1))
    exact ⟨e, Finset.mem_filter.2 ⟨he, her⟩⟩
  set uMin : ℕ := (s1.image fun e : ExtEdgeRec α ↦ e.1).min'
    (hs1.image fun e : ExtEdgeRec α ↦ e.1)
  set s2 := s1.filter fun e ↦ e.1 = uMin
  have hs2 : s2.Nonempty := by
    obtain ⟨e, he, heu⟩ := Finset.mem_image.1
      (Finset.min'_mem _ (hs1.image fun e : ExtEdgeRec α ↦ e.1))
    exact ⟨e, Finset.mem_filter.2 ⟨he, heu⟩⟩
  set vMin : ℕ := (s2.image fun e : ExtEdgeRec α ↦ e.2.1).min'
    (hs2.image fun e : ExtEdgeRec α ↦ e.2.1)
  set s3 := s2.filter fun e ↦ e.2.1 = vMin
  have hs3 : s3.Nonempty := by
    obtain ⟨e, he, hev⟩ := Finset.mem_image.1
      (Finset.min'_mem _ (hs2.image fun e : ExtEdgeRec α ↦ e.2.1))
    exact ⟨e, Finset.mem_filter.2 ⟨he, hev⟩⟩
  refine ⟨rMin, uMin, vMin, pickFromMultiset 0 (s3.val.map fun e ↦ e.2.2.2.1), rfl, ?_⟩
  have hex : ∃ a, a ∈ s3.val.map (fun e ↦ e.2.2.2.1) := by
    obtain ⟨e, he⟩ := hs3
    exact ⟨e.2.2.2.1, Multiset.mem_map.2 ⟨e, he, rfl⟩⟩
  have hmem : pickFromMultiset 0 (s3.val.map fun e ↦ e.2.2.2.1) ∈
      s3.val.map (fun e ↦ e.2.2.2.1) := pickFromMultiset_mem 0 hex
  obtain ⟨e, he3, he_lay⟩ := Multiset.mem_map.1 hmem
  have he3' : e ∈ s3 := he3
  obtain ⟨he2, hev⟩ := Finset.mem_filter.1 he3'
  obtain ⟨he1, heu⟩ := Finset.mem_filter.1 he2
  obtain ⟨hes, her⟩ := Finset.mem_filter.1 he1
  rcases e with ⟨e1, e2, e3, e4, ea⟩
  dsimp only at he_lay hev heu her
  subst heu; subst hev; subst her; subst he_lay
  exact ⟨ea, hes⟩

/-- Look up the advertised `rootInfo` of a neighbor sub-DLT `targetUID` inside `extEdges`. -/
noncomputable def lookupNeighborInfo {α : Type*} (default : α) (targetUID : ℕ)
    (s : Finset (ExtEdgeRec α)) : α :=
  pickFromMultiset default
    (s.val.filterMap fun e ↦ if e.2.2.1 = targetUID then some e.2.2.2.2 else none)

/-- Exact specification of `lookupNeighborInfo` when all records for `targetUID` advertise `x`. -/
theorem lookupNeighborInfo_eq {α : Type*} (default x : α) (targetUID : ℕ)
    {s : Finset (ExtEdgeRec α)}
    (hex : ∃ e ∈ s, e.2.2.1 = targetUID ∧ e.2.2.2.2 = x)
    (hall : ∀ e ∈ s, e.2.2.1 = targetUID → e.2.2.2.2 = x) :
    lookupNeighborInfo default targetUID s = x := by
  unfold lookupNeighborInfo
  apply pickFromMultiset_eq
  · rw [Multiset.mem_filterMap]
    obtain ⟨e, hes, het, hea⟩ := hex
    exact ⟨e, hes, by simp [het, hea]⟩
  · intro a ha
    rw [Multiset.mem_filterMap] at ha
    obtain ⟨e, hes, hif⟩ := ha
    by_cases ht : e.2.2.1 = targetUID
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hif
      rw [← hif]
      exact hall e hes ht
    · simp [ht] at hif

/-! ### Phase State, Cole–Vishkin 6-Coloring, and 6-Stage Star Merging -/

/-- Role assigned to each sub-DLT root during one star-merging phase. -/
inductive MergeRole where
  | free
  | center
  | child (parentRootUID : ℕ)
  | grandchild (parentRootUID : ℕ)
  deriving DecidableEq

/-- Per-vertex state carried across the super-rounds of one DLT merging phase. -/
structure MergePhaseState where
  /-- Current vertex DLT metadata (`uid, parentUID, layer, rootTag`). -/
  node : DLTNodeData
  /-- Selected outgoing attachment edge (meaningful at sub-DLT roots). -/
  target : TargetChoice
  /-- Current Cole–Vishkin color (initialized to `node.rootTag`). -/
  color : ℕ
  /-- Current star-merging role. -/
  role : MergeRole
  deriving DecidableEq

/-- One Cole–Vishkin color-reduction super-round on the contracted functional graph. -/
noncomputable def dltCVStepProtocol (L : ℕ) :
    SleepingProtocol MergePhaseState
      (MergePhaseState ×
        ((((ℕ × Option ℕ × ℕ × ℕ) × (ℕ × Option ℕ × ℕ × (ℕ × ℕ))) ×
            (((ℕ × Option ℕ × ℕ × ℕ) × (ℕ × ℕ)) ×
              (ℕ × ℕ × ℕ × ℕ × Finset (ExtEdgeRec ℕ)))) ×
          (ℕ × Option ℕ × ℕ × Finset (ExtEdgeRec ℕ))))
      (((ℕ × (ℕ × ℕ)) ⊕ (ℕ × ℕ × ℕ × ℕ)) ⊕
        (Option ℕ × Finset (ExtEdgeRec ℕ)))
      MergePhaseState :=
  ((dltSuperRound ℕ L).comapInput
    fun st : MergePhaseState ↦
      (st.node.uid, st.node.parentUID, st.node.layer, st.color)).keepInput.mapOutput
    fun q ↦
      let st := q.1
      let exts := q.2
      let newCol :=
        match st.target with
        | none => cvColor st.color (if st.color = 0 then 1 else 0)
        | some (r', _, _, _) => cvColor st.color (lookupNeighborInfo 0 r' exts)
      { st with color := newCol }

/-- Iterate `s` Cole–Vishkin super-rounds (`PackedSleepingProtocol` in `Type 0`). -/
noncomputable def dltCVIter (L : ℕ) :
    ℕ → PackedSleepingProtocol MergePhaseState MergePhaseState
  | 0 => ⟨MergePhaseState, PUnit, SleepingProtocol.idle MergePhaseState⟩
  | s + 1 =>
    (dltCVIter L s).seq (s * superRoundClock L)
      ⟨_, _, dltCVStepProtocol L⟩

/-- Correctness of `s` Cole–Vishkin super-rounds on any `DLTForest G` with proper root colors
`< M` (`2 ≤ M`): preserves `node`, `target`, `role`, maintains properness along `target` edges,
and reduces all root colors below `cvBound^[s] M`. -/
theorem dltCVIter_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    {L M : ℕ} (hL : ∀ v, F.layer v < L) (hM : 2 ≤ M)
    (initSt : V → MergePhaseState)
    (hnode : ∀ v, (initSt v).node.uid = uid v ∧
      (initSt v).node.parentUID = (F.parent v).map uid ∧
      (initSt v).node.layer = F.layer v)
    (htarget : ∀ r, F.parent r = none →
      ∀ r' u' v' lay, (initSt r).target = some (r', u', v', lay) →
        ∃ u v : V, F.rootOf u = r ∧ G.Adj u v ∧ F.rootOf v ≠ r ∧
          uid u = u' ∧ uid v = v' ∧ uid (F.rootOf v) = r' ∧ F.layer v = lay)
    (hcol_prop : ∀ r₁ r₂, F.parent r₁ = none → F.parent r₂ = none → r₁ ≠ r₂ →
      (initSt r₁).color ≠ (initSt r₂).color)
    (hcol_lt : ∀ r, F.parent r = none → (initSt r).color < M)
    (s : ℕ) :
    let out := (dltCVIter L s).prot.run G initSt (s * superRoundClock L)
    (∀ v, (out v).node = (initSt v).node ∧ (out v).target = (initSt v).target ∧
      (out v).role = (initSt v).role) ∧
    (∀ r q u' v' lay, F.parent r = none → F.parent q = none →
      (initSt r).target = some (uid q, u', v', lay) → (out r).color ≠ (out q).color) ∧
    (∀ r, F.parent r = none → (out r).color < cvBound^[s] M) ∧
    (dltCVIter L s).prot.awakeComplexity G initSt (s * superRoundClock L) ≤ 5 * s := by
  induction s with
  | zero =>
    refine ⟨fun v ↦ ?_, fun r q u' v' lay hr hq ht ↦ ?_, fun r hr ↦ ?_, ?_⟩
    · simp [dltCVIter]
    · simp only [dltCVIter, SleepingProtocol.idle_run]
      obtain ⟨_, v, _, _, hvr, _, _, hrv, _⟩ := htarget r hr (uid q) u' v' lay ht
      have hne : r ≠ q := fun heq ↦ hvr ((huid hrv).trans heq.symm)
      exact hcol_prop r q hr hq hne
    · simp only [dltCVIter, SleepingProtocol.idle_run, Function.iterate_zero, id_eq]
      exact hcol_lt r hr
    · simp [dltCVIter]
  | succ s ih =>
    set prev := (dltCVIter L s).prot.run G initSt (s * superRoundClock L)
    obtain ⟨hmeta, hprop, hlt, haw⟩ := ih
    have hsup := dltSuperRound_spec G F huid (fun w ↦ (prev w).color) hL
    have hrun_eq : ∀ v, (dltCVIter L (s + 1)).prot.run G initSt ((s + 1) * superRoundClock L) v =
        (dltCVStepProtocol L).run G prev (superRoundClock L) v := fun v ↦ by
      have hclk : (s + 1) * superRoundClock L = s * superRoundClock L + superRoundClock L := by
        ring
      rw [hclk]
      exact PackedSleepingProtocol.seq_run (dltCVIter L s) (s * superRoundClock L)
        ⟨_, _, dltCVStepProtocol L⟩ G initSt (superRoundClock L) v
    have hstep_meta : ∀ v,
        ((dltCVStepProtocol L).run G prev (superRoundClock L) v).node = (prev v).node ∧
        ((dltCVStepProtocol L).run G prev (superRoundClock L) v).target = (prev v).target ∧
        ((dltCVStepProtocol L).run G prev (superRoundClock L) v).role = (prev v).role :=
      fun v ↦ by
        unfold dltCVStepProtocol
        rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run]
        exact ⟨rfl, rfl, rfl⟩
    have hcomp_in : (fun w ↦ ((prev w).node.uid, (prev w).node.parentUID, (prev w).node.layer,
        (prev w).color)) =
        fun w ↦ (uid w, (F.parent w).map uid, F.layer w, (prev w).color) := by
      funext w
      rw [(hmeta w).1]
      exact Prod.ext (hnode w).1 (Prod.ext (hnode w).2.1 (Prod.ext (hnode w).2.2 rfl))
    have hcol_step : ∀ r, F.parent r = none →
        ((dltCVStepProtocol L).run G prev (superRoundClock L) r).color =
          match (initSt r).target with
          | none => cvColor (prev r).color (if (prev r).color = 0 then 1 else 0)
          | some (r', _, _, _) =>
            cvColor (prev r).color
              (lookupNeighborInfo 0 r' ((dltSuperRound ℕ L).run G
                (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, (prev w).color))
                (superRoundClock L) r)) := fun r hr ↦ by
      unfold dltCVStepProtocol
      rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
        SleepingProtocol.comapInput_run]
      dsimp only [Function.comp_def]
      rw [(hmeta r).2.1, hcomp_in]
    have hlookup_q : ∀ r q u' v' lay, F.parent r = none → F.parent q = none →
        (initSt r).target = some (uid q, u', v', lay) →
        lookupNeighborInfo 0 (uid q) ((dltSuperRound ℕ L).run G
          (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, (prev w).color))
          (superRoundClock L) r) = (prev q).color := fun r q u' v' lay hr hq ht ↦ by
      obtain ⟨u, v, hur, huv, hvr, _, _, hrv, _⟩ := htarget r hr (uid q) u' v' lay ht
      have hqv : F.rootOf v = q := huid hrv
      apply lookupNeighborInfo_eq
      · refine ⟨(uid u, uid v, uid (F.rootOf v), F.layer v, (prev (F.rootOf v)).color), ?_,
          by simp [hqv], by simp [hqv]⟩
        exact (hsup.1 r hr _).2 ⟨u, v, hur, huv, hvr, rfl⟩
      · intro e he het
        obtain ⟨u₁, v₁, _, _, _, rfl⟩ := (hsup.1 r hr e).1 he
        have : F.rootOf v₁ = q := huid het
        simp [this]
    have hcvB_ge2 : ∀ k, 2 ≤ cvBound^[k] M := by
      intro k
      induction k with
      | zero => exact hM
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        change 2 ≤ 2 * Nat.clog 2 (cvBound^[k] M)
        have : 1 ≤ Nat.clog 2 (cvBound^[k] M) := Nat.clog_pos (by omega) (by omega)
        omega
    refine ⟨fun v ↦ ?_, fun r q u' v' lay hr hq ht ↦ ?_, fun r hr ↦ ?_, ?_⟩
    · rw [hrun_eq v]
      exact ⟨(hstep_meta v).1.trans (hmeta v).1, (hstep_meta v).2.1.trans (hmeta v).2.1,
        (hstep_meta v).2.2.trans (hmeta v).2.2⟩
    · rw [hrun_eq r, hrun_eq q, hcol_step r hr, hcol_step q hq, ht]
      dsimp only
      rw [hlookup_q r q u' v' lay hr hq ht]
      have hne : (prev r).color ≠ (prev q).color := hprop r q u' v' lay hr hq ht
      cases hqt : (initSt q).target with
      | none => exact cvColor_ne hne
      | some tq => exact cvColor_ne hne
    · rw [hrun_eq r, hcol_step r hr, Function.iterate_succ_apply']
      cases hrt : (initSt r).target with
      | none =>
        have hne : (prev r).color ≠ (if (prev r).color = 0 then 1 else 0) := by
          split_ifs <;> omega
        have hlt2 : (if (prev r).color = 0 then 1 else 0) < cvBound^[s] M := by
          have := hcvB_ge2 s
          split_ifs <;> omega
        exact cvColor_lt hne (hlt r hr) hlt2
      | some t =>
        rcases t with ⟨r', u', v', lay⟩
        obtain ⟨u, v, _, _, _, _, _, hrv, _⟩ := htarget r hr r' u' v' lay hrt
        set q := F.rootOf v
        have hq : F.parent q = none := F.parent_rootOf v
        rw [← hrv] at hrt ⊢
        dsimp only
        rw [hlookup_q r q u' v' lay hr hq hrt]
        exact cvColor_lt (hprop r q u' v' lay hr hq hrt) (hlt r hr) (hlt q hq)
    · have hclk : (s + 1) * superRoundClock L = s * superRoundClock L + superRoundClock L := by
        ring
      rw [hclk]
      have hseq := PackedSleepingProtocol.seq_awakeComplexity_le (dltCVIter L s)
        (s * superRoundClock L) ⟨_, _, dltCVStepProtocol L⟩ G initSt (superRoundClock L)
      dsimp only at hseq
      have hstep_aw : (dltCVStepProtocol L).awakeComplexity G prev (superRoundClock L) ≤ 5 := by
        unfold dltCVStepProtocol
        rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
          SleepingProtocol.comapInput_awakeComplexity]
        dsimp only [Function.comp_def]
        rw [hcomp_in]
        exact hsup.2
      exact (hseq.trans (Nat.add_le_add haw hstep_aw)).trans (le_of_eq (by ring))

/-- One color-stage (`c ∈ {0, …, 5}`) of star merging:
- Every `free` root `r` with `color = c` and `target = some (q, ...)` becomes `child q` iff `q` is
  `free` or `center`.
- Every `free` root `q` becomes `center` iff some neighbor root `r'` in `extEdges q` has
  `role = free ∧ color = c ∧ targetRootUID = some (uid q)`. -/
noncomputable def dltStarStageProtocol (L c : ℕ) :
    SleepingProtocol MergePhaseState
      (MergePhaseState ×
        ((((ℕ × Option ℕ × ℕ × (ℕ × MergeRole × Option ℕ)) ×
              (ℕ × Option ℕ × ℕ × (ℕ × (ℕ × MergeRole × Option ℕ)))) ×
            (((ℕ × Option ℕ × ℕ × (ℕ × MergeRole × Option ℕ)) ×
                (ℕ × (ℕ × MergeRole × Option ℕ))) ×
              (ℕ × ℕ × ℕ × (ℕ × MergeRole × Option ℕ) ×
                Finset (ExtEdgeRec (ℕ × MergeRole × Option ℕ))))) ×
          (ℕ × Option ℕ × ℕ × Finset (ExtEdgeRec (ℕ × MergeRole × Option ℕ)))))
      (((ℕ × (ℕ × (ℕ × MergeRole × Option ℕ))) ⊕
          (ℕ × ℕ × ℕ × (ℕ × MergeRole × Option ℕ))) ⊕
        (Option ℕ × Finset (ExtEdgeRec (ℕ × MergeRole × Option ℕ))))
      MergePhaseState :=
  let infoOf : MergePhaseState → ℕ × MergeRole × Option ℕ := fun st ↦
    (st.color, st.role, st.target.map Prod.fst)
  ((dltSuperRound (ℕ × MergeRole × Option ℕ) L).comapInput
    fun st : MergePhaseState ↦
      (st.node.uid, st.node.parentUID, st.node.layer, infoOf st)).keepInput.mapOutput
    fun q ↦
      let st := q.1
      let exts := q.2
      let newRole :=
        match st.role with
        | MergeRole.free =>
          if st.color = c then
            match st.target with
            | none => MergeRole.free
            | some (r', _, _, _) =>
              let targetInfo := lookupNeighborInfo (0, MergeRole.free, none) r' exts
              match targetInfo.2.1 with
              | MergeRole.free => MergeRole.child r'
              | MergeRole.center => MergeRole.child r'
              | _ => MergeRole.free
          else
            if ∃ e ∈ exts, e.2.2.2.2.1 = c ∧ e.2.2.2.2.2.1 = MergeRole.free ∧
                e.2.2.2.2.2.2 = some st.node.uid then
              MergeRole.center
            else MergeRole.free
        | r => r
      { st with role := newRole }

/-- Final local cleanup stage: any remaining `free` root with `target = some (q, ...)` becomes
`grandchild q`. -/
def dltStarCleanupLocal (st : MergePhaseState) : MergePhaseState :=
  match st.role, st.target with
  | MergeRole.free, some (r', _, _, _) => { st with role := MergeRole.grandchild r' }
  | _, _ => st

/-- `dltStarCleanupLocal` preserves `node`. -/
@[simp] theorem dltStarCleanupLocal_node (st : MergePhaseState) :
    (dltStarCleanupLocal st).node = st.node := by
  rcases st with ⟨nd, tar, col, rl⟩
  unfold dltStarCleanupLocal; cases rl <;> cases tar <;> rfl

/-- `dltStarCleanupLocal` preserves `target`. -/
@[simp] theorem dltStarCleanupLocal_target (st : MergePhaseState) :
    (dltStarCleanupLocal st).target = st.target := by
  rcases st with ⟨nd, tar, col, rl⟩
  unfold dltStarCleanupLocal; cases rl <;> cases tar <;> rfl

/-- Exact `role` formula for `dltStarCleanupLocal`. -/
theorem dltStarCleanupLocal_role (st : MergePhaseState) :
    (dltStarCleanupLocal st).role =
      match st.role, st.target with
      | MergeRole.free, some (r', _, _, _) => MergeRole.grandchild r'
      | _, _ => st.role := by
  rcases st with ⟨nd, tar, col, rl⟩
  unfold dltStarCleanupLocal; cases rl <;> cases tar <;> rfl

/-- All `k` color-staged star-merging super-rounds (`k * superRoundClock L` clock rounds,
`≤ 5 * k` awake rounds). -/
noncomputable def dltStarStagesIter (L : ℕ) :
    ℕ → PackedSleepingProtocol MergePhaseState MergePhaseState
  | 0 => ⟨MergePhaseState, PUnit, SleepingProtocol.idle MergePhaseState⟩
  | c + 1 =>
    (dltStarStagesIter L c).seq (c * superRoundClock L) ⟨_, _, dltStarStageProtocol L c⟩

/-- Correctness invariant of `dltStarStagesIter L k` (`k ≤ 6`) for proper `< 6`-colored targets:
1. Every `child q` points to a `center` `q`.
2. Every `center` `q` has at least one `child` `r` pointing to `q`.
3. Every `free` root `r` with `color < k` and `target = some q` has `q` already in role `child _`.
4. `node`, `target`, `color` are unchanged, and awake complexity is `≤ 5 * k`. -/
theorem dltStarStagesIter_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    {L : ℕ} (hL : ∀ v, F.layer v < L)
    (initSt : V → MergePhaseState)
    (hnode : ∀ v, (initSt v).node.uid = uid v ∧
      (initSt v).node.parentUID = (F.parent v).map uid ∧
      (initSt v).node.layer = F.layer v)
    (hfree : ∀ v, (initSt v).role = MergeRole.free)
    (htarget : ∀ r, F.parent r = none →
      ∀ r' u' v' lay, (initSt r).target = some (r', u', v', lay) →
        ∃ u v : V, F.rootOf u = r ∧ G.Adj u v ∧ F.rootOf v ≠ r ∧
          uid u = u' ∧ uid v = v' ∧ uid (F.rootOf v) = r' ∧ F.layer v = lay)
    (hcol_prop : ∀ r q u' v' lay, F.parent r = none → F.parent q = none →
      (initSt r).target = some (uid q, u', v', lay) → (initSt r).color ≠ (initSt q).color)
    (k : ℕ) :
    let out := (dltStarStagesIter L k).prot.run G initSt (k * superRoundClock L)
    (∀ v, (out v).node = (initSt v).node ∧ (out v).target = (initSt v).target ∧
      (out v).color = (initSt v).color) ∧
    (∀ r, F.parent r = none → ∀ q', (out r).role ≠ MergeRole.grandchild q') ∧
    (∀ r, F.parent r = none → ∀ q', (out r).role = MergeRole.child q' →
      ∃ q, F.parent q = none ∧ uid q = q' ∧ (out q).role = MergeRole.center ∧
        ∃ u' v' lay, (initSt r).target = some (q', u', v', lay)) ∧
    (∀ q, F.parent q = none → (out q).role = MergeRole.center →
      ∃ r, F.parent r = none ∧ (out r).role = MergeRole.child (uid q)) ∧
    (∀ r q u' v' lay, F.parent r = none → F.parent q = none →
      (initSt r).target = some (uid q, u', v', lay) → (initSt r).color < k →
      (out r).role = MergeRole.free → ∃ q', (out q).role = MergeRole.child q') ∧
    (dltStarStagesIter L k).prot.awakeComplexity G initSt (k * superRoundClock L) ≤ 5 * k := by
  induction k with
  | zero =>
    refine ⟨fun v ↦ ?_, fun r _ q' h ↦ ?_, fun r _ q' h ↦ ?_,
      fun q _ h ↦ ?_, fun _ _ _ _ _ _ _ _ hlt _ ↦ by omega, ?_⟩
    · simp [dltStarStagesIter]
    · simp only [dltStarStagesIter, SleepingProtocol.idle_run, hfree r] at h; cases h
    · simp only [dltStarStagesIter, SleepingProtocol.idle_run, hfree r] at h; cases h
    · simp only [dltStarStagesIter, SleepingProtocol.idle_run, hfree q] at h; cases h
    · simp [dltStarStagesIter]
  | succ k ih =>
    set prev := (dltStarStagesIter L k).prot.run G initSt (k * superRoundClock L)
    obtain ⟨hmeta, hno_gc, hchild_c, hcenter_ch, hfree_blk, haw⟩ := ih
    let infoOf : MergePhaseState → ℕ × MergeRole × Option ℕ := fun st ↦
      (st.color, st.role, st.target.map Prod.fst)
    have hsup := dltSuperRound_spec G F huid (fun w ↦ infoOf (prev w)) hL
    have hrun_eq : ∀ v,
        (dltStarStagesIter L (k + 1)).prot.run G initSt ((k + 1) * superRoundClock L) v =
          (dltStarStageProtocol L k).run G prev (superRoundClock L) v := fun v ↦ by
      have hclk : (k + 1) * superRoundClock L = k * superRoundClock L + superRoundClock L := by
        ring
      rw [hclk]
      exact PackedSleepingProtocol.seq_run (dltStarStagesIter L k) (k * superRoundClock L)
        ⟨_, _, dltStarStageProtocol L k⟩ G initSt (superRoundClock L) v
    have hcomp_in : (fun w ↦ ((prev w).node.uid, (prev w).node.parentUID, (prev w).node.layer,
        infoOf (prev w))) =
        fun w ↦ (uid w, (F.parent w).map uid, F.layer w, infoOf (prev w)) := by
      funext w
      rw [(hmeta w).1]
      exact Prod.ext (hnode w).1 (Prod.ext (hnode w).2.1 (Prod.ext (hnode w).2.2 rfl))
    set extsOf := (dltSuperRound (ℕ × MergeRole × Option ℕ) L).run G
      (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, infoOf (prev w))) (superRoundClock L)
    have hrole_eq : ∀ r, F.parent r = none →
        ((dltStarStageProtocol L k).run G prev (superRoundClock L) r).role =
          match (prev r).role with
          | MergeRole.free =>
            if (initSt r).color = k then
              match (initSt r).target with
              | none => MergeRole.free
              | some (r', _, _, _) =>
                match (lookupNeighborInfo (0, MergeRole.free, none) r' (extsOf r)).2.1 with
                | MergeRole.free => MergeRole.child r'
                | MergeRole.center => MergeRole.child r'
                | _ => MergeRole.free
            else
              if ∃ e ∈ extsOf r, e.2.2.2.2.1 = k ∧ e.2.2.2.2.2.1 = MergeRole.free ∧
                  e.2.2.2.2.2.2 = some (uid r) then
                MergeRole.center
              else MergeRole.free
          | rl => rl := fun r hr ↦ by
      unfold dltStarStageProtocol
      rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
        SleepingProtocol.comapInput_run]
      dsimp only [Function.comp_def]
      rw [(hmeta r).2.2, (hmeta r).2.1, (hmeta r).1, (hnode r).1, hcomp_in]
    have hlookup_role : ∀ r q u' v' lay, F.parent r = none → F.parent q = none →
        (initSt r).target = some (uid q, u', v', lay) →
        (lookupNeighborInfo (0, MergeRole.free, none) (uid q) (extsOf r)).2.1 =
          (prev q).role := fun r q u' v' lay hr hq ht ↦ by
      obtain ⟨u, v, hur, huv, hvr, _, _, hrv, _⟩ := htarget r hr (uid q) u' v' lay ht
      have hqv : F.rootOf v = q := huid hrv
      have hlk : lookupNeighborInfo (0, MergeRole.free, none) (uid q) (extsOf r) =
          infoOf (prev q) := by
        apply lookupNeighborInfo_eq
        · refine ⟨(uid u, uid v, uid (F.rootOf v), F.layer v, infoOf (prev (F.rootOf v))), ?_,
            by simp [hqv], by simp [hqv]⟩
          exact (hsup.1 r hr _).2 ⟨u, v, hur, huv, hvr, rfl⟩
        · intro e he het
          obtain ⟨_, v₁, _, _, _, rfl⟩ := (hsup.1 r hr e).1 he
          have : F.rootOf v₁ = q := huid het
          simp [this]
      rw [hlk]
    have hkeep_nonfree : ∀ r, F.parent r = none → (prev r).role ≠ MergeRole.free →
        ((dltStarStageProtocol L k).run G prev (superRoundClock L) r).role = (prev r).role := by
      intro r hr hne
      rw [hrole_eq r hr]
      cases hpr : (prev r).role with
      | free => exact absurd hpr hne
      | center => rfl
      | child _ => rfl
      | grandchild _ => rfl
    have hq_becomes_center : ∀ r q u' v' lay, F.parent r = none → F.parent q = none →
        (prev r).role = MergeRole.free → (initSt r).color = k →
        (initSt r).target = some (uid q, u', v', lay) →
        ((prev q).role = MergeRole.free ∨ (prev q).role = MergeRole.center) →
        ((dltStarStageProtocol L k).run G prev (superRoundClock L) q).role =
          MergeRole.center := by
      intro r q u' v' lay hr hq hrf hrc ht hqr
      rcases hqr with hqf | hqc
      · rw [hrole_eq q hq, hqf]
        have hcol_ne : (initSt q).color ≠ k := fun hqc ↦
          hcol_prop r q u' v' lay hr hq ht (hrc.trans hqc.symm)
        simp only [hcol_ne, ↓reduceIte]
        obtain ⟨u, v, hur, huv, hvr, _, _, hrv, _⟩ := htarget r hr (uid q) u' v' lay ht
        have hqv : F.rootOf v = q := huid hrv
        have hne_rq : F.rootOf u ≠ q := fun heq ↦ hvr (hqv.trans (heq.symm.trans hur))
        have hex : ∃ e ∈ extsOf q, e.2.2.2.2.1 = k ∧ e.2.2.2.2.2.1 = MergeRole.free ∧
            e.2.2.2.2.2.2 = some (uid q) := by
          refine ⟨(uid v, uid u, uid (F.rootOf u), F.layer u,
            infoOf (prev (F.rootOf u))), ?_, ?_⟩
          · exact (hsup.1 q hq _).2 ⟨v, u, hqv, huv.symm, hne_rq, rfl⟩
          · simp [hur, infoOf, (hmeta r).2.2, (hmeta r).2.1, hrc, hrf, ht]
        simp [hex]
      · rw [hkeep_nonfree q hq (by rw [hqc]; decide), hqc]
    refine ⟨fun v ↦ ?_, fun r hr q' ↦ ?_, fun r hr q' hch ↦ ?_, fun q hq hc ↦ ?_,
      fun r q u' v' lay hr hq ht hlt hrf ↦ ?_, ?_⟩
    · rw [hrun_eq v]
      unfold dltStarStageProtocol
      rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run]
      exact hmeta v
    · rw [hrun_eq r, hrole_eq r hr]
      cases hpr : (prev r).role with
      | free =>
        split_ifs
        · cases (initSt r).target with
          | none => simp
          | some t =>
            cases hlk : (lookupNeighborInfo (0, MergeRole.free, none) t.1 (extsOf r)).2.1 <;>
              simp [hlk]
        · simp
        · simp
      | center => simp
      | child _ => simp
      | grandchild x => exact absurd hpr (hno_gc r hr x)
    · rw [hrun_eq r, hrole_eq r hr] at hch
      cases hpr : (prev r).role with
      | free =>
        rw [hpr] at hch
        by_cases hrc : (initSt r).color = k
        · simp only [hrc, ↓reduceIte] at hch
          cases hrt : (initSt r).target with
          | none => simp [hrt] at hch
          | some t =>
            rcases t with ⟨r', u', v', lay⟩
            simp only [hrt] at hch
            obtain ⟨u, v, _, _, _, _, _, hrv, _⟩ := htarget r hr r' u' v' lay hrt
            set q := F.rootOf v
            have hq : F.parent q = none := F.parent_rootOf v
            rw [← hrv] at hrt hch
            rw [hlookup_role r q u' v' lay hr hq hrt] at hch
            cases hqr : (prev q).role with
            | free =>
              rw [hqr] at hch
              have hqeq : uid q = q' := MergeRole.child.inj hch
              refine ⟨q, hq, hqeq, ?_, u', v', lay, by rw [← hrv, hqeq]⟩
              rw [hrun_eq q]
              exact hq_becomes_center r q u' v' lay hr hq hpr hrc hrt (Or.inl hqr)
            | center =>
              rw [hqr] at hch
              have hqeq : uid q = q' := MergeRole.child.inj hch
              refine ⟨q, hq, hqeq, ?_, u', v', lay, by rw [← hrv, hqeq]⟩
              rw [hrun_eq q]
              exact hq_becomes_center r q u' v' lay hr hq hpr hrc hrt (Or.inr hqr)
            | child _ => rw [hqr] at hch; cases hch
            | grandchild _ => rw [hqr] at hch; cases hch
        · simp only [hrc, ↓reduceIte] at hch
          split_ifs at hch
      | center => rw [hpr] at hch; cases hch
      | child p' =>
        rw [hpr] at hch
        have hp' : p' = q' := MergeRole.child.inj hch
        subst hp'
        obtain ⟨q, hq, hqu, hqc, u', v', lay, hrt⟩ := hchild_c r hr p' hpr
        refine ⟨q, hq, hqu, ?_, u', v', lay, hrt⟩
        rw [hrun_eq q, hkeep_nonfree q hq (by rw [hqc]; simp), hqc]
      | grandchild x => exact absurd hpr (hno_gc r hr x)
    · rw [hrun_eq q, hrole_eq q hq] at hc
      cases hpq : (prev q).role with
      | free =>
        rw [hpq] at hc
        by_cases hqc : (initSt q).color = k
        · simp only [hqc, ↓reduceIte] at hc
          cases hqt : (initSt q).target with
          | none => simp [hqt] at hc
          | some t =>
            simp only [hqt] at hc
            cases hlk : (lookupNeighborInfo (0, MergeRole.free, none) t.1 (extsOf q)).2.1 <;>
              simp [hlk] at hc
        · simp only [hqc, ↓reduceIte] at hc
          by_cases hex : ∃ e ∈ extsOf q, e.2.2.2.2.1 = k ∧
              e.2.2.2.2.2.1 = MergeRole.free ∧ e.2.2.2.2.2.2 = some (uid q)
          · obtain ⟨e, he, hcol_e, hrole_e, htar_e⟩ := hex
            obtain ⟨u, v, _, _, _, rfl⟩ := (hsup.1 q hq e).1 he
            set r := F.rootOf v
            have hr : F.parent r = none := F.parent_rootOf v
            dsimp only [infoOf] at hcol_e hrole_e htar_e
            rw [(hmeta r).2.2] at hcol_e
            rw [(hmeta r).2.1] at htar_e
            cases hrt : (initSt r).target with
            | none => simp [hrt] at htar_e
            | some t =>
              rcases t with ⟨r', u', v', lay⟩
              simp only [hrt, Option.map_some, Option.some.injEq] at htar_e
              subst htar_e
              refine ⟨r, hr, ?_⟩
              rw [hrun_eq r, hrole_eq r hr, hrole_e]
              simp only [hcol_e, ↓reduceIte, hrt, hlookup_role r q u' v' lay hr hq hrt, hpq]
          · simp [hex] at hc
      | center =>
        obtain ⟨r, hr, hrc⟩ := hcenter_ch q hq hpq
        refine ⟨r, hr, ?_⟩
        rw [hrun_eq r, hkeep_nonfree r hr (by rw [hrc]; simp), hrc]
      | child _ => rw [hpq] at hc; cases hc
      | grandchild x => exact absurd hpq (hno_gc q hq x)
    · rw [hrun_eq r, hrole_eq r hr] at hrf
      cases hpr : (prev r).role with
      | free =>
        rw [hpr] at hrf
        by_cases hrc : (initSt r).color = k
        · simp only [hrc, ↓reduceIte, ht, hlookup_role r q u' v' lay hr hq ht] at hrf
          cases hpq : (prev q).role with
          | free => rw [hpq] at hrf; cases hrf
          | center => rw [hpq] at hrf; cases hrf
          | child q' =>
            refine ⟨q', ?_⟩
            rw [hrun_eq q, hkeep_nonfree q hq (by rw [hpq]; simp), hpq]
          | grandchild q' => exact absurd hpq (hno_gc q hq q')
        · have hlt_k : (initSt r).color < k := by omega
          obtain ⟨q', hqc⟩ := hfree_blk r q u' v' lay hr hq ht hlt_k hpr
          refine ⟨q', ?_⟩
          rw [hrun_eq q, hkeep_nonfree q hq (by rw [hqc]; simp), hqc]
      | center => rw [hpr] at hrf; cases hrf
      | child _ => rw [hpr] at hrf; cases hrf
      | grandchild _ => rw [hpr] at hrf; cases hrf
    · have hclk : (k + 1) * superRoundClock L = k * superRoundClock L + superRoundClock L := by
        ring
      rw [hclk]
      have hseq := PackedSleepingProtocol.seq_awakeComplexity_le (dltStarStagesIter L k)
        (k * superRoundClock L) ⟨_, _, dltStarStageProtocol L k⟩ G initSt (superRoundClock L)
      dsimp only at hseq
      have hstep_aw :
          (dltStarStageProtocol L k).awakeComplexity G prev (superRoundClock L) ≤ 5 := by
        unfold dltStarStageProtocol
        rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
          SleepingProtocol.comapInput_awakeComplexity]
        dsimp only [Function.comp_def]
        rw [hcomp_in]
        exact hsup.2
      exact (hseq.trans (Nat.add_le_add haw hstep_aw)).trans (le_of_eq (by ring))

/-! ### Pure Path-Reversal and Re-Layering of an Attaching Sub-DLT -/

/-- Look up the parent UID of `x` in a gathered `Finset (ℕ × Option ℕ)` parent table. -/
noncomputable def lookupTreeParent (m : Finset (ℕ × Option ℕ)) (x : ℕ) : Option ℕ :=
  pickFromMultiset none (m.val.filterMap fun p ↦ if p.1 = x then some p.2 else none)

/-- Exact specification of `lookupTreeParent` on a gathered sub-DLT parent table. -/
theorem lookupTreeParent_eq {V : Type*} {G : SimpleGraph V}
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    {r : V} {m : Finset (ℕ × Option ℕ)}
    (hm : ∀ p : ℕ × Option ℕ, p ∈ m ↔
      ∃ w : V, F.rootOf w = r ∧ p = (uid w, (F.parent w).map uid))
    {w : V} (hw : F.rootOf w = r) :
    lookupTreeParent m (uid w) = (F.parent w).map uid := by
  unfold lookupTreeParent
  apply pickFromMultiset_eq
  · rw [Multiset.mem_filterMap]
    exact ⟨(uid w, (F.parent w).map uid), (hm _).2 ⟨w, hw, rfl⟩, by simp⟩
  · intro a ha
    rw [Multiset.mem_filterMap] at ha
    obtain ⟨p, hpm, hp_if⟩ := ha
    obtain ⟨w', _, rfl⟩ := (hm p).1 hpm
    by_cases hww' : uid w' = uid w
    · simp only [hww', ↓reduceIte, Option.some.injEq] at hp_if
      rw [← hp_if, huid hww']
    · simp [hww'] at hp_if

/-- Ancestor UID list walking up `parFn` from `x` for up to `fuel` steps. -/
def ancUIDList (parFn : ℕ → Option ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    match parFn x with
    | none => [x]
    | some p => x :: ancUIDList parFn k p

private theorem ancUIDList_eq_ofFn {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid : V → ℕ) (parFn : ℕ → Option ℕ) :
    ∀ {r : V}, (∀ w, F.rootOf w = r → parFn (uid w) = (F.parent w).map uid) →
      ∀ (k : ℕ) (u : V), F.rootOf u = r → F.layer u ≤ k →
        ancUIDList parFn k (uid u) =
          List.ofFn fun j : Fin (F.layer u + 1) ↦ uid (F.anc j.val u) := by
  intro r hparFn k
  induction k with
  | zero =>
    intro u hur hlu
    have hl0 : F.layer u = 0 := by omega
    apply List.ext_getElem
    · simp [ancUIDList, hl0]
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp [ancUIDList] at hi1; omega
      subst hi0
      simp [ancUIDList, F.anc_zero]
  | succ k ih =>
    intro u hur hlu
    rw [ancUIDList, hparFn u hur]
    cases hp : F.parent u with
    | none =>
      have hl0 : F.layer u = 0 := F.layer_root u hp
      apply List.ext_getElem
      · simp [hl0]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp [F.anc_zero]
    | some p =>
      have hlp : F.layer u = F.layer p + 1 := F.layer_parent u p hp
      have hpr : F.rootOf p = r := (F.rootOf_eq_of_parent hp).symm.trans hur
      simp only [Option.map_some]
      rw [ih p hpr (by omega)]
      apply List.ext_getElem
      · simp [hlp]
      · intro i hi1 hi2
        cases i with
        | zero => simp [F.anc_zero]
        | succ i =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, F.anc_succ_some hp]

/-- Compute the new layer of `x` after reversing `path` and attaching `path[0]` at `baseLayer`. -/
def rerootLayerAux (parFn : ℕ → Option ℕ) (path : List ℕ) (baseLayer : ℕ) :
    ℕ → ℕ → ℕ
  | 0, x => baseLayer + path.idxOf x
  | k + 1, x =>
    if x ∈ path then baseLayer + path.idxOf x
    else
      match parFn x with
      | none => baseLayer + path.idxOf x
      | some p => rerootLayerAux parFn path baseLayer k p + 1

/-- Compute the new `(parentUID, layer)` of vertex `x` inside a sub-DLT re-rooted at `uAttach`
with external parent `vAttach` and base layer `baseLayer`. -/
noncomputable def rerootNode (m : Finset (ℕ × Option ℕ)) (L uAttach vAttach baseLayer x : ℕ) :
    Option ℕ × ℕ :=
  let parFn := lookupTreeParent m
  let path := ancUIDList parFn L uAttach
  let newPar :=
    if x = uAttach then some vAttach
    else if x ∈ path then
      match path[path.idxOf x - 1]? with
      | some prev => some prev
      | none => some vAttach
    else parFn x
  (newPar, rerootLayerAux parFn path baseLayer L x)

private theorem rerootLayerAux_eq_of_ge {V : Type*} {G : SimpleGraph V} (F : DLTForest G)
    (uid : V → ℕ) (parFn : ℕ → Option ℕ) (path : List ℕ) (baseLayer : ℕ) {r : V}
    (hparFn : ∀ w, F.rootOf w = r → parFn (uid w) = (F.parent w).map uid)
    (hr_in : uid r ∈ path) :
    ∀ (k₁ k₂ : ℕ) (w : V), F.rootOf w = r → F.layer w ≤ k₁ → F.layer w ≤ k₂ →
      rerootLayerAux parFn path baseLayer k₁ (uid w) =
        rerootLayerAux parFn path baseLayer k₂ (uid w) := by
  intro k₁ k₂ w hwr hk₁ hk₂
  induction hlw : F.layer w generalizing w k₁ k₂ with
  | zero =>
    have hroot : F.parent w = none := F.parent_eq_none_of_layer_zero hlw
    have hwr_eq : w = r := (F.rootOf_of_root hroot).symm.trans hwr
    subst hwr_eq
    cases k₁ <;> cases k₂ <;> simp [rerootLayerAux, hr_in]
  | succ d ih =>
    cases k₁ with
    | zero => omega
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        simp only [rerootLayerAux]
        by_cases hin : uid w ∈ path
        · simp [hin]
        · simp only [hin, ↓reduceIte, hparFn w hwr]
          cases hp : F.parent w with
          | none => have := F.layer_root w hp; omega
          | some p =>
            have hlp : F.layer p = d := by have := F.layer_parent w p hp; omega
            have hpr : F.rootOf p = r := (F.rootOf_eq_of_parent hp).symm.trans hwr
            simp only [Option.map_some]
            exact congrArg (· + 1) (ih k₁ k₂ p hpr (by omega) (by omega) hlp)

/-- Re-rooting specification for a single attaching sub-DLT `T_r`: given attachment edge
`(uAttach ∈ T_r, vAttach ∉ T_r)` and `baseLayer`, `rerootNode` yields exact parent pointers
(every vertex in `T_r` gets a valid neighbor parent, with `uAttach` pointing to `vAttach` and all
other vertices pointing inside `T_r`) and exact layers satisfying `layer' w = layer' p + 1` along
every edge inside `T_r` and `layer' uAttach = baseLayer`. -/
theorem rerootNode_spec {V : Type*} {G : SimpleGraph V}
    (F : DLTForest G) {uid : V → ℕ} (huid : Function.Injective uid)
    {L : ℕ} (hL : ∀ v, F.layer v < L)
    {r u₀ vAttach : V} (hr : F.parent r = none) (hu₀ : F.rootOf u₀ = r)
    (baseLayer : ℕ)
    {m : Finset (ℕ × Option ℕ)}
    (hm : ∀ p : ℕ × Option ℕ, p ∈ m ↔
      ∃ w : V, F.rootOf w = r ∧ p = (uid w, (F.parent w).map uid)) :
    ∀ w : V, F.rootOf w = r →
      (w = u₀ →
        rerootNode m L (uid u₀) (uid vAttach) baseLayer (uid w) =
          (some (uid vAttach), baseLayer)) ∧
      (w ≠ u₀ →
        ∃ p : V, F.rootOf p = r ∧ G.Adj w p ∧
          (rerootNode m L (uid u₀) (uid vAttach) baseLayer (uid w)).1 = some (uid p) ∧
          (rerootNode m L (uid u₀) (uid vAttach) baseLayer (uid w)).2 =
            (rerootNode m L (uid u₀) (uid vAttach) baseLayer (uid p)).2 + 1) := by
  let parFn := lookupTreeParent m
  have hparFn : ∀ w, F.rootOf w = r → parFn (uid w) = (F.parent w).map uid :=
    fun w hw ↦ lookupTreeParent_eq F huid hm hw
  set path := ancUIDList parFn L (uid u₀)
  have hpath_eq : path = List.ofFn fun j : Fin (F.layer u₀ + 1) ↦ uid (F.anc j.val u₀) :=
    ancUIDList_eq_ofFn F uid parFn hparFn L u₀ hu₀ (Nat.le_of_lt (hL u₀))
  have hpath_nodup : path.Nodup := by
    rw [hpath_eq, List.nodup_ofFn]
    intro i j hij
    have heq := huid hij
    have hi := F.layer_anc i.val u₀ (Nat.le_of_lt_succ i.isLt)
    have hj := F.layer_anc j.val u₀ (Nat.le_of_lt_succ j.isLt)
    have : F.layer u₀ - i.val = F.layer u₀ - j.val := by rw [← hi, ← hj, heq]
    exact Fin.ext (by omega)
  have hr_in : uid r ∈ path := by
    rw [hpath_eq, List.mem_ofFn]
    exact ⟨⟨F.layer u₀, Nat.lt_succ_self _⟩, by rw [← hu₀, F.anc_layer_eq_rootOf]⟩
  have hidx_anc : ∀ j : Fin (F.layer u₀ + 1),
      path.idxOf (uid (F.anc j.val u₀)) = j.val := fun j ↦ by
    have hget : path[j.val]'(by rw [hpath_eq, List.length_ofFn]; exact j.isLt) =
        uid (F.anc j.val u₀) := by
      simp only [hpath_eq, List.getElem_ofFn]
    have hidx := List.Nodup.idxOf_getElem hpath_nodup j.val
      (by rw [hpath_eq, List.length_ofFn]; exact j.isLt)
    simpa [hget] using hidx
  have hmem_path_iff : ∀ w : V, uid w ∈ path ↔
      ∃ j : Fin (F.layer u₀ + 1), w = F.anc j.val u₀ := fun w ↦ by
    rw [hpath_eq, List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, (huid hj).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  have hroot_anc : ∀ j : Fin (F.layer u₀ + 1), F.rootOf (F.anc j.val u₀) = r := fun j ↦
    (F.rootOf_anc j.val u₀).trans hu₀
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hL u₀)
  intro w hwr
  refine ⟨?_, ?_⟩
  · intro hwu
    rw [hwu]
    unfold rerootNode
    have hu₀_in : uid u₀ ∈ path :=
      (hmem_path_iff u₀).2 ⟨⟨0, Nat.succ_pos _⟩, (F.anc_zero u₀).symm⟩
    have hu₀_idx : path.idxOf (uid u₀) = 0 := by
      have := hidx_anc ⟨0, Nat.succ_pos _⟩
      rwa [F.anc_zero] at this
    change (if uid u₀ = uid u₀ then some (uid vAttach) else _,
      rerootLayerAux parFn path baseLayer L (uid u₀)) = _
    simp only [↓reduceIte]
    refine Prod.ext rfl ?_
    cases hL_eq : L with
    | zero => omega
    | succ L' => simp [rerootLayerAux, hu₀_in, hu₀_idx]
  · intro hne
    by_cases hin : uid w ∈ path
    · obtain ⟨j, rfl⟩ := (hmem_path_iff w).1 hin
      have hj_pos : 0 < j.val := by
        by_contra h0
        have hj0 : j.val = 0 := by omega
        exact hne (by rw [hj0, F.anc_zero])
      let jPrev : Fin (F.layer u₀ + 1) := ⟨j.val - 1, by omega⟩
      let p := F.anc jPrev.val u₀
      have hpar_p : F.parent p = some (F.anc j.val u₀) := by
        have hlt_l : jPrev.val < F.layer u₀ := by dsimp only [jPrev]; omega
        have hlay_p : F.layer p = F.layer u₀ - jPrev.val := F.layer_anc jPrev.val u₀ (by omega)
        have hanc_succ : F.anc j.val u₀ = F.anc 1 p := by
          have : j.val = 1 + jPrev.val := by dsimp only [jPrev]; omega
          rw [this, F.anc_add]
        cases hpp : F.parent p with
        | none => have := F.layer_root p hpp; omega
        | some q =>
          rw [F.anc_succ_some hpp, F.anc_zero] at hanc_succ
          rw [hanc_succ]
      refine ⟨p, hroot_anc jPrev, (F.parent_adj p _ hpar_p).symm, ?_, ?_⟩
      · unfold rerootNode
        change (if uid (F.anc j.val u₀) = uid u₀ then some (uid vAttach)
          else if uid (F.anc j.val u₀) ∈ path then
            match path[path.idxOf (uid (F.anc j.val u₀)) - 1]? with
            | some prev => some prev
            | none => some (uid vAttach)
          else parFn (uid (F.anc j.val u₀))) = some (uid p)
        have hne_uid : uid (F.anc j.val u₀) ≠ uid u₀ := fun h ↦ hne (huid h)
        have hidx_j : path.idxOf (uid (F.anc j.val u₀)) = j.val := hidx_anc j
        have hget : path[j.val - 1]? = some (uid p) := by
          rw [List.getElem?_eq_getElem (by rw [hpath_eq, List.length_ofFn]; omega)]
          simp only [hpath_eq, List.getElem_ofFn]
          rfl
        simp only [hne_uid, ↓reduceIte, hin, hidx_j, hget]
      · unfold rerootNode
        change rerootLayerAux parFn path baseLayer L (uid (F.anc j.val u₀)) =
          rerootLayerAux parFn path baseLayer L (uid p) + 1
        have hp_in : uid p ∈ path := (hmem_path_iff p).2 ⟨jPrev, rfl⟩
        have hidx_j := hidx_anc j
        have hidx_p : path.idxOf (uid p) = jPrev.val := hidx_anc jPrev
        cases hL_eq : L with
        | zero => omega
        | succ L' =>
          simp only [rerootLayerAux, hin, hp_in, ↓reduceIte]
          rw [hidx_j, hidx_p]
          dsimp only [jPrev]
          omega
    · cases hp : F.parent w with
      | none =>
        have hwr_eq : w = r := (F.rootOf_of_root hp).symm.trans hwr
        subst hwr_eq
        exact absurd hr_in hin
      | some p =>
        have hpr : F.rootOf p = r := (F.rootOf_eq_of_parent hp).symm.trans hwr
        refine ⟨p, hpr, F.parent_adj w p hp, ?_, ?_⟩
        · unfold rerootNode
          have hne_uid : uid w ≠ uid u₀ := fun h ↦ hne (huid h)
          change (if uid w = uid u₀ then _ else if uid w ∈ path then _ else parFn (uid w)) = _
          simp only [hne_uid, hin, ↓reduceIte, hparFn w hwr, hp, Option.map_some]
        · unfold rerootNode
          change rerootLayerAux parFn path baseLayer L (uid w) =
            rerootLayerAux parFn path baseLayer L (uid p) + 1
          have hLw : F.layer w < L := hL w
          have hlp : F.layer w = F.layer p + 1 := F.layer_parent w p hp
          cases hL_eq : L with
          | zero => omega
          | succ L' =>
            conv_lhs =>
              simp only [rerootLayerAux, hin, ↓reduceIte, hparFn w hwr, hp, Option.map_some]
            exact congrArg (· + 1)
              (rerootLayerAux_eq_of_ge F uid parFn path baseLayer hparFn hr_in
                L' (L' + 1) p hpr (by omega) (by omega))

end Papers.arxiv_2112_05344
