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

public import Papers.arxiv_2112_05344.DLTSuperRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed Re-Rooting and One Complete DLT Merging Phase

Completes one full DLT merging phase (`arXiv:2112.05344`, Section 6, `main.tex:299–306`,
after [BM21]) unconditionally under standard Lean axioms on top of `DLTSuperRound`:

1. **Two-pass distributed re-rooting (`dltRerootPassProtocol`)**: first `child` sub-DLTs attach to
   `center` sub-DLTs (Pass 1), and then `grandchild` sub-DLTs refresh neighbor layers and attach to
   the re-layered `child` sub-DLTs (Pass 2), each in `2 * L + 2` clock rounds and `≤ 5` awake
   rounds.
2. **Complete single DLT merging phase (`dltMergePhaseProtocol`)**: composes target selection,
   `Nat.logStar M` Cole–Vishkin super-rounds, `6` color-staged star-merging super-rounds plus
   local cleanup, and both re-rooting passes.

## Main definitions

* `Papers.arxiv_2112_05344.RerootBroadcast`: root-to-subtree re-rooting broadcast payload.
* `Papers.arxiv_2112_05344.dltRerootPassProtocol`: one distributed path-reversal pass.
* `Papers.arxiv_2112_05344.dltMergePhaseProtocol`: one complete DLT merging phase halving the
  sub-DLT count on any connected graph with `≥ 2` sub-DLTs.

## Main results

* `Papers.arxiv_2112_05344.dltMergePhaseProtocol_spec`: produces a valid `DLTForest G` `F'`
  with `F'.roots ⊆ F.roots`, `F'.numTrees ≤ F.numTrees`, and `2 * F'.numTrees ≤ F.numTrees`
  whenever `G` is connected and `2 ≤ F.numTrees`, in `≤ 5 * Nat.logStar M + 45` awake rounds and
  `(2 * L + 2) * (Nat.logStar M + 9)` clock rounds.
-/

public section

namespace Papers.arxiv_2112_05344

open Cslib.Distributed.OrientedCycle

/-! ### Two-Pass Distributed Re-Rooting Protocol (`child` pass + `grandchild` pass) -/

/-- Broadcast payload for one re-rooting pass: `none` means keep current `(parentUID, layer)`,
while `some (treeMap, uAttachUID, vAttachUID, baseLayer)` instructs every vertex in the sub-DLT to
apply `rerootNode`. -/
abbrev RerootBroadcast := Option (Finset (ℕ × Option ℕ) × ℕ × ℕ × ℕ)

/-- Single re-rooting pass (`child` or `grandchild`):
1. Executes 1 global round where every vertex broadcasts `(uid, currentLayer)` so attachment
   vertices learn the updated layer of their target neighbor (used in Pass 2 for `grandchild`
   sub-DLTs after `child` sub-DLTs changed layers).
2. Gathers `(uid w, parentUID w)` (plus refreshed neighbor layers) to each sub-DLT root
   (`dltGatherProtocol`, `L + 1` clock, `≤ 2` awake).
3. Broadcasts `RerootBroadcast` down each sub-DLT (`dltBroadcastProtocol`, `L` clock,
   `≤ 2` awake), and each vertex locally applies `rerootNode` if instructed. -/
noncomputable def dltRerootPassProtocol (L : ℕ) (isGrandchildPass : Bool) :
    SleepingProtocol MergePhaseState
      (((MergePhaseState × (ℕ × ℕ × Finset (ℕ × ℕ))) ×
          ((MergePhaseState × Finset (ℕ × ℕ)) ×
            (ℕ × Option ℕ × ℕ × Finset (ℕ × Option ℕ × Option (ℕ × ℕ))))) ×
        (((MergePhaseState × Finset (ℕ × ℕ)) ×
            Finset (ℕ × Option ℕ × Option (ℕ × ℕ))) ×
          (ℕ × Option ℕ × ℕ × RerootBroadcast)))
      (((ℕ × ℕ) ⊕ (Option ℕ × Finset (ℕ × Option ℕ × Option (ℕ × ℕ)))) ⊕
        (ℕ × RerootBroadcast))
      MergePhaseState :=
  let nbLayerProt :
      SleepingProtocol (ℕ × ℕ) (ℕ × ℕ × Finset (ℕ × ℕ)) (ℕ × ℕ) (Finset (ℕ × ℕ)) :=
    { init := fun p ↦ (p.1, p.2, ∅)
      isAwake := fun r _ ↦ r == 0
      send := fun _ s ↦ (s.1, s.2.1)
      recv := fun _ s ms ↦ (s.1, s.2.1, ms.toFinset)
      output := fun s ↦ s.2.2 }
  let step1 := (nbLayerProt.comapInput fun st : MergePhaseState ↦
    (st.node.uid, st.node.layer)).keepInput
  -- Step 2 (`L + 1` clock, `≤ 2` awake): gather tree entries `(uid, par, none)` + neighbor layers.
  let step2 := ((dltGatherProtocol (ℕ × Option ℕ × Option (ℕ × ℕ)) L).comapInput
    fun q : MergePhaseState × Finset (ℕ × ℕ) ↦
      let st := q.1
      let nbs := q.2
      let localSet : Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) :=
        insert (st.node.uid, st.node.parentUID, none)
          (nbs.image fun p ↦ (st.node.uid, none, some p))
      (st.node.uid, st.node.parentUID, st.node.layer, localSet)).keepInput
  -- Step 3 (`L` clock, `≤ 2` awake): root builds `RerootBroadcast` and broadcasts down sub-DLT.
  let buildBroadcast :
      (MergePhaseState × Finset (ℕ × ℕ)) ×
        Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) → RerootBroadcast := fun p ↦
    let st := p.1.1
    let gathered := p.2
    let activeRole :=
      match isGrandchildPass, st.role with
      | false, MergeRole.child _ => true
      | true, MergeRole.grandchild _ => true
      | _, _ => false
    if activeRole then
      match st.target with
      | none => none
      | some (_, u', v', oldLay) =>
        let treeMap : Finset (ℕ × Option ℕ) :=
          (gathered.filter fun x ↦ x.2.2.isNone).image fun x ↦ (x.1, x.2.1)
        let newLay :=
          if isGrandchildPass then
            pickFromMultiset oldLay (gathered.val.filterMap fun x ↦
              if x.1 = u' then
                match x.2.2 with
                | some (nbId, nbLay) => if nbId = v' then some nbLay else none
                | none => none
              else none)
          else oldLay
        some (treeMap, u', v', newLay + 1)
    else none
  let step3 := ((dltBroadcastProtocol RerootBroadcast).comapInput
    fun p : (MergePhaseState × Finset (ℕ × ℕ)) ×
        Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) ↦
      (p.1.1.node.uid, p.1.1.node.parentUID, p.1.1.node.layer,
        buildBroadcast p)).keepInput.mapOutput
    fun q ↦
      let st := q.1.1.1
      match q.2 with
      | none => st
      | some (treeMap, u', v', baseLayer) =>
        let res := rerootNode treeMap L u' v' baseLayer st.node.uid
        { st with node := { st.node with parentUID := res.1, layer := res.2 } }
  (step1.seq 1 step2).seq (1 + (L + 1)) step3

/-- Clock-round budget of one re-rooting pass (`1 + (L + 1) + L = 2 * L + 2`). -/
abbrev rerootPassClock (L : ℕ) : ℕ := 1 + (L + 1) + L

/-- Specification of one re-rooting pass (`dltRerootPassProtocol L isGC`):
- Every vertex in a non-participating sub-DLT keeps its exact `MergePhaseState`.
- Every vertex in a participating sub-DLT (`child` when `isGC = false`, `grandchild` when
  `isGC = true`) updates `(parentUID, layer)` via `rerootNode` using the current layer of `v_q`
  (original `F.layer v_q` when `isGC = false`, refreshed `(curSt v_q).node.layer` when
  `isGC = true`).
- Worst-case awake complexity is `≤ 5`. -/
private theorem dltRerootPassProtocol_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (F_comm : DLTForest G)
    {uid : V → ℕ} (huid : Function.Injective uid)
    {L : ℕ} (hL : ∀ v, F_comm.layer v < L) (isGC : Bool)
    (curSt : V → MergePhaseState)
    (huid_eq : ∀ v, (curSt v).node.uid = uid v)
    (hpar_eq : ∀ v, (curSt v).node.parentUID = (F_comm.parent v).map uid)
    (hlay_eq : ∀ v, (curSt v).node.layer = F_comm.layer v) :
    let out := (dltRerootPassProtocol L isGC).run G curSt (rerootPassClock L)
    (∀ v, (out v).node.uid = uid v ∧ (out v).node.rootTag = (curSt v).node.rootTag ∧
      (out v).target = (curSt v).target ∧ (out v).color = (curSt v).color ∧
      (out v).role = (curSt v).role) ∧
    (∀ v,
      let r := F_comm.rootOf v
      let active :=
        match isGC, (curSt r).role with
        | false, MergeRole.child _ => true
        | true, MergeRole.grandchild _ => true
        | _, _ => false
      (active = false → out v = curSt v) ∧
      (active = true → ∀ r' u' v' lay, (curSt r).target = some (r', u', v', lay) →
        ∀ u v_att : V, F_comm.rootOf u = r → G.Adj u v_att → uid u = u' → uid v_att = v' →
          let base := (if isGC then (curSt v_att).node.layer else lay) + 1
          (v = u → (out v).node.parentUID = some (uid v_att) ∧ (out v).node.layer = base) ∧
          (v ≠ u → ∃ p : V, F_comm.rootOf p = r ∧ G.Adj v p ∧
            (out v).node.parentUID = some (uid p) ∧
            (out v).node.layer = (out p).node.layer + 1))) ∧
    (dltRerootPassProtocol L isGC).awakeComplexity G curSt (rerootPassClock L) ≤ 5 := by
  classical
  let nbLayerProt :
      SleepingProtocol (ℕ × ℕ) (ℕ × ℕ × Finset (ℕ × ℕ)) (ℕ × ℕ) (Finset (ℕ × ℕ)) :=
    { init := fun p ↦ (p.1, p.2, ∅)
      isAwake := fun r _ ↦ r == 0
      send := fun _ s ↦ (s.1, s.2.1)
      recv := fun _ s ms ↦ (s.1, s.2.1, ms.toFinset)
      output := fun s ↦ s.2.2 }
  let step1 := (nbLayerProt.comapInput fun st : MergePhaseState ↦
    (st.node.uid, st.node.layer)).keepInput
  let step2 := ((dltGatherProtocol (ℕ × Option ℕ × Option (ℕ × ℕ)) L).comapInput
    fun q : MergePhaseState × Finset (ℕ × ℕ) ↦
      let st := q.1
      let nbs := q.2
      let localSet : Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) :=
        insert (st.node.uid, st.node.parentUID, none)
          (nbs.image fun p ↦ (st.node.uid, none, some p))
      (st.node.uid, st.node.parentUID, st.node.layer, localSet)).keepInput
  let nbsOf : V → Finset (ℕ × ℕ) := fun w ↦
    nbLayerProt.run G (fun z ↦ (uid z, (curSt z).node.layer)) 1 w
  have hnbs_mem : ∀ (u : V) (p : ℕ × ℕ), p ∈ nbsOf u ↔
      ∃ v : V, G.Adj u v ∧ p = (uid v, (curSt v).node.layer) := fun u p ↦ by
    unfold nbsOf nbLayerProt
    rw [SleepingProtocol.run_eq_output_state, SleepingProtocol.state_succ]
    change p ∈ (((G.neighborFinset u).filter fun _ ↦ true).val.map
      fun v ↦ (uid v, (curSt v).node.layer)).toFinset ↔ _
    have hfilt : (G.neighborFinset u).filter (fun _ ↦ true) = G.neighborFinset u := by
      ext w; simp
    rw [hfilt, Multiset.mem_toFinset, Multiset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, (G.mem_neighborFinset u v).1 hv, rfl⟩
    · rintro ⟨v, hadj, rfl⟩; exact ⟨v, (G.mem_neighborFinset u v).2 hadj, rfl⟩
  have h1_run : step1.run G curSt 1 = fun w ↦ (curSt w, nbsOf w) := by
    funext w
    simp only [step1, SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    refine Prod.ext rfl ?_
    change nbLayerProt.run G (fun z ↦ ((curSt z).node.uid, (curSt z).node.layer)) 1 w = nbsOf w
    simp_rw [huid_eq]
    rfl
  have h1_aw : step1.awakeComplexity G curSt 1 ≤ 1 := by
    simp only [step1, SleepingProtocol.keepInput_awakeComplexity,
      SleepingProtocol.comapInput_awakeComplexity]
    exact nbLayerProt.awakeComplexity_le_clock G _ 1
  let localSetOf : V → Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) := fun w ↦
    insert (uid w, (F_comm.parent w).map uid, none)
      ((nbsOf w).image fun p ↦ (uid w, none, some p))
  have hgat := dltGatherProtocol_spec G F_comm huid localSetOf hL
  let gatheredOf : V → Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) :=
    (dltGatherProtocol (ℕ × Option ℕ × Option (ℕ × ℕ)) L).run G
      (fun w ↦ (uid w, (F_comm.parent w).map uid, F_comm.layer w, localSetOf w)) (L + 1)
  have h2_run : (step1.seq 1 step2).run G curSt (1 + (L + 1)) =
      fun w ↦ ((curSt w, nbsOf w), gatheredOf w) := by
    funext w
    rw [SleepingProtocol.seq_run, h1_run]
    simp only [step2, SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    refine Prod.ext rfl ?_
    have hfn : (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
        insert ((curSt z).node.uid, (curSt z).node.parentUID, none)
          ((nbsOf z).image fun p ↦ ((curSt z).node.uid, none, some p)))) =
        fun z ↦ (uid z, (F_comm.parent z).map uid, F_comm.layer z, localSetOf z) := by
      funext z; simp [huid_eq z, hpar_eq z, hlay_eq z, localSetOf]
    exact congrFun (congrArg (fun f ↦ (dltGatherProtocol _ L).run G f (L + 1)) hfn) w
  have h2_aw : (step1.seq 1 step2).awakeComplexity G curSt (1 + (L + 1)) ≤ 3 := by
    have hseq := SleepingProtocol.seq_awakeComplexity_le step1 1 step2 G curSt (L + 1)
    rw [h1_run] at hseq
    have hstep2_aw : step2.awakeComplexity G (fun w ↦ (curSt w, nbsOf w)) (L + 1) ≤ 2 := by
      simp only [step2, SleepingProtocol.keepInput_awakeComplexity,
        SleepingProtocol.comapInput_awakeComplexity]
      dsimp only [Function.comp_def]
      have hfn : (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
          insert ((curSt z).node.uid, (curSt z).node.parentUID, none)
            ((nbsOf z).image fun p ↦ ((curSt z).node.uid, none, some p)))) =
          fun z ↦ (uid z, (F_comm.parent z).map uid, F_comm.layer z, localSetOf z) := by
        funext z; simp [huid_eq z, hpar_eq z, hlay_eq z, localSetOf]
      rw [hfn]
      exact hgat.2
    exact hseq.trans (by omega)
  let buildBroadcast :
      (MergePhaseState × Finset (ℕ × ℕ)) ×
        Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) → RerootBroadcast := fun p ↦
    let st := p.1.1
    let gathered := p.2
    let activeRole :=
      match isGC, st.role with
      | false, MergeRole.child _ => true
      | true, MergeRole.grandchild _ => true
      | _, _ => false
    if activeRole then
      match st.target with
      | none => none
      | some (_, u', v', oldLay) =>
        let treeMap : Finset (ℕ × Option ℕ) :=
          (gathered.filter fun x ↦ x.2.2.isNone).image fun x ↦ (x.1, x.2.1)
        let newLay :=
          if isGC then
            pickFromMultiset oldLay (gathered.val.filterMap fun x ↦
              if x.1 = u' then
                match x.2.2 with
                | some (nbId, nbLay) => if nbId = v' then some nbLay else none
                | none => none
              else none)
          else oldLay
        some (treeMap, u', v', newLay + 1)
    else none
  let bcastPayload : V → RerootBroadcast := fun w ↦
    buildBroadcast ((curSt w, nbsOf w), gatheredOf w)
  have hbc := dltBroadcastProtocol_spec G F_comm huid bcastPayload hL
  have hfull_run : ∀ v, (dltRerootPassProtocol L isGC).run G curSt (rerootPassClock L) v =
      match bcastPayload (F_comm.rootOf v) with
      | none => curSt v
      | some (treeMap, u', v', baseLayer) =>
        let res := rerootNode treeMap L u' v' baseLayer (uid v)
        { curSt v with node := { (curSt v).node with parentUID := res.1, layer := res.2 } } := by
    intro v
    unfold dltRerootPassProtocol rerootPassClock
    rw [SleepingProtocol.seq_run, h2_run, SleepingProtocol.mapOutput_run,
      SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run]
    dsimp only [Function.comp_def]
    have hfn : (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
        bcastPayload z)) =
        fun z ↦ (uid z, (F_comm.parent z).map uid, F_comm.layer z, bcastPayload z) := by
      funext z; simp [huid_eq z, hpar_eq z, hlay_eq z]
    have hbc_v : (dltBroadcastProtocol RerootBroadcast).run G
        (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
          bcastPayload z)) L v = bcastPayload (F_comm.rootOf v) := by
      rw [hfn]; exact hbc.1 v
    change (match (dltBroadcastProtocol RerootBroadcast).run G
        (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
          bcastPayload z)) L v with
      | none => curSt v
      | some (treeMap, u', v', baseLayer) =>
        let res := rerootNode treeMap L u' v' baseLayer (curSt v).node.uid
        { curSt v with node := { (curSt v).node with parentUID := res.1, layer := res.2 } }) = _
    rw [hbc_v]
    cases bcastPayload (F_comm.rootOf v) with
    | none => rfl
    | some p => simp only [huid_eq v]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [hfull_run v]
    cases bcastPayload (F_comm.rootOf v) with
    | none => exact ⟨huid_eq v, rfl, rfl, rfl, rfl⟩
    | some p => exact ⟨huid_eq v, rfl, rfl, rfl, rfl⟩
  · set r := F_comm.rootOf v
    have hr : F_comm.parent r = none := F_comm.parent_rootOf v
    refine ⟨fun hact_false ↦ ?_,
      fun hact_true r' u' v' lay hrt u v_att hur huv hu' hv' ↦ ?_⟩
    · rw [hfull_run v]
      have hnone : bcastPayload r = none := by
        simp only [bcastPayload, buildBroadcast, hact_false, Bool.false_eq_true, ↓reduceIte]
      rw [hnone]
    · let treeMap : Finset (ℕ × Option ℕ) :=
        ((gatheredOf r).filter fun x ↦ x.2.2.isNone).image fun x ↦ (x.1, x.2.1)
      have htreeMap : ∀ p : ℕ × Option ℕ, p ∈ treeMap ↔
          ∃ w : V, F_comm.rootOf w = r ∧ p = (uid w, (F_comm.parent w).map uid) := fun p ↦ by
        simp only [treeMap, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hx_g, hx_none⟩, rfl⟩
          obtain ⟨w, hwr, hx_loc⟩ := (hgat.1 r hr x).1 hx_g
          simp only [localSetOf, Finset.mem_insert, Finset.mem_image] at hx_loc
          rcases hx_loc with rfl | ⟨nb, _, rfl⟩
          · exact ⟨w, hwr, rfl⟩
          · simp at hx_none
        · rintro ⟨w, hwr, rfl⟩
          refine ⟨(uid w, (F_comm.parent w).map uid, none), ⟨?_, rfl⟩, rfl⟩
          exact (hgat.1 r hr _).2 ⟨w, hwr, Finset.mem_insert_self _ _⟩
      have hnewLay : (if isGC then
            pickFromMultiset lay ((gatheredOf r).val.filterMap fun x ↦
              if x.1 = u' then
                match x.2.2 with
                | some (nbId, nbLay) => if nbId = v' then some nbLay else none
                | none => none
              else none)
          else lay) = if isGC then (curSt v_att).node.layer else lay := by
        cases isGC with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          apply pickFromMultiset_eq
          · rw [Multiset.mem_filterMap]
            refine ⟨(uid u, none, some (uid v_att, (curSt v_att).node.layer)),
                ?_, by simp [hu', hv']⟩
            exact (hgat.1 r hr _).2 ⟨u, hur, Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨(uid v_att, (curSt v_att).node.layer),
                (hnbs_mem u _).2 ⟨v_att, huv, rfl⟩, rfl⟩)⟩
          · intro a ha
            rw [Multiset.mem_filterMap] at ha
            obtain ⟨x, hx_g, hx_if⟩ := ha
            have hx_g' : x ∈ gatheredOf r := hx_g
            obtain ⟨w, _, hx_loc⟩ := (hgat.1 r hr x).1 hx_g'
            simp only [localSetOf, Finset.mem_insert, Finset.mem_image] at hx_loc
            rcases hx_loc with rfl | ⟨nb, hnb, rfl⟩
            · dsimp only at hx_if; split_ifs at hx_if
            · obtain ⟨z, _, rfl⟩ := (hnbs_mem w nb).1 hnb
              dsimp only at hx_if
              by_cases hwu : uid w = u'
              · simp only [hwu, ↓reduceIte] at hx_if
                by_cases hzv : uid z = v'
                · simp only [hzv, ↓reduceIte, Option.some.injEq] at hx_if
                  have hz_eq : z = v_att := huid (hzv.trans hv'.symm)
                  rw [← hx_if, hz_eq]
                · simp [hzv] at hx_if
              · simp [hwu] at hx_if
      have hbcast_r : bcastPayload r =
          some (treeMap, u', v', (if isGC then (curSt v_att).node.layer else lay) + 1) := by
        simp only [bcastPayload, buildBroadcast, hact_true, ↓reduceIte, hrt]
        rw [hnewLay]
      have hrr := rerootNode_spec F_comm huid hL hr hur (vAttach := v_att)
        ((if isGC then (curSt v_att).node.layer else lay) + 1) htreeMap v rfl
      refine ⟨fun hvu ↦ ?_, fun hne ↦ ?_⟩
      · rw [hfull_run v, hbcast_r, ← hu', ← hv']
        dsimp only
        rw [hrr.1 hvu]
        exact ⟨rfl, rfl⟩
      · obtain ⟨p, hpr, hadj_vp, hpar_p, hlay_p⟩ := hrr.2 hne
        refine ⟨p, hpr, hadj_vp, ?_, ?_⟩
        · rw [hfull_run v, hbcast_r, ← hu', ← hv']
          exact hpar_p
        · rw [hfull_run v, hfull_run p, hpr, hbcast_r, ← hu', ← hv']
          exact hlay_p
  · unfold dltRerootPassProtocol rerootPassClock
    let step3 := ((dltBroadcastProtocol RerootBroadcast).comapInput
      fun p : (MergePhaseState × Finset (ℕ × ℕ)) ×
          Finset (ℕ × Option ℕ × Option (ℕ × ℕ)) ↦
        (p.1.1.node.uid, p.1.1.node.parentUID, p.1.1.node.layer,
          buildBroadcast p)).keepInput.mapOutput
      fun q ↦
        let st := q.1.1.1
        match q.2 with
        | none => st
        | some (treeMap, u', v', baseLayer) =>
          let res := rerootNode treeMap L u' v' baseLayer st.node.uid
          { st with node := { st.node with parentUID := res.1, layer := res.2 } }
    have hseq := SleepingProtocol.seq_awakeComplexity_le (step1.seq 1 step2) (1 + (L + 1))
      step3 G curSt L
    rw [h2_run] at hseq
    have h3_aw : step3.awakeComplexity G (fun w ↦ ((curSt w, nbsOf w), gatheredOf w)) L ≤ 2 := by
      dsimp only [step3]
      rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
        SleepingProtocol.comapInput_awakeComplexity]
      dsimp only [Function.comp_def]
      have hfn : (fun z ↦ ((curSt z).node.uid, (curSt z).node.parentUID, (curSt z).node.layer,
          bcastPayload z)) =
          fun z ↦ (uid z, (F_comm.parent z).map uid, F_comm.layer z, bcastPayload z) := by
        funext z; simp [huid_eq z, hpar_eq z, hlay_eq z]
      rw [hfn]
      exact hbc.2
    exact hseq.trans (by omega)

/-! ### Complete Single DLT Merging Phase (`dltMergePhaseProtocol`) -/

/-- Clock-round budget of one complete DLT merging phase (`O(L * (log* M + 1))`). -/
abbrev dltMergePhaseClock (L M : ℕ) : ℕ :=
  superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
    rerootPassClock L + rerootPassClock L

/-- Explicit arithmetic form of `dltMergePhaseClock`. -/
theorem dltMergePhaseClock_eq (L M : ℕ) :
    dltMergePhaseClock L M = (2 * L + 2) * (Nat.logStar M + 9) := by
  unfold dltMergePhaseClock rerootPassClock
  rw [superRoundClock_eq]
  ring

/-- **One complete DLT merging phase (`arXiv:2112.05344`, §6, after [BM21])**:
1. Target selection super-round (`selectMinTarget`).
2. `Nat.logStar M` Cole–Vishkin 6-coloring super-rounds (`dltCVIter`).
3. `6` color-staged star-merging super-rounds (`dltStarStagesIter`) + local cleanup.
4. Pass 1 re-rooting (`child` sub-DLTs attach to `center` sub-DLTs).
5. Pass 2 re-rooting (`grandchild` sub-DLTs attach to re-layered `child` sub-DLTs).
Maps `DLTNodeData` to updated `DLTNodeData` representing a valid `DLTForest G` with at most half as
many sub-DLTs (when `G` is connected and `F.numTrees ≥ 2`). -/
noncomputable def dltMergePhaseProtocol (L M : ℕ) :
    PackedSleepingProtocol DLTNodeData DLTNodeData :=
  let stepTarget : PackedSleepingProtocol DLTNodeData MergePhaseState :=
    ⟨_, _,
      ((dltSuperRound Unit L).comapInput
        fun nd : DLTNodeData ↦ (nd.uid, nd.parentUID, nd.layer, ())).keepInput.mapOutput
        fun q ↦ ⟨q.1, selectMinTarget q.2, q.1.rootTag, MergeRole.free⟩⟩
  let stepCV := dltCVIter L (Nat.logStar M)
  let stepStar : PackedSleepingProtocol MergePhaseState MergePhaseState :=
    ⟨_, _, (dltStarStagesIter L 6).prot.mapOutput dltStarCleanupLocal⟩
  let stepRR1 : PackedSleepingProtocol MergePhaseState MergePhaseState :=
    ⟨_, _, dltRerootPassProtocol L false⟩
  let stepRR2 : PackedSleepingProtocol MergePhaseState DLTNodeData :=
    ⟨_, _, (dltRerootPassProtocol L true).mapOutput MergePhaseState.node⟩
  let p12 := stepTarget.seq (superRoundClock L) stepCV
  let p123 := p12.seq (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar
  let p1234 := p123.seq
    (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L) stepRR1
  p1234.seq
    (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
      rerootPassClock L) stepRR2

/-- **Main Specification of One DLT Merging Phase (`dltMergePhaseProtocol`)**:
for any finite graph `G` (`Fintype.card V ≤ L`), injective `uid`, and root tags `< M`
(`2 ≤ M`, distinct on distinct roots of `F`), executing `dltMergePhaseProtocol L M` for
`dltMergePhaseClock L M` clock rounds produces updated `DLTNodeData` representing a valid
`DLTForest G` `F'` such that:
1. `F'.roots ⊆ F.roots` and `F'.numTrees ≤ F.numTrees`;
2. if `G.Connected` and `2 ≤ F.numTrees`, then `2 * F'.numTrees ≤ F.numTrees` (exact halving);
3. every vertex's output equals `mkDLTNodeData F' uid rootTag v`;
4. worst-case awake complexity is at most `5 * Nat.logStar M + 45` (`O(log* M + 1)`) and clock
   rounds are `(2 * L + 2) * (Nat.logStar M + 9)`. -/
theorem dltMergePhaseProtocol_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (F : DLTForest G) {uid rootTag : V → ℕ} (huid : Function.Injective uid)
    {L M : ℕ} (hL_card : Fintype.card V ≤ L) (hM : 2 ≤ M)
    (htag_inj : ∀ r₁ r₂, F.parent r₁ = none → F.parent r₂ = none → r₁ ≠ r₂ →
      rootTag r₁ ≠ rootTag r₂)
    (htag_lt : ∀ r, F.parent r = none → rootTag r < M) :
    let out := (dltMergePhaseProtocol L M).prot.run G (mkDLTNodeData F uid rootTag)
      (dltMergePhaseClock L M)
    (∃ F' : DLTForest G,
      (∀ v, out v = mkDLTNodeData F' uid rootTag v) ∧
      F'.roots ⊆ F.roots ∧
      F'.numTrees ≤ F.numTrees ∧
      (G.Connected → 2 ≤ F.numTrees → 2 * F'.numTrees ≤ F.numTrees)) ∧
    (dltMergePhaseProtocol L M).prot.awakeComplexity G (mkDLTNodeData F uid rootTag)
      (dltMergePhaseClock L M) ≤ 5 * Nat.logStar M + 45 ∧
    dltMergePhaseClock L M = (2 * L + 2) * (Nat.logStar M + 9) := by
  classical
  have hL : ∀ v, F.layer v < L := fun v ↦ lt_of_lt_of_le (F.layer_lt_card v) hL_card
  let nd0 := mkDLTNodeData F uid rootTag
  let stepTarget : PackedSleepingProtocol DLTNodeData MergePhaseState :=
    ⟨_, _,
      ((dltSuperRound Unit L).comapInput
        fun nd : DLTNodeData ↦ (nd.uid, nd.parentUID, nd.layer, ())).keepInput.mapOutput
        fun q ↦ ⟨q.1, selectMinTarget q.2, q.1.rootTag, MergeRole.free⟩⟩
  let stepCV := dltCVIter L (Nat.logStar M)
  let stepStar : PackedSleepingProtocol MergePhaseState MergePhaseState :=
    ⟨_, _, (dltStarStagesIter L 6).prot.mapOutput dltStarCleanupLocal⟩
  let stepRR1 : PackedSleepingProtocol MergePhaseState MergePhaseState :=
    ⟨_, _, dltRerootPassProtocol L false⟩
  let stepRR2 : PackedSleepingProtocol MergePhaseState DLTNodeData :=
    ⟨_, _, (dltRerootPassProtocol L true).mapOutput MergePhaseState.node⟩
  -- 1. Target selection
  have hsup0 := dltSuperRound_spec G F huid (fun _ : V ↦ ()) hL
  set st1 := stepTarget.prot.run G nd0 (superRoundClock L)
  have hst1_node : ∀ v, (st1 v).node = nd0 v := fun v ↦ by
    dsimp only [st1, stepTarget]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run]
  have hst1_col : ∀ v, (st1 v).color = rootTag v := fun v ↦ by
    dsimp only [st1, stepTarget]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run]
    exact mkDLTNodeData_rootTag F uid rootTag v
  have hst1_role : ∀ v, (st1 v).role = MergeRole.free := fun v ↦ by
    dsimp only [st1, stepTarget]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run]
  have hnd0_in : (fun w ↦ ((nd0 w).uid, (nd0 w).parentUID, (nd0 w).layer, ())) =
      fun w ↦ (uid w, (F.parent w).map uid, F.layer w, ()) := by
    funext w; simp [nd0]
  have hst1_target : ∀ r, F.parent r = none →
      ∀ r' u' v' lay, (st1 r).target = some (r', u', v', lay) →
        ∃ u v : V, F.rootOf u = r ∧ G.Adj u v ∧ F.rootOf v ≠ r ∧
          uid u = u' ∧ uid v = v' ∧ uid (F.rootOf v) = r' ∧ F.layer v = lay := by
    intro r hr r' u' v' lay htar
    dsimp only [st1, stepTarget] at htar
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
      SleepingProtocol.comapInput_run] at htar
    dsimp only [Function.comp_def] at htar
    rw [hnd0_in] at htar
    set exts := (dltSuperRound Unit L).run G
      (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, ())) (superRoundClock L) r
    have hne : exts.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, selectMinTarget_empty] at htar
      cases htar
    obtain ⟨r₁, u₁, v₁, lay₁, hsel, a, hmem⟩ := selectMinTarget_eq_some hne
    rw [hsel] at htar
    injection htar with htuple
    have hr1 : r₁ = r' := by simpa using congrArg Prod.fst htuple
    have hu1 : u₁ = u' := by simpa using congrArg (fun x ↦ x.2.1) htuple
    have hv1 : v₁ = v' := by simpa using congrArg (fun x ↦ x.2.2.1) htuple
    have hlay1 : lay₁ = lay := by simpa using congrArg (fun x ↦ x.2.2.2) htuple
    subst hr1; subst hu1; subst hv1; subst hlay1
    obtain ⟨u, v, hur, huv, hvr, heq⟩ := (hsup0.1 r hr _).1 hmem
    exact ⟨u, v, hur, huv, hvr, (congrArg Prod.fst heq).symm,
      (congrArg (fun x ↦ x.2.1) heq).symm, (congrArg (fun x ↦ x.2.2.1) heq).symm,
      (congrArg (fun x ↦ x.2.2.2.1) heq).symm⟩
  have hst1_conn : G.Connected → 2 ≤ F.numTrees →
      ∀ r, F.parent r = none → (st1 r).target.isSome := by
    intro hconn h2 r hr
    obtain ⟨r₂, hr₂_mem, hne_r⟩ : ∃ r₂ ∈ F.roots, r₂ ≠ r := by
      have : 1 < F.roots.card := by rw [← F.numTrees_eq_card]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 this
      by_cases har : a = r
      · exact ⟨b, hb, har ▸ hab.symm⟩
      · exact ⟨a, ha, har⟩
    obtain ⟨p⟩ := hconn r r₂
    have hcross : ∀ {a b : V} (w : G.Walk a b), F.rootOf a = r → F.rootOf b ≠ r →
        ∃ u v : V, F.rootOf u = r ∧ G.Adj u v ∧ F.rootOf v ≠ r := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact absurd ha hb
      | @cons x y z hxy w' ihw =>
        intro hx hz
        by_cases hy : F.rootOf y = r
        · exact ihw hy hz
        · exact ⟨x, y, hx, hxy, hy⟩
    have hr₂_root : F.parent r₂ = none := (F.mem_roots r₂).1 hr₂_mem
    obtain ⟨u, v, hur, huv, hvr⟩ := hcross p (F.rootOf_of_root hr)
      (by rwa [F.rootOf_of_root hr₂_root])
    set exts := (dltSuperRound Unit L).run G
      (fun w ↦ (uid w, (F.parent w).map uid, F.layer w, ())) (superRoundClock L) r
    have hne : exts.Nonempty := ⟨(uid u, uid v, uid (F.rootOf v), F.layer v, ()),
      (hsup0.1 r hr _).2 ⟨u, v, hur, huv, hvr, rfl⟩⟩
    obtain ⟨r', u', v', lay, hsel, _⟩ := selectMinTarget_eq_some hne
    dsimp only [st1, stepTarget]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.keepInput_run,
      SleepingProtocol.comapInput_run]
    dsimp only [Function.comp_def]
    rw [hnd0_in]
    change (selectMinTarget exts).isSome = true
    rw [hsel]; rfl
  have h1_aw : stepTarget.prot.awakeComplexity G nd0 (superRoundClock L) ≤ 5 := by
    dsimp only [stepTarget]
    rw [SleepingProtocol.mapOutput_awakeComplexity, SleepingProtocol.keepInput_awakeComplexity,
      SleepingProtocol.comapInput_awakeComplexity]
    dsimp only [Function.comp_def]
    rw [hnd0_in]
    exact hsup0.2
  -- 2. Cole–Vishkin `Nat.logStar M` super-rounds
  set st2 := stepCV.prot.run G st1 (Nat.logStar M * superRoundClock L)
  have hcv := dltCVIter_spec G F huid hL hM st1
    (fun v ↦ by rw [hst1_node v]; simp [nd0])
    hst1_target
    (fun r₁ r₂ hr₁ hr₂ hne ↦ by
      rw [hst1_col r₁, hst1_col r₂]; exact htag_inj r₁ r₂ hr₁ hr₂ hne)
    (fun r hr ↦ by rw [hst1_col r]; exact htag_lt r hr)
    (Nat.logStar M)
  have hst2_lt6 : ∀ r, F.parent r = none → (st2 r).color < 6 := fun r hr ↦
    lt_of_lt_of_le (hcv.2.2.1 r hr) (iterate_cvBound_logStar_le M)
  -- 3. `6` color-staged star merging super-rounds + local cleanup
  set st3_pre := (dltStarStagesIter L 6).prot.run G st2 (6 * superRoundClock L)
  have hst := dltStarStagesIter_spec G F huid hL st2
    (fun v ↦ by rw [(hcv.1 v).1, hst1_node v]; simp [nd0])
    (fun v ↦ by rw [(hcv.1 v).2.2, hst1_role v])
    (fun r hr r' u' v' lay ht ↦ hst1_target r hr r' u' v' lay ((hcv.1 r).2.1 ▸ ht))
    (fun r q u' v' lay hr hq ht ↦ hcv.2.1 r q u' v' lay hr hq ((hcv.1 r).2.1 ▸ ht))
    6
  set st3 := stepStar.prot.run G st2 (6 * superRoundClock L)
  have hst3_eq : ∀ v, st3 v = dltStarCleanupLocal (st3_pre v) := fun v ↦
    SleepingProtocol.mapOutput_run (dltStarStagesIter L 6).prot dltStarCleanupLocal G st2
      (6 * superRoundClock L) v
  have hst3_node : ∀ v, (st3 v).node = nd0 v := fun v ↦ by
    rw [hst3_eq v, dltStarCleanupLocal_node]
    exact (hst.1 v).1.trans ((hcv.1 v).1.trans (hst1_node v))
  have hst3_target : ∀ v, (st3 v).target = (st1 v).target := fun v ↦ by
    rw [hst3_eq v, dltStarCleanupLocal_target]
    exact (hst.1 v).2.1.trans (hcv.1 v).2.1
  have hst3_child_c : ∀ r, F.parent r = none → ∀ q', (st3 r).role = MergeRole.child q' →
      ∃ q, F.parent q = none ∧ uid q = q' ∧ (st3 q).role = MergeRole.center ∧
        ∃ u' v' lay, (st1 r).target = some (q', u', v', lay) := by
    intro r hr q' hch
    rw [hst3_eq r, dltStarCleanupLocal_role] at hch
    have hpre_ch : (st3_pre r).role = MergeRole.child q' := by
      cases hrl : (st3_pre r).role <;> cases htr : (st3_pre r).target <;>
        simp only [hrl, htr] at hch <;> cases hch <;> rfl
    obtain ⟨q, hq, hqu, hqc, u', v', lay, hrt⟩ := hst.2.2.1 r hr q' hpre_ch
    refine ⟨q, hq, hqu, ?_, u', v', lay, (hcv.1 r).2.1 ▸ hrt⟩
    rw [hst3_eq q, dltStarCleanupLocal_role, hqc]
  have hst3_gc_ch : ∀ r, F.parent r = none → ∀ q', (st3 r).role = MergeRole.grandchild q' →
      ∃ q, F.parent q = none ∧ uid q = q' ∧ (∃ q'', (st3 q).role = MergeRole.child q'') ∧
        ∃ u' v' lay, (st1 r).target = some (q', u', v', lay) := by
    intro r hr q' hgc
    rw [hst3_eq r, dltStarCleanupLocal_role] at hgc
    cases hrl : (st3_pre r).role with
    | free =>
      cases htr : (st3_pre r).target with
      | none => simp [hrl, htr] at hgc
      | some t =>
        rcases t with ⟨r', u', v', lay⟩
        simp only [hrl, htr] at hgc
        have hr'q : r' = q' := MergeRole.grandchild.inj hgc
        subst hr'q
        have hst1_r : (st1 r).target = some (r', u', v', lay) :=
          ((hst.1 r).2.1.trans (hcv.1 r).2.1).symm.trans htr
        obtain ⟨u, v, _, _, _, _, _, hrv, _⟩ := hst1_target r hr r' u' v' lay hst1_r
        set q := F.rootOf v
        have hq : F.parent q = none := F.parent_rootOf v
        have hst2_r : (st2 r).target = some (uid q, u', v', lay) := by
          rw [hrv]; exact (hcv.1 r).2.1.trans hst1_r
        obtain ⟨q'', hqch⟩ := hst.2.2.2.2.1 r q u' v' lay hr hq hst2_r (hst2_lt6 r hr) hrl
        refine ⟨q, hq, hrv, ⟨q'', ?_⟩, u', v', lay, hst1_r⟩
        rw [hst3_eq q, dltStarCleanupLocal_role, hqch]
    | center => simp [hrl] at hgc
    | child _ => simp [hrl] at hgc
    | grandchild x => exact absurd hrl (hst.2.1 r hr x)
  have hst3_center_ch : ∀ q, F.parent q = none → (st3 q).role = MergeRole.center →
      ∃ r, F.parent r = none ∧ (st3 r).role = MergeRole.child (uid q) := by
    intro q hq hc
    rw [hst3_eq q, dltStarCleanupLocal_role] at hc
    have hpre_c : (st3_pre q).role = MergeRole.center := by
      cases hrl : (st3_pre q).role <;> cases htr : (st3_pre q).target <;>
        simp only [hrl, htr] at hc <;> cases hc <;> rfl
    obtain ⟨r, hr, hrc⟩ := hst.2.2.2.1 q hq hpre_c
    refine ⟨r, hr, ?_⟩
    rw [hst3_eq r, dltStarCleanupLocal_role, hrc]
  have hst3_free_none : ∀ r, F.parent r = none → (st3 r).role = MergeRole.free →
      (st1 r).target = none := by
    intro r hr hfr
    rw [hst3_eq r, dltStarCleanupLocal_role] at hfr
    cases hrl : (st3_pre r).role with
    | free =>
      cases htr : (st3_pre r).target with
      | none => exact ((hst.1 r).2.1.trans (hcv.1 r).2.1).symm.trans htr
      | some t => simp [hrl, htr] at hfr
    | center => simp [hrl] at hfr
    | child _ => simp [hrl] at hfr
    | grandchild _ => simp [hrl] at hfr
  -- 4. Pass 1 re-rooting (`child` sub-DLTs attach to `center` sub-DLTs → `F₁ : DLTForest G`)
  set st4 := stepRR1.prot.run G st3 (rerootPassClock L)
  have hrr1 := dltRerootPassProtocol_spec G F huid hL false st3
    (fun v ↦ by rw [hst3_node v]; exact mkDLTNodeData_uid F uid rootTag v)
    (fun v ↦ by rw [hst3_node v]; exact mkDLTNodeData_parentUID F uid rootTag v)
    (fun v ↦ by rw [hst3_node v]; exact mkDLTNodeData_layer F uid rootTag v)
  have hF1_exists : ∃ F₁ : DLTForest G,
      (∀ v, (st4 v).node.parentUID = (F₁.parent v).map uid ∧
        (st4 v).node.layer = F₁.layer v) ∧
      (∀ v, F₁.parent v = none ↔
        F.parent v = none ∧ ∀ q', (st3 v).role ≠ MergeRole.child q') ∧
      (∀ v, (∃ q', (st3 (F.rootOf v)).role = MergeRole.grandchild q') →
        F₁.parent v = F.parent v ∧ F₁.layer v = F.layer v ∧
        F₁.rootOf v = F.rootOf v) := by
    have hparent1 : ∀ v : V,
        ((st4 v).node.parentUID = none ∧ (st4 v).node.layer = 0 ∧
          F.parent v = none ∧ ∀ q', (st3 v).role ≠ MergeRole.child q') ∨
        (∃ p : V, G.Adj v p ∧ (st4 v).node.parentUID = some (uid p) ∧
          (st4 v).node.layer = (st4 p).node.layer + 1) := by
      intro v
      set r := F.rootOf v
      have hr : F.parent r = none := F.parent_rootOf v
      by_cases hch : ∃ q', (st3 r).role = MergeRole.child q'
      · obtain ⟨q', hrl⟩ := hch
        right
        obtain ⟨q, hq, hqu, hqc, u', v', lay, hrt1⟩ := hst3_child_c r hr q' hrl
        obtain ⟨u, v_att, hur, huv, hvr, hu', hv', hrv, hlay_v⟩ :=
          hst1_target r hr q' u' v' lay hrt1
        have hrt3 : (st3 r).target = some (q', u', v', lay) := (hst3_target r).trans hrt1
        have hact := (hrr1.2.1 v).2 (by simp [r, hrl]) q' u' v' lay hrt3 u v_att hur huv hu' hv'
        by_cases hvu : v = u
        · refine ⟨v_att, hvu ▸ huv, (hact.1 hvu).1, ?_⟩
          have hq_vatt : F.rootOf v_att = q := huid (hrv.trans hqu.symm)
          have hst4_vatt : st4 v_att = st3 v_att :=
            (hrr1.2.1 v_att).1 (by simp [hq_vatt, hqc])
          have hlay_vatt : (st4 v_att).node.layer = lay := by
            rw [hst4_vatt, hst3_node v_att, mkDLTNodeData_layer]; exact hlay_v
          simpa [hlay_vatt] using (hact.1 hvu).2
        · obtain ⟨p, _, hadj, hpar, hlay⟩ := hact.2 hvu
          exact ⟨p, hadj, hpar, hlay⟩
      · have hact_f : (match false, (st3 r).role with
            | false, MergeRole.child _ => true
            | true, MergeRole.grandchild _ => true
            | _, _ => false) = false := by
          cases hrl : (st3 r).role with
          | child q' => exact absurd ⟨q', hrl⟩ hch
          | free => rfl
          | center => rfl
          | grandchild _ => rfl
        have hkeep : st4 v = st3 v := (hrr1.2.1 v).1 hact_f
        rw [hkeep, hst3_node v]
        cases hp : F.parent v with
        | none =>
          have hvr_eq : v = r := (F.rootOf_of_root hp).symm
          exact Or.inl ⟨by simp [nd0, hp], by simp [nd0, F.layer_root v hp], rfl,
            fun q' hq' ↦ hch ⟨q', hvr_eq ▸ hq'⟩⟩
        | some p =>
          have hpr : F.rootOf p = r := (F.rootOf_eq_of_parent hp).symm
          have hkeep_p : st4 p = st3 p := (hrr1.2.1 p).1 (by rwa [hpr])
          exact Or.inr ⟨p, F.parent_adj v p hp, by simp [nd0, hp],
            by rw [hkeep_p, hst3_node p]; simp [nd0, F.layer_parent v p hp]⟩
    let par1 : V → Option V := fun v ↦
      if h : ∃ p : V, G.Adj v p ∧ (st4 v).node.parentUID = some (uid p) ∧
          (st4 v).node.layer = (st4 p).node.layer + 1 then some (Classical.choose h) else none
    let F₁ : DLTForest G :=
      { parent := par1
        layer := fun v ↦ (st4 v).node.layer
        parent_adj := fun v p hp ↦ by
          dsimp only [par1] at hp
          split_ifs at hp with hex
          cases hp; exact (Classical.choose_spec hex).1
        layer_parent := fun v p hp ↦ by
          dsimp only [par1] at hp
          split_ifs at hp with hex
          cases hp; exact (Classical.choose_spec hex).2.2
        layer_root := fun v hv ↦ by
          dsimp only [par1] at hv
          split_ifs at hv with hex
          rcases hparent1 v with ⟨_, hl0, _, _⟩ | hex'
          · exact hl0
          · exact absurd hex' hex }
    have hF1_parUID : ∀ v, (st4 v).node.parentUID = (F₁.parent v).map uid := fun v ↦ by
      dsimp only [F₁, par1]
      split_ifs with hex
      · exact (Classical.choose_spec hex).2.1
      · rcases hparent1 v with ⟨hpn, _, _, _⟩ | hex'
        · exact hpn
        · exact absurd hex' hex
    have hF1_roots : ∀ v, F₁.parent v = none ↔
        F.parent v = none ∧ ∀ q', (st3 v).role ≠ MergeRole.child q' := fun v ↦ by
      constructor
      · intro h0
        dsimp only [F₁, par1] at h0
        split_ifs at h0 with hex
        rcases hparent1 v with ⟨_, _, hFp, hnc⟩ | hex'
        · exact ⟨hFp, hnc⟩
        · exact absurd hex' hex
      · rintro ⟨hFp, hnc⟩
        have hkeep : st4 v = st3 v := (hrr1.2.1 v).1 (by
          rw [F.rootOf_of_root hFp]
          cases hrl : (st3 v).role with
          | child q' => exact absurd hrl (hnc q')
          | free => rfl
          | center => rfl
          | grandchild _ => rfl)
        have hpn : (st4 v).node.parentUID = none := by
          rw [hkeep, hst3_node v]; simp [nd0, hFp]
        dsimp only [F₁, par1]
        split_ifs with hex
        · obtain ⟨_, _, hsome, _⟩ := hex
          rw [hpn] at hsome; cases hsome
        · rfl
    refine ⟨F₁, fun v ↦ ⟨hF1_parUID v, rfl⟩, hF1_roots, ?_⟩
    have hgc_par : ∀ v, (∃ q', (st3 (F.rootOf v)).role = MergeRole.grandchild q') →
        F₁.parent v = F.parent v ∧ F₁.layer v = F.layer v := by
      intro v ⟨q', hgc⟩
      have hkeep : st4 v = st3 v := (hrr1.2.1 v).1 (by simp [hgc])
      have hlay : F₁.layer v = F.layer v := by
        change (st4 v).node.layer = F.layer v
        rw [hkeep, hst3_node v, mkDLTNodeData_layer]
      refine ⟨?_, hlay⟩
      have hpu : (F₁.parent v).map uid = (F.parent v).map uid := by
        rw [← hF1_parUID v, hkeep, hst3_node v, mkDLTNodeData_parentUID]
      cases h1 : F₁.parent v <;> cases h2 : F.parent v <;> simp_all [huid.eq_iff]
    intro v hgc
    refine ⟨(hgc_par v hgc).1, (hgc_par v hgc).2, ?_⟩
    have hrt_eq : ∀ d w, F.layer w = d →
        (∃ q', (st3 (F.rootOf w)).role = MergeRole.grandchild q') →
          F₁.rootOf w = F.rootOf w := by
      intro d
      induction d with
      | zero =>
        intro w hw0 hgcw
        have hFp := F.parent_eq_none_of_layer_zero hw0
        have hF1p : F₁.parent w = none := (hgc_par w hgcw).1.trans hFp
        rw [F₁.rootOf_of_root hF1p, F.rootOf_of_root hFp]
      | succ d ihd =>
        intro w hwd hgcw
        cases hp : F.parent w with
        | none => have := F.layer_root w hp; omega
        | some p =>
          have hpr : F.rootOf w = F.rootOf p := F.rootOf_eq_of_parent hp
          have hF1p : F₁.parent w = some p := (hgc_par w hgcw).1.trans hp
          rw [F₁.rootOf_eq_of_parent hF1p, hpr]
          exact ihd p (by have := F.layer_parent w p hp; omega) (hpr ▸ hgcw)
    exact hrt_eq (F.layer v) v rfl hgc
  obtain ⟨F₁, hF1_st, hF1_roots, hF1_gc⟩ := hF1_exists
  have hL1 : ∀ v, F₁.layer v < L := fun v ↦ lt_of_lt_of_le (F₁.layer_lt_card v) hL_card
  have hF1_child_not_gc : ∀ v, (∃ q', (st3 (F.rootOf v)).role = MergeRole.child q') →
      ∀ q'', (st3 (F₁.rootOf v)).role ≠ MergeRole.grandchild q'' := by
    intro v hch
    have hinv : ∀ d w, F₁.layer w = d →
        ((∃ q', (st3 (F.rootOf w)).role = MergeRole.child q') ∨
          (st3 (F.rootOf w)).role = MergeRole.center) →
        ∀ q'', (st3 (F₁.rootOf w)).role ≠ MergeRole.grandchild q'' := by
      intro d
      induction d with
      | zero =>
        intro w hw0 hw_cc q''
        have hF1p : F₁.parent w = none := F₁.parent_eq_none_of_layer_zero hw0
        rw [F₁.rootOf_of_root hF1p]
        have hF0 := (hF1_roots w).1 hF1p
        have hwr : F.rootOf w = w := F.rootOf_of_root hF0.1
        rw [hwr] at hw_cc
        rcases hw_cc with ⟨q', hq'⟩ | hc
        · exact absurd hq' (hF0.2 q')
        · rw [hc]; simp
      | succ d ihd =>
        intro w hwd hw_cc
        cases hp1 : F₁.parent w with
        | none => have := F₁.layer_root w hp1; omega
        | some p =>
          have hlp : F₁.layer p = d := by have := F₁.layer_parent w p hp1; omega
          rw [F₁.rootOf_eq_of_parent hp1]
          refine ihd p hlp ?_
          have hpu : (st4 w).node.parentUID = some (uid p) := by
            rw [(hF1_st w).1, hp1]; rfl
          rcases hw_cc with ⟨q', hch_w⟩ | hc_w
          · set r := F.rootOf w
            have hr : F.parent r = none := F.parent_rootOf w
            obtain ⟨q, hq, hqu, hqc, u', v', lay, hrt1⟩ := hst3_child_c r hr q' hch_w
            obtain ⟨u, v_att, hur, huv, _, hu', hv', hrv, _⟩ :=
              hst1_target r hr q' u' v' lay hrt1
            have hrt3 : (st3 r).target = some (q', u', v', lay) := (hst3_target r).trans hrt1
            have hact := (hrr1.2.1 w).2 (by simp [r, hch_w]) q' u' v' lay hrt3 u v_att hur huv hu'
              hv'
            by_cases hwu : w = u
            · have hp_eq : p = v_att := huid (Option.some.inj (hpu.symm.trans (hact.1 hwu).1))
              right
              have hq_p : F.rootOf p = q := by rw [hp_eq]; exact huid (hrv.trans hqu.symm)
              rwa [hq_p]
            · obtain ⟨p', hp'r, _, hp'u, _⟩ := hact.2 hwu
              have hp_eq : p = p' := huid (Option.some.inj (hpu.symm.trans hp'u))
              left
              exact ⟨q', by rw [hp_eq, hp'r]; exact hch_w⟩
          · have hkeep : st4 w = st3 w := (hrr1.2.1 w).1 (by simp [hc_w])
            have hFp : (F.parent w).map uid = some (uid p) := by
              rw [← hpu, hkeep, hst3_node w, mkDLTNodeData_parentUID]
            cases hfw : F.parent w with
            | none => simp [hfw] at hFp
            | some p' =>
              simp only [hfw, Option.map_some, Option.some.injEq] at hFp
              have hp_eq : p' = p := huid hFp
              subst hp_eq
              right
              rwa [← F.rootOf_eq_of_parent hfw]
    exact hinv (F₁.layer v) v rfl (Or.inl hch)
  -- 5. Pass 2 re-rooting (`grandchild` sub-DLTs attach to re-layered `child` sub-DLTs → `F'`).
  set st5 := (dltRerootPassProtocol L true).run G st4 (rerootPassClock L)
  have hrr2 := dltRerootPassProtocol_spec G F₁ huid hL1 true st4
    (fun v ↦ (hrr1.1 v).1)
    (fun v ↦ (hF1_st v).1)
    (fun v ↦ (hF1_st v).2)
  have hst4_role : ∀ v, (st4 v).role = (st3 v).role := fun v ↦ (hrr1.1 v).2.2.2.2
  have hst4_target : ∀ v, (st4 v).target = (st1 v).target :=
    fun v ↦ (hrr1.1 v).2.2.1.trans (hst3_target v)
  have hst4_tag : ∀ v, (st4 v).node.rootTag = rootTag v := fun v ↦ by
    rw [(hrr1.1 v).2.1, hst3_node v, mkDLTNodeData_rootTag]
  have hparent2 : ∀ v : V,
      ((st5 v).node.parentUID = none ∧ (st5 v).node.layer = 0 ∧
        F.parent v = none ∧ (∀ q', (st3 v).role ≠ MergeRole.child q') ∧
        (∀ q', (st3 v).role ≠ MergeRole.grandchild q')) ∨
      (∃ p : V, G.Adj v p ∧ (st5 v).node.parentUID = some (uid p) ∧
        (st5 v).node.layer = (st5 p).node.layer + 1) := by
    intro v
    set r₁ := F₁.rootOf v
    have hr₁ : F₁.parent r₁ = none := F₁.parent_rootOf v
    have hFr₁ : F.parent r₁ = none := ((hF1_roots r₁).1 hr₁).1
    by_cases hgc : ∃ q', (st4 r₁).role = MergeRole.grandchild q'
    · obtain ⟨q', hrl⟩ := hgc
      right
      have hrl3 : (st3 r₁).role = MergeRole.grandchild q' := (hst4_role r₁).symm.trans hrl
      obtain ⟨q, hq, hqu, ⟨q'', hqch⟩, u', v', lay, hrt1⟩ := hst3_gc_ch r₁ hFr₁ q' hrl3
      obtain ⟨u, v_att, hur, huv, _, hu', hv', hrv, _⟩ :=
        hst1_target r₁ hFr₁ q' u' v' lay hrt1
      have hgc_u : ∃ x, (st3 (F.rootOf u)).role = MergeRole.grandchild x :=
        ⟨q', hur.symm ▸ hrl3⟩
      have hur₁ : F₁.rootOf u = r₁ := (hF1_gc u hgc_u).2.2.trans hur
      have hrt4 : (st4 r₁).target = some (q', u', v', lay) := (hst4_target r₁).trans hrt1
      have hact := (hrr2.2.1 v).2 (by simp [r₁, hrl]) q' u' v' lay hrt4 u v_att hur₁ huv hu' hv'
      by_cases hvu : v = u
      · refine ⟨v_att, hvu ▸ huv, (hact.1 hvu).1, ?_⟩
        have hq_vatt : F.rootOf v_att = q := huid (hrv.trans hqu.symm)
        have hnot_gc : ∀ x, (st4 (F₁.rootOf v_att)).role ≠ MergeRole.grandchild x :=
          fun x ↦ by
            rw [hst4_role]; exact hF1_child_not_gc v_att ⟨q'', hq_vatt.symm ▸ hqch⟩ x
        have hst5_vatt : st5 v_att = st4 v_att := (hrr2.2.1 v_att).1 (by
          cases hrv4 : (st4 (F₁.rootOf v_att)).role with
          | grandchild x => exact absurd hrv4 (hnot_gc x)
          | free => rfl
          | center => rfl
          | child _ => rfl)
        simpa [hst5_vatt] using (hact.1 hvu).2
      · obtain ⟨p, _, hadj, hpar, hlay⟩ := hact.2 hvu
        exact ⟨p, hadj, hpar, hlay⟩
    · have hact_f : (match true, (st4 r₁).role with
          | false, MergeRole.child _ => true
          | true, MergeRole.grandchild _ => true
          | _, _ => false) = false := by
        cases hrl : (st4 r₁).role with
        | grandchild q' => exact absurd ⟨q', hrl⟩ hgc
        | free => rfl
        | center => rfl
        | child _ => rfl
      have hkeep : st5 v = st4 v := (hrr2.2.1 v).1 hact_f
      rw [hkeep]
      cases hp1 : F₁.parent v with
      | none =>
        have hvr₁ : v = r₁ := (F₁.rootOf_of_root hp1).symm
        have hF0 := (hF1_roots v).1 hp1
        exact Or.inl ⟨by rw [(hF1_st v).1, hp1]; rfl,
          by rw [(hF1_st v).2]; exact F₁.layer_root v hp1,
          hF0.1, hF0.2, fun q' hq' ↦ hgc ⟨q', by rw [hst4_role, ← hvr₁]; exact hq'⟩⟩
      | some p =>
        have hpr₁ : F₁.rootOf p = r₁ := (F₁.rootOf_eq_of_parent hp1).symm
        have hkeep_p : st5 p = st4 p := (hrr2.2.1 p).1 (by rwa [hpr₁])
        exact Or.inr ⟨p, F₁.parent_adj v p hp1, by rw [(hF1_st v).1, hp1]; rfl,
          by rw [hkeep_p, (hF1_st v).2, (hF1_st p).2]; exact F₁.layer_parent v p hp1⟩
  let par' : V → Option V := fun v ↦
    if h : ∃ p : V, G.Adj v p ∧ (st5 v).node.parentUID = some (uid p) ∧
        (st5 v).node.layer = (st5 p).node.layer + 1 then some (Classical.choose h) else none
  let F' : DLTForest G :=
    { parent := par'
      layer := fun v ↦ (st5 v).node.layer
      parent_adj := fun v p hp ↦ by
        dsimp only [par'] at hp
        split_ifs at hp with hex
        cases hp; exact (Classical.choose_spec hex).1
      layer_parent := fun v p hp ↦ by
        dsimp only [par'] at hp
        split_ifs at hp with hex
        cases hp; exact (Classical.choose_spec hex).2.2
      layer_root := fun v hv ↦ by
        dsimp only [par'] at hv
        split_ifs at hv with hex
        rcases hparent2 v with ⟨_, hl0, _, _, _⟩ | hex'
        · exact hl0
        · exact absurd hex' hex }
  have hF'_parUID : ∀ v, (st5 v).node.parentUID = (F'.parent v).map uid := fun v ↦ by
    dsimp only [F', par']
    split_ifs with hex
    · exact (Classical.choose_spec hex).2.1
    · rcases hparent2 v with ⟨hpn, _, _, _, _⟩ | hex'
      · exact hpn
      · exact absurd hex' hex
  have hF'_roots : ∀ v, F'.parent v = none →
      F.parent v = none ∧ (∀ q', (st3 v).role ≠ MergeRole.child q') ∧
        (∀ q', (st3 v).role ≠ MergeRole.grandchild q') := fun v hv ↦ by
    dsimp only [F', par'] at hv
    split_ifs at hv with hex
    rcases hparent2 v with ⟨_, _, hFp, hnc, hng⟩ | hex'
    · exact ⟨hFp, hnc, hng⟩
    · exact absurd hex' hex
  have hout_eq : ∀ v, (dltMergePhaseProtocol L M).prot.run G nd0 (dltMergePhaseClock L M) v =
      (st5 v).node := fun v ↦ by
    unfold dltMergePhaseProtocol dltMergePhaseClock
    change ((((stepTarget.seq (superRoundClock L) stepCV).seq
      (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).seq
      (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L) stepRR1).seq
      (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
        rerootPassClock L) stepRR2).prot.run G nd0 _ v = (st5 v).node
    have hr12 : (stepTarget.seq (superRoundClock L) stepCV).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L) = st2 :=
      funext fun w ↦ PackedSleepingProtocol.seq_run stepTarget _ stepCV G nd0 _ w
    have hr123 : ((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L) = st3 := by
      funext w
      rw [PackedSleepingProtocol.seq_run, hr12]
    have hr1234 : (((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L)
          stepRR1).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
          rerootPassClock L) = st4 := by
      funext w
      rw [PackedSleepingProtocol.seq_run, hr123]
    rw [PackedSleepingProtocol.seq_run, hr1234]
    exact SleepingProtocol.mapOutput_run (dltRerootPassProtocol L true) MergePhaseState.node G
      st4 (rerootPassClock L) v
  refine ⟨⟨F', ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    rw [hout_eq v]
    apply DLTNodeData.ext
    · simpa only [mkDLTNodeData_uid] using (hrr2.1 v).1
    · simpa only [mkDLTNodeData_parentUID] using hF'_parUID v
    · simp only [mkDLTNodeData_layer]; rfl
    · simpa only [mkDLTNodeData_rootTag] using (hrr2.1 v).2.1.trans (hst4_tag v)
  · intro r hr
    rw [DLTForest.mem_roots] at hr ⊢
    exact (hF'_roots r hr).1
  · rw [F'.numTrees_eq_card, F.numTrees_eq_card]
    refine Finset.card_le_card fun r hr ↦ ?_
    rw [DLTForest.mem_roots] at hr ⊢
    exact (hF'_roots r hr).1
  · intro hconn h2
    have hcenter : ∀ q ∈ F'.roots, (st3 q).role = MergeRole.center := by
      intro q hq
      have hq' := hF'_roots q ((F'.mem_roots q).1 hq)
      cases hrl : (st3 q).role with
      | center => rfl
      | child x => exact absurd hrl (hq'.2.1 x)
      | grandchild x => exact absurd hrl (hq'.2.2 x)
      | free =>
        have hnone := hst3_free_none q hq'.1 hrl
        have hsome := hst1_conn hconn h2 q hq'.1
        simp [hnone] at hsome
    let chOf : {q // q ∈ F'.roots} → V := fun q ↦
      Classical.choose (hst3_center_ch q.1 (hF'_roots q.1 ((F'.mem_roots q.1).1 q.2)).1
        (hcenter q.1 q.2))
    have hchOf_spec : ∀ q : {q // q ∈ F'.roots},
        F.parent (chOf q) = none ∧ (st3 (chOf q)).role = MergeRole.child (uid q.1) := fun q ↦
      Classical.choose_spec (hst3_center_ch q.1 (hF'_roots q.1 ((F'.mem_roots q.1).1 q.2)).1
        (hcenter q.1 q.2))
    have hchOf_inj : Function.Injective chOf := by
      intro q₁ q₂ heq
      have h1 := (hchOf_spec q₁).2
      have h2' := (hchOf_spec q₂).2
      rw [heq] at h1
      exact Subtype.ext (huid (MergeRole.child.inj (h1.symm.trans h2')))
    let chSet : Finset V := Finset.univ.image chOf
    have hchSet_card : chSet.card = F'.numTrees := by
      rw [Finset.card_image_of_injective _ hchOf_inj, Finset.card_univ, Fintype.card_coe,
        F'.numTrees_eq_card]
    have hdisj : Disjoint F'.roots chSet := Finset.disjoint_left.2 fun q hq hq_ch ↦ by
      obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.1 hq_ch
      have h1 := hcenter (chOf q₀) hq
      have h2' := (hchOf_spec q₀).2
      rw [h1] at h2'; cases h2'
    have hunion_sub : F'.roots ∪ chSet ⊆ F.roots := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h1 | h2'
      · exact (F.mem_roots x).2 (hF'_roots x ((F'.mem_roots x).1 h1)).1
      · obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.1 h2'
        exact (F.mem_roots _).2 (hchOf_spec q₀).1
    have hcard_sum : F'.numTrees + chSet.card ≤ F.numTrees := by
      rw [F'.numTrees_eq_card, F.numTrees_eq_card]
      calc F'.roots.card + chSet.card
          = (F'.roots ∪ chSet).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ F.roots.card := Finset.card_le_card hunion_sub
    omega
  · unfold dltMergePhaseProtocol dltMergePhaseClock
    have hr12 : (stepTarget.seq (superRoundClock L) stepCV).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L) = st2 :=
      funext fun w ↦ PackedSleepingProtocol.seq_run stepTarget _ stepCV G nd0 _ w
    have hr123 : ((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L) = st3 := by
      funext w
      rw [PackedSleepingProtocol.seq_run, hr12]
    have hr1234 : (((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L)
          stepRR1).prot.run G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
          rerootPassClock L) = st4 := by
      funext w
      rw [PackedSleepingProtocol.seq_run, hr123]
    have haw12 : (stepTarget.seq (superRoundClock L) stepCV).prot.awakeComplexity G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L) ≤ 5 + 5 * Nat.logStar M := by
      have h := PackedSleepingProtocol.seq_awakeComplexity_le stepTarget (superRoundClock L)
        stepCV G nd0 (Nat.logStar M * superRoundClock L)
      exact h.trans (Nat.add_le_add h1_aw hcv.2.2.2)
    have haw3 : stepStar.prot.awakeComplexity G st2 (6 * superRoundClock L) ≤ 30 := by
      dsimp only [stepStar]
      rw [SleepingProtocol.mapOutput_awakeComplexity]
      exact hst.2.2.2.2.2
    have haw123 : ((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).prot.awakeComplexity G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L) ≤
        5 * Nat.logStar M + 35 := by
      have h := PackedSleepingProtocol.seq_awakeComplexity_le
        (stepTarget.seq (superRoundClock L) stepCV)
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar G nd0
        (6 * superRoundClock L)
      rw [hr12] at h
      exact h.trans (by omega)
    have haw1234 : (((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L)
          stepRR1).prot.awakeComplexity G nd0
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
          rerootPassClock L) ≤ 5 * Nat.logStar M + 40 := by
      have h := PackedSleepingProtocol.seq_awakeComplexity_le
        ((stepTarget.seq (superRoundClock L) stepCV).seq
          (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar)
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L)
        stepRR1 G nd0 (rerootPassClock L)
      rw [hr123] at h
      have hrr1_aw : stepRR1.prot.awakeComplexity G st3 (rerootPassClock L) ≤ 5 := hrr1.2.2
      exact h.trans (by omega)
    have haw_all := PackedSleepingProtocol.seq_awakeComplexity_le
      (((stepTarget.seq (superRoundClock L) stepCV).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L) stepStar).seq
        (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L)
          stepRR1)
      (superRoundClock L + Nat.logStar M * superRoundClock L + 6 * superRoundClock L +
        rerootPassClock L)
      stepRR2 G nd0 (rerootPassClock L)
    rw [hr1234] at haw_all
    have hrr2_aw : stepRR2.prot.awakeComplexity G st4 (rerootPassClock L) ≤ 5 := by
      dsimp only [stepRR2]
      rw [SleepingProtocol.mapOutput_awakeComplexity]
      exact hrr2.2.2
    exact haw_all.trans (by omega)
  · exact dltMergePhaseClock_eq L M

end Papers.arxiv_2112_05344
