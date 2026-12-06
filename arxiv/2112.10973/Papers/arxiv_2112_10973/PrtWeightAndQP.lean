module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.CompactKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Prt-Weight` Linear-Time Heuristic, Branch-and-Bound Lower Bound, and `AlgPrtQP`

Formalizes Section 4.2.2–4.2.4 (`main.tex:849-988`) of *Minimizing Congestion for Balanced
Dominators* (`arXiv:2112.10973`) unconditionally under standard Lean axioms:

1. **Theorem (`Prt-Weight`, `main.tex:861-863`)**: executable greedy algorithm `prtWeight` on the
   compact neighborhood kernel producing a valid neighborhood partitioning
   (`prtWeight_isNeighborhoodPartition`) in at most `2 * |V| + 2 * |E|` elementary steps
   (`prtWeight_steps_le`).
2. **Branch-and-bound lower bound** (`main.tex:953-956`): `partialPartition_squareSum_lower_bound`.
3. **Quadratic program `AlgPrtQP`** (`main.tex:971-987`): `IsPrtQPFeasible`, `prtQPObjective`,
   `isPrtQPFeasible_of_isNeighborhoodPartition`, and
   `exists_isNeighborhoodPartition_of_isPrtQPFeasible`.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

/-! ### Theorem (`Prt-Weight`): Linear-Time Greedy Heuristic (`main.tex:861-863`) -/

section PrtWeightHelpers

variable {V : Type*}

/-- State threaded through `prtWeight`: current vertex-to-landmark assignment and piece sizes. -/
private structure PrtWeightState (V : Type*) where
  assign : V → V
  size : V → ℕ

/-- Pick a candidate in-neighbor `v ∈ cands` whose assigned landmark minimizes `size`, charging one
elementary step per scanned candidate (`O(deg⁻_{H_c}(u))`). -/
private def pickMinSizeCand (assign : V → V) (size : V → ℕ) :
    List V → V → Costed V
  | [], best => Costed.pure best
  | v :: rest, best =>
    let best' := if size (assign v) < size (assign best) then v else best
    (Costed.tick 1 best').bind fun b ↦ pickMinSizeCand assign size rest b

private theorem pickMinSizeCand_mem {assign : V → V} {size : V → ℕ} :
    ∀ (l : List V) (best : V),
      (pickMinSizeCand assign size l best).val = best ∨
        (pickMinSizeCand assign size l best).val ∈ l
  | [], _ => Or.inl rfl
  | v :: rest, best => by
    unfold pickMinSizeCand
    simp only [Costed.val_bind, Costed.val_tick]
    rcases pickMinSizeCand_mem rest (if size (assign v) < size (assign best) then v else best) with
      h | h
    · rw [h]
      split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem v h)

private theorem pickMinSizeCand_steps {assign : V → V} {size : V → ℕ} :
    ∀ (l : List V) (best : V), (pickMinSizeCand assign size l best).steps = l.length
  | [], _ => rfl
  | v :: rest, best => by
    unfold pickMinSizeCand
    simp only [Costed.steps_bind, Costed.steps_tick, List.length_cons]
    rw [pickMinSizeCand_steps rest]
    omega

end PrtWeightHelpers

section PrtWeight

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Process one bag `u ∈ K.reps` in `Prt-Weight`. -/
private noncomputable def prtWeightStep (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) (u : V) (st : PrtWeightState V) :
    Costed (PrtWeightState V) :=
  let bagSize := (K.bag u).card
  if u ∈ L then
    Costed.tick (bagSize + 1)
      { assign := fun w ↦ if w ∈ K.bag u then u else st.assign w
        size := fun l ↦ if l = u then st.size l + bagSize else st.size l }
  else
    match (K.inNeighbors u).sort (· ≤ ·) with
    | [] => Costed.tick (bagSize + 1) st
    | v0 :: rest =>
      ((Costed.tick 1 v0).bind fun b ↦ pickMinSizeCand st.assign st.size rest b).bind fun best ↦
        let target := st.assign best
        Costed.tick (bagSize + 1)
          { assign := fun w ↦ if w ∈ K.bag u then target else st.assign w
            size := fun l ↦ if l = target then st.size l + bagSize else st.size l }

/-- Fold `prtWeightStep` over a list of representatives. -/
private noncomputable def prtWeightFold (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) :
    List V → PrtWeightState V → Costed (PrtWeightState V)
  | [], st => Costed.pure st
  | u :: rest, st =>
    (prtWeightStep G L K u st).bind fun st' ↦ prtWeightFold G L K rest st'

/-- BFS / distance-layer ordering of the bags `K.reps` of a compact neighborhood kernel:
layer `0`, layer `1`, ..., layer `maxDistToLandmarks G L`. -/
private noncomputable def kernelBFSOrder (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) : List V :=
  (List.range (maxDistToLandmarks G L + 1)).flatMap fun d ↦
    (K.reps.filter fun u ↦ natDistToLandmarks G L u = d).sort (· ≤ ·)

/-- **Algorithm `Prt-Weight`** (`main.tex:852-877`):
traverses all bags of the compact neighborhood kernel `(H_c, φ)` in BFS (distance-layer) order,
greedily assigning each bag to the smallest-piece candidate landmark, returning the assignment
together with an exact elementary step count. -/
noncomputable def prtWeight (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) (defaultLandmark : V) : Costed (V → V) :=
  let init : PrtWeightState V := { assign := fun _ ↦ defaultLandmark, size := fun _ ↦ 0 }
  (prtWeightFold G L K (kernelBFSOrder G L K) init).bind fun st ↦ Costed.pure st.assign

private theorem prtWeightStep_steps_le (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) (u : V) (st : PrtWeightState V) :
    (prtWeightStep G L K u st).steps ≤ (K.inNeighbors u).card + (K.bag u).card + 1 := by
  unfold prtWeightStep
  split_ifs
  · simp
  · cases hsort : (K.inNeighbors u).sort (· ≤ ·) with
    | nil => simp
    | cons v0 rest =>
      simp only [Costed.steps_bind, Costed.steps_tick, pickMinSizeCand_steps]
      have hlen : (v0 :: rest).length = (K.inNeighbors u).card := by
        rw [← hsort, Finset.length_sort]
      simp only [List.length_cons] at hlen
      omega

private theorem prtWeightFold_steps_le (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) :
    ∀ (us : List V) (st : PrtWeightState V),
      (prtWeightFold G L K us st).steps ≤
        (us.map fun u ↦ (K.inNeighbors u).card + (K.bag u).card + 1).sum
  | [], _ => by simp [prtWeightFold]
  | u :: rest, st => by
    simp only [prtWeightFold, Costed.steps_bind, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (prtWeightStep_steps_le G L K u st) (prtWeightFold_steps_le G L K rest _)

private theorem kernelBFSOrder_nodup (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) : (kernelBFSOrder G L K).Nodup := by
  unfold kernelBFSOrder
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ Finset.sort_nodup _ _, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne ↦ ?_
  intro u hu1 hu2
  rw [Finset.mem_sort, Finset.mem_filter] at hu1 hu2
  exact hne (hu1.2.symm.trans hu2.2)

private theorem mem_kernelBFSOrder_iff (G : SimpleGraph V) (L : Finset V)
    (K : CompactNeighborhoodKernel G L) (u : V) :
    u ∈ kernelBFSOrder G L K ↔ u ∈ K.reps := by
  simp only [kernelBFSOrder, List.mem_flatMap, List.mem_range, Finset.mem_sort, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hu, _⟩; exact hu
  · intro hu
    exact ⟨natDistToLandmarks G L u,
      Nat.lt_succ_of_le (natDistToLandmarks_le_maxDist G L u), hu, rfl⟩

private theorem prtWeightFold_invariants {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) :
    ∀ (us : List V) (st : PrtWeightState V) (done : Finset V),
      us.Nodup →
      (∀ u ∈ us, u ∈ K.reps) →
      (∀ u ∈ us, u ∉ done) →
      (∀ u ∈ done, u ∈ K.reps) →
      (∀ i (hi : i < us.length), ∀ v ∈ K.inNeighbors us[i],
        v ∈ done ∨ ∃ j, ∃ (_ : j < us.length), j < i ∧ us[j] = v) →
      (∀ u ∈ done, st.assign u ∈ L) →
      (∀ u ∈ done, u ∈ L → st.assign u = u) →
      (∀ u ∈ done, ∀ w ∈ K.bag u, st.assign w = st.assign u) →
      (∀ u ∈ done, u ∉ L → ∃ v ∈ done, v ∈ K.inNeighbors u ∧ st.assign v = st.assign u) →
      let res := (prtWeightFold G L K us st).val
      let finalDone := done ∪ us.toFinset
      (∀ u ∈ finalDone, res.assign u ∈ L) ∧
      (∀ u ∈ finalDone, u ∈ L → res.assign u = u) ∧
      (∀ u ∈ finalDone, ∀ w ∈ K.bag u, res.assign w = res.assign u) ∧
      (∀ u ∈ finalDone, u ∉ L →
        ∃ v ∈ finalDone, v ∈ K.inNeighbors u ∧ res.assign v = res.assign u)
  | [], st, done, _, _, _, _, _, hmap, hfix, hconst, hin => by
    simpa [prtWeightFold] using ⟨hmap, hfix, hconst, hin⟩
  | u :: rest, st, done, hnd, hreps, hnotDone, hdoneReps, htopo, hmap, hfix, hconst, hin => by
    rw [List.nodup_cons] at hnd
    have hu_rep : u ∈ K.reps := hreps u List.mem_cons_self
    have hu_notDone : u ∉ done := hnotDone u List.mem_cons_self
    have hin_done : ∀ v ∈ K.inNeighbors u, v ∈ done := by
      intro v hv
      rcases htopo 0 (by simp) v hv with h | ⟨j, _, hj, _⟩
      · exact h
      · omega
    set st' := (prtWeightStep G L K u st).val
    have hdisj_u : ∀ x ∈ done, ∀ w ∈ K.bag x, w ∉ K.bag u := fun x hx w hw hwu ↦
      Finset.disjoint_left.mp
        (K.bag_disjoint x (hdoneReps x hx) u hu_rep (fun hEq ↦ hu_notDone (hEq ▸ hx))) hw hwu
    have hstep_prop : ∃ t ∈ L,
        (u ∈ L → t = u) ∧
        (u ∉ L → ∃ v ∈ K.inNeighbors u, st.assign v = t) ∧
        (∀ w : V, st'.assign w = if w ∈ K.bag u then t else st.assign w) := by
      by_cases huL : u ∈ L
      · exact ⟨u, huL, fun _ ↦ rfl, fun h ↦ absurd huL h, fun w ↦ by
          simp only [st', prtWeightStep, huL, ↓reduceIte, Costed.val_tick]⟩
      · cases hsort : (K.inNeighbors u).sort (· ≤ ·) with
        | nil =>
          exfalso
          obtain ⟨v, hv, _⟩ := K.exists_inNeighbor hL hu_rep huL
          have hmem : v ∈ (K.inNeighbors u).sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
          rw [hsort] at hmem; simp at hmem
        | cons v0 vs =>
          set best := (pickMinSizeCand st.assign st.size vs v0).val
          have hbest_mem : best ∈ K.inNeighbors u := by
            have h1 : best ∈ v0 :: vs := by
              rcases pickMinSizeCand_mem vs v0 with h | h
              · exact h ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem v0 h
            exact (Finset.mem_sort _).mp (hsort ▸ h1)
          have hbest_done : best ∈ done := hin_done best hbest_mem
          refine ⟨st.assign best, hmap best hbest_done, fun h ↦ absurd h huL,
            fun _ ↦ ⟨best, hbest_mem, rfl⟩, fun w ↦ ?_⟩
          simp only [st', prtWeightStep, huL, ↓reduceIte, hsort, Costed.val_bind, Costed.val_tick,
            best]
    obtain ⟨t, htL, ht_fix, ht_in, hst'_assign⟩ := hstep_prop
    have hst'_eq_old : ∀ x ∈ done, ∀ w ∈ K.bag x, st'.assign w = st.assign w := fun x hx w hw ↦ by
      rw [hst'_assign w]
      simp [hdisj_u x hx w hw]
    have hst'_eq_done : ∀ x ∈ done, st'.assign x = st.assign x := fun x hx ↦
      hst'_eq_old x hx x (K.self_mem_bag x (hdoneReps x hx))
    have hst'_u : ∀ w ∈ K.bag u, st'.assign w = t := fun w hw ↦ by
      rw [hst'_assign w]
      simp [hw]
    have hst'_u_self : st'.assign u = t := hst'_u u (K.self_mem_bag u hu_rep)
    have hrec := prtWeightFold_invariants hL K rest st' (insert u done)
      hnd.2 (fun x hx ↦ hreps x (List.mem_cons_of_mem u hx))
      (fun x hx hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hxd
        · exact hnd.1 hx
        · exact hnotDone x (List.mem_cons_of_mem u hx) hxd)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxd
        · exact hu_rep
        · exact hdoneReps x hxd)
      (fun i hi v hv ↦ by
        rcases htopo (i + 1) (Nat.succ_lt_succ hi) v hv with hvd | ⟨j, hjlen, hj, hjv⟩
        · exact Or.inl (Finset.mem_insert_of_mem hvd)
        · cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hjv
            subst hjv
            exact Or.inl (Finset.mem_insert_self _ _)
          | succ j' =>
            exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hjlen, Nat.lt_of_succ_lt_succ hj, hjv⟩)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxd
        · exact hst'_u_self ▸ htL
        · rw [hst'_eq_done x hxd]; exact hmap x hxd)
      (fun x hx hxL ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxd
        · exact hst'_u_self.trans (ht_fix hxL)
        · rw [hst'_eq_done x hxd]; exact hfix x hxd hxL)
      (fun x hx w hw ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxd
        · exact (hst'_u w hw).trans hst'_u_self.symm
        · rw [hst'_eq_old x hxd w hw, hst'_eq_done x hxd]; exact hconst x hxd w hw)
      (fun x hx hx_notL ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxd
        · obtain ⟨v, hv_in, hv_eq⟩ := ht_in hx_notL
          have hv_done : v ∈ done := hin_done v hv_in
          exact ⟨v, Finset.mem_insert_of_mem hv_done, hv_in,
            (hst'_eq_done v hv_done).trans (hv_eq.trans hst'_u_self.symm)⟩
        · obtain ⟨v, hv_done, hv_in, hv_eq⟩ := hin x hxd hx_notL
          exact ⟨v, Finset.mem_insert_of_mem hv_done, hv_in, by
            rw [hst'_eq_done v hv_done, hst'_eq_done x hxd]; exact hv_eq⟩)
    simpa [prtWeightFold, Costed.val_bind, Finset.union_insert] using hrec

private theorem kernelBFSOrder_topo {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) :
    ∀ i (hi : i < (kernelBFSOrder G L K).length),
      ∀ v ∈ K.inNeighbors (kernelBFSOrder G L K)[i],
        ∃ j, ∃ (_ : j < (kernelBFSOrder G L K).length), j < i ∧
          (kernelBFSOrder G L K)[j] = v := by
  set us := kernelBFSOrder G L K
  have hmono : ∀ a b (ha : a < us.length) (hb : b < us.length), a ≤ b →
      natDistToLandmarks G L us[a] ≤ natDistToLandmarks G L us[b] := by
    have haux : ∀ (ds : List ℕ) (f : ℕ → List V),
        (∀ d ∈ ds, ∀ x ∈ f d, natDistToLandmarks G L x = d) →
        ds.Pairwise (· ≤ ·) →
        (ds.flatMap f).Pairwise fun x y ↦
          natDistToLandmarks G L x ≤ natDistToLandmarks G L y := by
      intro ds f hf hpw
      induction ds with
      | nil => simp
      | cons d rest ih =>
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih (fun d' hd' ↦ hf d' (List.mem_cons_of_mem d hd')) hpw.2, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb _
          rw [hf d List.mem_cons_self _ (List.getElem_mem ha),
            hf d List.mem_cons_self _ (List.getElem_mem hb)]
        · intro x hx y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨d', hd', hyd'⟩ := hy
          rw [hf d List.mem_cons_self x hx, hf d' (List.mem_cons_of_mem d hd') y hyd']
          exact hpw.1 d' hd'
    have hpw_us : us.Pairwise fun x y ↦ natDistToLandmarks G L x ≤ natDistToLandmarks G L y := by
      refine haux (List.range (maxDistToLandmarks G L + 1))
        (fun d ↦ (K.reps.filter fun u ↦ natDistToLandmarks G L u = d).sort (· ≤ ·))
        (fun d _ x hx ↦ (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2) ?_
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt
      simp only [List.getElem_range]
      omega
    intro a b ha hb hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpw_us) a b ha hb hlt
  intro i hi v hv
  have hv_mem : v ∈ us := (mem_kernelBFSOrder_iff G L K v).mpr (K.inNeighbor_mem_reps hv)
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv_mem
  refine ⟨j, hj, ?_, hjv⟩
  by_contra hnotlt
  have hle : i ≤ j := by omega
  have hd_le := hmono i j hi hj hle
  have hd_lt := K.inNeighbor_natDist_lt hL hv
  rw [hjv] at hd_le
  omega

/-- **Theorem (`Prt-Weight`, correctness, `main.tex:861-863`)**:
`prtWeight` produces a valid neighborhood partitioning of `(G, L)`. -/
theorem prtWeight_isNeighborhoodPartition {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) (defaultLandmark : V) :
    IsNeighborhoodPartition G L (prtWeight G L K defaultLandmark).val := by
  have hinv := prtWeightFold_invariants hL K (kernelBFSOrder G L K)
    { assign := fun _ ↦ defaultLandmark, size := fun _ ↦ 0 } ∅
    (kernelBFSOrder_nodup G L K)
    (fun u hu ↦ (mem_kernelBFSOrder_iff G L K u).mp hu)
    (fun _ _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
    (fun i hi v hv ↦ Or.inr (kernelBFSOrder_topo hL K i hi v hv))
    (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
  have hto : (∅ ∪ (kernelBFSOrder G L K).toFinset) = K.reps := by
    ext u; simp [mem_kernelBFSOrder_iff]
  rw [hto] at hinv
  obtain ⟨hmap, hfix, hconst, hin⟩ := hinv
  rw [isNeighborhoodPartition_iff_compactKernel hL K]
  unfold prtWeight
  simp only [Costed.val_bind, Costed.val_pure]
  refine ⟨fun w ↦ ?_, fun u huL ↦ hfix u (K.landmarks_subset_reps hL huL) huL, hconst,
    fun u hu hu_notL ↦ ?_⟩
  · obtain ⟨u, hu_rep, hw_bag⟩ := K.bag_cover w
    rw [hconst u hu_rep w hw_bag]
    exact hmap u hu_rep
  · obtain ⟨v, _, hv_in, hv_eq⟩ := hin u hu hu_notL
    exact ⟨v, hv_in, hv_eq⟩

/-- **Theorem (`Prt-Weight`, linear running time, `main.tex:861-863`)**:
`prtWeight` executes in at most `2 * |V| + 2 * |E|` elementary steps (`O(n + m)`). -/
theorem prtWeight_steps_le (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) (defaultLandmark : V) :
    (prtWeight G L K defaultLandmark).steps ≤ 2 * Fintype.card V + 2 * G.edgeFinset.card := by
  unfold prtWeight
  simp only [Costed.steps_bind, Costed.steps_pure, add_zero]
  have h1 := prtWeightFold_steps_le G L K (kernelBFSOrder G L K)
    { assign := fun _ ↦ defaultLandmark, size := fun _ ↦ 0 }
  have hsum_eq : ((kernelBFSOrder G L K).map
      fun u ↦ (K.inNeighbors u).card + (K.bag u).card + 1).sum =
      ∑ u ∈ K.reps, ((K.inNeighbors u).card + (K.bag u).card + 1) := by
    have hto : (kernelBFSOrder G L K).toFinset = K.reps := by
      ext u; rw [List.mem_toFinset, mem_kernelBFSOrder_iff]
    rw [← hto, List.sum_toFinset _ (kernelBFSOrder_nodup G L K)]
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have hbags : ∑ u ∈ K.reps, (K.bag u).card = Fintype.card V := by
    have hdisj : (K.reps : Set V).PairwiseDisjoint K.bag := fun u hu v hv hne ↦
      K.bag_disjoint u hu v hv hne
    rw [← Finset.card_biUnion hdisj]
    have huniv : K.reps.biUnion K.bag = Finset.univ := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact K.bag_cover w
    rw [huniv, Finset.card_univ]
  have hreps_le : ∑ _u ∈ K.reps, 1 ≤ Fintype.card V := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_le_univ K.reps
  have hin_le : ∑ u ∈ K.reps, (K.inNeighbors u).card ≤ 2 * G.edgeFinset.card := by
    calc ∑ u ∈ K.reps, (K.inNeighbors u).card
        ≤ ∑ u ∈ K.reps, G.degree u :=
          Finset.sum_le_sum fun u _ ↦ compactKernel_inDegree_le_degree G hL K u
      _ ≤ ∑ u : V, G.degree u :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  omega

end PrtWeight

/-! ### Branch-and-Bound Lower Bound (`main.tex:953-956`) -/

section BranchAndBoundLowerBound

variable {V : Type*}

/-- **Branch-and-bound lower bound** (`main.tex:953-956`):
if a partial partitioning assigns `a' u` vertices to each landmark `u ∈ L` and any full completion
assigns `a u ≥ a' u` vertices with `∑ u ∈ L, a u = n`, then
`∑ a' u ^ 2 + (n - ∑ a' u) ^ 2 / |L| ≤ ∑ a u ^ 2`. -/
theorem partialPartition_squareSum_lower_bound {L : Finset V} (hL : L.Nonempty)
    {a' a : V → ℕ} {n : ℕ} (hle : ∀ u ∈ L, a' u ≤ a u) (hsum : ∑ u ∈ L, a u = n) :
    (∑ u ∈ L, (a' u : ℝ) ^ 2) +
      ((n : ℝ) - ∑ u ∈ L, (a' u : ℝ)) ^ 2 / (L.card : ℝ) ≤
      ∑ u ∈ L, (a u : ℝ) ^ 2 := by
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  let δ : V → ℝ := fun u ↦ (a u : ℝ) - (a' u : ℝ)
  have hδ_nonneg : ∀ u ∈ L, 0 ≤ δ u := fun u hu ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (hle u hu))
  have hsum_δ : ∑ u ∈ L, δ u = (n : ℝ) - ∑ u ∈ L, (a' u : ℝ) := by
    simp only [δ, Finset.sum_sub_distrib]
    have hsumR : ∑ u ∈ L, (a u : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    rw [hsumR]
  have hcs : (∑ u ∈ L, δ u) ^ 2 ≤ (L.card : ℝ) * ∑ u ∈ L, (δ u) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ ∑ u ∈ L, ∑ v ∈ L, (δ u - δ v) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ u ∈ L, ∑ v ∈ L, (δ u - δ v) ^ 2 =
        2 * (L.card : ℝ) * (∑ u ∈ L, (δ u) ^ 2) - 2 * (∑ u ∈ L, δ u) ^ 2 := by
      have h1 : ∀ u ∈ L, ∑ v ∈ L, (δ u - δ v) ^ 2 =
          (L.card : ℝ) * (δ u) ^ 2 - 2 * δ u * (∑ v ∈ L, δ v) + ∑ v ∈ L, (δ v) ^ 2 := by
        intro u _
        have hterm : ∀ v ∈ L, (δ u - δ v) ^ 2 = (δ u) ^ 2 - 2 * δ u * δ v + (δ v) ^ 2 := by
          intro v _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmul : ∑ u ∈ L, 2 * δ u * (∑ v ∈ L, δ v) = 2 * (∑ u ∈ L, δ u) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmul]; ring
    linarith
  have hcs_div : ((n : ℝ) - ∑ u ∈ L, (a' u : ℝ)) ^ 2 / (L.card : ℝ) ≤ ∑ u ∈ L, (δ u) ^ 2 := by
    rw [← hsum_δ, div_le_iff₀ hLpos]
    linarith
  have hpoint : ∑ u ∈ L, (a' u : ℝ) ^ 2 + ∑ u ∈ L, (δ u) ^ 2 ≤ ∑ u ∈ L, (a u : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have ha'_nn : (0 : ℝ) ≤ (a' u : ℝ) := Nat.cast_nonneg _
    have hδ_nn : 0 ≤ δ u := hδ_nonneg u hu
    have hEq : (a u : ℝ) = (a' u : ℝ) + δ u := by simp [δ]
    rw [hEq]
    nlinarith
  linarith

end BranchAndBoundLowerBound

/-! ### Quadratic Program `AlgPrtQP` (`main.tex:971-987`) -/

section PrtQP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the quadratic program `AlgPrtQP` (`main.tex:968-976`) on a compact
neighborhood kernel `(H_c, φ)`: binary variables `x u v ∈ {0, 1}` for `u ∈ L, v ∈ V_c`, fixing
`x u u = 1` on `L`, assigning every `v ∈ V_c` to a unique landmark, and requiring each non-landmark
`v ∈ V_c \ L` to match at least one in-neighbor `w ∈ N_{H_c}^-(v)`. -/
def IsPrtQPFeasible {G : SimpleGraph V} {L : Finset V} (K : CompactNeighborhoodKernel G L)
    (x : V → V → ℕ) : Prop :=
  (∀ u ∈ L, ∀ v ∈ K.reps, x u v = 0 ∨ x u v = 1) ∧
  (∀ u ∈ L, x u u = 1) ∧
  (∀ v ∈ K.reps, ∑ u ∈ L, x u v = 1) ∧
  (∀ u ∈ L, ∀ v ∈ K.reps, v ∉ L → x u v ≤ ∑ w ∈ K.inNeighbors v, x u w)

/-- Objective function of `AlgPrtQP` (`main.tex:973`):
`∑ u ∈ L, (∑ v ∈ V_c, |φ(v)| * x_{u, v})^2`. -/
def prtQPObjective {G : SimpleGraph V} {L : Finset V} (K : CompactNeighborhoodKernel G L)
    (x : V → V → ℕ) : ℕ :=
  ∑ u ∈ L, (∑ v ∈ K.reps, (K.bag v).card * x u v) ^ 2

/-- Indicator variables `x_{u, v} = 1` iff `assign v = u` (`main.tex:969`). -/
def qpIndicatorOfAssign (assign : V → V) (u v : V) : ℕ :=
  if assign v = u then 1 else 0

/-- Every valid neighborhood partitioning yields a feasible solution to `AlgPrtQP` with identical
square-sum objective (`main.tex:980-987`). -/
theorem isPrtQPFeasible_of_isNeighborhoodPartition {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) {assign : V → V}
    (hpart : IsNeighborhoodPartition G L assign) :
    IsPrtQPFeasible K (qpIndicatorOfAssign assign) ∧
      prtQPObjective K (qpIndicatorOfAssign assign) = pieceSquareSum L assign := by
  have hk := (isNeighborhoodPartition_iff_compactKernel hL K).mp hpart
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u _ v _; unfold qpIndicatorOfAssign; split_ifs <;> simp
  · intro u hu; simp [qpIndicatorOfAssign, hk.2.1 u hu]
  · intro v _
    simp [qpIndicatorOfAssign, hk.1 v]
  · intro u _ v hv hv_notL
    unfold qpIndicatorOfAssign
    split_ifs with hvu
    · obtain ⟨w, hw_in, hw_eq⟩ := hk.2.2.2 v hv hv_notL
      have hterm : (if assign w = u then 1 else 0) = 1 := by simp [hw_eq, hvu]
      calc 1 = if assign w = u then 1 else 0 := hterm.symm
        _ ≤ ∑ w' ∈ K.inNeighbors v, (if assign w' = u then 1 else 0) :=
          Finset.single_le_sum (f := fun w' ↦ if assign w' = u then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hw_in
    · exact Nat.zero_le _
  · rw [prtQPObjective, pieceSquareSum_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    have hdisj : (K.reps.filter fun v ↦ assign v = u : Set V).PairwiseDisjoint K.bag :=
      fun v₁ hv₁ v₂ hv₂ hne ↦
        K.bag_disjoint v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 hne
    have hpiece_eq : piece assign u = (K.reps.filter fun v ↦ assign v = u).biUnion K.bag := by
      ext w
      simp only [mem_piece, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hwu
        obtain ⟨v, hv_rep, hw_bag⟩ := K.bag_cover w
        exact ⟨v, ⟨hv_rep, (hk.2.2.1 v hv_rep w hw_bag).symm.trans hwu⟩, hw_bag⟩
      · rintro ⟨v, ⟨hv_rep, hvu⟩, hw_bag⟩
        exact (hk.2.2.1 v hv_rep w hw_bag).trans hvu
    rw [hpiece_eq, Finset.card_biUnion hdisj]
    have hsum_filt : ∑ v ∈ K.reps, (K.bag v).card * qpIndicatorOfAssign assign u v =
        ∑ v ∈ K.reps.filter fun v ↦ assign v = u, (K.bag v).card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold qpIndicatorOfAssign
      split_ifs <;> simp
    exact hsum_filt

/-- Every feasible solution `x` of `AlgPrtQP` decodes to a valid neighborhood partitioning with
the exact same piece-size square sum (`main.tex:985-987`). -/
theorem exists_isNeighborhoodPartition_of_isPrtQPFeasible {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) {x : V → V → ℕ}
    (hx : IsPrtQPFeasible K x) :
    ∃ assign : V → V,
      IsNeighborhoodPartition G L assign ∧
      (∀ u ∈ L, ∀ v ∈ K.reps, assign v = u ↔ x u v = 1) ∧
      pieceSquareSum L assign = prtQPObjective K x := by
  classical
  obtain ⟨hbin, hdiag, hsum1, hnbr⟩ := hx
  have huniq : ∀ v ∈ K.reps, ∃! u, u ∈ L ∧ x u v = 1 := by
    intro v hv
    have hpos : 0 < ∑ u ∈ L, x u v := by rw [hsum1 v hv]; omega
    obtain ⟨u, huL, hupos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hu1 : x u v = 1 := (hbin u huL v hv).resolve_left hupos
    refine ⟨u, ⟨huL, hu1⟩, fun u' ⟨hu'L, hu'1⟩ ↦ ?_⟩
    by_contra hne
    have hge2 : 2 ≤ ∑ w ∈ L, x w v := by
      calc 2 = x u v + x u' v := by omega
        _ = ∑ w ∈ ({u, u'} : Finset V), x w v := by rw [Finset.sum_pair (Ne.symm hne)]
        _ ≤ ∑ w ∈ L, x w v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.insert_subset huL (Finset.singleton_subset_iff.mpr hu'L))
            (fun _ _ _ ↦ Nat.zero_le _)
    have := hsum1 v hv; omega
  let assignRep : V → V := fun v ↦
    if hv : v ∈ K.reps then Classical.choose (huniq v hv) else v
  let assign : V → V := fun w ↦ assignRep (Classical.choose (K.bag_cover w))
  have hrep_spec : ∀ v ∈ K.reps, assignRep v ∈ L ∧ x (assignRep v) v = 1 := fun v hv ↦ by
    simp only [assignRep, hv, ↓reduceDIte]
    exact (Classical.choose_spec (huniq v hv)).1
  have hrep_iff : ∀ u ∈ L, ∀ v ∈ K.reps, assignRep v = u ↔ x u v = 1 := by
    intro u huL v hv
    constructor
    · rintro rfl; exact (hrep_spec v hv).2
    · intro hx1
      have hu := (Classical.choose_spec (huniq v hv)).2 u ⟨huL, hx1⟩
      simp only [assignRep, hv, ↓reduceDIte]
      exact hu.symm
  have hbag_const : ∀ u ∈ K.reps, ∀ w ∈ K.bag u, assign w = assignRep u := by
    intro u hu w hw
    dsimp only [assign]
    have hc := Classical.choose_spec (K.bag_cover w)
    have hEq : Classical.choose (K.bag_cover w) = u := by
      by_contra hne
      exact Finset.disjoint_left.mp (K.bag_disjoint _ hc.1 u hu hne) hc.2 hw
    rw [hEq]
  have hassign_rep : ∀ u ∈ K.reps, assign u = assignRep u :=
    fun u hu ↦ hbag_const u hu u (K.self_mem_bag u hu)
  have hpart : IsNeighborhoodPartition G L assign := by
    rw [isNeighborhoodPartition_iff_compactKernel hL K]
    refine ⟨fun w ↦ ?_, fun u huL ↦ ?_, fun u hu w hw ↦ ?_, fun u hu hu_notL ↦ ?_⟩
    · have hc := Classical.choose_spec (K.bag_cover w)
      exact (hrep_spec _ hc.1).1
    · have hu_rep : u ∈ K.reps := K.landmarks_subset_reps hL huL
      rw [hassign_rep u hu_rep]
      exact (hrep_iff u huL u hu_rep).mpr (hdiag u huL)
    · rw [hbag_const u hu w hw, hassign_rep u hu]
    · set l := assignRep u
      have hlL : l ∈ L := (hrep_spec u hu).1
      have hxlu : x l u = 1 := (hrep_spec u hu).2
      have hge1 : 1 ≤ ∑ w ∈ K.inNeighbors u, x l w := hxlu ▸ hnbr l hlL u hu hu_notL
      have hne0 : ∑ w ∈ K.inNeighbors u, x l w ≠ 0 := by omega
      obtain ⟨w, hw_in, hw_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hw_rep : w ∈ K.reps := K.inNeighbor_mem_reps hw_in
      have hxlw : x l w = 1 := (hbin l hlL w hw_rep).resolve_left hw_ne0
      refine ⟨w, hw_in, ?_⟩
      rw [hassign_rep w hw_rep, hassign_rep u hu]
      exact (hrep_iff l hlL w hw_rep).mpr hxlw
  have hobj_eq : prtQPObjective K x = pieceSquareSum L assign := by
    have heq_ind : ∀ u ∈ L, ∀ v ∈ K.reps, x u v = qpIndicatorOfAssign assign u v := by
      intro u huL v hv
      unfold qpIndicatorOfAssign
      rw [hassign_rep v hv]
      by_cases h1 : x u v = 1
      · simp [h1, (hrep_iff u huL v hv).mpr h1]
      · have h0 : x u v = 0 := (hbin u huL v hv).resolve_right h1
        have hne : assignRep v ≠ u := fun heq ↦ h1 ((hrep_iff u huL v hv).mp heq)
        simp [h0, hne]
    have hsame : prtQPObjective K x = prtQPObjective K (qpIndicatorOfAssign assign) := by
      unfold prtQPObjective
      refine Finset.sum_congr rfl fun u huL ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun v hv ↦ by rw [heq_ind u huL v hv]
    rw [hsame]
    exact (isPrtQPFeasible_of_isNeighborhoodPartition hL K hpart).2
  exact ⟨assign, hpart, fun u huL v hv ↦ by rw [hassign_rep v hv]; exact hrep_iff u huL v hv,
    hobj_eq.symm⟩

end PrtQP

end Papers.arxiv_2112_10973
