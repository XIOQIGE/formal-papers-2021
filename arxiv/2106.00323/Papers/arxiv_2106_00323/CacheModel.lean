module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongnan Ye, Chundong Wang, "Boosting the
   Search Performance of B+-tree for Non-volatile Memory with Sentinels", arXiv:2106.00323,
   https://arxiv.org/abs/2106.00323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.Basic
public import Papers.arxiv_2106_00323.Search

/-!
# Cache-Line Access Traces, Paging Cost, and Read-Amplification Analysis

Formalizes the cache-miss and read-amplification analysis from Chongnan Ye and Chundong Wang,
*Boosting the Search Performance of B+-tree for Non-volatile Memory with Sentinels*
(`arXiv:2106.00323`, Section 1, Section 2.3, Section 3, and Section 3.1).

We model node memory accesses at cache-line granularity (`NodeCacheLine`), connect execution traces
directly to the canonical paging problem `Cslib.DataStructure.Paging.problem` from
`CslibFrontier.DataStructure.Paging.Basic`, and prove exact cold-cache miss counts for both
baseline sorted linear search and Algorithm 1 (*Search With Sentinel Array*).

## Main definitions

- `Papers.arxiv_2106_00323.NodeCacheLine`: disjoint address space of sentinel and data cache
  lines for a B+-tree node.
- `Papers.arxiv_2106_00323.coldCacheStates`: greedy no-eviction cache trajectory on a request
  trace.
- `Papers.arxiv_2106_00323.linearSearchWithTrace`: sorted linear search returning both lookup
  result and exact cache-line access trace.
- `Papers.arxiv_2106_00323.sentinelSearchWithTrace`: Algorithm 1 returning both lookup result
  and exact sentinel + data cache-line access trace.

## Main results

- `Papers.arxiv_2106_00323.coldCacheStates_valid`,
  `Papers.arxiv_2106_00323.coldCacheStates_cost`, and
  `Papers.arxiv_2106_00323.le_scheduleCost_of_validSchedule`: exact compulsory-miss optimality
  characterization in `Cslib.DataStructure.Paging.problem`.
- `Papers.arxiv_2106_00323.linearSearchWithTrace_fst` and
  `Papers.arxiv_2106_00323.sentinelSearchWithTrace_fst`: trace-instrumented searches return the
  exact lookup result.
- `Papers.arxiv_2106_00323.linearSearch_misses_of_getElem` and
  `Papers.arxiv_2106_00323.linearSearch_worst_case_misses`: linear search touches `j / c + 1`
  cache lines for index `j`, and `m = lineCount c entries.length` cache lines in the worst case.
- `Papers.arxiv_2106_00323.sentinelSearch_misses_le` and
  `Papers.arxiv_2106_00323.sentinelSearch_worst_case_misses`: Algorithm 1 touches at most
  `lineCount s m + 1` cache lines, attaining equality in the worst case for `s ≥ 2, m ≥ 2`.
- `Papers.arxiv_2106_00323.sentinel_reduces_worst_case_misses`: strict worst-case paging-cost
  reduction whenever `m ≤ (m - 2) * s`.
- `Papers.arxiv_2106_00323.paper_512B_node_analysis`,
  `Papers.arxiv_2106_00323.paper_2KB_node_analysis`, and
  `Papers.arxiv_2106_00323.paper_fig4_example_key_140`: concrete node realizations of the
  paper's 512B, 2KB (32 vs. 5 misses), and key-140 (4 vs. 2 misses) analyses
  (`main.tex:165, 226`).
-/

public section

namespace Papers.arxiv_2106_00323

universe u v

/-! ### Cache-Line Address Space and Cold-Cache Paging Model -/

/-- Cache-line address space for a B+-tree node augmented with a Sentinel Array:
`sentinel l` addresses the `l`-th cache line of the Sentinel Array, and `data l` addresses the
`l`-th cache line of KV pairs (`main.tex:165, 226`). -/
inductive NodeCacheLine : Type
  | sentinel (lineIdx : ℕ)
  | data (lineIdx : ℕ)
  deriving DecidableEq, Repr

/-- Greedy insert-on-miss cache trajectory for a request sequence starting from cache state `s`. -/
@[expose] def coldCacheStates (s : Finset NodeCacheLine) :
    List NodeCacheLine → List (Finset NodeCacheLine)
  | [] => []
  | r :: rs =>
    let s' := insert r s
    s' :: coldCacheStates s' rs

/-- Length of `coldCacheStates s reqs` equals `reqs.length`. -/
@[simp] theorem coldCacheStates_length (s : Finset NodeCacheLine) (reqs : List NodeCacheLine) :
    (coldCacheStates s reqs).length = reqs.length := by
  induction reqs generalizing s with
  | nil => simp [coldCacheStates]
  | cons r rs ih => simp [coldCacheStates, ih]

/-- Whenever the working set `s ∪ reqs.toFinset` fits in a cache of capacity `K`, the greedy
insert-on-miss trajectory is a valid schedule for `Cslib.DataStructure.Paging.problem`. -/
theorem coldCacheStates_valid (K : ℕ) (s : Finset NodeCacheLine) (reqs : List NodeCacheLine)
    (hfit : (s ∪ reqs.toFinset).card ≤ K) :
    (Cslib.DataStructure.Paging.problem NodeCacheLine K).ValidSchedule s reqs
      (coldCacheStates s reqs) := by
  induction reqs generalizing s with
  | nil =>
    exact Cslib.DataStructure.Online.Problem.validSchedule_nil
      (Cslib.DataStructure.Paging.problem NodeCacheLine K) s
  | cons r rs ih =>
    rw [coldCacheStates, Cslib.DataStructure.Online.Problem.validSchedule_cons]
    have hUnion : insert r s ∪ rs.toFinset = s ∪ (r :: rs).toFinset := by
      ext x
      simp
    have hstep : Cslib.DataStructure.Paging.ValidStep K s r (insert r s) := by
      by_cases hr : r ∈ s
      · rw [Finset.insert_eq_of_mem hr]
        have hs : s.card ≤ K :=
          le_trans (Finset.card_le_card Finset.subset_union_left) hfit
        exact Cslib.DataStructure.Paging.validStep_hit hs hr
      · have hlt : s.card < (insert r s).card := by
          rw [Finset.card_insert_of_notMem hr]
          exact Nat.lt_succ_self s.card
        have hle : (insert r s).card ≤ K := by
          refine le_trans (Finset.card_le_card ?_) hfit
          rw [← hUnion]
          exact Finset.subset_union_left
        exact Cslib.DataStructure.Paging.validStep_insert (lt_of_lt_of_le hlt hle) hr
    refine ⟨hstep, ih (insert r s) ?_⟩
    rwa [hUnion]

/-- Exact paging cost of `coldCacheStates s reqs`: equals the number of newly accessed cache lines
`(reqs.toFinset \ s).card`. -/
theorem coldCacheStates_cost (K : ℕ) (s : Finset NodeCacheLine) (reqs : List NodeCacheLine) :
    (Cslib.DataStructure.Paging.problem NodeCacheLine K).scheduleCost s reqs
      (coldCacheStates s reqs) = (reqs.toFinset \ s).card := by
  induction reqs generalizing s with
  | nil =>
    rw [coldCacheStates, Cslib.DataStructure.Online.Problem.scheduleCost_nil]
    simp
  | cons r rs ih =>
    rw [coldCacheStates, Cslib.DataStructure.Online.Problem.scheduleCost_cons, ih]
    by_cases hr : r ∈ s
    · have hcost :
          (Cslib.DataStructure.Paging.problem NodeCacheLine K).stepCost s r (insert r s) = 0 :=
        Cslib.DataStructure.Paging.stepCost_of_mem (s' := insert r s) hr
      rw [hcost, Nat.zero_add, Finset.insert_eq_of_mem hr]
      congr 1
      ext x
      simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxs⟩
        exact ⟨Or.inr hx, hxs⟩
      · rintro ⟨rfl | hx, hxs⟩
        · exact absurd hr hxs
        · exact ⟨hx, hxs⟩
    · have hcost :
          (Cslib.DataStructure.Paging.problem NodeCacheLine K).stepCost s r (insert r s) = 1 :=
        Cslib.DataStructure.Paging.stepCost_of_notMem (s' := insert r s) hr
      rw [hcost]
      have hnotmem : r ∉ rs.toFinset \ insert r s := by simp
      have hset : (r :: rs).toFinset \ s = insert r (rs.toFinset \ insert r s) := by
        ext x
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxs⟩
          · exact Or.inl rfl
          · by_cases hxr : x = r
            · exact Or.inl hxr
            · exact Or.inr ⟨hx, fun h ↦ by rcases h with rfl | hxs' <;> contradiction⟩
        · rintro (rfl | ⟨hx, hnot⟩)
          · exact ⟨Or.inl rfl, hr⟩
          · exact ⟨Or.inr hx, fun hxs ↦ hnot (Or.inr hxs)⟩
      rw [hset, Finset.card_insert_of_notMem hnotmem]
      omega

/-- Universal compulsory-miss lower bound: for any cache capacity `K` and any valid paging schedule
starting at cache `s`, the total cache-miss cost is at least `(reqs.toFinset \ s).card`. -/
theorem le_scheduleCost_of_validSchedule (K : ℕ) {s : Finset NodeCacheLine}
    {reqs : List NodeCacheLine} {states : List (Finset NodeCacheLine)}
    (hv : (Cslib.DataStructure.Paging.problem NodeCacheLine K).ValidSchedule s reqs states) :
    (reqs.toFinset \ s).card ≤
      (Cslib.DataStructure.Paging.problem NodeCacheLine K).scheduleCost s reqs states := by
  induction reqs generalizing s states with
  | nil =>
    cases states with
    | nil =>
      simp
    | cons _ _ =>
      have hlen := hv.length_eq
      simp at hlen
  | cons r rs ih =>
    cases states with
    | nil =>
      have hlen := hv.length_eq
      simp at hlen
    | cons s' ss =>
      rw [Cslib.DataStructure.Online.Problem.validSchedule_cons] at hv
      rcases hv with ⟨hstep, hrest⟩
      rw [Cslib.DataStructure.Online.Problem.scheduleCost_cons]
      have hih := ih hrest
      by_cases hr : r ∈ s
      · have heq : s' = s := Cslib.DataStructure.Paging.validStep_hit_eq hstep hr
        have hsub : (r :: rs).toFinset \ s ⊆ rs.toFinset \ s' := by
          intro x hx
          rw [heq]
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          rcases hx with ⟨rfl | hxr, hxs⟩
          · exact absurd hr hxs
          · exact ⟨hxr, hxs⟩
        have hcard : ((r :: rs).toFinset \ s).card ≤ (rs.toFinset \ s').card :=
          Finset.card_le_card hsub
        omega
      · have hsub' : s' ⊆ insert r s := Cslib.DataStructure.Paging.validStep_miss_subset hstep hr
        have hcost :
            (Cslib.DataStructure.Paging.problem NodeCacheLine K).stepCost s r s' = 1 :=
          Cslib.DataStructure.Paging.stepCost_of_notMem (s' := s') hr
        have hsub : (r :: rs).toFinset \ s ⊆ insert r (rs.toFinset \ s') := by
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          rcases hx with ⟨rfl | hxr, hxs⟩
          · exact Or.inl rfl
          · by_cases hxeq : x = r
            · exact Or.inl hxeq
            · refine Or.inr ⟨hxr, fun hxs' ↦ ?_⟩
              rcases Finset.mem_insert.1 (hsub' hxs') with hxr' | hxs''
              · exact hxeq hxr'
              · exact hxs hxs''
        have hcard : ((r :: rs).toFinset \ s).card ≤ (rs.toFinset \ s').card + 1 :=
          le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        rw [hcost]
        omega

/-- Cold-cache miss cost starting from an empty cache `∅` equals `reqs.toFinset.card`. -/
theorem coldCacheStates_cost_empty (K : ℕ) (reqs : List NodeCacheLine) :
    (Cslib.DataStructure.Paging.problem NodeCacheLine K).scheduleCost ∅ reqs
      (coldCacheStates ∅ reqs) = reqs.toFinset.card := by
  simpa using coldCacheStates_cost K ∅ reqs

/-! ### Instrumented Baseline Linear Search -/

/-- Sorted linear search loop tracking every accessed data cache line (`main.tex:98-102, 226`). -/
@[expose] def linearSearchLoop {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (key : α) :
    ℕ → List (α × β) → Option β × List NodeCacheLine
  | _, [] => (none, [])
  | idx, (k, v) :: rest =>
    let line := NodeCacheLine.data (idx / c)
    if key < k then
      (none, [line])
    else if k = key then
      (some v, [line])
    else
      let res := linearSearchLoop c key (idx + 1) rest
      (res.1, line :: res.2)

/-- Baseline sorted linear search returning both the lookup result and the exact cache-line
access trace. -/
@[expose] def linearSearchWithTrace {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (key : α) : Option β × List NodeCacheLine :=
  linearSearchLoop c key 0 entries

private theorem linearSearchLoop_fst {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (key : α) :
    ∀ (idx : ℕ) (l : List (α × β)), l.IsSortedAssoc →
      (linearSearchLoop c key idx l).1 = List.lookup key l
  | _, [], _ => rfl
  | idx, (k, v) :: rest, h => by
    rw [List.isSortedAssoc_cons_iff] at h
    unfold linearSearchLoop
    split_ifs with hlt heq
    · have hne : key ≠ k := ne_of_lt hlt
      rw [List.lookup_cons_of_ne hne]
      exact (List.lookup_eq_none_of_forall_ne fun p hp ↦
        ne_of_gt (lt_trans hlt (h.1 p hp))).symm
    · subst heq
      simp
    · have hne : key ≠ k := Ne.symm heq
      rw [List.lookup_cons_of_ne hne]
      exact linearSearchLoop_fst c key (idx + 1) rest h.2

/-- Baseline sorted linear search returns `List.lookup key entries` on any sorted node. -/
theorem linearSearchWithTrace_fst {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    (linearSearchWithTrace c entries key).1 = List.lookup key entries :=
  linearSearchLoop_fst c key 0 entries h

private theorem linearSearchLoop_trace_subset {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) (key : α) :
    ∀ (idx : ℕ) (l : List (α × β)),
      ∀ x ∈ (linearSearchLoop c key idx l).2,
        ∃ d, x = NodeCacheLine.data d ∧ idx / c ≤ d ∧ d < lineCount c (idx + l.length)
  | _, [], _, hx => by simp [linearSearchLoop] at hx
  | idx, (k, v) :: rest, x, hx => by
    unfold linearSearchLoop at hx
    split_ifs at hx with hlt heq
    · simp only [List.mem_singleton] at hx
      refine ⟨idx / c, hx, le_rfl, div_lt_lineCount hc (by simp)⟩
    · simp only [List.mem_singleton] at hx
      refine ⟨idx / c, hx, le_rfl, div_lt_lineCount hc (by simp)⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · refine ⟨idx / c, rfl, le_rfl, div_lt_lineCount hc (by simp)⟩
      · rcases linearSearchLoop_trace_subset hc key (idx + 1) rest x hx' with
          ⟨d, rfl, hdlo, hdhi⟩
        refine ⟨d, rfl, le_trans (Nat.div_le_div_right (Nat.le_succ idx)) hdlo, ?_⟩
        have hlen : idx + 1 + rest.length = idx + ((k, v) :: rest).length := by
          simp
          omega
        rwa [hlen] at hdhi

/-- Baseline linear search accesses at most `lineCount c entries.length` distinct cache lines. -/
theorem linearSearch_misses_le {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) (key : α) :
    (linearSearchWithTrace c entries key).2.toFinset.card ≤ lineCount c entries.length := by
  have hsub :
      (linearSearchWithTrace c entries key).2.toFinset ⊆
        (Finset.range (lineCount c entries.length)).image NodeCacheLine.data := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases linearSearchLoop_trace_subset hc key 0 entries x hx with ⟨d, rfl, _, hdhi⟩
    simp only [Nat.zero_add] at hdhi
    exact Finset.mem_image.2 ⟨d, Finset.mem_range.2 hdhi, rfl⟩
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simp))

private theorem linearSearchLoop_trace_of_getElem {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (key : α) :
    ∀ (idx : ℕ) (l : List (α × β)), l.IsSortedAssoc → ∀ {j : ℕ} (hj : j < l.length),
      l[j].1 = key →
      (linearSearchLoop c key idx l).2 =
        (List.range (j + 1)).map (fun t ↦ NodeCacheLine.data ((idx + t) / c))
  | _, [], _, _, hj, _ => by simp at hj
  | idx, (k, v) :: rest, h, j, hj, hk => by
    rw [List.isSortedAssoc_cons_iff] at h
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hk
      subst hk
      simp [linearSearchLoop, List.range_succ]
    | succ j' =>
      simp only [List.getElem_cons_succ] at hk
      have hj' : j' < rest.length := by simpa using hj
      have hklt : k < key := by
        rw [← hk]
        exact h.1 rest[j'] (List.getElem_mem hj')
      have hnotlt : ¬ key < k := not_lt_of_gt hklt
      have hne : k ≠ key := ne_of_lt hklt
      unfold linearSearchLoop
      simp only [hnotlt, ↓reduceIte, hne]
      rw [linearSearchLoop_trace_of_getElem c key (idx + 1) rest h.2 hj' hk]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_def]
      congr 2
      omega

/-- Exact cache-line miss count for baseline linear search when `entries[j].1 = key`
(`main.tex:160, 226`): accesses every data cache line `0, 1, ..., j / c`, incurring exactly
`j / c + 1` cold cache misses. -/
theorem linearSearch_misses_of_getElem {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) {entries : List (α × β)} (h : entries.IsSortedAssoc) {j : ℕ}
    (hj : j < entries.length) {key : α} (hk : entries[j].1 = key) :
    (linearSearchWithTrace c entries key).2.toFinset.card = j / c + 1 := by
  have htrace :
      (linearSearchWithTrace c entries key).2 =
        (List.range (j + 1)).map (fun t ↦ NodeCacheLine.data (t / c)) := by
    simpa [linearSearchWithTrace] using
      linearSearchLoop_trace_of_getElem c key 0 entries h hj hk
  have hfinset :
      (linearSearchWithTrace c entries key).2.toFinset =
        (Finset.range (j / c + 1)).image NodeCacheLine.data := by
    rw [htrace]
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / c, ?_, rfl⟩
      have hle : t / c ≤ j / c := Nat.div_le_div_right (Nat.le_of_lt_succ ht)
      omega
    · rintro ⟨d, hd, rfl⟩
      refine ⟨d * c, ?_, ?_⟩
      · have hle : d ≤ j / c := Nat.le_of_lt_succ hd
        have hmul : d * c ≤ j / c * c := Nat.mul_le_mul_right c hle
        have hdiv : j / c * c ≤ j := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le j c
        omega
      · rw [Nat.mul_div_cancel _ hc]
  rw [hfinset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_range]

/-- Worst-case cache misses of baseline linear search (`main.tex:165`): searching for the largest
key in a non-empty sorted node incurs exactly `lineCount c entries.length` cold cache misses. -/
theorem linearSearch_worst_case_misses {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) {entries : List (α × β)} (h : entries.IsSortedAssoc) (hne : entries ≠ []) :
    (linearSearchWithTrace c entries
        (entries[entries.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.2 hne)
          Nat.zero_lt_one)).1).2.toFinset.card =
      lineCount c entries.length := by
  have hpos : 0 < entries.length := List.length_pos_iff_ne_nil.2 hne
  rw [linearSearch_misses_of_getElem hc h (Nat.sub_lt hpos Nat.zero_lt_one) rfl,
    lineCount_eq_sub_one_div_add_one hc hpos]

/-! ### Instrumented Algorithm 1 (Search With Sentinel Array) -/

/-- Instrumented sentinel-array loop of Algorithm 1 (`main.tex:234-241`), returning the selected
cache-line index together with the exact trace of sentinel cache lines accessed (`i / s`). -/
@[expose] def alg1TraceLoop {α : Type u} [LinearOrder α] (s : ℕ) (sentinels : List α) (key : α)
    (i lineIdx : ℕ) : ℕ × List NodeCacheLine :=
  if h : i < sentinels.length then
    let sline := NodeCacheLine.sentinel (i / s)
    if key < sentinels[i] then
      (lineIdx, [sline])
    else
      let res := alg1TraceLoop s sentinels key (i + 1) (lineIdx + 1)
      (res.1, sline :: res.2)
  else
    (lineIdx, [])
termination_by sentinels.length - i

/-- Full trace-instrumented Algorithm 1 (*Search With Sentinel Array*, `main.tex:165, 226,
228-244`): probes the Sentinel Array (`s` sentinels per cache line), then scans the single target
data cache line (`c` KV pairs per cache line), recording every accessed cache line. -/
@[expose] def sentinelSearchWithTrace {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) :
    Option β × List NodeCacheLine :=
  let probe := alg1TraceLoop s sentinels key 1 0
  let lineEntries := cacheLine c entries probe.1
  let result := List.lookup key lineEntries
  let dataTrace := if lineEntries = [] then [] else [NodeCacheLine.data probe.1]
  (result, probe.2 ++ dataTrace)

private theorem alg1TraceLoop_fst {α : Type u} [LinearOrder α] (s : ℕ) (sentinels : List α)
    (key : α) (i lineIdx : ℕ) :
    (alg1TraceLoop s sentinels key i lineIdx).1 =
      lineIdx + ((sentinels.drop i).takeWhile fun x ↦ decide (¬ key < x)).length := by
  unfold alg1TraceLoop
  dsimp only
  split_ifs with h hlt
  · rw [List.drop_eq_getElem_cons h, List.takeWhile_cons]
    simp [hlt]
  · rw [List.drop_eq_getElem_cons h, List.takeWhile_cons]
    have hdec : decide (¬ key < sentinels[i]) = true := by simp [hlt]
    rw [hdec]
    simp only [↓reduceIte, List.length_cons]
    rw [alg1TraceLoop_fst s sentinels key (i + 1) (lineIdx + 1)]
    omega
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
    simp
termination_by sentinels.length - i

/-- The instrumented sentinel search returns the exact same lookup result as
`sentinelSearchLine`. -/
theorem sentinelSearchWithTrace_fst {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) :
    (sentinelSearchWithTrace c s entries sentinels key).1 =
      sentinelSearchLine c entries sentinels key := by
  unfold sentinelSearchWithTrace
  dsimp only
  rw [sentinelSearchLine_eq_lookup_cacheLine, alg1TraceLoop_fst, Nat.zero_add]
  rfl

/-- On any sorted node with `c > 0`, `sentinelSearchWithTrace` returns `List.lookup key entries`. -/
theorem sentinelSearchWithTrace_fst_eq_lookup {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) (s : ℕ) {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    (sentinelSearchWithTrace c s entries (sentinelArray c entries) key).1 =
      List.lookup key entries := by
  rw [sentinelSearchWithTrace_fst, alg1_search_eq_lookup hc h key]

private theorem alg1TraceLoop_snd_mem {α : Type u} [LinearOrder α] {s : ℕ} (hs : 0 < s)
    (sentinels : List α) (key : α) (i lineIdx : ℕ) :
    ∀ x ∈ (alg1TraceLoop s sentinels key i lineIdx).2,
      ∃ l < lineCount s sentinels.length, x = NodeCacheLine.sentinel l := by
  unfold alg1TraceLoop
  split_ifs with h hlt
  · intro x hx
    simp only [List.mem_singleton] at hx
    exact ⟨i / s, div_lt_lineCount hs h, hx⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨i / s, div_lt_lineCount hs h, rfl⟩
    · exact alg1TraceLoop_snd_mem hs sentinels key (i + 1) (lineIdx + 1) x hx'
  · intro x hx
    simp at hx
termination_by sentinels.length - i

/-- General cache-miss upper bound for Algorithm 1 (`main.tex:165`):
searching a sorted node of `m = lineCount c entries.length` cache lines with `s > 0` sentinels
per cache line accesses at most `lineCount s m + 1` distinct cache lines (at most `lineCount s m`
sentinel cache lines plus at most `1` data cache line). -/
theorem sentinelSearch_misses_le {α : Type u} {β : Type v} [LinearOrder α] {c s : ℕ}
    (hc : 0 < c) (hs : 0 < s) (entries : List (α × β)) (key : α) :
    (sentinelSearchWithTrace c s entries (sentinelArray c entries) key).2.toFinset.card ≤
      lineCount s (lineCount c entries.length) + 1 := by
  unfold sentinelSearchWithTrace
  set sent := sentinelArray c entries
  set b := (alg1TraceLoop s sent key 1 0).1
  set sSet := (Finset.range (lineCount s (lineCount c entries.length))).image NodeCacheLine.sentinel
  have hsub :
      ((alg1TraceLoop s sent key 1 0).2 ++
          if cacheLine c entries b = [] then [] else [NodeCacheLine.data b]).toFinset ⊆
        insert (NodeCacheLine.data b) sSet := by
    intro x hx
    rw [List.mem_toFinset, List.mem_append] at hx
    rcases hx with hxS | hxD
    · rcases alg1TraceLoop_snd_mem hs sent key 1 0 x hxS with ⟨l, hl, rfl⟩
      rw [sentinelArray_length hc] at hl
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_range.2 hl, rfl⟩)
    · split_ifs at hxD with hnil
      · simp at hxD
      · simp only [List.mem_singleton] at hxD
        exact hxD ▸ Finset.mem_insert_self _ _
  have hcard :
      (insert (NodeCacheLine.data b) sSet).card ≤
        lineCount s (lineCount c entries.length) + 1 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    have hsCard : sSet.card ≤ lineCount s (lineCount c entries.length) :=
      le_trans Finset.card_image_le (by simp)
    omega
  exact le_trans (Finset.card_le_card hsub) hcard

private theorem takeWhile_eq_self_of_forall {γ : Type*} (p : γ → Bool) :
    ∀ (l : List γ), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = true := h x (List.mem_cons_self)
    rw [List.takeWhile_cons, hx]
    simp only [↓reduceIte]
    exact congrArg (x :: ·) (takeWhile_eq_self_of_forall p xs
      fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem alg1TraceLoop_snd_of_ge_all {α : Type u} [LinearOrder α] (s : ℕ)
    (sentinels : List α) (key : α) (hge : ∀ j (hj : j < sentinels.length), sentinels[j] ≤ key)
    (i lineIdx : ℕ) :
    (alg1TraceLoop s sentinels key i lineIdx).2 =
      (List.range (sentinels.length - i)).map
        (fun t ↦ NodeCacheLine.sentinel ((i + t) / s)) := by
  unfold alg1TraceLoop
  dsimp only
  split_ifs with h hlt
  · exact absurd hlt (not_lt_of_ge (hge i h))
  · dsimp only
    rw [alg1TraceLoop_snd_of_ge_all s sentinels key hge (i + 1) (lineIdx + 1)]
    have hsub : sentinels.length - i = (sentinels.length - (i + 1)) + 1 := by omega
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_def]
    congr 2
    omega
  · have hzero : sentinels.length - i = 0 := by omega
    rw [hzero]
    simp
termination_by sentinels.length - i

/-- Exact worst-case cache misses of Algorithm 1 (`main.tex:165`):
when each sentinel cache line holds `s ≥ 2` sentinels and the node spans `m ≥ 2` cache lines,
searching for the largest key scans all `lineCount s m` sentinel cache lines plus `1` data cache
line, incurring **exact** cold-cache miss count `lineCount s m + 1`. -/
theorem sentinelSearch_worst_case_misses {α : Type u} {β : Type v} [LinearOrder α] {c s : ℕ}
    (hc : 0 < c) (hs : 2 ≤ s) {entries : List (α × β)} (h : entries.IsSortedAssoc)
    (hm : 2 ≤ lineCount c entries.length) :
    (sentinelSearchWithTrace c s entries (sentinelArray c entries)
        (entries[entries.length - 1]'(Nat.sub_lt
          ((lineCount_pos_iff hc).1 (by omega)) Nat.zero_lt_one)).1).2.toFinset.card =
      lineCount s (lineCount c entries.length) + 1 := by
  have hspos : 0 < s := by omega
  have hpos : 0 < entries.length := (lineCount_pos_iff hc).1 (by omega)
  set key := (entries[entries.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).1
  set sent := sentinelArray c entries
  have hsentLen : sent.length = lineCount c entries.length := sentinelArray_length hc entries
  have hge : ∀ j (hj : j < sent.length), sent[j] ≤ key := by
    intro j hj
    rw [sentinelArray_getElem hc entries hj]
    have hjlt : j * c < entries.length := (lt_lineCount_iff hc).1 (by rwa [← hsentLen])
    have hle : j * c ≤ entries.length - 1 := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · simp [key, heq]
    · exact le_of_lt (List.pairwise_iff_getElem.1 h.pairwise _ _ hjlt
        (Nat.sub_lt hpos Nat.zero_lt_one) hlt)
  have hprobe_fst : (alg1TraceLoop s sent key 1 0).1 = sent.length - 1 := by
    rw [alg1TraceLoop_fst, Nat.zero_add]
    have htw : ((sent.drop 1).takeWhile fun x ↦ decide (¬ key < x)) = sent.drop 1 := by
      apply takeWhile_eq_self_of_forall
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨t, ht, rfl⟩
      simp only [List.getElem_drop, decide_eq_true_eq]
      exact not_lt_of_ge (hge (1 + t) (by rw [List.length_drop] at ht; omega))
    rw [htw, List.length_drop]
  have hprobe_snd :
      (alg1TraceLoop s sent key 1 0).2 =
        (List.range (sent.length - 1)).map (fun t ↦ NodeCacheLine.sentinel ((1 + t) / s)) :=
    alg1TraceLoop_snd_of_ge_all s sent key hge 1 0
  have hline_ne : cacheLine c entries (sent.length - 1) ≠ [] := by
    rw [cacheLine_ne_nil_iff hc, ← hsentLen]
    omega
  set sSet := (Finset.range (lineCount s (lineCount c entries.length))).image NodeCacheLine.sentinel
  have hfinset :
      (sentinelSearchWithTrace c s entries sent key).2.toFinset =
        insert (NodeCacheLine.data (sent.length - 1)) sSet := by
    unfold sentinelSearchWithTrace
    dsimp only
    rw [hprobe_fst, hprobe_snd]
    simp only [hline_ne, ↓reduceIte]
    ext x
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_toFinset, List.mem_map,
      List.mem_range, sSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · refine Or.inr ⟨(1 + t) / s, ?_, rfl⟩
        rw [← hsentLen]
        exact div_lt_lineCount hspos (by omega)
      · exact Or.inl rfl
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact Or.inr rfl
      · refine Or.inl ?_
        rw [lt_lineCount_iff hspos, ← hsentLen] at hl
        rcases Nat.eq_zero_or_pos l with rfl | hlpos
        · refine ⟨0, by omega, ?_⟩
          have hdiv : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv]
        · refine ⟨l * s - 1, ?_, ?_⟩
          · have hls : 1 ≤ l * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
            omega
          · have hls : 1 ≤ l * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
            have hadd : 1 + (l * s - 1) = l * s := by omega
            rw [hadd, Nat.mul_div_cancel _ hspos]
  rw [hfinset]
  have hnotmem : NodeCacheLine.data (sent.length - 1) ∉ sSet := by
    simp only [sSet, Finset.mem_image]
    rintro ⟨_, _, hcontra⟩
    cases hcontra
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_range]

/-- Strict worst-case paging-cost reduction (`main.tex:165`):
under `Cslib.DataStructure.Paging.problem NodeCacheLine K` starting from a cold cache `∅`,
whenever `s ≥ 2`, `m = lineCount c entries.length ≥ 2`, `m ≤ (m - 2) * s`, and `m ≤ K`,
Algorithm 1 returns the exact same value as linear search while incurring strictly fewer cache
misses in the worst case (`lineCount s m + 1 < m`). -/
theorem sentinel_reduces_worst_case_misses {α : Type u} {β : Type v} [LinearOrder α] {c s K : ℕ}
    (hc : 0 < c) (hs : 2 ≤ s) {entries : List (α × β)} (h : entries.IsSortedAssoc)
    (hm : 2 ≤ lineCount c entries.length)
    (hthresh : lineCount c entries.length ≤ (lineCount c entries.length - 2) * s)
    (hK : lineCount c entries.length ≤ K) :
    let hpos : 0 < entries.length := (lineCount_pos_iff hc).1 (by omega)
    let key := (entries[entries.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).1
    let sTrace := (sentinelSearchWithTrace c s entries (sentinelArray c entries) key).2
    let lTrace := (linearSearchWithTrace c entries key).2
    (Cslib.DataStructure.Paging.problem NodeCacheLine K).ValidSchedule ∅ sTrace
        (coldCacheStates ∅ sTrace) ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine K).ValidSchedule ∅ lTrace
        (coldCacheStates ∅ lTrace) ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine K).scheduleCost ∅ sTrace
          (coldCacheStates ∅ sTrace) <
        (Cslib.DataStructure.Paging.problem NodeCacheLine K).scheduleCost ∅ lTrace
          (coldCacheStates ∅ lTrace) := by
  have hspos : 0 < s := by omega
  have hpos : 0 < entries.length := (lineCount_pos_iff hc).1 (by omega)
  have hne : entries ≠ [] := List.ne_nil_of_length_pos hpos
  dsimp only
  set key := (entries[entries.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).1
  set sTrace := (sentinelSearchWithTrace c s entries (sentinelArray c entries) key).2
  set lTrace := (linearSearchWithTrace c entries key).2
  have hsCard : sTrace.toFinset.card = lineCount s (lineCount c entries.length) + 1 :=
    sentinelSearch_worst_case_misses hc hs h hm
  have hlCard : lTrace.toFinset.card = lineCount c entries.length :=
    linearSearch_worst_case_misses hc h hne
  have hstrict : lineCount s (lineCount c entries.length) + 1 < lineCount c entries.length :=
    (lineCount_add_one_lt_iff hspos hm).2 hthresh
  refine ⟨?_, ?_, ?_⟩
  · apply coldCacheStates_valid
    simp only [Finset.empty_union, hsCard]
    omega
  · apply coldCacheStates_valid
    simp only [Finset.empty_union, hlCard]
    exact hK
  · rw [coldCacheStates_cost_empty, coldCacheStates_cost_empty, hsCard, hlCard]
    exact hstrict

/-- Exact two-miss theorem when the Sentinel Array fits in a single cache line
(`2 ≤ m ≤ s`, `main.tex:165, 226`): for **any** target key, Algorithm 1 accesses sentinel cache
line `0` and the single target data cache line, incurring exactly `2` cold cache misses. -/
theorem sentinelSearch_misses_eq_two_of_le_s {α : Type u} {β : Type v} [LinearOrder α] {c s : ℕ}
    (hc : 0 < c) {entries : List (α × β)}
    (hm2 : 2 ≤ lineCount c entries.length) (hms : lineCount c entries.length ≤ s) (key : α) :
    (sentinelSearchWithTrace c s entries (sentinelArray c entries) key).2.toFinset.card = 2 := by
  have hspos : 0 < s := by omega
  set sent := sentinelArray c entries
  have hsentLen : sent.length = lineCount c entries.length := sentinelArray_length hc entries
  have h1 : 1 < sent.length := by omega
  have hhead_mem : NodeCacheLine.sentinel 0 ∈ (alg1TraceLoop s sent key 1 0).2 := by
    unfold alg1TraceLoop
    dsimp only
    simp only [h1, ↓reduceDIte]
    have hdiv : 1 / s = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    split_ifs <;> simp
  have hall_zero : ∀ x ∈ (alg1TraceLoop s sent key 1 0).2, x = NodeCacheLine.sentinel 0 := by
    intro x hx
    rcases alg1TraceLoop_snd_mem hspos sent key 1 0 x hx with ⟨l, hl, rfl⟩
    rw [hsentLen] at hl
    have hlc : lineCount s (lineCount c entries.length) ≤ 1 := by
      rw [lineCount_le_iff hspos]
      omega
    have hl0 : l = 0 := by omega
    rw [hl0]
  set b := (alg1TraceLoop s sent key 1 0).1
  have hb_lt : b < lineCount c entries.length := by
    have hbf : b = sentinelProbeLine sent key := by
      have hfst := alg1TraceLoop_fst s sent key 1 0
      rw [Nat.zero_add] at hfst
      exact hfst
    rw [hbf, ← hsentLen]
    exact sentinelProbeLine_lt (List.ne_nil_of_length_pos (by omega)) key
  have hline_ne : cacheLine c entries b ≠ [] := (cacheLine_ne_nil_iff hc entries b).2 hb_lt
  have hfinset :
      (sentinelSearchWithTrace c s entries sent key).2.toFinset =
        {NodeCacheLine.sentinel 0, NodeCacheLine.data b} := by
    unfold sentinelSearchWithTrace
    dsimp only
    change ((alg1TraceLoop s sent key 1 0).2 ++
        if cacheLine c entries b = [] then [] else [NodeCacheLine.data b]).toFinset = _
    simp only [hline_ne, ↓reduceIte]
    ext x
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, List.mem_toFinset]
    constructor
    · rintro (hx | rfl)
      · exact Or.inl (hall_zero x hx)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl hhead_mem
      · exact Or.inr rfl
  rw [hfinset, Finset.card_pair (by intro h; cases h)]

/-! ### Concrete Paper Node Realizations (`main.tex:165, 226`) -/

/-- Sorted B+-tree leaf node of `n` KV pairs `(10, 0), (20, 1), ..., (10 * n, n - 1)` used to
instantiate the paper's 512B, 2KB, and 16-entry key-140 examples (`main.tex:165, 226`). -/
@[expose] def uniformKeyNode (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i ↦ (10 * (i + 1), i)

/-- Length of `uniformKeyNode n` is `n`. -/
@[simp] theorem uniformKeyNode_length (n : ℕ) : (uniformKeyNode n).length = n := by
  simp [uniformKeyNode]

/-- Indexing into `uniformKeyNode n` yields `(10 * (i + 1), i)`. -/
theorem uniformKeyNode_getElem (n i : ℕ) (hi : i < (uniformKeyNode n).length) :
    (uniformKeyNode n)[i] = (10 * (i + 1), i) := by
  simp [uniformKeyNode]

/-- Every `uniformKeyNode n` is a strictly sorted association list. -/
theorem uniformKeyNode_isSortedAssoc (n : ℕ) : (uniformKeyNode n).IsSortedAssoc := by
  rw [List.isSortedAssoc_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [uniformKeyNode, List.map_map, List.getElem_map, List.getElem_range, Function.comp_def]
  omega

/-- Concrete 512B node realization (`main.tex:165`): with 64B cache lines, 8B sentinels (`s = 8`),
16B KV pairs (`c = 4`), and 512B node size (`8` cache lines, `32` KV pairs), the Sentinel Array
fits in `1` cache line and reduces worst-case cold-cache misses from `8` to `2`. -/
theorem paper_512B_node_analysis :
    let entries := uniformKeyNode 32
    entries.IsSortedAssoc ∧
      lineCount 4 entries.length = 8 ∧
      lineCount 8 (lineCount 4 entries.length) = 1 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 8).scheduleCost ∅
          (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 320).2
          (coldCacheStates ∅
            (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 320).2) = 2 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 8).scheduleCost ∅
          (linearSearchWithTrace 4 entries 320).2
          (coldCacheStates ∅ (linearSearchWithTrace 4 entries 320).2) = 8 := by
  have hsort := uniformKeyNode_isSortedAssoc 32
  have hlen : (uniformKeyNode 32).length = 32 := uniformKeyNode_length 32
  have hm : lineCount 4 (uniformKeyNode 32).length = 8 := by rw [hlen]; decide
  have hsl : lineCount 8 (lineCount 4 (uniformKeyNode 32).length) = 1 := by rw [hm]; decide
  have hlast : ((uniformKeyNode 32)[(uniformKeyNode 32).length - 1]'(by omega)).1 = 320 := by
    rw [uniformKeyNode_getElem, hlen]
  refine ⟨hsort, hm, hsl, ?_, ?_⟩
  · rw [coldCacheStates_cost_empty, ← hlast]
    have hwc := sentinelSearch_worst_case_misses (c := 4) (s := 8) (by omega) (by omega) hsort
      (by omega)
    rw [hwc, hm]
    decide
  · rw [coldCacheStates_cost_empty, ← hlast]
    have hwc := linearSearch_worst_case_misses (c := 4) (by omega) hsort
      (List.ne_nil_of_length_pos (by omega))
    rw [hwc, hm]

/-- Concrete 2KB node realization (`main.tex:165`): with 64B cache lines, 8B sentinels (`s = 8`),
16B KV pairs (`c = 4`), and 2048B (2KB) node size (`32` cache lines, `128` KV pairs), the Sentinel
Array occupies `4` cache lines and reduces worst-case cold-cache misses from `32` to `5`. -/
theorem paper_2KB_node_analysis :
    let entries := uniformKeyNode 128
    entries.IsSortedAssoc ∧
      lineCount 4 entries.length = 32 ∧
      lineCount 8 (lineCount 4 entries.length) = 4 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 32).scheduleCost ∅
          (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 1280).2
          (coldCacheStates ∅
            (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 1280).2) = 5 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 32).scheduleCost ∅
          (linearSearchWithTrace 4 entries 1280).2
          (coldCacheStates ∅ (linearSearchWithTrace 4 entries 1280).2) = 32 := by
  have hsort := uniformKeyNode_isSortedAssoc 128
  have hlen : (uniformKeyNode 128).length = 128 := uniformKeyNode_length 128
  have hm : lineCount 4 (uniformKeyNode 128).length = 32 := by rw [hlen]; decide
  have hsl : lineCount 8 (lineCount 4 (uniformKeyNode 128).length) = 4 := by rw [hm]; decide
  have hlast : ((uniformKeyNode 128)[(uniformKeyNode 128).length - 1]'(by omega)).1 = 1280 := by
    rw [uniformKeyNode_getElem, hlen]
  refine ⟨hsort, hm, hsl, ?_, ?_⟩
  · rw [coldCacheStates_cost_empty, ← hlast]
    have hwc := sentinelSearch_worst_case_misses (c := 4) (s := 8) (by omega) (by omega) hsort
      (by omega)
    rw [hwc, hm]
    decide
  · rw [coldCacheStates_cost_empty, ← hlast]
    have hwc := linearSearch_worst_case_misses (c := 4) (by omega) hsort
      (List.ne_nil_of_length_pos (by omega))
    rw [hwc, hm]

/-- Concrete Fig. 4 example (`main.tex:226`): searching for key `140` in a 16-entry (4-cache-line,
`c = 4` KV pairs/line, `s = 8` sentinels/line) sorted node where `140` lies in the 4th cache line
returns `some 13`, incurring `2` cold cache misses with Sentinel Array vs. `4` with linear search.
-/
theorem paper_fig4_example_key_140 :
    let entries := uniformKeyNode 16
    entries.IsSortedAssoc ∧
      (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 140).1 = some 13 ∧
      (linearSearchWithTrace 4 entries 140).1 = some 13 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 8).scheduleCost ∅
          (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 140).2
          (coldCacheStates ∅
            (sentinelSearchWithTrace 4 8 entries (sentinelArray 4 entries) 140).2) = 2 ∧
      (Cslib.DataStructure.Paging.problem NodeCacheLine 8).scheduleCost ∅
          (linearSearchWithTrace 4 entries 140).2
          (coldCacheStates ∅ (linearSearchWithTrace 4 entries 140).2) = 4 := by
  have hsort := uniformKeyNode_isSortedAssoc 16
  have hlen : (uniformKeyNode 16).length = 16 := uniformKeyNode_length 16
  have hm : lineCount 4 (uniformKeyNode 16).length = 4 := by rw [hlen]; decide
  have h13 : (uniformKeyNode 16)[13]'(by omega) = (140, 13) := by
    rw [uniformKeyNode_getElem]
  have hmem : (140, 13) ∈ uniformKeyNode 16 := by
    rw [← h13]
    exact List.getElem_mem (by omega)
  have hlookup : List.lookup 140 (uniformKeyNode 16) = some 13 :=
    hsort.lookup_eq_some_iff.2 hmem
  refine ⟨hsort, ?_, ?_, ?_, ?_⟩
  · rw [sentinelSearchWithTrace_fst_eq_lookup (by omega) 8 hsort 140, hlookup]
  · rw [linearSearchWithTrace_fst 4 hsort 140, hlookup]
  · rw [coldCacheStates_cost_empty]
    exact sentinelSearch_misses_eq_two_of_le_s (by omega) (by omega) (by omega) 140
  · rw [coldCacheStates_cost_empty]
    have hkey : ((uniformKeyNode 16)[13]'(by omega)).1 = 140 := by rw [h13]
    rw [linearSearch_misses_of_getElem (by omega) hsort (by omega) hkey]

end Papers.arxiv_2106_00323
