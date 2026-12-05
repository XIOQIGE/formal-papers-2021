module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen and Hua Mao, "Efficient algorithms
   for collecting the statistics of large-scale IP address data", arXiv:2108.04000,
   https://arxiv.org/abs/2108.04000 (published version by Hui Liu, Yi Cao, Zehan Cai, Hua Mao,
   and Jie Chen, Computer Science and Information Systems, Vol. 22, No. 3, 927-944, 2025,
   DOI: 10.2298/CSIS241201033L). Original paper copyright (c) 2021-2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, algorithms, correctness proofs, and complexity bounds formalized in
   Lean 4; no endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2108_04000.SSMB
public import Papers.arxiv_2108_04000.TLMB

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel TLMB/SSMB Schemes, Hash Mapping Baseline, and Benchmark Bounds (`arXiv:2108.04000`)

Formalizes the multi-computer parallelization schemes for TLMB (`2^r` computers partitioning by
the leading `r` bits of the first IPv4 octet) and SSMB (`q` computers partitioning by the active
first octets), the collision-resolved `Hash Mapping` baseline together with pigeonhole
hash-collision existence and quadratic worst-case collision-chain cost bounds, and the Table 2–4
synthetic benchmark parameter and memory-hierarchy theorems from Jie Chen and Hua Mao, *Efficient
algorithms for collecting the statistics of large-scale IP address data* (`arXiv:2108.04000`,
`ess.tex`, Sections 1, 3.5, and 4).

## Main declarations

- **Parallel TLMB (`2^r` computers, Section 3.5.1)**: `tlmbNodeIdx`, `tlmbNodeIdx_lt`,
  `tlmbParallelLayer1Blocks`, `tlmbParallelLayer1Bytes`, `tlmbParallelLayer1Blocks_mul`,
  `tlmbParallelLayer1Blocks_two`, `tlmbParallelLayer1Bytes_two`,
  `tlmbParallelLayer2MaxBlocks`, `tlmbParallelLayer2MaxBytes`,
  `tlmbParallelLayer2MaxBytes_mul`, `tlmbParallelLayer2MaxBytes_two`,
  `tlmbNodeSubstream`, `tlmbParallelMergedEntries`, `tlmbParallelMergedEntries_perm`,
  `tlmbParallelRun`, `tlmbParallelRun_correct`, `tlmbParallelTopKSorted`,
  `tlmbParallelTopKSorted_correct`.
- **Parallel SSMB (`q` computers, Section 3.5.2)**: `ssmbParallelNodeSteps`,
  `ssmbCountTotalSteps_eq_mul_parallel`, `ssmbCountPass_filter_eq`,
  `ssmbParallelRun`, `ssmbParallelRun_eq_ssmbRun`, `ssmbParallelRun_correct`.
- **Hash Mapping baseline and collision analysis (Sections 1, 4.1, and 4.3)**:
  `chainInsert`, `chainBuildDistinct_steps`, `HashBucketTable`, `hashTableEmpty`,
  `hashTableStep`, `hashTableBuild`, `hashTableEntries`, `hashTableEntries_perm`,
  `hashMappingRun`, `hashMappingRun_correct`, `hashMappingRunSorted`,
  `hashMappingRunSorted_correct`, `exists_hash_collision_of_lt_card`,
  `exists_hash_collision_ipv4`, `tlmb_indexing_collision_free`,
  `ssmb_indexing_collision_free`.
- **Synthetic dataset specifications and memory hierarchy (Section 4, Tables 2 and 4)**:
  `SyntheticDatasetSpec`, `dataset1Spec`, `dataset2Spec`, `dataset3Spec`,
  `datasetSpecs_consistent`, `ssmb_le_tlmb_lt_dense4D_of_card_le`.

## Source correspondence

- `ess.tex` Section 3.5.1 (line 252):
  `tlmbNodeIdx`, `tlmbParallelLayer1Blocks`, `tlmbParallelLayer1Blocks_two` (`256 * 64` for
  `r = 2`), `tlmbParallelLayer2MaxBytes`, `tlmbParallelLayer2MaxBytes_two` (`8 GiB` for `r = 2`),
  `tlmbParallelMergedEntries_perm`, `tlmbParallelRun_correct`, `tlmbParallelTopKSorted_correct`.
- `ess.tex` Section 3.5.2 (line 255):
  `ssmbParallelNodeSteps`, `ssmbCountTotalSteps_eq_mul_parallel` (`q`-fold counting speedup),
  `ssmbCountPass_filter_eq`, `ssmbParallelRun_correct`.
- `ess.tex` Section 1 (line 97), Section 4.1 (line 337),
  Section 4.3 (line 350):
  `hashMappingRun`, `hashMappingRun_correct`, `exists_hash_collision_of_lt_card`,
  `exists_hash_collision_ipv4`, `chainBuildDistinct_steps`,
  `tlmb_indexing_collision_free`, `ssmb_indexing_collision_free`.
- `ess.tex` Section 4.1–4.3, Table 2 (`\label{tb:statistics}`,
  lines 258–275) and Table 4 (`\label{tb:results:memory}`, lines 303–325):
  `SyntheticDatasetSpec`, `dataset1Spec`, `dataset2Spec`, `dataset3Spec`,
  `datasetSpecs_consistent`, `ssmb_le_tlmb_lt_dense4D_of_card_le`.

-/

@[expose] public section

namespace Papers.arxiv_2108_04000

section ParallelTLMB

/-- Computer index in `0 .. 2^r - 1` assigned to IPv4 address `ip` by the leading `r` bits of its
first octet `ip.a` (`ess.tex` Section 3.5.1, line 252). -/
def tlmbNodeIdx (r : ℕ) (ip : IPv4) : ℕ :=
  ip.a.val / 2 ^ (8 - r)

/-- Defining formula for `tlmbNodeIdx`. -/
theorem tlmbNodeIdx_def (r : ℕ) (ip : IPv4) :
    tlmbNodeIdx r ip = ip.a.val / 2 ^ (8 - r) :=
  rfl

/-- For every `r ≤ 8`, the leading-`r`-bit computer index `tlmbNodeIdx r ip` lies strictly below
`2 ^ r`. -/
theorem tlmbNodeIdx_lt {r : ℕ} (hr : r ≤ 8) (ip : IPv4) :
    tlmbNodeIdx r ip < 2 ^ r := by
  dsimp [tlmbNodeIdx]
  have hpow : 2 ^ (8 - r) * 2 ^ r = 256 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have hlt : ip.a.val < 2 ^ (8 - r) * 2 ^ r := by
    rw [hpow]
    exact ip.a.isLt
  exact Nat.div_lt_of_lt_mul hlt

/-- Number of Layer-1 memory blocks assigned to each of the `2 ^ r` computers in the parallel TLMB
scheme (`(256 * 256) / 2 ^ r`, `ess.tex` Section 3.5.1, line 252). -/
def tlmbParallelLayer1Blocks (r : ℕ) : ℕ :=
  tlmbLayer1Blocks / 2 ^ r

/-- Byte size of the Layer-1 memory blocks on each computer in the parallel TLMB scheme. -/
def tlmbParallelLayer1Bytes (r : ℕ) : ℕ :=
  tlmbParallelLayer1Blocks r * blockBytes

/-- For every `r ≤ 8`, the `2 ^ r` computers partition all `256 * 256` Layer-1 memory blocks
evenly without remainder. -/
theorem tlmbParallelLayer1Blocks_mul {r : ℕ} (hr : r ≤ 8) :
    2 ^ r * tlmbParallelLayer1Blocks r = tlmbLayer1Blocks := by
  rw [tlmbParallelLayer1Blocks]
  have hdvd : 2 ^ r ∣ tlmbLayer1Blocks := by
    change 2 ^ r ∣ 2 ^ 16
    exact Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mul_div_cancel' hdvd

/-- Worked example in `ess.tex` Section 3.5.1 (line 252): when `r = 2` (`2^2 = 4` computers), each
computer holds `256 * 64` Layer-1 memory blocks. -/
theorem tlmbParallelLayer1Blocks_two :
    tlmbParallelLayer1Blocks 2 = 256 * 64 :=
  rfl

/-- When `r = 2` (`4` computers), each computer's Layer-1 table occupies `32 MiB`
(`32 * 1024 ^ 2` bytes). -/
theorem tlmbParallelLayer1Bytes_two :
    tlmbParallelLayer1Bytes 2 = 32 * 1024 ^ 2 :=
  rfl

/-- Worst-case number of Layer-2 memory blocks per computer in the parallel TLMB scheme with
`2 ^ r` computers (`256 ^ 3 / 2 ^ r`). -/
def tlmbParallelLayer2MaxBlocks (r : ℕ) : ℕ :=
  256 ^ 3 / 2 ^ r

/-- Worst-case Layer-2 byte usage per computer in the parallel TLMB scheme (`32 GiB / 2 ^ r`,
`ess.tex` Section 3.5.1, line 252). -/
def tlmbParallelLayer2MaxBytes (r : ℕ) : ℕ :=
  tlmbParallelLayer2MaxBlocks r * blockBytes

/-- For every `r ≤ 8`, the worst-case Layer-2 byte capacities across all `2 ^ r` computers sum to
the full `32 GiB` dense 4D array size `dense4DBytes`. -/
theorem tlmbParallelLayer2MaxBytes_mul {r : ℕ} (hr : r ≤ 8) :
    2 ^ r * tlmbParallelLayer2MaxBytes r = dense4DBytes := by
  rw [tlmbParallelLayer2MaxBytes, tlmbParallelLayer2MaxBlocks, dense4DBytes_eq,
    blockBytes_eq, ← Nat.mul_assoc]
  have hdvd : 2 ^ r ∣ 256 ^ 3 := by
    have h24 : 256 ^ 3 = 2 ^ 24 := by norm_num
    rw [h24]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mul_div_cancel' hdvd]
  norm_num

/-- Worked example in `ess.tex` Section 3.5.1 (line 252): when `r = 2` (`4` computers), the
worst-case Layer-2 memory size per computer is `8 GiB` (`8 * 1024 ^ 3` bytes). -/
theorem tlmbParallelLayer2MaxBytes_two :
    tlmbParallelLayer2MaxBytes 2 = 8 * 1024 ^ 3 :=
  rfl

/-- Substream of `P` routed to computer `node` under `r`-bit first-octet partitioning. -/
def tlmbNodeSubstream (r node : ℕ) (P : List IPv4) : List IPv4 :=
  P.filter fun ip ↦ tlmbNodeIdx r ip == node

@[simp]
theorem mem_tlmbNodeSubstream {r node : ℕ} {P : List IPv4} {ip : IPv4} :
    ip ∈ tlmbNodeSubstream r node P ↔ ip ∈ P ∧ tlmbNodeIdx r ip = node := by
  simp [tlmbNodeSubstream, beq_iff_eq]

private lemma count_tlmbNodeSubstream (r node : ℕ) (P : List IPv4) (ip : IPv4) :
    (tlmbNodeSubstream r node P).count ip =
      if tlmbNodeIdx r ip = node then P.count ip else 0 := by
  rw [tlmbNodeSubstream]
  induction P with
  | nil => simp
  | cons x xs ih =>
    by_cases hxn : tlmbNodeIdx r x = node
    · simp only [List.filter_cons, hxn, beq_self_eq_true, ↓reduceIte]
      by_cases hix : x = ip
      · subst hix
        simp [List.count_cons_self, ih, ite_eq_left hxn]
      · rw [List.count_cons_of_ne hix, List.count_cons_of_ne hix, ih]
    · have hbeq : (tlmbNodeIdx r x == node) = false := beq_false_of_ne hxn
      simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hip : tlmbNodeIdx r ip = node
      · have hne : x ≠ ip := fun h ↦ hxn (h ▸ hip)
        rw [ite_eq_left hip, ite_eq_left hip, List.count_cons_of_ne hne]
      · rw [ite_eq_right hip, ite_eq_right hip]

/-- Merged second-layer nonzero `(ip, count)` entries across all `2 ^ r` parallel computers
(`ess.tex` Section 3.5.1, line 252). -/
def tlmbParallelMergedEntries (r : ℕ) (P : List IPv4) : List (IPv4 × ℕ) :=
  (List.range (2 ^ r)).flatMap fun node ↦
    tlmbNonzeroEntries (tlmbBuild (tlmbNodeSubstream r node P)).1

private lemma tlmbNonzeroEntries_substream_spec (r node : ℕ) (P : List IPv4) {p : IPv4 × ℕ}
    (hp : p ∈ tlmbNonzeroEntries (tlmbBuild (tlmbNodeSubstream r node P)).1) :
    tlmbNodeIdx r p.1 = node ∧ p.2 = P.count p.1 ∧ 0 < p.2 := by
  have hperm := tlmbNonzeroEntries_perm (tlmbNodeSubstream r node P)
  have hmem := mem_ipCountPairs_iff.mp (hperm.subset hp)
  obtain ⟨⟨hipP, hnode⟩, hcnt⟩ :=
    (mem_tlmbNodeSubstream.mp hmem.1), hmem.2
  rw [count_tlmbNodeSubstream, ite_eq_left hnode] at hcnt
  exact ⟨hnode, hcnt, hcnt ▸ List.count_pos_iff.mpr hipP⟩

private lemma nodup_map_fst_flatMap_by_node (r : ℕ) (P : List IPv4) :
    ∀ nodes : List ℕ, nodes.Nodup →
      (((nodes.flatMap fun node ↦
        tlmbNonzeroEntries (tlmbBuild (tlmbNodeSubstream r node P)).1)).map Prod.fst).Nodup := by
  intro nodes hnd
  induction nodes with
  | nil => simp
  | cons node rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_append, List.nodup_append]
    have hperm_node := tlmbNonzeroEntries_perm (tlmbNodeSubstream r node P)
    have hnd_node :
        ((tlmbNonzeroEntries (tlmbBuild (tlmbNodeSubstream r node P)).1).map Prod.fst).Nodup :=
      (hperm_node.map Prod.fst).nodup_iff.mpr
        (nodup_map_fst_ipCountPairs (tlmbNodeSubstream r node P))
    refine ⟨hnd_node, ih hnd.2, fun ip hip1 ip' hip2 heq ↦ ?_⟩
    rcases List.mem_map.mp hip1 with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hip2 with ⟨q, hq, hqp⟩
    rcases List.mem_flatMap.mp hq with ⟨node', hnode', hqnode⟩
    have hp_node : tlmbNodeIdx r p.1 = node :=
      (tlmbNonzeroEntries_substream_spec r node P hp).1
    have hq_node : tlmbNodeIdx r q.1 = node' :=
      (tlmbNonzeroEntries_substream_spec r node' P hqnode).1
    have hnn : node = node' := by
      rw [← hp_node, heq, ← hqp, hq_node]
    exact hnd.1 (hnn ▸ hnode')

/-- For every `r ≤ 8`, merging the nonzero Layer-2 entries built independently by the `2 ^ r`
computers yields a permutation of `ipCountPairs P`. -/
theorem tlmbParallelMergedEntries_perm {r : ℕ} (hr : r ≤ 8) (P : List IPv4) :
    (tlmbParallelMergedEntries r P).Perm (ipCountPairs P) := by
  refine perm_ipCountPairs_of_nodup_fst
    (nodup_map_fst_flatMap_by_node r P (List.range (2 ^ r)) List.nodup_range) ?_ ?_
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨node, _, hpnode⟩
    exact (tlmbNonzeroEntries_substream_spec r node P hpnode).2
  · intro ip hip
    set node := tlmbNodeIdx r ip
    have hnode_mem : node ∈ List.range (2 ^ r) :=
      List.mem_range.mpr (tlmbNodeIdx_lt hr ip)
    have hip_sub : ip ∈ tlmbNodeSubstream r node P :=
      mem_tlmbNodeSubstream.mpr ⟨hip, rfl⟩
    have hcnt : (tlmbNodeSubstream r node P).count ip = P.count ip := by
      rw [count_tlmbNodeSubstream, ite_eq_left rfl]
    have hpair : (ip, P.count ip) ∈ ipCountPairs (tlmbNodeSubstream r node P) := by
      rw [← hcnt]
      exact mem_ipCountPairs_of_mem hip_sub
    have hperm_node := tlmbNonzeroEntries_perm (tlmbNodeSubstream r node P)
    exact List.mem_flatMap.mpr ⟨node, hnode_mem, hperm_node.symm.subset hpair⟩

/-- Parallel TLMB top-`k` execution across `2 ^ r` computers (`ess.tex` Section 3.5.1, line 252):
merges the Layer-2 nonzero entries from all `2 ^ r` computers and selects the top-`k` IPv4
addresses via a size-`k` min-heap. -/
def tlmbParallelRun (r : ℕ) (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) × ℕ :=
  topKHeapRun k (tlmbParallelMergedEntries r P)

/-- Descending-sorted parallel TLMB top-`k` execution across `2 ^ r` computers. -/
def tlmbParallelTopKSorted (r : ℕ) (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) :=
  topKExtractSorted k (tlmbParallelMergedEntries r P)

private lemma isTopKIPs_of_perm_entries {P : List IPv4} {entries : List (IPv4 × ℕ)}
    {k : ℕ} {res : List (IPv4 × ℕ)} (hperm : entries.Perm (ipCountPairs P))
    (htop : IsTopKPairs entries k res) : IsTopKIPs P k res := by
  have htop' : IsTopKPairs (ipCountPairs P) k res := htop.perm_left hperm
  rcases htop' with ⟨hnd, hmem, hlen, hdom⟩
  refine (isTopKIPs_iff_of_subset hmem).mpr ⟨hnd.of_map Prod.fst, hlen, ?_⟩
  intro e he q hq hqnot
  have hnotfst : q.1 ∉ res.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨e', he', he1⟩
    have he2 := (mem_ipCountPairs_iff.mp (hmem e' he')).2
    have hq2 := (mem_ipCountPairs_iff.mp hq).2
    have heq : e' = q := Prod.ext he1 (he2.trans (he1 ▸ hq2.symm))
    exact hqnot (heq ▸ he')
  exact hdom e he q hq hnotfst

/-- For every `r ≤ 8`, the parallel TLMB top-`k` pipeline across `2 ^ r` computers returns a valid
top-`k` frequent IPv4 list satisfying `IsTopKIPs P k`. -/
theorem tlmbParallelRun_correct {r : ℕ} (hr : r ≤ 8) (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (tlmbParallelRun r P k).1 := by
  have hperm := tlmbParallelMergedEntries_perm hr P
  have hnd : ((tlmbParallelMergedEntries r P).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  exact isTopKIPs_of_perm_entries hperm (topKHeapRun_correct k hnd)

/-- For every `r ≤ 8`, `tlmbParallelTopKSorted r P k` returns a descending-sorted top-`k` list
satisfying `IsSortedTopKIPs P k`. -/
theorem tlmbParallelTopKSorted_correct {r : ℕ} (hr : r ≤ 8) (P : List IPv4) (k : ℕ) :
    IsSortedTopKIPs P k (tlmbParallelTopKSorted r P k) := by
  have hperm := tlmbParallelMergedEntries_perm hr P
  have hnd : ((tlmbParallelMergedEntries r P).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  exact isSortedTopKIPs_iff.mpr
    ⟨isTopKIPs_of_perm_entries hperm (topKExtractSorted_correct k hnd),
      topKExtractSorted_pairwise k _⟩

end ParallelTLMB

section ParallelSSMB

/-- Counting steps executed by each individual computer in the parallel SSMB scheme (`256^3`
shared-block zeroing steps plus `P.length` stream checks, `ess.tex` Section 3.5.2, line 255). -/
def ssmbParallelNodeSteps (P : List IPv4) : ℕ :=
  256 ^ 3 + P.length

/-- Defining formula for `ssmbParallelNodeSteps`. -/
theorem ssmbParallelNodeSteps_def (P : List IPv4) :
    ssmbParallelNodeSteps P = 256 ^ 3 + P.length :=
  rfl

/-- Every individual computer `a : Fin 256` performs exactly `ssmbParallelNodeSteps P` counting
operations in `ssmbCountPass P a`. -/
theorem ssmbCountPass_steps_eq_parallelNodeSteps (P : List IPv4) (a : Fin 256) :
    (ssmbCountPass P a).2 = ssmbParallelNodeSteps P :=
  ssmbCountPass_steps P a

/-- Parallel SSMB `q`-fold counting speedup theorem (`ess.tex` Section 3.5.2, line 255): the
sequential counting work `ssmbCountTotalSteps P` across all `q = (distinctFirstOctets P).card`
subsets equals `q` times the per-computer counting work `ssmbParallelNodeSteps P`. -/
theorem ssmbCountTotalSteps_eq_mul_parallel (P : List IPv4) :
    ssmbCountTotalSteps P = (distinctFirstOctets P).card * ssmbParallelNodeSteps P := by
  rw [ssmbCountTotalSteps_eq, ssmbParallelNodeSteps]
  ring

/-- Running `ssmbCountPass` on the pre-routed first-octet subset `P.filter (fun ip ↦ ip.a == a)`
produces the exact same counter block as scanning the full stream `P`. -/
theorem ssmbCountPass_filter_eq (P : List IPv4) (a : Fin 256) :
    (ssmbCountPass (P.filter fun ip ↦ ip.a == a) a).1 = (ssmbCountPass P a).1 := by
  funext idx
  set t := ssmbSlotEquiv.symm idx
  have hidx : ssmbSlotIdx t.1 t.2.1 t.2.2 = idx :=
    ssmbSlotEquiv.apply_symm_apply idx
  rw [← hidx, ssmbCountPass_read, ssmbCountPass_read]
  induction P with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x.a = a
    · simp only [List.filter_cons, hxa, beq_self_eq_true, ↓reduceIte]
      by_cases hix : x = ⟨a, t.1, t.2.1, t.2.2⟩
      · subst hix
        simp [List.count_cons_self, ih]
      · rw [List.count_cons_of_ne hix, List.count_cons_of_ne hix, ih]
    · simp only [List.filter_cons, beq_iff_eq, hxa, ↓reduceIte, ih]
      have hne : x ≠ ⟨a, t.1, t.2.1, t.2.2⟩ := fun h ↦ hxa (by rw [h])
      rw [List.count_cons_of_ne hne]

/-- Parallel SSMB execution across `q = (distinctFirstOctets P).card` computers sharing a size-`k`
minimum heap (`ess.tex` Section 3.5.2, line 255). -/
def ssmbParallelRun (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) × ℕ :=
  topKHeapRun k
    ((activeOctetsList P).flatMap fun a ↦
      ssmbExtractPass a (ssmbCountPass (P.filter fun ip ↦ ip.a == a) a).1)

/-- The shared min-heap output of `ssmbParallelRun P k` is identical to the sequential
`(ssmbRun P k).1`. -/
theorem ssmbParallelRun_eq_ssmbRun (P : List IPv4) (k : ℕ) :
    (ssmbParallelRun P k).1 = (ssmbRun P k).1 := by
  have hflat :
      ((activeOctetsList P).flatMap fun a ↦
        ssmbExtractPass a (ssmbCountPass (P.filter fun ip ↦ ip.a == a) a).1) =
      ((activeOctetsList P).flatMap fun a ↦
        ssmbExtractPass a (ssmbCountPass P a).1) :=
    List.flatMap_congr fun a _ ↦ by rw [ssmbCountPass_filter_eq]
  rw [ssmbParallelRun, hflat, ← ssmbRun_fst_eq]

/-- Exact top-`k` correctness of the `q`-computer parallel SSMB scheme (`ess.tex` Section 3.5.2):
for every IPv4 stream `P` and target count `k`, `(ssmbParallelRun P k).1` satisfies
`IsTopKIPs P k`. -/
theorem ssmbParallelRun_correct (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (ssmbParallelRun P k).1 := by
  rw [ssmbParallelRun_eq_ssmbRun]
  exact ssmbRun_correct P k

end ParallelSSMB

section HashMappingBaseline

/-- Insert an IPv4 occurrence into a hash-bucket collision chain `List (IPv4 × ℕ)`, incrementing
the matching entry's counter or appending `(ip, 1)` on a new key, and returning
`(updatedChain, keyComparisonSteps)`. -/
def chainInsert (ip : IPv4) : List (IPv4 × ℕ) → List (IPv4 × ℕ) × ℕ
  | [] => ([(ip, 1)], 1)
  | (k, c) :: rest =>
    if ip = k then
      ((k, c + 1) :: rest, 1)
    else
      let res := chainInsert ip rest
      ((k, c) :: res.1, res.2 + 1)

/-- Lookup the multiplicity stored for `ip` in a collision chain `chain`. -/
def chainLookup (ip : IPv4) : List (IPv4 × ℕ) → ℕ
  | [] => 0
  | (k, c) :: rest => if ip = k then c else chainLookup ip rest

@[simp]
theorem chainLookup_nil (ip : IPv4) : chainLookup ip [] = 0 :=
  rfl

private lemma chainInsert_lookup (ip ip' : IPv4) (chain : List (IPv4 × ℕ)) :
    chainLookup ip' (chainInsert ip chain).1 =
      chainLookup ip' chain + if ip' = ip then 1 else 0 := by
  induction chain with
  | nil =>
    simp only [chainInsert, chainLookup, Nat.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    dsimp [chainInsert]
    by_cases hik : ip = k
    · subst hik
      simp only [↓reduceIte, chainLookup]
      by_cases hip' : ip' = ip <;> simp [hip']
    · simp only [hik, ↓reduceIte, chainLookup]
      by_cases hip' : ip' = k
      · subst hip'
        have hne : ip' ≠ ip := fun h ↦ hik h.symm
        simp [hne]
      · simp [hip', ih]

private lemma chainInsert_nodup_fst (ip : IPv4) {chain : List (IPv4 × ℕ)}
    (hnd : (chain.map Prod.fst).Nodup) :
    (((chainInsert ip chain).1).map Prod.fst).Nodup := by
  induction chain with
  | nil => simp [chainInsert]
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp [chainInsert]
    by_cases hik : ip = k
    · subst hik
      simp [List.nodup_cons, hnd.1, hnd.2]
    · simp only [hik, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      have hmem_sub : ∀ x ∈ ((chainInsert ip rest).1).map Prod.fst,
          x = ip ∨ x ∈ rest.map Prod.fst := by
        clear hnd ih
        induction rest with
        | nil =>
          intro x hx
          simp only [chainInsert, List.map_cons, List.map_nil, List.mem_singleton] at hx
          exact Or.inl hx
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨k2, c2⟩
          intro x hx
          dsimp [chainInsert] at hx
          by_cases hik2 : ip = k2
          · simp only [hik2, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hxtl
            · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ hxtl)
          · simp only [hik2, ↓reduceIte, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hxtl
            · exact Or.inr List.mem_cons_self
            · rcases ih2 x hxtl with rfl | hmem
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hmem)
      intro hk_mem
      rcases hmem_sub k hk_mem with hkip | hkrest
      · exact hik hkip.symm
      · exact hnd.1 hkrest

private lemma mem_chain_iff_lookup {chain : List (IPv4 × ℕ)}
    (hnd : (chain.map Prod.fst).Nodup) (hpos : ∀ e ∈ chain, 0 < e.2) {p : IPv4 × ℕ} :
    p ∈ chain ↔ 0 < p.2 ∧ chainLookup p.1 chain = p.2 := by
  induction chain with
  | nil =>
    simp only [List.not_mem_nil, chainLookup_nil, false_iff, not_and]
    omega
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, chainLookup]
    by_cases hpk : p.1 = k
    · constructor
      · rintro (rfl | hrest)
        · exact ⟨hpos (k, c) List.mem_cons_self, by simp⟩
        · exfalso
          have hmem_fst : p.1 ∈ rest.map Prod.fst := List.mem_map_of_mem hrest
          exact hnd.1 (hpk ▸ hmem_fst)
      · rintro ⟨_, hlook⟩
        simp only [hpk, ↓reduceIte] at hlook
        left
        exact Prod.ext hpk hlook.symm
    · simp only [hpk, ↓reduceIte]
      have hne : p ≠ (k, c) := fun h ↦ hpk (congrArg Prod.fst h)
      simp only [hne, false_or]
      exact ih hnd.2 (fun e he ↦ hpos e (List.mem_cons_of_mem _ he))

private lemma chainInsert_pos (ip : IPv4) {chain : List (IPv4 × ℕ)}
    (hpos : ∀ e ∈ chain, 0 < e.2) :
    ∀ e ∈ (chainInsert ip chain).1, 0 < e.2 := by
  induction chain with
  | nil =>
    intro e he
    simp only [chainInsert, List.mem_singleton] at he
    subst he
    omega
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    dsimp [chainInsert]
    by_cases hik : ip = k
    · simp only [hik, ↓reduceIte, List.mem_cons]
      rintro e (rfl | herest)
      · omega
      · exact hpos e (List.mem_cons_of_mem _ herest)
    · simp only [hik, ↓reduceIte, List.mem_cons]
      rintro e (rfl | herest)
      · exact hpos (k, c) List.mem_cons_self
      · exact ih (fun e' he' ↦ hpos e' (List.mem_cons_of_mem _ he')) e herest

private lemma chainInsert_steps_of_notMem (ip : IPv4) {chain : List (IPv4 × ℕ)}
    (hnot : ip ∉ chain.map Prod.fst) :
    (chainInsert ip chain).1 = chain ++ [(ip, 1)] ∧
      (chainInsert ip chain).2 = chain.length + 1 := by
  induction chain with
  | nil => simp [chainInsert]
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    obtain ⟨hik, hnot_rest⟩ := hnot
    obtain ⟨ihChain, ihSteps⟩ := ih hnot_rest
    simp [chainInsert, hik, ihChain, ihSteps]

/-- Fold `chainInsert` over a list `P` into a single collision chain, returning
`(finalChain, totalComparisonSteps)`. -/
def chainBuild (P : List IPv4) : List (IPv4 × ℕ) × ℕ :=
  P.foldl
    (fun acc ip ↦
      let step := chainInsert ip acc.1
      (step.1, acc.2 + step.2))
    ([], 0)

private lemma chainBuild_distinct_aux (pref suff : List IPv4) (c : ℕ)
    (hnd : (pref ++ suff).Nodup) :
    let initChain := pref.map fun ip ↦ (ip, 1)
    (suff.foldl
      (fun acc ip ↦
        let step := chainInsert ip acc.1
        (step.1, acc.2 + step.2))
      (initChain, c)).2 =
      c + suff.length * pref.length + suff.length * (suff.length + 1) / 2 := by
  induction suff generalizing pref c with
  | nil => simp
  | cons ip rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hnot : ip ∉ ((pref.map fun x ↦ (x, 1)).map Prod.fst) := by
      simp only [List.map_map, Function.comp_def, List.map_id']
      intro hmem
      have hnd' : (pref ++ ip :: rest).Nodup := hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 ip hmem ip List.mem_cons_self rfl
    obtain ⟨hchain, hsteps⟩ := chainInsert_steps_of_notMem ip hnot
    have hinit : (pref.map fun x ↦ (x, 1)) ++ [(ip, 1)] = (pref ++ [ip]).map fun x ↦ (x, 1) := by
      simp
    have hnd_next : ((pref ++ [ip]) ++ rest).Nodup := by
      simpa [List.append_assoc] using hnd
    have ih_res := ih (pref ++ [ip]) (c + (pref.length + 1)) hnd_next
    simp only [List.length_map] at hsteps
    rw [hchain, hsteps, hinit]
    rw [ih_res]
    simp only [List.length_append, List.length_singleton]
    have htri : rest.length * (rest.length + 1) / 2 + (rest.length + 1) =
        (rest.length + 1) * (rest.length + 1 + 1) / 2 := by
      have hdvd : 2 ∣ rest.length * (rest.length + 1) := by
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self rest.length).two_dvd
      rcases hdvd with ⟨m, hm⟩
      have h2 : (rest.length + 1) * (rest.length + 1 + 1) = 2 * (m + (rest.length + 1)) := by
        linarith
      rw [hm, h2]
      omega
    rw [← htri]
    ring

/-- Worst-case collision-chain cost (`ess.tex` Section 1 line 97 & Section 4.3 line 350): when `n`
distinct IPv4 addresses collide into a single hash bucket, linear collision chaining performs
exactly `n * (n + 1) / 2` key-comparison steps (`Θ(n^2)`). -/
theorem chainBuildDistinct_steps {P : List IPv4} (hnd : P.Nodup) :
    (chainBuild P).2 = P.length * (P.length + 1) / 2 := by
  simpa [chainBuild] using chainBuild_distinct_aux [] P 0 (by simpa using hnd)

/-- An `M`-bucket collision-chained hash table mapping each bucket `b : Fin M` to a list of
`(IPv4 × ℕ)` occurrence pairs. -/
abbrev HashBucketTable (M : ℕ) : Type :=
  Fin M → List (IPv4 × ℕ)

/-- Initial empty `M`-bucket hash table. -/
def hashTableEmpty (M : ℕ) : HashBucketTable M :=
  fun _ ↦ []

/-- Insert one IPv4 record `ip` into bucket `hash ip` of `tbl` via `chainInsert`, returning
`(updatedTable, comparisonSteps)`. -/
def hashTableStep {M : ℕ} (hash : IPv4 → Fin M) (tbl : HashBucketTable M) (ip : IPv4) :
    HashBucketTable M × ℕ :=
  let b := hash ip
  let res := chainInsert ip (tbl b)
  (fun b' ↦ if b' = b then res.1 else tbl b', res.2)

/-- Build a collision-chained hash table over stream `P` using `hash : IPv4 → Fin M`, returning
`(finalTable, totalSteps)`. -/
def hashTableBuild {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) :
    HashBucketTable M × ℕ :=
  P.foldl
    (fun acc ip ↦
      let step := hashTableStep hash acc.1 ip
      (step.1, acc.2 + step.2))
    (hashTableEmpty M, 0)

/-- Extract all `(ip, count)` entries across all `M` buckets of `tbl`. -/
def hashTableEntries {M : ℕ} (tbl : HashBucketTable M) : List (IPv4 × ℕ) :=
  (List.finRange M).flatMap tbl

private lemma hashTableBuild_bucket_eq {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4)
    (b : Fin M) :
    (hashTableBuild hash P).1 b =
      (chainBuild (P.filter fun ip ↦ hash ip == b)).1 := by
  have haux : ∀ (suff : List IPv4) (tbl : HashBucketTable M) (c1 c2 : ℕ),
      (suff.foldl
        (fun acc ip ↦
          let step := hashTableStep hash acc.1 ip
          (step.1, acc.2 + step.2))
        (tbl, c1)).1 b =
      ((suff.filter fun ip ↦ hash ip == b).foldl
        (fun acc ip ↦
          let step := chainInsert ip acc.1
          (step.1, acc.2 + step.2))
        (tbl b, c2)).1 := by
    intro suff
    induction suff with
    | nil => intros; rfl
    | cons ip rest ih =>
      intro tbl c1 c2
      simp only [List.foldl_cons]
      by_cases hb : hash ip = b
      · simp only [List.filter_cons, hb, beq_self_eq_true, ↓reduceIte, List.foldl_cons]
        have hstep : (hashTableStep hash tbl ip).1 b = (chainInsert ip (tbl b)).1 := by
          simp [hashTableStep, hb]
        rw [ih (hashTableStep hash tbl ip).1 _ (c2 + (chainInsert ip (tbl b)).2), hstep]
      · have hbeq : (hash ip == b) = false := beq_false_of_ne hb
        simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        have hstep : (hashTableStep hash tbl ip).1 b = tbl b := by
          have hne : b ≠ hash ip := Ne.symm hb
          simp [hashTableStep, hne]
        rw [ih (hashTableStep hash tbl ip).1 _ c2, hstep]
  exact haux P (hashTableEmpty M) 0 0

private lemma chainBuild_spec (L : List IPv4) :
    (((chainBuild L).1).map Prod.fst).Nodup ∧
      (∀ e ∈ (chainBuild L).1, 0 < e.2) ∧
      (∀ ip, chainLookup ip (chainBuild L).1 = L.count ip) := by
  have haux : ∀ (suff : List IPv4) (chain : List (IPv4 × ℕ)) (c : ℕ),
      (chain.map Prod.fst).Nodup →
      (∀ e ∈ chain, 0 < e.2) →
      let res := suff.foldl
        (fun acc ip ↦ let step := chainInsert ip acc.1; (step.1, acc.2 + step.2))
        (chain, c)
      (res.1.map Prod.fst).Nodup ∧
        (∀ e ∈ res.1, 0 < e.2) ∧
        (∀ ip, chainLookup ip res.1 = chainLookup ip chain + suff.count ip) := by
    intro suff
    induction suff with
    | nil =>
      intro chain c hnd hpos
      exact ⟨hnd, hpos, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro chain c hnd hpos
      simp only [List.foldl_cons]
      have hnd' := chainInsert_nodup_fst x hnd
      have hpos' := chainInsert_pos x hpos
      obtain ⟨ih1, ih2, ih3⟩ := ih (chainInsert x chain).1 (c + (chainInsert x chain).2) hnd' hpos'
      refine ⟨ih1, ih2, fun ip ↦ ?_⟩
      rw [ih3 ip, chainInsert_lookup x ip chain, List.count_cons]
      by_cases hix : x = ip
      · subst hix
        simp only [↓reduceIte, beq_self_eq_true]
        omega
      · have hne : ip ≠ x := Ne.symm hix
        have hbeq : (x == ip) = false := beq_false_of_ne hix
        simp only [hne, ↓reduceIte, hbeq, Bool.false_eq_true]
        omega
  obtain ⟨h1, h2, h3⟩ := haux L [] 0 List.nodup_nil (fun _ h ↦ by simp at h)
  exact ⟨h1, h2, fun ip ↦ by simpa [chainBuild] using h3 ip⟩

private lemma count_filter_hash {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) (b : Fin M)
    (ip : IPv4) :
    (P.filter fun x ↦ hash x == b).count ip = if hash ip = b then P.count ip else 0 := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    by_cases hxb : hash x = b
    · simp only [List.filter_cons, hxb, beq_self_eq_true, ↓reduceIte]
      by_cases hix : x = ip
      · subst hix
        simp [List.count_cons_self, ih, ite_eq_left hxb]
      · rw [List.count_cons_of_ne hix, List.count_cons_of_ne hix, ih]
    · have hbeq : (hash x == b) = false := beq_false_of_ne hxb
      simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hip : hash ip = b
      · have hne : x ≠ ip := fun h ↦ hxb (h ▸ hip)
        rw [ite_eq_left hip, ite_eq_left hip, List.count_cons_of_ne hne]
      · rw [ite_eq_right hip, ite_eq_right hip]

private lemma chainBuild_mem_iff {L : List IPv4} {p : IPv4 × ℕ} :
    p ∈ (chainBuild L).1 ↔ p.1 ∈ L ∧ p.2 = L.count p.1 := by
  obtain ⟨hnd, hpos, hlook⟩ := chainBuild_spec L
  rw [mem_chain_iff_lookup hnd hpos, hlook p.1]
  constructor
  · rintro ⟨hp_pos, hcnt⟩
    exact ⟨List.count_pos_iff.mp (hcnt.symm ▸ hp_pos), hcnt.symm⟩
  · rintro ⟨hmem, hcnt⟩
    exact ⟨hcnt ▸ List.count_pos_iff.mpr hmem, hcnt.symm⟩

private lemma hashTableEntries_bucket_spec {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4)
    (b : Fin M) {p : IPv4 × ℕ} (hp : p ∈ (hashTableBuild hash P).1 b) :
    hash p.1 = b ∧ p.2 = P.count p.1 ∧ 0 < p.2 := by
  rw [hashTableBuild_bucket_eq] at hp
  obtain ⟨hmem_filt, hcnt_filt⟩ := chainBuild_mem_iff.mp hp
  simp only [List.mem_filter, beq_iff_eq] at hmem_filt
  rw [count_filter_hash, ite_eq_left hmem_filt.2] at hcnt_filt
  exact ⟨hmem_filt.2, hcnt_filt, hcnt_filt ▸ List.count_pos_iff.mpr hmem_filt.1⟩

/-- For any bucket count `M` and hash function `hash : IPv4 → Fin M`, the entries collected across
all `M` buckets of `(hashTableBuild hash P).1` form a permutation of `ipCountPairs P`. -/
theorem hashTableEntries_perm {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) :
    (hashTableEntries (hashTableBuild hash P).1).Perm (ipCountPairs P) := by
  have hnd_all : ∀ buckets : List (Fin M), buckets.Nodup →
      (((buckets.flatMap (hashTableBuild hash P).1)).map Prod.fst).Nodup := by
    intro buckets hnd
    induction buckets with
    | nil => simp
    | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.map_append, List.nodup_append]
      have hnd_b : (((hashTableBuild hash P).1 b).map Prod.fst).Nodup := by
        rw [hashTableBuild_bucket_eq]
        exact (chainBuild_spec _).1
      refine ⟨hnd_b, ih hnd.2, fun ip hip1 ip' hip2 heq ↦ ?_⟩
      rcases List.mem_map.mp hip1 with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hip2 with ⟨q, hq, hqp⟩
      rcases List.mem_flatMap.mp hq with ⟨b', hb', hqb'⟩
      have hb1 : hash p.1 = b := (hashTableEntries_bucket_spec hash P b hp).1
      have hb2 : hash q.1 = b' := (hashTableEntries_bucket_spec hash P b' hqb').1
      have hbb : b = b' := by rw [← hb1, heq, ← hqp, hb2]
      exact hnd.1 (hbb ▸ hb')
  refine perm_ipCountPairs_of_nodup_fst
    (hnd_all (List.finRange M) (List.nodup_finRange M)) ?_ ?_
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨b, _, hpb⟩
    exact (hashTableEntries_bucket_spec hash P b hpb).2
  · intro ip hip
    set b := hash ip
    refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
    rw [hashTableBuild_bucket_eq]
    refine chainBuild_mem_iff.mpr ⟨?_, ?_⟩
    · simp [List.mem_filter, hip, b]
    · rw [count_filter_hash, ite_eq_left rfl]

/-- Executable `Hash Mapping` baseline (`ess.tex` Section 4.1, line 337): aggregates all IPv4
records of `P` into an `M`-bucket hash table using `hash : IPv4 → Fin M`, then constructs a size-`k`
minimum heap from the aggregated statistical results. -/
def hashMappingRun {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) (k : ℕ) :
    List (IPv4 × ℕ) × ℕ :=
  let built := hashTableBuild hash P
  let entries := hashTableEntries built.1
  let heapRes := topKHeapRun k entries
  (heapRes.1, built.2 + heapRes.2)

/-- Descending-sorted `Hash Mapping` baseline top-`k` pipeline. -/
def hashMappingRunSorted {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) (k : ℕ) :
    List (IPv4 × ℕ) :=
  topKExtractSorted k (hashTableEntries (hashTableBuild hash P).1)

/-- For every hash function `hash : IPv4 → Fin M`, stream `P`, and target `k`,
`(hashMappingRun hash P k).1` returns a valid top-`k` frequent IPv4 list satisfying
`IsTopKIPs P k`. -/
theorem hashMappingRun_correct {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (hashMappingRun hash P k).1 := by
  have hperm := hashTableEntries_perm hash P
  have hnd : ((hashTableEntries (hashTableBuild hash P).1).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  exact isTopKIPs_of_perm_entries hperm (topKHeapRun_correct k hnd)

/-- For every hash function `hash : IPv4 → Fin M`, stream `P`, and target `k`,
`hashMappingRunSorted hash P k` satisfies `IsSortedTopKIPs P k`. -/
theorem hashMappingRunSorted_correct {M : ℕ} (hash : IPv4 → Fin M) (P : List IPv4) (k : ℕ) :
    IsSortedTopKIPs P k (hashMappingRunSorted hash P k) := by
  have hperm := hashTableEntries_perm hash P
  have hnd : ((hashTableEntries (hashTableBuild hash P).1).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  exact isSortedTopKIPs_iff.mpr
    ⟨isTopKIPs_of_perm_entries hperm (topKExtractSorted_correct k hnd),
      topKExtractSorted_pairwise k _⟩

/-- Pigeonhole hash-collision theorem on active IPv4 subsets (`ess.tex` Section 1 line 97 &
Section 4.3 line 350): for any finite active set `S : Finset IPv4` and bucket count `M < S.card`,
every hash function `hash : IPv4 → Fin M` suffers at least one collision between two distinct
addresses `ip₁, ip₂ ∈ S`. -/
theorem exists_hash_collision_of_lt_card {M : ℕ} {S : Finset IPv4} (hM : M < S.card)
    (hash : IPv4 → Fin M) :
    ∃ ip₁ ∈ S, ∃ ip₂ ∈ S, ip₁ ≠ ip₂ ∧ hash ip₁ = hash ip₂ := by
  have hlt : (Finset.univ : Finset (Fin M)).card < S.card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hM
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun ip _ ↦ Finset.mem_univ (hash ip))

/-- Pigeonhole hash-collision theorem on the IPv4 address space (`ess.tex` Section 1 line 97):
for any bucket count `M < 256 ^ 4`, every hash function `hash : IPv4 → Fin M` maps at least two
distinct IPv4 addresses to the same hash code. -/
theorem exists_hash_collision_ipv4 {M : ℕ} (hM : M < 256 ^ 4) (hash : IPv4 → Fin M) :
    ∃ ip₁ ip₂ : IPv4, ip₁ ≠ ip₂ ∧ hash ip₁ = hash ip₂ := by
  have hlt : Fintype.card (Fin M) < Fintype.card IPv4 := by
    rw [Fintype.card_fin, card_ipv4]
    exact hM
  exact Fintype.exists_ne_map_eq_of_card_lt hash hlt

/-- In contrast to bounded-bucket hash functions (`exists_hash_collision_ipv4`), TLMB's radix-256
two-layer mapping `IPv4.equivBlockSlotLast` is bijective on `IPv4` with zero collisions
(`ess.tex` Abstract line 80 & Section 4.3 line 350). -/
theorem tlmb_indexing_collision_free :
    Function.Bijective IPv4.equivBlockSlotLast :=
  IPv4.equivBlockSlotLast.bijective

/-- SSMB's radix-256 per-subset mapping `IPv4.equivFirstTail` is bijective on `IPv4` with zero
collisions (`ess.tex` Section 3.3.2 line 213 & Section 4.3 line 350). -/
theorem ssmb_indexing_collision_free :
    Function.Bijective IPv4.equivFirstTail :=
  IPv4.equivFirstTail.bijective

end HashMappingBaseline

section BenchmarkSpecifications

/-- Parameters of a synthetic IPv4 benchmark dataset from Table 2 (`\label{tb:statistics}`,
`ess.tex` lines 258–275 and Section 4.1 line 331). -/
structure SyntheticDatasetSpec where
  /-- Dataset identifier (`1`, `2`, or `3`). -/
  datasetId : ℕ
  /-- Total number of IPv4 flow records (`n`). -/
  numRecords : ℕ
  /-- Number of distinct individual IPv4 addresses. -/
  numDistinctIPs : ℕ
  /-- Mean number of records per distinct IPv4 address (`100`). -/
  avgRecordsPerIP : ℕ
  deriving DecidableEq, Repr

/-- Synthetic Dataset 1 from Table 2 (`ess.tex` line 270): `5,000,000` IP records across `50,000`
individual IP addresses (`100` records per IP on average). -/
def dataset1Spec : SyntheticDatasetSpec :=
  ⟨1, 5000000, 50000, 100⟩

/-- Synthetic Dataset 2 from Table 2 (`ess.tex` line 271): `10,000,000` IP records across `100,000`
individual IP addresses (`100` records per IP on average). -/
def dataset2Spec : SyntheticDatasetSpec :=
  ⟨2, 10000000, 100000, 100⟩

/-- Synthetic Dataset 3 from Table 2 (`ess.tex` line 272): `50,000,000` IP records across `500,000`
individual IP addresses (`100` records per IP on average). -/
def dataset3Spec : SyntheticDatasetSpec :=
  ⟨3, 50000000, 500000, 100⟩

/-- All three synthetic datasets in Table 2 satisfy `numRecords = numDistinctIPs * avgRecordsPerIP`
with `avgRecordsPerIP = 100` and `numDistinctIPs ≤ 500,000` (`ess.tex` Section 4.1 line 331). -/
theorem datasetSpecs_consistent :
    dataset1Spec.numRecords = dataset1Spec.numDistinctIPs * dataset1Spec.avgRecordsPerIP ∧
    dataset2Spec.numRecords = dataset2Spec.numDistinctIPs * dataset2Spec.avgRecordsPerIP ∧
    dataset3Spec.numRecords = dataset3Spec.numDistinctIPs * dataset3Spec.avgRecordsPerIP ∧
    dataset1Spec.numDistinctIPs ≤ 500000 ∧
    dataset2Spec.numDistinctIPs ≤ 500000 ∧
    dataset3Spec.numDistinctIPs ≤ 500000 := by
  decide

/-- Theoretical memory hierarchy across the Table 2–4 benchmark regime (`ess.tex` Sections 3.4
and 4.2–4.3): for any IPv4 stream `P` with at most `500,000` distinct IPv4 addresses (covering
all three synthetic datasets in Table 2), SSMB's constant `128 MiB` block uses at most TLMB's
table memory `tlmbTableBytes (tlmbBuild P).1`, which in turn is strictly bounded by `1,128 MiB`
and strictly less than the `32 GiB` dense 4D preallocation `dense4DBytes`. -/
theorem ssmb_le_tlmb_lt_dense4D_of_card_le {P : List IPv4}
    (hcard : (distinctIPs P).card ≤ 500000) :
    ssmbSharedBytes ≤ tlmbTableBytes (tlmbBuild P).1 ∧
      tlmbTableBytes (tlmbBuild P).1 ≤ 128 * 1024 ^ 2 + 500000 * 2048 ∧
      tlmbTableBytes (tlmbBuild P).1 < dense4DBytes := by
  have hpre : (distinctPrefixes P).card ≤ (distinctIPs P).card :=
    Finset.card_image_le
  have hpre_bound : (distinctPrefixes P).card ≤ 500000 :=
    hpre.trans hcard
  rw [ssmbSharedBytes_eq, tlmbTableBytes_build, dense4DBytes_eq]
  refine ⟨by omega, by omega, by omega⟩

end BenchmarkSpecifications

end Papers.arxiv_2108_04000
