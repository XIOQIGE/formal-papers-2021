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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2108_04000.IPv4AndMemory
public import Papers.arxiv_2108_04000.MinHeap

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single Shared Memory Block (SSMB) and IP Mapping Top-$k$ Algorithms

Formalizes the Single Shared Memory Block (`SSMB`) algorithm, the two-stage `IP Mapping`
baseline, exact correctness proofs, constant shared-block memory and time complexity bounds,
and the Algorithm 2 pseudocode discrepancy witness from Jie Chen and Hua Mao, *Efficient
algorithms for collecting the statistics of large-scale IP address data* (`arXiv:2108.04000`,
`ess.tex`, Sections 3.3.2, 3.4, and 4.1).

## Main declarations

- **Shared block and single-pass counting**: `Papers.arxiv_2108_04000.SSMBBlock`,
  `Papers.arxiv_2108_04000.ssmbZeroBlock`, `Papers.arxiv_2108_04000.ssmbCountStep`,
  `Papers.arxiv_2108_04000.ssmbCountPass`, `Papers.arxiv_2108_04000.ssmbCountPass_steps`,
  `Papers.arxiv_2108_04000.ssmbCountPass_read`, `Papers.arxiv_2108_04000.ssmbExtractPass`,
  `Papers.arxiv_2108_04000.ssmbExtractPass_perm`.
- **Active first-octet partitioning and full SSMB execution**:
  `Papers.arxiv_2108_04000.activeOctetsList`,
  `Papers.arxiv_2108_04000.activeOctetsList_length_eq`,
  `Papers.arxiv_2108_04000.activeOctetsList_length_le`,
  `Papers.arxiv_2108_04000.ssmbExtractAll_perm`, `Papers.arxiv_2108_04000.ssmbRun`,
  `Papers.arxiv_2108_04000.ssmbRun_correct`, `Papers.arxiv_2108_04000.ssmbRunSorted`,
  `Papers.arxiv_2108_04000.ssmbRunSorted_correct`,
  `Papers.arxiv_2108_04000.ssmbRunSorted_extract_steps_le`.
- **IP Mapping baseline**: `Papers.arxiv_2108_04000.ipMappingRun`,
  `Papers.arxiv_2108_04000.ipMapping_survivors_length_le`,
  `Papers.arxiv_2108_04000.ipMappingRun_correct`.
- **Memory and complexity bounds**: `Papers.arxiv_2108_04000.ssmbSharedBytes`,
  `Papers.arxiv_2108_04000.ssmbSharedBytes_eq`,
  `Papers.arxiv_2108_04000.ssmbSharedBytes_le_ipMappingBytes`,
  `Papers.arxiv_2108_04000.ssmbSharedBytes_isBigO_const`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_eq`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_le`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_isBigO_linear`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_isBigO_bounded`,
  `Papers.arxiv_2108_04000.ssmbRun_steps_le`, `Papers.arxiv_2108_04000.ssmbRun_isBigO_linear`,
  `Papers.arxiv_2108_04000.ssmbRun_isBigO_bounded`.
- **Algorithm 2 pseudocode discrepancy witness**: `Papers.arxiv_2108_04000.ssmbPrintedInnerStep`,
  `Papers.arxiv_2108_04000.ssmbPrintedPass`, `Papers.arxiv_2108_04000.ssmbPrintedPass_collision`.

## Source correspondence

- `ess.tex` Section 3.3.2 (Algorithm 2, lines 212–242):
  `Papers.arxiv_2108_04000.SSMBBlock`, `Papers.arxiv_2108_04000.ssmbZeroBlock`,
  `Papers.arxiv_2108_04000.ssmbCountPass`, `Papers.arxiv_2108_04000.ssmbExtractPass`,
  `Papers.arxiv_2108_04000.activeOctetsList`, `Papers.arxiv_2108_04000.ssmbRun`,
  `Papers.arxiv_2108_04000.ssmbRunSorted`, `Papers.arxiv_2108_04000.ssmbRun_correct`,
  `Papers.arxiv_2108_04000.ssmbRunSorted_correct`.
- `ess.tex` Section 3.4 (line 247):
  `Papers.arxiv_2108_04000.ssmbSharedBytes`, `Papers.arxiv_2108_04000.ssmbSharedBytes_eq`,
  `Papers.arxiv_2108_04000.ssmbSharedBytes_isBigO_const`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_le`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_isBigO_linear`,
  `Papers.arxiv_2108_04000.ssmbCountTotalSteps_isBigO_bounded`,
  `Papers.arxiv_2108_04000.ssmbRun_steps_le`, `Papers.arxiv_2108_04000.ssmbRun_isBigO_linear`,
  `Papers.arxiv_2108_04000.ssmbRun_isBigO_bounded`.
- `ess.tex` Section 4.1 (`IP Mapping`, line 339):
  `Papers.arxiv_2108_04000.ipMappingRun`,
  `Papers.arxiv_2108_04000.ipMapping_survivors_length_le`,
  `Papers.arxiv_2108_04000.ipMappingRun_correct`.
-/

@[expose] public section

open Asymptotics Filter

namespace Papers.arxiv_2108_04000

section SharedBlockCounting

/-- A single `128 MiB` shared memory block of $256^3$ 64-bit counter slots indexed by
`Fin (256 ^ 3)`. -/
abbrev SSMBBlock : Type := Fin (256 ^ 3) → ℕ

/-- The zero-initialized shared memory block assigning `0` to every slot. -/
def ssmbZeroBlock : SSMBBlock := fun _ ↦ 0

@[simp]
theorem ssmbZeroBlock_apply (idx : Fin (256 ^ 3)) : ssmbZeroBlock idx = 0 :=
  rfl

/-- Increments the shared-block slot `ssmbSlotIdx ip.b ip.c ip.d` by `1` whenever `ip.a = a`,
leaving all other slots and non-matching IP addresses unchanged. -/
def ssmbCountStep (a : Fin 256) (blk : SSMBBlock) (ip : IPv4) : SSMBBlock :=
  if ip.a = a then
    let idx := ssmbSlotIdx ip.b ip.c ip.d
    fun j ↦ if j = idx then blk j + 1 else blk j
  else
    blk

private lemma ssmbCountStep_read (a b c d : Fin 256) (blk : SSMBBlock) (ip : IPv4) :
    ssmbCountStep a blk ip (ssmbSlotIdx b c d) =
      blk (ssmbSlotIdx b c d) + if ip = ⟨a, b, c, d⟩ then 1 else 0 := by
  by_cases ha : ip.a = a
  · simp only [ssmbCountStep, ha, ↓reduceIte]
    by_cases hbcd : ssmbSlotIdx b c d = ssmbSlotIdx ip.b ip.c ip.d
    · obtain ⟨hb, hc, hd⟩ := ssmbSlotIdx_injective hbcd
      have hip : ip = ⟨a, b, c, d⟩ := by
        ext <;> simp [ha, hb, hc, hd]
      simp [hbcd, hip]
    · have hip : ip ≠ ⟨a, b, c, d⟩ := by
        intro heq
        apply hbcd
        rw [heq]
      simp [hbcd, hip]
  · have hip : ip ≠ ⟨a, b, c, d⟩ := fun heq ↦ ha (by rw [heq])
    simp [ssmbCountStep, ha, hip]

/-- Single counting pass of SSMB for first-octet subset `a`: re-zeros the $256^3$-slot shared
block (`256 ^ 3` zeroing steps), scans every record of `P` (`P.length` checks), and increments
the slot `ssmbSlotIdx ip.b ip.c ip.d` whenever `ip.a = a`. Returns `(finalBlock, stepCount)`. -/
def ssmbCountPass (P : List IPv4) (a : Fin 256) : SSMBBlock × ℕ :=
  P.foldl
    (fun acc ip ↦ (ssmbCountStep a acc.1 ip, acc.2 + 1))
    (ssmbZeroBlock, 256 ^ 3)

private lemma ssmbCountPass_fold_spec (P : List IPv4) (a : Fin 256) (blk : SSMBBlock)
    (steps : ℕ) :
    (∀ b c d : Fin 256,
      (P.foldl (fun acc ip ↦ (ssmbCountStep a acc.1 ip, acc.2 + 1)) (blk, steps)).1
          (ssmbSlotIdx b c d) =
        blk (ssmbSlotIdx b c d) + P.count ⟨a, b, c, d⟩) ∧
    (P.foldl (fun acc ip ↦ (ssmbCountStep a acc.1 ip, acc.2 + 1)) (blk, steps)).2 =
      steps + P.length := by
  induction P generalizing blk steps with
  | nil => simp
  | cons ip rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨ihRead, ihSteps⟩ := ih (ssmbCountStep a blk ip) (steps + 1)
    refine ⟨fun b c d ↦ ?_, by omega⟩
    rw [ihRead b c d, ssmbCountStep_read]
    by_cases heq : ip = ⟨a, b, c, d⟩
    · subst heq
      rw [ite_eq_left rfl, List.count_cons_self]
      omega
    · rw [ite_eq_right heq, List.count_cons_of_ne heq]
      omega

/-- Exact step count of `ssmbCountPass P a`: `256 ^ 3` zeroing steps plus `P.length` record
checks. -/
theorem ssmbCountPass_steps (P : List IPv4) (a : Fin 256) :
    (ssmbCountPass P a).2 = 256 ^ 3 + P.length :=
  (ssmbCountPass_fold_spec P a ssmbZeroBlock (256 ^ 3)).2

/-- Exactness of single-pass shared-block counting: after `ssmbCountPass P a`, reading slot
`ssmbSlotIdx b c d` returns the exact multiplicity `P.count ⟨a, b, c, d⟩`. -/
theorem ssmbCountPass_read (P : List IPv4) (a b c d : Fin 256) :
    (ssmbCountPass P a).1 (ssmbSlotIdx b c d) = P.count ⟨a, b, c, d⟩ := by
  dsimp only [ssmbCountPass]
  rw [(ssmbCountPass_fold_spec P a ssmbZeroBlock (256 ^ 3)).1 b c d]
  simp

/-- Extracts all nonzero `(ip, count)` entries for first-octet subset `a` by traversing every
index `idx` in `List.finRange (256 ^ 3)` and decoding `ssmbSlotEquiv.symm idx = (b, c, d)` into
`⟨a, b, c, d⟩`. -/
def ssmbExtractPass (a : Fin 256) (blk : SSMBBlock) : List (IPv4 × ℕ) :=
  (List.finRange (256 ^ 3)).filterMap fun idx ↦
    if 0 < blk idx then
      some (⟨a, (ssmbSlotEquiv.symm idx).1, (ssmbSlotEquiv.symm idx).2.1,
        (ssmbSlotEquiv.symm idx).2.2⟩, blk idx)
    else
      none

private lemma map_fst_filterMap_ite {α β γ : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → β) (g : α → γ) (L : List α) :
    (L.filterMap fun x ↦ if p x then some (f x, g x) else none).map Prod.fst =
      (L.filter fun x ↦ decide (p x)).map f := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih]

private lemma ssmbExtractPass_aux_nodup_fst (a : Fin 256) (blk : SSMBBlock)
    (L : List (Fin (256 ^ 3))) (hL : L.Nodup) :
    ((L.filterMap fun idx ↦
        if 0 < blk idx then
          some ((⟨a, (ssmbSlotEquiv.symm idx).1, (ssmbSlotEquiv.symm idx).2.1,
            (ssmbSlotEquiv.symm idx).2.2⟩ : IPv4), blk idx)
        else none).map Prod.fst).Nodup := by
  rw [map_fst_filterMap_ite]
  refine (hL.filter _).map ?_
  intro idx₁ idx₂ heq
  have ht : ssmbSlotEquiv.symm idx₁ = ssmbSlotEquiv.symm idx₂ := by
    have h1 := congrArg IPv4.b heq
    have h2 := congrArg IPv4.c heq
    have h3 := congrArg IPv4.d heq
    exact Prod.ext h1 (Prod.ext h2 h3)
  exact ssmbSlotEquiv.symm.injective ht

private lemma ssmbExtractPass_nodup_fst (a : Fin 256) (blk : SSMBBlock) :
    ((ssmbExtractPass a blk).map Prod.fst).Nodup :=
  ssmbExtractPass_aux_nodup_fst a blk (List.finRange (256 ^ 3)) (List.nodup_finRange (256 ^ 3))

private lemma mem_ssmbExtractPass_iff {a : Fin 256} {blk : SSMBBlock} {p : IPv4 × ℕ} :
    p ∈ ssmbExtractPass a blk ↔
      ∃ idx : Fin (256 ^ 3), 0 < blk idx ∧
        let t := ssmbSlotEquiv.symm idx
        (⟨a, t.1, t.2.1, t.2.2⟩, blk idx) = p := by
  simp only [ssmbExtractPass, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨idx, h⟩
    by_cases hpos : 0 < blk idx
    · simp only [ite_eq_left hpos, Option.some.injEq] at h
      exact ⟨idx, hpos, h⟩
    · simp only [ite_eq_right hpos] at h
      cases h
  · rintro ⟨idx, hpos, rfl⟩
    exact ⟨idx, by simp [hpos]⟩

private lemma count_filter_firstOctet (P : List IPv4) (a : Fin 256) (ip : IPv4) :
    (P.filter fun x ↦ x.a == a).count ip = if ip.a = a then P.count ip else 0 := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x.a = a
    · simp only [List.filter_cons, hxa, beq_self_eq_true, ↓reduceIte]
      by_cases hix : x = ip
      · subst hix
        simp only [List.count_cons_self, ih, ite_eq_left hxa]
      · rw [List.count_cons_of_ne hix, List.count_cons_of_ne hix, ih]
    · simp only [List.filter_cons, beq_iff_eq, hxa, ↓reduceIte, ih]
      by_cases hip : ip.a = a
      · have hne : x ≠ ip := fun h ↦ hxa (h ▸ hip)
        rw [ite_eq_left hip, ite_eq_left hip, List.count_cons_of_ne hne]
      · rw [ite_eq_right hip, ite_eq_right hip]

private lemma mem_filter_firstOctet {P : List IPv4} {a : Fin 256} {ip : IPv4} :
    ip ∈ P.filter (fun x ↦ x.a == a) ↔ ip ∈ P ∧ ip.a = a := by
  simp [List.mem_filter, beq_iff_eq]

private lemma ssmbExtractPass_mem_spec {P : List IPv4} {a : Fin 256} {p : IPv4 × ℕ}
    (hp : p ∈ ssmbExtractPass a (ssmbCountPass P a).1) :
    p.1.a = a ∧ p.2 = P.count p.1 ∧ 0 < p.2 := by
  obtain ⟨idx, hpos, hEq⟩ := mem_ssmbExtractPass_iff.mp hp
  set t := ssmbSlotEquiv.symm idx
  have hslot : ssmbSlotIdx t.1 t.2.1 t.2.2 = idx := by
    change ssmbSlotEquiv (ssmbSlotEquiv.symm idx) = idx
    exact ssmbSlotEquiv.apply_symm_apply idx
  have hread : (ssmbCountPass P a).1 idx = P.count ⟨a, t.1, t.2.1, t.2.2⟩ := by
    rw [← hslot, ssmbCountPass_read]
  rw [← hEq]
  exact ⟨rfl, hread, hread ▸ hpos⟩

/-- The nonzero pairs extracted from `ssmbCountPass P a` are a permutation of `ipCountPairs`
on the subset `P.filter (fun ip ↦ ip.a == a)`. -/
theorem ssmbExtractPass_perm (P : List IPv4) (a : Fin 256) :
    (ssmbExtractPass a (ssmbCountPass P a).1).Perm
      (ipCountPairs (P.filter fun ip ↦ ip.a == a)) := by
  refine perm_ipCountPairs_of_nodup_fst (ssmbExtractPass_nodup_fst a _) ?_ ?_
  · intro p hp
    obtain ⟨ha, hcnt, hpos⟩ := ssmbExtractPass_mem_spec hp
    rw [count_filter_firstOctet, ite_eq_left ha]
    exact ⟨hcnt, hpos⟩
  · intro ip hip
    obtain ⟨hipP, ha⟩ := mem_filter_firstOctet.mp hip
    have hcnt : (P.filter fun x ↦ x.a == a).count ip = P.count ip := by
      rw [count_filter_firstOctet, ite_eq_left ha]
    have hpos : 0 < P.count ip := List.count_pos_iff.mpr hipP
    set idx := ssmbSlotIdx ip.b ip.c ip.d
    have ht : ssmbSlotEquiv.symm idx = (ip.b, ip.c, ip.d) :=
      ssmbSlotEquiv.symm_apply_apply (ip.b, ip.c, ip.d)
    have hread : (ssmbCountPass P a).1 idx = P.count ip := by
      rw [ssmbCountPass_read]
      have hip_eq : (⟨a, ip.b, ip.c, ip.d⟩ : IPv4) = ip := by
        ext <;> simp [ha]
      rw [hip_eq]
    refine mem_ssmbExtractPass_iff.mpr ⟨idx, hread ▸ hpos, ?_⟩
    rw [ht, hread, hcnt]
    ext <;> simp [ha]

end SharedBlockCounting

section SSMBAlgorithm

/-- Deduplicated list of distinct first octets occurring in `P`. -/
def activeOctetsList (P : List IPv4) : List (Fin 256) :=
  (P.map IPv4.a).dedup

/-- Definitional formula for `activeOctetsList`. -/
theorem activeOctetsList_def (P : List IPv4) :
    activeOctetsList P = (P.map IPv4.a).dedup :=
  rfl

/-- `activeOctetsList P` contains no duplicate first octets. -/
theorem nodup_activeOctetsList (P : List IPv4) : (activeOctetsList P).Nodup :=
  List.nodup_dedup _

@[simp]
theorem mem_activeOctetsList {P : List IPv4} {a : Fin 256} :
    a ∈ activeOctetsList P ↔ a ∈ distinctFirstOctets P := by
  simp only [activeOctetsList, List.mem_dedup, List.mem_map, mem_distinctFirstOctets]

/-- The length of `activeOctetsList P` equals `(distinctFirstOctets P).card`. -/
theorem activeOctetsList_length_eq (P : List IPv4) :
    (activeOctetsList P).length = (distinctFirstOctets P).card := by
  have hfin : (activeOctetsList P).toFinset = distinctFirstOctets P := by
    ext a
    simp only [List.mem_toFinset, mem_activeOctetsList]
  rw [← hfin, List.toFinset_card_of_nodup (nodup_activeOctetsList P)]

/-- The number of active first-octet subsets is at most `256`. -/
theorem activeOctetsList_length_le (P : List IPv4) :
    (activeOctetsList P).length ≤ 256 := by
  rw [activeOctetsList_length_eq]
  exact card_distinctFirstOctets_le_bound P

private lemma nodup_map_fst_flatMap_of_octet {octets : List (Fin 256)}
    (hnd : octets.Nodup) (h : Fin 256 → List (IPv4 × ℕ))
    (hnd_each : ∀ a ∈ octets, ((h a).map Prod.fst).Nodup)
    (hoct_each : ∀ a ∈ octets, ∀ p ∈ h a, p.1.a = a) :
    ((octets.flatMap h).map Prod.fst).Nodup := by
  induction octets with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨hnd_each a List.mem_cons_self,
      ih hnd.2 (fun b hb ↦ hnd_each b (List.mem_cons_of_mem a hb))
        (fun b hb p hp ↦ hoct_each b (List.mem_cons_of_mem a hb) p hp),
      fun ip hip1 ip' hip2 heq_ip ↦ ?_⟩
    rcases List.mem_map.mp hip1 with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hip2 with ⟨q, hq, hqp⟩
    rcases List.mem_flatMap.mp hq with ⟨b, hb, hqb⟩
    have ha : p.1.a = a := hoct_each a List.mem_cons_self p hp
    have hb_eq : q.1.a = b := hoct_each b (List.mem_cons_of_mem a hb) q hqb
    have hab : a = b := by rw [← ha, heq_ip, ← hqp, hb_eq]
    exact hnd.1 (hab ▸ hb)

/-- Concatenating all extracted pairs across `activeOctetsList P` yields a permutation of
`ipCountPairs P`. -/
theorem ssmbExtractAll_perm (P : List IPv4) :
    ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1).Perm
      (ipCountPairs P) := by
  refine perm_ipCountPairs_of_nodup_fst ?_ ?_ ?_
  · exact nodup_map_fst_flatMap_of_octet (nodup_activeOctetsList P)
      (fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)
      (fun a _ ↦ ssmbExtractPass_nodup_fst a (ssmbCountPass P a).1)
      (fun a _ p hp ↦ (ssmbExtractPass_mem_spec hp).1)
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨a, _, hpa⟩
    exact (ssmbExtractPass_mem_spec hpa).2
  · intro ip hip
    have ha_mem : ip.a ∈ activeOctetsList P :=
      mem_activeOctetsList.mpr (mem_distinctFirstOctets.mpr ⟨ip, hip, rfl⟩)
    have hperm_a := ssmbExtractPass_perm P ip.a
    have hfilt_mem : ip ∈ P.filter (fun x ↦ x.a == ip.a) :=
      mem_filter_firstOctet.mpr ⟨hip, rfl⟩
    have hcnt : (P.filter fun x ↦ x.a == ip.a).count ip = P.count ip := by
      rw [count_filter_firstOctet, ite_eq_left rfl]
    have hpair_mem : (ip, P.count ip) ∈ ipCountPairs (P.filter fun x ↦ x.a == ip.a) := by
      rw [← hcnt]
      exact mem_ipCountPairs_of_mem hfilt_mem
    exact List.mem_flatMap.mpr ⟨ip.a, ha_mem, hperm_a.symm.subset hpair_mem⟩

/-- Full SSMB multi-pass algorithm (`ess.tex` Section 3.3.2, Algorithm 2): iterates over each
active first octet `a ∈ activeOctetsList P`, executes `ssmbCountPass P a` (`256 ^ 3 + P.length`
steps), traverses all `256 ^ 3` shared-block slots via `ssmbExtractPass`, and maintains the
single shared size-`k` min-heap across subsets via `foldl` calling `topKStep k` per nonzero
entry. Returns `(finalHeap, totalStepCount)`. -/
def ssmbRun (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) × ℕ :=
  (activeOctetsList P).foldl
    (fun acc a ↦
      let countRes := ssmbCountPass P a
      let extracted := ssmbExtractPass a countRes.1
      extracted.foldl
        (fun hacc entry ↦
          let step := topKStep k hacc.1 entry
          (step.1, hacc.2 + step.2))
        (acc.1, acc.2 + (countRes.2 + 256 ^ 3)))
    ([], 0)

/-- Runs `ssmbRun P k` and extracts the resulting top-`k` IP-count pairs in descending order of
occurrence count via `heapExtractDescBy Prod.snd`. -/
def ssmbRunSorted (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) :=
  (heapExtractDescBy Prod.snd (ssmbRun P k).1).1

private lemma foldl_topKStep_eq_topKHeapRun (k : ℕ) (entries : List (IPv4 × ℕ)) :
    entries.foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      ([], 0) = topKHeapRun k entries :=
  rfl

private lemma foldl_topKStep_shift (k : ℕ) (entries : List (IPv4 × ℕ)) (h : List (IPv4 × ℕ))
    (c d : ℕ) :
    entries.foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      (h, c + d) =
    let r := entries.foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      (h, c)
    (r.1, r.2 + d) := by
  induction entries generalizing h c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.add_right_comm c d]
    exact ih _ _

private lemma foldl_topKStep_add (k : ℕ) (entries : List (IPv4 × ℕ)) (h : List (IPv4 × ℕ))
    (c : ℕ) :
    entries.foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      (h, c) =
    let r := entries.foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      (h, 0)
    (r.1, r.2 + c) := by
  simpa [Nat.zero_add] using foldl_topKStep_shift k entries h 0 c

private lemma foldl_ssmb_abstract (k B : ℕ) (stepCost : Fin 256 → ℕ)
    (hcost : ∀ a, stepCost a = B) (g : Fin 256 → List (IPv4 × ℕ))
    (octets : List (Fin 256)) (h : List (IPv4 × ℕ)) (c : ℕ) :
    octets.foldl
      (fun acc a ↦
        (g a).foldl
          (fun hacc entry ↦
            let step := topKStep k hacc.1 entry
            (step.1, hacc.2 + step.2))
          (acc.1, acc.2 + stepCost a))
      (h, c) =
    ((octets.flatMap g).foldl
      (fun hacc entry ↦
        let step := topKStep k hacc.1 entry
        (step.1, hacc.2 + step.2))
      (h, 0) |>.1,
      c + octets.length * B +
        ((octets.flatMap g).foldl
          (fun hacc entry ↦
            let step := topKStep k hacc.1 entry
            (step.1, hacc.2 + step.2))
          (h, 0)).2) := by
  induction octets generalizing h c with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.length_cons]
    rw [hcost a, foldl_topKStep_add]
    dsimp only
    set r1 := (g a).foldl
      (fun hacc entry ↦ let step := topKStep k hacc.1 entry; (step.1, hacc.2 + step.2))
      (h, 0)
    rw [ih r1.1 (r1.2 + (c + B))]
    rw [List.foldl_append, foldl_topKStep_add k (rest.flatMap g) r1.1 r1.2]
    dsimp only
    refine Prod.ext rfl ?_
    ring

private lemma ssmbRun_eq_topKHeapRun (P : List IPv4) (k : ℕ) :
    ssmbRun P k =
      ((topKHeapRun k
        ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)).1,
       (distinctFirstOctets P).card * (2 * 256 ^ 3 + P.length) +
         (topKHeapRun k
           ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)).2) := by
  have hrun := foldl_ssmb_abstract k (2 * 256 ^ 3 + P.length)
    (fun a ↦ (ssmbCountPass P a).2 + 256 ^ 3)
    (fun a ↦ by rw [ssmbCountPass_steps]; ring)
    (fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)
    (activeOctetsList P) [] 0
  rw [foldl_topKStep_eq_topKHeapRun, activeOctetsList_length_eq, Nat.zero_add] at hrun
  exact hrun

/-- The final heap returned by `ssmbRun P k` coincides with running `topKHeapRun k` on all
extracted nonzero entries across `activeOctetsList P`. -/
theorem ssmbRun_fst_eq (P : List IPv4) (k : ℕ) :
    (ssmbRun P k).1 =
      (topKHeapRun k
        ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)).1 := by
  rw [ssmbRun_eq_topKHeapRun]

/-- Exact total step count of `ssmbRun P k`: `q * (2 * 256 ^ 3 + P.length) + heapSteps`, where
`q = (distinctFirstOctets P).card`. -/
theorem ssmbRun_steps_eq (P : List IPv4) (k : ℕ) :
    (ssmbRun P k).2 =
      (distinctFirstOctets P).card * (2 * 256 ^ 3 + P.length) +
        (topKHeapRun k
          ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)).2 := by
  rw [ssmbRun_eq_topKHeapRun]

private lemma unique_fst_of_nodup_pairs {l : List (IPv4 × ℕ)}
    (hnd : (l.map Prod.fst).Nodup) {a b : IPv4 × ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (heq : a.1 = b.1) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | haxs <;> rcases hb with rfl | hbxs
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hbxs) hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem haxs) hnd.1
    · exact ih hnd.2 haxs hbxs

private lemma isTopKIPs_of_isTopKPairs {P : List IPv4} {entries : List (IPv4 × ℕ)}
    {k : ℕ} {res : List (IPv4 × ℕ)} (hperm : entries.Perm (ipCountPairs P))
    (htop : IsTopKPairs entries k res) : IsTopKIPs P k res := by
  rcases htop with ⟨hnd_res, hmem_res, hlen_res, hdom_res⟩
  have hnd_entries : (entries.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  refine (isTopKIPs_iff_of_subset_perm hperm hmem_res).mpr
    ⟨hnd_res.of_map Prod.fst, hlen_res, fun e he q hq hqnot ↦ ?_⟩
  have hq1_not : q.1 ∉ res.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨e', he', he1⟩
    have heq : e' = q :=
      unique_fst_of_nodup_pairs hnd_entries (hmem_res e' he') hq he1
    exact hqnot (heq ▸ he')
  exact hdom_res e he q hq hq1_not

/-- Exact top-$k$ correctness of `ssmbRun`: for every IPv4 stream `P` and target count `k`,
`(ssmbRun P k).1` satisfies `IsTopKIPs P k`. -/
theorem ssmbRun_correct (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (ssmbRun P k).1 := by
  rw [ssmbRun_fst_eq]
  have hperm := ssmbExtractAll_perm P
  have hnd : (((activeOctetsList P).flatMap fun a ↦
      ssmbExtractPass a (ssmbCountPass P a).1).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  exact isTopKIPs_of_isTopKPairs hperm (topKHeapRun_correct k hnd)

/-- Exact sorted top-$k$ correctness of `ssmbRunSorted`: for every IPv4 stream `P` and target
count `k`, `ssmbRunSorted P k` satisfies `IsSortedTopKIPs P k`. -/
theorem ssmbRunSorted_correct (P : List IPv4) (k : ℕ) :
    IsSortedTopKIPs P k (ssmbRunSorted P k) := by
  refine isSortedTopKIPs_iff.mpr ⟨?_, ?_⟩
  · exact isTopKIPs_of_perm (heapExtractDescBy_perm Prod.snd (ssmbRun P k).1).symm
      (ssmbRun_correct P k)
  · refine heapExtractDescBy_pairwise Prod.snd ?_
    rw [ssmbRun_fst_eq]
    exact isMinHeap_topKHeapRun k _

/-- Final descending heap extraction in `ssmbRunSorted` uses at most
`k * (2 * (Nat.log 2 k + 2))` comparison/swap steps (`O(k \log k)`). -/
theorem ssmbRunSorted_extract_steps_le (P : List IPv4) (k : ℕ) :
    (heapExtractDescBy Prod.snd (ssmbRun P k).1).2 ≤ k * (2 * (Nat.log 2 k + 2)) := by
  have hlen : (ssmbRun P k).1.length ≤ k := by
    rw [ssmbRun_fst_eq, topKHeapRun_length]
    exact min_le_left _ _
  have hsteps := heapExtractDescBy_steps_le Prod.snd (ssmbRun P k).1
  have hlog : Nat.log 2 (ssmbRun P k).1.length ≤ Nat.log 2 k := Nat.log_mono_right hlen
  exact le_trans hsteps (Nat.mul_le_mul hlen (by omega))

end SSMBAlgorithm

section IPMappingBaseline

/-- Two-stage IP Mapping baseline (`ess.tex` Section 4.1, line 339): partitions `P` across
active first octets `a ∈ activeOctetsList P`, independently counts each subset into its own
$256^3$-slot array and selects at most `k` local top entries via `topKHeapRun k`, merges the
at most `q * k` surviving pairs, and runs `topKHeapRun k` on the merged survivors. -/
def ipMappingRun (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) :=
  let subsetTopKs := (activeOctetsList P).map fun a ↦
    (topKHeapRun k (ssmbExtractPass a (ssmbCountPass P a).1)).1
  (topKHeapRun k subsetTopKs.flatten).1

private lemma sum_length_map_le_mul {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ k) :
    (l.map f).flatten.length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hxs := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
    rw [Nat.add_one_mul]
    omega

/-- The merged candidate list passed to the final min-heap in `ipMappingRun` contains at most
`(distinctFirstOctets P).card * k` entries (`q * k` survivors). -/
theorem ipMapping_survivors_length_le (P : List IPv4) (k : ℕ) :
    ((activeOctetsList P).map fun a ↦
      (topKHeapRun k (ssmbExtractPass a (ssmbCountPass P a).1)).1).flatten.length ≤
      (distinctFirstOctets P).card * k := by
  rw [← activeOctetsList_length_eq P]
  refine sum_length_map_le_mul _ _ k fun a _ ↦ ?_
  rw [topKHeapRun_length]
  exact min_le_left _ _

private lemma isTopKPairs_partition_merge_map {α β : Type*}
    {octets : List β} {g : β → List (α × ℕ)} {k : ℕ}
    (hnd_all : ((octets.flatMap g).map Prod.fst).Nodup)
    (hnd_each : ∀ a ∈ octets, ((g a).map Prod.fst).Nodup)
    (hnd_merged : (((octets.map fun a ↦ (topKHeapRun k (g a)).1).flatten).map Prod.fst).Nodup) :
    IsTopKPairs (octets.flatMap g) k
      (topKHeapRun k (octets.map fun a ↦ (topKHeapRun k (g a)).1).flatten).1 := by
  have hf : ∀ grp ∈ octets.map g, IsTopKPairs grp k (topKHeapRun k grp).1 := by
    intro grp hgrp
    rcases List.mem_map.mp hgrp with ⟨a, ha, rfl⟩
    exact topKHeapRun_correct k (hnd_each a ha)
  have hperm : (octets.flatMap g).Perm (octets.map g).flatten := by
    rw [List.flatMap_def]
  have hmap : ((octets.map g).map fun grp ↦ (topKHeapRun k grp).1).flatten =
      (octets.map fun a ↦ (topKHeapRun k (g a)).1).flatten := by
    simp only [List.map_map, Function.comp_def]
  have hres : IsTopKPairs ((octets.map g).map fun grp ↦ (topKHeapRun k grp).1).flatten k
      (topKHeapRun k (octets.map fun a ↦ (topKHeapRun k (g a)).1).flatten).1 := by
    rw [hmap]
    exact topKHeapRun_correct k hnd_merged
  exact isTopKPairs_partition_merge hnd_all hperm (fun grp ↦ (topKHeapRun k grp).1) hf hres

/-- Exact top-$k$ correctness of the two-stage IP Mapping baseline (`ess.tex` Section 4.1): for
every IPv4 stream `P` and target count `k`, `ipMappingRun P k` satisfies `IsTopKIPs P k`. -/
theorem ipMappingRun_correct (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (ipMappingRun P k) := by
  have hperm_all := ssmbExtractAll_perm P
  have hnd_all :
      (((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1).map
        Prod.fst).Nodup :=
    (hperm_all.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  have hnd_merged :
      ((((activeOctetsList P).map fun a ↦
        (topKHeapRun k (ssmbExtractPass a (ssmbCountPass P a).1)).1).flatten).map
          Prod.fst).Nodup := by
    rw [← List.flatMap_def]
    refine nodup_map_fst_flatMap_of_octet (nodup_activeOctetsList P)
      (fun a ↦ (topKHeapRun k (ssmbExtractPass a (ssmbCountPass P a).1)).1) ?_ ?_
    · intro a _
      have htop_a := topKHeapRun_correct k (ssmbExtractPass_nodup_fst a (ssmbCountPass P a).1)
      rcases htop_a with ⟨hnd_a, _, _, _⟩
      exact hnd_a
    · intro a _ p hp
      have htop_a := topKHeapRun_correct k (ssmbExtractPass_nodup_fst a (ssmbCountPass P a).1)
      rcases htop_a with ⟨_, hmem_a, _, _⟩
      exact (ssmbExtractPass_mem_spec (hmem_a p hp)).1
  exact isTopKIPs_of_isTopKPairs hperm_all
    (isTopKPairs_partition_merge_map hnd_all
      (fun a _ ↦ ssmbExtractPass_nodup_fst a (ssmbCountPass P a).1) hnd_merged)

end IPMappingBaseline

section MemoryAndComplexity

/-- Byte size of the single shared memory block in SSMB (`ess.tex` Section 3.4, line 247):
`256 ^ 3` 64-bit counters totaling `128 MiB` (`128 * 1024 ^ 2` bytes). -/
def ssmbSharedBytes : ℕ :=
  ssmbBlockBytes

/-- The SSMB shared memory block occupies exactly `128 MiB` (`128 * 1024 ^ 2` bytes),
independent of stream length `n` and distinct first-octet count `q`. -/
theorem ssmbSharedBytes_eq : ssmbSharedBytes = 128 * 1024 ^ 2 :=
  ssmbBlockBytes_eq

/-- `ssmbSharedBytes` equals the product of the slot space cardinality
`Fintype.card (Fin (256 ^ 3))` and the 64-bit word byte width `wordBytes`. -/
theorem ssmbSharedBytes_eq_card_mul_wordBytes :
    ssmbSharedBytes = Fintype.card (Fin (256 ^ 3)) * wordBytes := by
  rw [Fintype.card_fin]
  rfl

/-- For every nonempty IPv4 stream `P`, SSMB's single shared block uses at most the memory of
`IP Mapping`'s `q`-array preallocation `(distinctFirstOctets P).card * ssmbBlockBytes`. -/
theorem ssmbSharedBytes_le_ipMappingBytes {P : List IPv4} (hP : P ≠ []) :
    ssmbSharedBytes ≤ (distinctFirstOctets P).card * ssmbBlockBytes := by
  rcases List.exists_mem_of_ne_nil P hP with ⟨ip, hip⟩
  have hpos : 0 < (distinctFirstOctets P).card :=
    Finset.card_pos.mpr ⟨ip.a, mem_distinctFirstOctets.mpr ⟨ip, hip, rfl⟩⟩
  simpa [ssmbSharedBytes] using Nat.le_mul_of_pos_left ssmbBlockBytes hpos

/-- SSMB's shared-block memory is $O(1)$ (`=O[atTop] Function.const ℕ (1 : ℝ)`), independent of
input stream size `n`. -/
theorem ssmbSharedBytes_isBigO_const :
    Function.const ℕ (ssmbSharedBytes : ℝ) =O[atTop] Function.const ℕ (1 : ℝ) := by
  refine IsBigO.of_bound (ssmbSharedBytes : ℝ) (Eventually.of_forall fun n ↦ ?_)
  simp [Function.const_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- Total counting-pass steps across all active first octets of `P`: sum of
`(ssmbCountPass P a).2` over `a ∈ activeOctetsList P`. -/
def ssmbCountTotalSteps (P : List IPv4) : ℕ :=
  ((activeOctetsList P).map fun a ↦ (ssmbCountPass P a).2).sum

/-- Exact formula for `ssmbCountTotalSteps P`: `q * P.length + q * 256 ^ 3`, where
`q = (distinctFirstOctets P).card`. -/
theorem ssmbCountTotalSteps_eq (P : List IPv4) :
    ssmbCountTotalSteps P =
      (distinctFirstOctets P).card * P.length + (distinctFirstOctets P).card * 256 ^ 3 := by
  have hmap : ((activeOctetsList P).map fun a ↦ (ssmbCountPass P a).2) =
      List.replicate (activeOctetsList P).length (256 ^ 3 + P.length) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate]
    exact ssmbCountPass_steps P _
  rw [ssmbCountTotalSteps, hmap, List.sum_replicate, smul_eq_mul, activeOctetsList_length_eq]
  ring

/-- Upper bound on counting work in terms of `q = (distinctFirstOctets P).card` and `P.length`. -/
theorem ssmbCountTotalSteps_le (P : List IPv4) :
    ssmbCountTotalSteps P ≤
      (distinctFirstOctets P).card * P.length + (distinctFirstOctets P).card * 256 ^ 3 :=
  (ssmbCountTotalSteps_eq P).le

/-- Uniform $O(q \cdot n)$ asymptotic bound on `ssmbCountTotalSteps` when `(P n).length = n` and
`(distinctFirstOctets (P n)).card ≤ qBound`. -/
theorem ssmbCountTotalSteps_isBigO_bounded (P : ℕ → List IPv4) (qBound : ℕ)
    (hlen : ∀ n, (P n).length = n)
    (hq : ∀ n, (distinctFirstOctets (P n)).card ≤ qBound) :
    (fun n : ℕ ↦ (ssmbCountTotalSteps (P n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (qBound : ℝ) * n := by
  refine IsBigO.of_bound ((1 : ℝ) + (256 : ℝ) ^ 3) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hle : ssmbCountTotalSteps (P n) ≤ qBound * n + qBound * 256 ^ 3 := by
    rw [ssmbCountTotalSteps_eq, hlen n]
    have hqn := hq n
    nlinarith
  have hstep :
      (ssmbCountTotalSteps (P n) : ℝ) ≤ ((1 : ℝ) + (256 : ℝ) ^ 3) * ((qBound : ℝ) * n) := by
    have hreal : (ssmbCountTotalSteps (P n) : ℝ) ≤ (qBound : ℝ) * n + (qBound : ℝ) * 256 ^ 3 := by
      exact_mod_cast hle
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hq_nonneg : (0 : ℝ) ≤ (qBound : ℝ) := Nat.cast_nonneg qBound
    nlinarith
  have hrhs_nonneg : (0 : ℝ) ≤ (qBound : ℝ) * n :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact hstep

/-- Linear $O(n)$ asymptotic bound on `ssmbCountTotalSteps` for every length-`n` IPv4 stream
family (`q ≤ 256` unconditionally). -/
theorem ssmbCountTotalSteps_isBigO_linear (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n) :
    (fun n : ℕ ↦ (ssmbCountTotalSteps (P n) : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine IsBigO.of_bound ((256 : ℝ) + (256 : ℝ) ^ 4) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hle : ssmbCountTotalSteps (P n) ≤ 256 * n + 256 * 256 ^ 3 := by
    rw [ssmbCountTotalSteps_eq, hlen n]
    have hq := card_distinctFirstOctets_le_bound (P n)
    nlinarith
  have hstep : (ssmbCountTotalSteps (P n) : ℝ) ≤ ((256 : ℝ) + (256 : ℝ) ^ 4) * n := by
    have hreal : (ssmbCountTotalSteps (P n) : ℝ) ≤ (256 : ℝ) * n + (256 : ℝ) * 256 ^ 3 := by
      exact_mod_cast hle
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hstep

/-- Worst-case total step bound for `ssmbRun P k` in terms of `q = (distinctFirstOctets P).card`,
`n = P.length`, `m = (distinctIPs P).card`, and `k`:
`q * (2 * 256 ^ 3 + n) + m * (2 * (Nat.log 2 k + 2))`. -/
theorem ssmbRun_steps_le (P : List IPv4) (k : ℕ) :
    (ssmbRun P k).2 ≤
      (distinctFirstOctets P).card * (2 * 256 ^ 3 + P.length) +
        (distinctIPs P).card * (2 * (Nat.log 2 k + 2)) := by
  rw [ssmbRun_steps_eq]
  refine Nat.add_le_add_left ?_ _
  have hcost := topKHeapRun_cost_le k
    ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1)
  have hlen :
      ((activeOctetsList P).flatMap fun a ↦ ssmbExtractPass a (ssmbCountPass P a).1).length =
        (distinctIPs P).card := by
    rw [(ssmbExtractAll_perm P).length_eq, length_ipCountPairs]
  rwa [hlen] at hcost

/-- Overall fixed-`k` linear time complexity of `ssmbRun`: `(ssmbRun (P n) k).2` is $O(n)$ for
every length-`n` family of IPv4 streams. -/
theorem ssmbRun_isBigO_linear (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n) (k : ℕ) :
    (fun n : ℕ ↦ ((ssmbRun (P n) k).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  set C : ℝ := 256 * (2 * 256 ^ 3 + 1) + 2 * ((Nat.log 2 k : ℝ) + 2)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hsteps :
      (ssmbRun (P n) k).2 ≤ 256 * (2 * 256 ^ 3 + n) + n * (2 * (Nat.log 2 k + 2)) := by
    have hle := ssmbRun_steps_le (P n) k
    have hq : (distinctFirstOctets (P n)).card ≤ 256 := card_distinctFirstOctets_le_bound (P n)
    have hm : (distinctIPs (P n)).card ≤ n := by
      simpa [hlen n] using card_distinctIPs_le_length (P n)
    rw [hlen n] at hle
    exact le_trans hle (Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.mul_le_mul_right _ hm))
  have hreal : ((ssmbRun (P n) k).2 : ℝ) ≤
      (256 : ℝ) * (2 * 256 ^ 3 + n) + (n : ℝ) * (2 * ((Nat.log 2 k : ℝ) + 2)) := by
    exact_mod_cast hsteps
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hC : ((ssmbRun (P n) k).2 : ℝ) ≤ C * n := by
    dsimp only [C]
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hC

/-- Bounded-`q`, fixed-`k` complexity of `ssmbRun`: when `(distinctFirstOctets (P n)).card ≤ qBound`
and `(P n).length = n`, `(ssmbRun (P n) k).2` is $O(q_{\mathrm{bound}} \cdot n)$. -/
theorem ssmbRun_isBigO_bounded (P : ℕ → List IPv4) (qBound : ℕ)
    (hlen : ∀ n, (P n).length = n)
    (hq : ∀ n, (distinctFirstOctets (P n)).card ≤ qBound) (k : ℕ) :
    (fun n : ℕ ↦ ((ssmbRun (P n) k).2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (qBound : ℝ) * n := by
  set C : ℝ := 2 * 256 ^ 3 + 1 + 2 * ((Nat.log 2 k : ℝ) + 2)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hne : P n ≠ [] := by
    intro hemp
    have h0 := hlen n
    simp [hemp] at h0
    omega
  obtain ⟨ip, hip⟩ := List.exists_mem_of_ne_nil (P n) hne
  have hq_pos : 1 ≤ qBound := by
    have h1 : 1 ≤ (distinctFirstOctets (P n)).card :=
      Finset.card_pos.mpr ⟨ip.a, mem_distinctFirstOctets.mpr ⟨ip, hip, rfl⟩⟩
    exact le_trans h1 (hq n)
  have hsteps :
      (ssmbRun (P n) k).2 ≤ qBound * (2 * 256 ^ 3 + n) + qBound * n * (2 * (Nat.log 2 k + 2)) := by
    have hle := ssmbRun_steps_le (P n) k
    have hm : (distinctIPs (P n)).card ≤ n := by
      simpa [hlen n] using card_distinctIPs_le_length (P n)
    have hmn : n ≤ qBound * n := Nat.le_mul_of_pos_left n hq_pos
    rw [hlen n] at hle
    exact le_trans hle
      (Nat.add_le_add (Nat.mul_le_mul_right _ (hq n))
        (Nat.mul_le_mul_right _ (le_trans hm hmn)))
  have hreal : ((ssmbRun (P n) k).2 : ℝ) ≤
      (qBound : ℝ) * (2 * 256 ^ 3 + n) + (qBound : ℝ) * n * (2 * ((Nat.log 2 k : ℝ) + 2)) := by
    exact_mod_cast hsteps
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hq_nonneg : (0 : ℝ) ≤ (qBound : ℝ) := Nat.cast_nonneg qBound
  have hC : ((ssmbRun (P n) k).2 : ℝ) ≤ C * ((qBound : ℝ) * n) := by
    dsimp only [C]
    nlinarith
  have hrhs_nonneg : (0 : ℝ) ≤ (qBound : ℝ) * n :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact hC

end MemoryAndComplexity

section Algorithm2Erratum

/-- Literal printed inner loop of Algorithm 2 (`ess.tex` lines 229–233): loops `j` from `1` to `q`
and, when `j == q`, increments the slot at base-255 index `ssmbPrintedSlotIdx ip.b ip.c ip.d`
without checking `ip.a = subset` or resetting the block. -/
def ssmbPrintedInnerStep (q : ℕ) (blk : ℕ → ℕ) (ip : IPv4) : ℕ → ℕ :=
  (List.range' 1 q).foldl
    (fun b j ↦
      if j == q then
        let p := ssmbPrintedSlotIdx ip.b ip.c ip.d
        fun idx ↦ if idx = p then b idx + 1 else b idx
      else
        b)
    blk

/-- Literal printed counting pass of Algorithm 2 (`ess.tex` lines 225–234) over stream `P` with
`q` logical subsets: initializes a single block to zero and applies `ssmbPrintedInnerStep q` to
every record `ip ∈ P` in one outer pass. -/
def ssmbPrintedPass (P : List IPv4) (q : ℕ) : ℕ → ℕ :=
  P.foldl (ssmbPrintedInnerStep q) (fun _ ↦ 0)

private lemma ssmbPrintedSlotIdx_zero : ssmbPrintedSlotIdx 0 0 0 = 0 :=
  rfl

private lemma ssmbPrintedPass_two_witness :
    ssmbPrintedPass [⟨⟨1, by decide⟩, 0, 0, 0⟩, ⟨⟨2, by decide⟩, 0, 0, 0⟩] 2 0 = 2 := by
  rw [ssmbPrintedPass, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have hrange : List.range' 1 2 = [1, 2] := rfl
  simp only [ssmbPrintedInnerStep, hrange, List.foldl_cons, List.foldl_nil, beq_iff_eq]
  simp [ssmbPrintedSlotIdx_zero]

/-- Concrete discrepancy witness for Algorithm 2 (`ess.tex` lines 229–235): on the two-address
stream `P := [1.0.0.0, 2.0.0.0]` (`q = 2` distinct first octets), `ssmbPrintedPass P 2` collides
both distinct IPv4 addresses into slot `0` with aggregated count `2` instead of `1` each, whereas
the repaired `ssmbCountPass` records `1` in each subset pass. -/
theorem ssmbPrintedPass_collision :
    let ip₁ : IPv4 := ⟨⟨1, by decide⟩, 0, 0, 0⟩
    let ip₂ : IPv4 := ⟨⟨2, by decide⟩, 0, 0, 0⟩
    let P : List IPv4 := [ip₁, ip₂]
    ip₁ ≠ ip₂ ∧
      (distinctFirstOctets P).card = 2 ∧
      P.count ip₁ = 1 ∧
      P.count ip₂ = 1 ∧
      ssmbPrintedSlotIdx ip₁.b ip₁.c ip₁.d = 0 ∧
      ssmbPrintedSlotIdx ip₂.b ip₂.c ip₂.d = 0 ∧
      ssmbPrintedPass P 2 0 = 2 ∧
      (ssmbCountPass P ⟨1, by decide⟩).1 (ssmbSlotIdx 0 0 0) = 1 ∧
      (ssmbCountPass P ⟨2, by decide⟩).1 (ssmbSlotIdx 0 0 0) = 1 := by
  dsimp only
  have hcard :
      (distinctFirstOctets [⟨⟨1, by decide⟩, 0, 0, 0⟩, ⟨⟨2, by decide⟩, 0, 0, 0⟩]).card = 2 := by
    rw [← activeOctetsList_length_eq]
    decide
  refine ⟨by decide, hcard, by decide, by decide, ssmbPrintedSlotIdx_zero,
    ssmbPrintedSlotIdx_zero, ssmbPrintedPass_two_witness, ?_, ?_⟩
  · rw [ssmbCountPass_read]
    decide
  · rw [ssmbCountPass_read]
    decide

end Algorithm2Erratum

end Papers.arxiv_2108_04000
