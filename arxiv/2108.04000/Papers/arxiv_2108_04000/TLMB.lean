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

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_04000.IPv4AndMemory
public import Papers.arxiv_2108_04000.MinHeap

/-!
# Two-Layer Memory Block (`TLMB`) Algorithm and Complexity (`arXiv:2108.04000`)

Formalizes the Two-Layer Memory Block (`TLMB`) data structure, executable Algorithm 1
(`\label{alg:ESS}` with repaired radix-256 Layer-1 indexing), full counting and top-$k$
correctness proofs, exact memory geometry bounds, asymptotic $O(n)$ fixed-$k$ and two-variable
$(n, k)$ complexity bounds, and the Section 3.4 complexity and memory discrepancy witnesses from
Chen and Mao (`arXiv:2108.04000`, `ess.tex`, Sections 3.3.1
and 3.4).

## Main declarations

- **TLMB table and executable Algorithm 1**: `Papers.arxiv_2108_04000.TLMBTable`,
  `Papers.arxiv_2108_04000.tlmbInit`, `Papers.arxiv_2108_04000.tlmbInit_layer1`,
  `Papers.arxiv_2108_04000.tlmbInit_layer2`, `Papers.arxiv_2108_04000.tlmbRead`,
  `Papers.arxiv_2108_04000.tlmbRead_def`, `Papers.arxiv_2108_04000.tlmbRead_init`,
  `Papers.arxiv_2108_04000.TLMBTable.IsWellFormed`,
  `Papers.arxiv_2108_04000.TLMBTable.isWellFormed_def`,
  `Papers.arxiv_2108_04000.TLMBTable.isWellFormed_iff`,
  `Papers.arxiv_2108_04000.tlmbInit_wellFormed`, `Papers.arxiv_2108_04000.tlmbStep`,
  `Papers.arxiv_2108_04000.tlmbBuild`, `Papers.arxiv_2108_04000.tlmbNonzeroEntries`,
  `Papers.arxiv_2108_04000.tlmbLayer1InitSteps`, `Papers.arxiv_2108_04000.tlmbLayer1InitSteps_eq`,
  `Papers.arxiv_2108_04000.tlmbScanSteps`, `Papers.arxiv_2108_04000.tlmbScanSteps_def`,
  `Papers.arxiv_2108_04000.tlmbTopK`, `Papers.arxiv_2108_04000.tlmbTopK_def`,
  `Papers.arxiv_2108_04000.tlmbTopKSorted`, `Papers.arxiv_2108_04000.tlmbTopKSorted_def`.
- **Correctness invariants and top-$k$ theorems**: `Papers.arxiv_2108_04000.tlmbStep_wellFormed`,
  `Papers.arxiv_2108_04000.tlmbStep_read`, `Papers.arxiv_2108_04000.tlmbBuild_wellFormed`,
  `Papers.arxiv_2108_04000.tlmbBuild_read_eq_count`,
  `Papers.arxiv_2108_04000.tlmbBuild_layer2_length`,
  `Papers.arxiv_2108_04000.tlmbNonzeroEntries_perm`,
  `Papers.arxiv_2108_04000.tlmbNonzeroEntries_length_build`,
  `Papers.arxiv_2108_04000.tlmbTopK_correct`, `Papers.arxiv_2108_04000.tlmbTopK_one_eq_max`,
  `Papers.arxiv_2108_04000.tlmbTopKSorted_correct`.
- **Memory usage and complexity analysis**: `Papers.arxiv_2108_04000.tlmbTableBytes`,
  `Papers.arxiv_2108_04000.tlmbTableBytes_def`, `Papers.arxiv_2108_04000.tlmbTableBytes_build`,
  `Papers.arxiv_2108_04000.tlmbTableBytes_worst_case_le`,
  `Papers.arxiv_2108_04000.tlmbBuild_steps_le`, `Papers.arxiv_2108_04000.tlmbBuild_isBigO`,
  `tlmbBuild_scan_isBigO`, `tlmbTopK_isBigO_fixed_k`,
  `Papers.arxiv_2108_04000.tlmbTopK_isBigO_k_log_k_add_n`,
  `Papers.arxiv_2108_04000.tlmbTopK_steps_le`, `Papers.arxiv_2108_04000.tlmbTopK_steps_le_min`.
- **Section 3.4 discrepancy witnesses**: `Papers.arxiv_2108_04000.tlmbLayer2PrintedBytes`,
  `Papers.arxiv_2108_04000.tlmbLayer2_bytes_ne_printed`,
  `Papers.arxiv_2108_04000.tlmbLayer2_bytes_eq_two_mul_printed`,
  `Papers.arxiv_2108_04000.tlmb_erratum_heap_not_isBigO`.

## Source correspondence

- `ess.tex` Section 3.3.1 (Algorithm 1, lines 166–210):
  `Papers.arxiv_2108_04000.TLMBTable`, `Papers.arxiv_2108_04000.tlmbInit`,
  `Papers.arxiv_2108_04000.tlmbRead`, `Papers.arxiv_2108_04000.tlmbStep`,
  `Papers.arxiv_2108_04000.tlmbBuild`, `Papers.arxiv_2108_04000.tlmbNonzeroEntries`,
  `Papers.arxiv_2108_04000.tlmbTopK`, `Papers.arxiv_2108_04000.tlmbTopKSorted`,
  `Papers.arxiv_2108_04000.tlmbTopK_one_eq_max`.
- `ess.tex` Section 3.4 (lines 245, 252):
  `Papers.arxiv_2108_04000.tlmbTableBytes_build` (`128 MiB + 2s KiB`),
  `Papers.arxiv_2108_04000.tlmbTableBytes_worst_case_le` (`128 MiB + 32 GiB`),
  `Papers.arxiv_2108_04000.tlmbBuild_isBigO` / `Papers.arxiv_2108_04000.tlmbBuild_scan_isBigO`
  (`O(n)` counting), `Papers.arxiv_2108_04000.tlmbTopK_isBigO_fixed_k`,
  `Papers.arxiv_2108_04000.tlmbTopK_steps_le`.
-/

@[expose] public section

open Asymptotics Filter

namespace Papers.arxiv_2108_04000

section TLMBStructure

/-- Two-Layer Memory Block (`TLMB`) table storing 64-bit occurrence counters for IPv4 addresses.
Layer 1 is a fixed `256 * 256` array of 256-slot pointer blocks indexed by
`tlmbBlockIdx a b` and third octet `c`; Layer 2 dynamically allocates 256-counter blocks indexed by
the fourth octet `d`. -/
@[ext]
structure TLMBTable where
  /-- Layer-1 directory mapping `(tlmbBlockIdx a b, c)` to an optional Layer-2 block index. -/
  layer1 : Fin (256 * 256) → Fin 256 → Option ℕ
  /-- Dynamically allocated Layer-2 memory blocks, each storing `256` counters indexed by `d`. -/
  layer2 : List (Fin 256 → ℕ)

/-- Initial empty `TLMBTable` with all Layer-1 entries `none` and no allocated Layer-2 blocks. -/
def tlmbInit : TLMBTable :=
  ⟨fun _ _ ↦ none, []⟩

@[simp]
theorem tlmbInit_layer1 : tlmbInit.layer1 = fun _ _ ↦ none :=
  rfl

@[simp]
theorem tlmbInit_layer2 : tlmbInit.layer2 = [] :=
  rfl

/-- Look up the occurrence count stored in `t` for IPv4 address `ip`, returning `0` if the
corresponding Layer-1 slot is `none` (or out of bounds). -/
def tlmbRead (t : TLMBTable) (ip : IPv4) : ℕ :=
  match t.layer1 (tlmbBlockIdx ip.a ip.b) ip.c with
  | none => 0
  | some m => (t.layer2[m]?).getD (fun _ ↦ 0) ip.d

/-- Defining formula for `tlmbRead`. -/
theorem tlmbRead_def (t : TLMBTable) (ip : IPv4) :
    tlmbRead t ip =
      match t.layer1 (tlmbBlockIdx ip.a ip.b) ip.c with
      | none => 0
      | some m => (t.layer2[m]?).getD (fun _ ↦ 0) ip.d :=
  rfl

@[simp]
theorem tlmbRead_init (ip : IPv4) : tlmbRead tlmbInit ip = 0 :=
  rfl

/-- Well-formedness invariant for `TLMBTable`:
1. Every Layer-1 pointer `some m` refers to a valid index `m < t.layer2.length`.
2. Distinct Layer-1 slots `(p, c)` never alias the same Layer-2 block index `m`.
3. Every allocated Layer-2 block index `m < t.layer2.length` is referenced from Layer 1. -/
def TLMBTable.IsWellFormed (t : TLMBTable) : Prop :=
  (∀ p c m, t.layer1 p c = some m → m < t.layer2.length) ∧
  (∀ p₁ c₁ p₂ c₂ m, t.layer1 p₁ c₁ = some m → t.layer1 p₂ c₂ = some m → p₁ = p₂ ∧ c₁ = c₂) ∧
  (∀ m < t.layer2.length, ∃ p c, t.layer1 p c = some m)

/-- Unfolding equality for `TLMBTable.IsWellFormed`. -/
theorem TLMBTable.isWellFormed_def (t : TLMBTable) :
    t.IsWellFormed =
      ((∀ p c m, t.layer1 p c = some m → m < t.layer2.length) ∧
        (∀ p₁ c₁ p₂ c₂ m, t.layer1 p₁ c₁ = some m → t.layer1 p₂ c₂ = some m →
          p₁ = p₂ ∧ c₁ = c₂) ∧
        (∀ m < t.layer2.length, ∃ p c, t.layer1 p c = some m)) :=
  rfl

/-- Logical equivalence unfolding `TLMBTable.IsWellFormed`. -/
theorem TLMBTable.isWellFormed_iff {t : TLMBTable} :
    t.IsWellFormed ↔
      (∀ p c m, t.layer1 p c = some m → m < t.layer2.length) ∧
      (∀ p₁ c₁ p₂ c₂ m, t.layer1 p₁ c₁ = some m → t.layer1 p₂ c₂ = some m →
        p₁ = p₂ ∧ c₁ = c₂) ∧
      (∀ m < t.layer2.length, ∃ p c, t.layer1 p c = some m) :=
  Iff.rfl

/-- The initial empty table `tlmbInit` is well-formed. -/
theorem tlmbInit_wellFormed : tlmbInit.IsWellFormed := by
  refine ⟨fun _ _ _ h ↦ ?_, fun _ _ _ _ _ h ↦ ?_, fun m hm ↦ ?_⟩
  · simp [tlmbInit] at h
  · simp [tlmbInit] at h
  · simp [tlmbInit] at hm

/-- Single insertion step of Algorithm 1 (`\label{alg:ESS}`) with repaired radix-256 indexing:
looks up `(tlmbBlockIdx ip.a ip.b, ip.c)` in Layer 1; if `none`, allocates a zero-initialized
256-entry block with `1` at `ip.d` (charging `259` operations); if `some m`, increments slot `ip.d`
in Layer-2 block `m` (charging `3` operations). -/
def tlmbStep (t : TLMBTable) (ip : IPv4) : TLMBTable × ℕ :=
  let p := tlmbBlockIdx ip.a ip.b
  let c := ip.c
  match t.layer1 p c with
  | none =>
    let m := t.layer2.length
    let layer1' : Fin (256 * 256) → Fin 256 → Option ℕ :=
      fun p' c' ↦ if p' = p ∧ c' = c then some m else t.layer1 p' c'
    let blk : Fin 256 → ℕ := fun d' ↦ if d' = ip.d then 1 else 0
    (⟨layer1', t.layer2 ++ [blk]⟩, 259)
  | some m =>
    let blk := (t.layer2[m]?).getD (fun _ ↦ 0)
    let blk' : Fin 256 → ℕ := fun d' ↦ if d' = ip.d then blk d' + 1 else blk d'
    (⟨t.layer1, t.layer2.set m blk'⟩, 3)

/-- Build a `TLMBTable` over an IPv4 stream `P` by folding `tlmbStep` from `tlmbInit`,
returning `(finalTable, totalCountingSteps)`. -/
def tlmbBuild (P : List IPv4) : TLMBTable × ℕ :=
  P.foldl
    (fun acc ip ↦
      let step := tlmbStep acc.1 ip
      (step.1, acc.2 + step.2))
    (tlmbInit, 0)

/-- Traverse Layer 1 over `(p, c)` pairs (`tlmbLayer1Equiv.symm p`) and each referenced Layer-2
block over `d : Fin 256`, collecting all `(ip, cnt)` entries with `0 < cnt`. -/
def tlmbNonzeroEntries (t : TLMBTable) : List (IPv4 × ℕ) :=
  (List.finRange (256 * 256)).flatMap fun p ↦
    let ab := tlmbLayer1Equiv.symm p
    (List.finRange 256).flatMap fun c ↦
      match t.layer1 p c with
      | none => []
      | some m =>
        let blk := (t.layer2[m]?).getD (fun _ ↦ 0)
        (List.finRange 256).filterMap fun d ↦
          let cnt := blk d
          if 0 < cnt then some (⟨ab.1, ab.2, c, d⟩, cnt) else none

/-- Number of elementary operations to allocate and zero-initialize the `256 * 256` Layer-1 blocks
of `256` entries each (`256 ^ 3`). -/
def tlmbLayer1InitSteps : ℕ :=
  256 ^ 3

/-- Exact value of `tlmbLayer1InitSteps` (`256 ^ 3`). -/
theorem tlmbLayer1InitSteps_eq : tlmbLayer1InitSteps = 256 ^ 3 :=
  rfl

/-- Number of elementary operations for Layer-1 initialization/scan (`256 ^ 3`) plus scanning all
allocated Layer-2 blocks (`256 * t.layer2.length`) to collect nonzero entries. -/
def tlmbScanSteps (t : TLMBTable) : ℕ :=
  tlmbLayer1InitSteps + 256 * t.layer2.length

/-- Defining formula for `tlmbScanSteps`. -/
theorem tlmbScanSteps_def (t : TLMBTable) :
    tlmbScanSteps t = tlmbLayer1InitSteps + 256 * t.layer2.length :=
  rfl

/-- Full executable Algorithm 1 (`\label{alg:ESS}`) pipeline: builds the TLMB count table over `P`,
extracts nonzero `(ip, count)` entries, and selects the top-`k` pairs via a size-`k` min-heap,
returning `(topKPairs, totalSteps)`. -/
def tlmbTopK (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) × ℕ :=
  let built := tlmbBuild P
  let entries := tlmbNonzeroEntries built.1
  let heapRes := topKHeapRun k entries
  (heapRes.1, built.2 + tlmbScanSteps built.1 + heapRes.2)

/-- Defining formula for `tlmbTopK`. -/
theorem tlmbTopK_def (P : List IPv4) (k : ℕ) :
    tlmbTopK P k =
      let built := tlmbBuild P
      let entries := tlmbNonzeroEntries built.1
      let heapRes := topKHeapRun k entries
      (heapRes.1, built.2 + tlmbScanSteps built.1 + heapRes.2) :=
  rfl

/-- Full executable TLMB top-`k` pipeline returning the selected `(ip, count)` pairs sorted in
nonincreasing order of occurrence count. -/
def tlmbTopKSorted (P : List IPv4) (k : ℕ) : List (IPv4 × ℕ) :=
  topKExtractSorted k (tlmbNonzeroEntries (tlmbBuild P).1)

/-- Defining formula for `tlmbTopKSorted`. -/
theorem tlmbTopKSorted_def (P : List IPv4) (k : ℕ) :
    tlmbTopKSorted P k = topKExtractSorted k (tlmbNonzeroEntries (tlmbBuild P).1) :=
  rfl

end TLMBStructure

section TLMBCorrectness

/-- A single `tlmbStep` insertion preserves `TLMBTable.IsWellFormed`. -/
theorem tlmbStep_wellFormed {t : TLMBTable} (ht : t.IsWellFormed) (ip : IPv4) :
    (tlmbStep t ip).1.IsWellFormed := by
  rcases TLMBTable.isWellFormed_iff.mp ht with ⟨hbound, hinj, hsurj⟩
  dsimp [tlmbStep]
  set p := tlmbBlockIdx ip.a ip.b
  set c := ip.c
  cases hlay : t.layer1 p c with
  | none =>
    dsimp only
    rw [TLMBTable.isWellFormed_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p' c' m' h
      dsimp only at h
      split_ifs at h with hpc
      · cases h; simp
      · have hm := hbound p' c' m' h
        simp; omega
    · intro p₁ c₁ p₂ c₂ m' h₁ h₂
      dsimp only at h₁ h₂
      split_ifs at h₁ with hpc₁ <;> split_ifs at h₂ with hpc₂
      · exact ⟨hpc₁.1.trans hpc₂.1.symm, hpc₁.2.trans hpc₂.2.symm⟩
      · cases h₁
        have hm := hbound p₂ c₂ t.layer2.length h₂
        omega
      · cases h₂
        have hm := hbound p₁ c₁ t.layer2.length h₁
        omega
      · exact hinj p₁ c₁ p₂ c₂ m' h₁ h₂
    · intro m' hm'
      simp only [List.length_append, List.length_singleton] at hm'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
      · rcases hsurj m' hlt with ⟨p', c', hp'⟩
        refine ⟨p', c', ?_⟩
        dsimp only
        split_ifs with hpc
        · rcases hpc with ⟨rfl, rfl⟩
          rw [hlay] at hp'
          cases hp'
        · exact hp'
      · exact ⟨p, c, by simp⟩
  | some m =>
    dsimp only
    rw [TLMBTable.isWellFormed_iff]
    simpa [List.length_set] using ⟨hbound, hinj, hsurj⟩

/-- On any well-formed table `t`, inserting `ip` via `tlmbStep` increments the stored count for
`ip` by `1` and leaves all other IPv4 counts unchanged. -/
theorem tlmbStep_read {t : TLMBTable} (ht : t.IsWellFormed) (ip ip' : IPv4) :
    tlmbRead (tlmbStep t ip).1 ip' = tlmbRead t ip' + if ip' = ip then 1 else 0 := by
  rcases TLMBTable.isWellFormed_iff.mp ht with ⟨hbound, hinj, _⟩
  dsimp [tlmbStep, tlmbRead]
  set p := tlmbBlockIdx ip.a ip.b
  set p' := tlmbBlockIdx ip'.a ip'.b
  cases hlay : t.layer1 p ip.c with
  | none =>
    dsimp only
    by_cases hpc : p' = p ∧ ip'.c = ip.c
    · have hab : ip'.a = ip.a ∧ ip'.b = ip.b := tlmbBlockIdx_injective hpc.1
      have hsame : ip' = ip ↔ ip'.d = ip.d := by
        constructor
        · intro h; subst h; rfl
        · intro hd; ext <;> [exact congrArg Fin.val hab.1;
            exact congrArg Fin.val hab.2; exact congrArg Fin.val hpc.2; exact congrArg Fin.val hd]
      rw [hpc.1, hpc.2, hlay]
      simp only [and_self, ↓reduceIte, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hsame]
      simp
    · have hne : ip' ≠ ip := by
        intro heq; subst heq; exact hpc ⟨rfl, rfl⟩
      simp only [hpc, ↓reduceIte, hne]
      cases hlay' : t.layer1 p' ip'.c with
      | none => simp
      | some m' =>
        have hm' : m' < t.layer2.length := hbound p' ip'.c m' hlay'
        simp [List.getElem?_append_left hm']
  | some m =>
    dsimp only
    have hm : m < t.layer2.length := hbound p ip.c m hlay
    by_cases hpc : p' = p ∧ ip'.c = ip.c
    · have hab : ip'.a = ip.a ∧ ip'.b = ip.b := tlmbBlockIdx_injective hpc.1
      have hsame : ip' = ip ↔ ip'.d = ip.d := by
        constructor
        · intro h; subst h; rfl
        · intro hd; ext <;> [exact congrArg Fin.val hab.1;
            exact congrArg Fin.val hab.2; exact congrArg Fin.val hpc.2; exact congrArg Fin.val hd]
      have hread_m : t.layer1 p' ip'.c = some m := by
        rw [hpc.1, hpc.2, hlay]
      rw [hread_m]
      simp only [List.getElem?_set_self hm, List.getElem?_eq_getElem hm, Option.getD_some, hsame]
      split_ifs <;> omega
    · have hne : ip' ≠ ip := by
        intro heq; subst heq; exact hpc ⟨rfl, rfl⟩
      simp only [hne, ↓reduceIte, Nat.add_zero]
      cases hlay' : t.layer1 p' ip'.c with
      | none => rfl
      | some m' =>
        have hm'ne : m' ≠ m := by
          intro heqm
          subst heqm
          exact hpc (hinj p' ip'.c p ip.c m' hlay' hlay)
        simp [List.getElem?_set_ne hm'ne.symm]

private lemma tlmbStep_layer2_length_and_mem {t : TLMBTable} {pref : List IPv4}
    (hlen : t.layer2.length = (distinctPrefixes pref).card)
    (hcov : ∀ a b c, (t.layer1 (tlmbBlockIdx a b) c).isSome ↔ (a, b, c) ∈ distinctPrefixes pref)
    (ip : IPv4) :
    (tlmbStep t ip).1.layer2.length = (distinctPrefixes (pref ++ [ip])).card ∧
      ∀ a b c, ((tlmbStep t ip).1.layer1 (tlmbBlockIdx a b) c).isSome ↔
        (a, b, c) ∈ distinctPrefixes (pref ++ [ip]) := by
  have hdist : distinctPrefixes (pref ++ [ip]) = insert ip.prefix3 (distinctPrefixes pref) := by
    ext pre
    simp only [mem_distinctPrefixes, List.mem_append, List.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨q, hq | rfl, rfl⟩
      · exact Or.inr ⟨q, hq, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨ip, Or.inr rfl, rfl⟩
      · exact ⟨q, Or.inl hq, rfl⟩
  rw [hdist]
  dsimp [tlmbStep]
  cases hlay : t.layer1 (tlmbBlockIdx ip.a ip.b) ip.c with
  | none =>
    have hnot : ip.prefix3 ∉ distinctPrefixes pref := by
      intro hmem
      have hsome := (hcov ip.a ip.b ip.c).mpr hmem
      simp [hlay] at hsome
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton,
        Finset.card_insert_of_notMem hnot, hlen]
    · intro a b c
      simp only [Finset.mem_insert, IPv4.prefix3_def, Prod.mk.injEq]
      by_cases habc : (a, b, c) = (ip.a, ip.b, ip.c)
      · rcases Prod.mk.injEq a (b, c) ip.a (ip.b, ip.c) |>.mp habc with ⟨rfl, hbc⟩
        rcases Prod.mk.injEq b c ip.b ip.c |>.mp hbc with ⟨rfl, rfl⟩
        simp
      · have hne : ¬ (tlmbBlockIdx a b = tlmbBlockIdx ip.a ip.b ∧ c = ip.c) := by
          rintro ⟨hab, rfl⟩
          rcases tlmbBlockIdx_injective hab with ⟨rfl, rfl⟩
          exact habc rfl
        simp only [hne, ↓reduceIte, hcov a b c]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) habc
          · exact h
  | some m =>
    have hmem : ip.prefix3 ∈ distinctPrefixes pref := by
      apply (hcov ip.a ip.b ip.c).mp
      simp [hlay]
    rw [Finset.insert_eq_of_mem hmem]
    refine ⟨?_, ?_⟩
    · simpa [List.length_set] using hlen
    · exact hcov

private lemma tlmbBuild_fold_aux (pref suff : List IPv4) (t : TLMBTable) (c : ℕ)
    (ht : t.IsWellFormed)
    (hlen : t.layer2.length = (distinctPrefixes pref).card)
    (hcov : ∀ a b c0, (t.layer1 (tlmbBlockIdx a b) c0).isSome ↔
      (a, b, c0) ∈ distinctPrefixes pref) :
    let res := suff.foldl
      (fun acc ip ↦ let step := tlmbStep acc.1 ip; (step.1, acc.2 + step.2))
      (t, c)
    res.1.IsWellFormed ∧
      (∀ ip, tlmbRead res.1 ip = tlmbRead t ip + suff.count ip) ∧
      res.1.layer2.length = (distinctPrefixes (pref ++ suff)).card ∧
      res.2 ≤ c + 259 * suff.length := by
  induction suff generalizing pref t c with
  | nil =>
    exact ⟨ht, fun _ ↦ by simp, by simpa using hlen, by simp⟩
  | cons ip rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    set step := tlmbStep t ip
    have hwf' : step.1.IsWellFormed := tlmbStep_wellFormed ht ip
    have hstep_cost : step.2 ≤ 259 := by
      cases hlay : t.layer1 (tlmbBlockIdx ip.a ip.b) ip.c <;> simp [step, tlmbStep, hlay]
    obtain ⟨hlen', hcov'⟩ := tlmbStep_layer2_length_and_mem hlen hcov ip
    have ihres := ih (pref ++ [ip]) step.1 (c + step.2) hwf' hlen' hcov'
    refine ⟨ihres.1, fun ip' ↦ ?_, ?_, ?_⟩
    · rw [ihres.2.1 ip', tlmbStep_read ht ip ip', List.count_cons]
      by_cases hbeq : ip == ip'
      · have heq : ip = ip' := beq_iff_eq.mp hbeq
        subst heq
        simp only [↓reduceIte, beq_self_eq_true]
        omega
      · have hne : ip' ≠ ip := fun h ↦ hbeq (beq_iff_eq.mpr h.symm)
        simp only [hne, ↓reduceIte, hbeq, Bool.false_eq_true]
        omega
    · simpa [List.append_assoc] using ihres.2.2.1
    · have hle := ihres.2.2.2
      dsimp only at hle ⊢
      omega

private lemma card_distinctPrefixes_nil : (distinctPrefixes []).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun pre h ↦ by
    simp only [mem_distinctPrefixes, List.not_mem_nil, false_and, exists_false] at h)

/-- Building a TLMB table from any IPv4 stream `P` always produces a well-formed table. -/
theorem tlmbBuild_wellFormed (P : List IPv4) : (tlmbBuild P).1.IsWellFormed :=
  (tlmbBuild_fold_aux [] P tlmbInit 0 tlmbInit_wellFormed
    card_distinctPrefixes_nil
    (fun _ _ _ ↦ by simp [tlmbInit])).1

/-- After building the TLMB table for `P`, `tlmbRead (tlmbBuild P).1 ip` equals the exact
multiplicity `P.count ip` for every IPv4 address `ip`. -/
theorem tlmbBuild_read_eq_count (P : List IPv4) (ip : IPv4) :
    tlmbRead (tlmbBuild P).1 ip = P.count ip := by
  have haux := (tlmbBuild_fold_aux [] P tlmbInit 0 tlmbInit_wellFormed
    card_distinctPrefixes_nil
    (fun _ _ _ ↦ by simp [tlmbInit])).2.1 ip
  simpa [tlmbBuild, tlmbRead, tlmbInit] using haux

/-- The number of allocated Layer-2 blocks in `(tlmbBuild P).1` equals the number of distinct
first-three-octet prefixes `(distinctPrefixes P).card`. -/
theorem tlmbBuild_layer2_length (P : List IPv4) :
    (tlmbBuild P).1.layer2.length = (distinctPrefixes P).card := by
  simpa [tlmbBuild] using (tlmbBuild_fold_aux [] P tlmbInit 0 tlmbInit_wellFormed
    card_distinctPrefixes_nil
    (fun _ _ _ ↦ by simp [tlmbInit])).2.2.1

/-- Total counting operations performed by `tlmbBuild P` are at most `259 * P.length`. -/
theorem tlmbBuild_steps_le (P : List IPv4) :
    (tlmbBuild P).2 ≤ 259 * P.length := by
  simpa [tlmbBuild] using (tlmbBuild_fold_aux [] P tlmbInit 0 tlmbInit_wellFormed
    card_distinctPrefixes_nil
    (fun _ _ _ ↦ by simp [tlmbInit])).2.2.2

private lemma filterMap_block_spec (ab : Fin 256 × Fin 256) (c : Fin 256) (blk : Fin 256 → ℕ) :
    ∀ l : List (Fin 256), l.Nodup →
      let res := l.filterMap fun d ↦
        let cnt := blk d; if 0 < cnt then some ((⟨ab.1, ab.2, c, d⟩ : IPv4), cnt) else none
      (res.map Prod.fst).Nodup ∧
        ∀ e ∈ res, e.1.a = ab.1 ∧ e.1.b = ab.2 ∧ e.1.c = c ∧ e.1.d ∈ l := by
  intro l hl
  induction l with
  | nil => simp
  | cons d ds ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ihnd, ihmem⟩ := ih hl.2
    by_cases hpos : 0 < blk d
    · simp only [List.filterMap_cons, hpos, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨⟨fun hm ↦ ?_, ihnd⟩, ?_⟩
      · rw [List.mem_map] at hm
        rcases hm with ⟨e, he, heq⟩
        have hmemd := (ihmem e he).2.2.2
        have hd_eq : e.1.d = d := congrArg IPv4.d heq
        exact hl.1 (hd_eq ▸ hmemd)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨rfl, rfl, rfl, List.mem_cons_self⟩
        · have hs := ihmem e he'
          exact ⟨hs.1, hs.2.1, hs.2.2.1, List.mem_cons_of_mem d hs.2.2.2⟩
    · simp only [List.filterMap_cons, hpos, ↓reduceIte]
      exact ⟨ihnd, fun e he ↦
        let hs := ihmem e he
        ⟨hs.1, hs.2.1, hs.2.2.1, List.mem_cons_of_mem d hs.2.2.2⟩⟩

private lemma nodup_map_fst_tlmbNonzeroEntries (t : TLMBTable) :
    ((tlmbNonzeroEntries t).map Prod.fst).Nodup := by
  let slotList : Fin (256 * 256) → Fin 256 → List (IPv4 × ℕ) := fun p c ↦
    let ab := tlmbLayer1Equiv.symm p
    match t.layer1 p c with
    | none => []
    | some m =>
      let blk := (t.layer2[m]?).getD (fun _ ↦ 0)
      (List.finRange 256).filterMap fun d ↦
        let cnt := blk d; if 0 < cnt then some (⟨ab.1, ab.2, c, d⟩, cnt) else none
  let pList : Fin (256 * 256) → List (IPv4 × ℕ) := fun p ↦
    (List.finRange 256).flatMap (slotList p)
  have hslot_spec : ∀ p c, ((slotList p c).map Prod.fst).Nodup ∧
      ∀ ip ∈ (slotList p c).map Prod.fst,
        (ip.a, ip.b) = tlmbLayer1Equiv.symm p ∧ ip.c = c := by
    intro p c
    dsimp [slotList]
    cases t.layer1 p c with
    | none => simp
    | some m =>
      have hspec := filterMap_block_spec (tlmbLayer1Equiv.symm p) c
        ((t.layer2[m]?).getD (fun _ ↦ 0)) (List.finRange 256) (List.nodup_finRange 256)
      refine ⟨hspec.1, fun ip hip ↦ ?_⟩
      rcases List.mem_map.mp hip with ⟨e, he, rfl⟩
      have hs := hspec.2 e he
      exact ⟨Prod.ext hs.1 hs.2.1, hs.2.2.1⟩
  have hp_spec : ∀ p, ((pList p).map Prod.fst).Nodup ∧
      ∀ ip ∈ (pList p).map Prod.fst, (ip.a, ip.b) = tlmbLayer1Equiv.symm p := by
    intro p
    dsimp [pList]
    rw [List.map_flatMap]
    refine ⟨List.nodup_flatMap.mpr ⟨fun c _ ↦ (hslot_spec p c).1, ?_⟩, fun ip hip ↦ ?_⟩
    · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 256)).imp ?_
      intro c₁ c₂ hne ip h1 h2
      exact hne (((hslot_spec p c₁).2 ip h1).2.symm.trans ((hslot_spec p c₂).2 ip h2).2)
    · rcases List.mem_flatMap.mp hip with ⟨c, _, hipc⟩
      exact ((hslot_spec p c).2 ip hipc).1
  change (((List.finRange (256 * 256)).flatMap pList).map Prod.fst).Nodup
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun p _ ↦ (hp_spec p).1, ?_⟩
  refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (256 * 256))).imp ?_
  intro p₁ p₂ hne ip h1 h2
  have heq : tlmbLayer1Equiv.symm p₁ = tlmbLayer1Equiv.symm p₂ :=
    ((hp_spec p₁).2 ip h1).symm.trans ((hp_spec p₂).2 ip h2)
  exact hne (tlmbLayer1Equiv.symm.injective heq)

private lemma mem_tlmbNonzeroEntries_iff {t : TLMBTable} {e : IPv4 × ℕ} :
    e ∈ tlmbNonzeroEntries t ↔ 0 < e.2 ∧ e.2 = tlmbRead t e.1 := by
  constructor
  · intro he
    simp only [tlmbNonzeroEntries, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨p, c, hmem⟩
    cases hlay : t.layer1 p c with
    | none => simp [hlay] at hmem
    | some m =>
      simp only [hlay, List.mem_filterMap, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨d, hsome⟩
      split_ifs at hsome with hpos
      · cases hsome
        have hp : tlmbBlockIdx (tlmbLayer1Equiv.symm p).1 (tlmbLayer1Equiv.symm p).2 = p := by
          simpa only [tlmbLayer1Equiv_apply] using tlmbLayer1Equiv.apply_symm_apply p
        refine ⟨hpos, ?_⟩
        simp [tlmbRead, hp, hlay]
  · rintro ⟨hpos, hcnt⟩
    simp only [tlmbNonzeroEntries, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨tlmbBlockIdx e.1.a e.1.b, e.1.c, ?_⟩
    cases hlay : t.layer1 (tlmbBlockIdx e.1.a e.1.b) e.1.c with
    | none =>
      have h0 : tlmbRead t e.1 = 0 := by simp [tlmbRead, hlay]
      omega
    | some m =>
      simp only [List.mem_filterMap, List.mem_finRange, true_and]
      refine ⟨e.1.d, ?_⟩
      have hread : (t.layer2[m]?).getD (fun _ ↦ 0) e.1.d = e.2 := by
        simpa [tlmbRead, hlay] using hcnt.symm
      rw [hread]
      simp only [hpos, ↓reduceIte]
      have hsymm : tlmbLayer1Equiv.symm (tlmbBlockIdx e.1.a e.1.b) = (e.1.a, e.1.b) := by
        simpa only [tlmbLayer1Equiv_apply] using
          tlmbLayer1Equiv.symm_apply_apply (e.1.a, e.1.b)
      rw [hsymm]

/-- The nonzero entries extracted by `tlmbNonzeroEntries (tlmbBuild P).1` are a permutation of
`ipCountPairs P`. -/
theorem tlmbNonzeroEntries_perm (P : List IPv4) :
    (tlmbNonzeroEntries (tlmbBuild P).1).Perm (ipCountPairs P) := by
  refine perm_ipCountPairs_of_nodup_fst (nodup_map_fst_tlmbNonzeroEntries (tlmbBuild P).1)
    (fun e he ↦ ?_) (fun ip hip ↦ ?_)
  · obtain ⟨hpos, hread⟩ := mem_tlmbNonzeroEntries_iff.mp he
    exact ⟨hread.trans (tlmbBuild_read_eq_count P e.1), hpos⟩
  · exact mem_tlmbNonzeroEntries_iff.mpr
      ⟨List.count_pos_iff.mpr hip, (tlmbBuild_read_eq_count P ip).symm⟩

/-- The number of nonzero entries extracted by `tlmbNonzeroEntries (tlmbBuild P).1` equals
`(distinctIPs P).card`. -/
theorem tlmbNonzeroEntries_length_build (P : List IPv4) :
    (tlmbNonzeroEntries (tlmbBuild P).1).length = (distinctIPs P).card := by
  rw [(tlmbNonzeroEntries_perm P).length_eq, length_ipCountPairs]

private lemma isTopKIPs_of_isTopKPairs {P : List IPv4} {k : ℕ} {res : List (IPv4 × ℕ)}
    (h : IsTopKPairs (ipCountPairs P) k res) :
    IsTopKIPs P k res := by
  rcases h with ⟨hnd, hmem, hlen, hdom⟩
  refine (isTopKIPs_iff_of_subset hmem).mpr ⟨hnd.of_map Prod.fst, hlen, ?_⟩
  intro e he q hq hqnot
  have hnotfst : q.1 ∉ res.map Prod.fst := by
    intro hmem_fst
    rcases List.mem_map.mp hmem_fst with ⟨e', he', he1⟩
    have he2 := (mem_ipCountPairs_iff.mp (hmem e' he')).2
    have hq2 := (mem_ipCountPairs_iff.mp hq).2
    have heq : e' = q := Prod.ext he1 (he2.trans (he1 ▸ hq2.symm))
    exact hqnot (heq ▸ he')
  exact hdom e he q hq hnotfst

/-- `tlmbTopK P k` returns a valid top-`k` frequent IPv4 list satisfying `IsTopKIPs P k` for
every stream `P` and every `k : ℕ` (including `k = 0` and `k = 1`). -/
theorem tlmbTopK_correct (P : List IPv4) (k : ℕ) :
    IsTopKIPs P k (tlmbTopK P k).1 := by
  dsimp only [tlmbTopK]
  have hperm := tlmbNonzeroEntries_perm P
  have hnd : ((tlmbNonzeroEntries (tlmbBuild P).1).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  have hpairs : IsTopKPairs (ipCountPairs P) k
      (topKHeapRun k (tlmbNonzeroEntries (tlmbBuild P).1)).1 :=
    (topKHeapRun_correct k hnd).perm_left hperm
  exact isTopKIPs_of_isTopKPairs hpairs

/-- Specialization of `tlmbTopK` to `k = 1` via `topKHeapRun_one_eq_max` (`ess.tex` line 209):
for any nonempty stream `P`, `tlmbTopK P 1` returns a singleton `[(ip, c)]` attaining the maximum
occurrence count in `P`. -/
theorem tlmbTopK_one_eq_max {P : List IPv4} (hne : P ≠ []) :
    ∃ ip c, (tlmbTopK P 1).1 = [(ip, c)] ∧ ip ∈ P ∧ c = P.count ip ∧
      ∀ ip' ∈ P, P.count ip' ≤ c := by
  dsimp only [tlmbTopK]
  have hperm := tlmbNonzeroEntries_perm P
  have hne_entries : tlmbNonzeroEntries (tlmbBuild P).1 ≠ [] := by
    intro hemp
    have hmem : (P.head hne, P.count (P.head hne)) ∈ ipCountPairs P :=
      mem_ipCountPairs_of_mem (List.head_mem hne)
    have hmem' := hperm.symm.subset hmem
    rw [hemp] at hmem'
    exact List.not_mem_nil hmem'
  obtain ⟨m, hm_eq, hm_mem, hm_max⟩ := topKHeapRun_one_eq_max hne_entries
  rcases m with ⟨ip, c⟩
  obtain ⟨hip, hc⟩ := mem_ipCountPairs_iff.mp (hperm.subset hm_mem)
  refine ⟨ip, c, hm_eq, hip, hc, fun ip' hip' ↦ ?_⟩
  exact hm_max (ip', P.count ip') (hperm.symm.subset (mem_ipCountPairs_of_mem hip'))

/-- `tlmbTopKSorted P k` returns a descending-sorted top-`k` list satisfying
`IsSortedTopKIPs P k`. -/
theorem tlmbTopKSorted_correct (P : List IPv4) (k : ℕ) :
    IsSortedTopKIPs P k (tlmbTopKSorted P k) := by
  dsimp only [tlmbTopKSorted]
  have hperm := tlmbNonzeroEntries_perm P
  have hnd : ((tlmbNonzeroEntries (tlmbBuild P).1).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (nodup_map_fst_ipCountPairs P)
  have hpairs : IsTopKPairs (ipCountPairs P) k
      (topKExtractSorted k (tlmbNonzeroEntries (tlmbBuild P).1)) :=
    (topKExtractSorted_correct k hnd).perm_left hperm
  exact isSortedTopKIPs_iff.mpr
    ⟨isTopKIPs_of_isTopKPairs hpairs, topKExtractSorted_pairwise k _⟩

end TLMBCorrectness

section MemoryAndComplexity

/-- Total byte usage of a `TLMBTable`: `128 MiB` for Layer 1 plus `2 KiB` per allocated
Layer-2 memory block (`ess.tex` Section 3.4 line 245). -/
def tlmbTableBytes (t : TLMBTable) : ℕ :=
  tlmbLayer1Bytes + t.layer2.length * blockBytes

/-- Defining formula for `tlmbTableBytes`. -/
theorem tlmbTableBytes_def (t : TLMBTable) :
    tlmbTableBytes t = tlmbLayer1Bytes + t.layer2.length * blockBytes :=
  rfl

/-- Exact byte usage of the TLMB table built on `P`: `128 MiB + 2s KiB`, where
`s = (distinctPrefixes P).card` is the number of distinct 3-octet prefixes in `P`. -/
theorem tlmbTableBytes_build (P : List IPv4) :
    tlmbTableBytes (tlmbBuild P).1 = 128 * 1024 ^ 2 + (distinctPrefixes P).card * 2048 := by
  rw [tlmbTableBytes, tlmbLayer1Bytes_eq, tlmbBuild_layer2_length, blockBytes_eq]

/-- Worst-case TLMB byte usage over any IPv4 stream `P`: at most `128 MiB + 32 GiB`
(`ess.tex` Section 3.4.1 line 252). -/
theorem tlmbTableBytes_worst_case_le (P : List IPv4) :
    tlmbTableBytes (tlmbBuild P).1 ≤ 128 * 1024 ^ 2 + 32 * 1024 ^ 3 := by
  rw [tlmbTableBytes_build]
  have hbd := card_distinctPrefixes_le_bound P
  omega

/-- Printed Layer-2 byte size `$s$ KB` (`s * 1024` bytes) in `ess.tex` Section 3.4 line 245. -/
def tlmbLayer2PrintedBytes (s : ℕ) : ℕ :=
  s * 1024

/-- Defining formula for `tlmbLayer2PrintedBytes`. -/
theorem tlmbLayer2PrintedBytes_def (s : ℕ) :
    tlmbLayer2PrintedBytes s = s * 1024 :=
  rfl

/-- Erratum 3a witness: for `s = 1` Layer-2 block, the true block size `2048` bytes differs from
the printed `1024` bytes (`"$s$ KB"` in `ess.tex` line 245). -/
theorem tlmbLayer2_bytes_ne_printed :
    1 * blockBytes ≠ tlmbLayer2PrintedBytes 1 := by
  rw [blockBytes_eq, tlmbLayer2PrintedBytes]
  omega

/-- The actual Layer-2 byte size for `s` blocks is exactly twice `tlmbLayer2PrintedBytes s`. -/
theorem tlmbLayer2_bytes_eq_two_mul_printed (s : ℕ) :
    s * blockBytes = 2 * tlmbLayer2PrintedBytes s := by
  rw [blockBytes_eq, tlmbLayer2PrintedBytes]
  omega

private lemma isBigO_nat_linear_plus_const {f : ℕ → ℕ} {A B : ℕ}
    (hf : ∀ n, f n ≤ A * n + B) :
    (fun n ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine IsBigO.of_bound ((A + B : ℕ) : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : f n ≤ (A + B) * n := by
    have h1 := hf n
    have h2 : B ≤ B * n := Nat.le_mul_of_pos_right B hn
    rw [Nat.add_mul]
    omega
  exact_mod_cast hnat

/-- Counting phase of TLMB is asymptotically `O(n)` for every length-`n` IPv4 stream family. -/
theorem tlmbBuild_isBigO (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n) :
    (fun n ↦ ((tlmbBuild (P n)).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) :=
  isBigO_nat_linear_plus_const (A := 259) (B := 0) fun n ↦ by
    simpa [hlen n] using tlmbBuild_steps_le (P n)

/-- Counting plus full Layer-1 initialization/scan (`256 ^ 3`) and Layer-2 scan (`256 * s`)
remains `O(n)` for every length-`n` IPv4 stream family (`ess.tex` line 245). -/
theorem tlmbBuild_scan_isBigO (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n) :
    (fun n ↦ (((tlmbBuild (P n)).2 + tlmbScanSteps (tlmbBuild (P n)).1 : ℕ) : ℝ))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine isBigO_nat_linear_plus_const (A := 515) (B := 256 ^ 3) fun n ↦ ?_
  have hb := tlmbBuild_steps_le (P n)
  have hl2 : (tlmbBuild (P n)).1.layer2.length ≤ n := by
    rw [tlmbBuild_layer2_length]
    exact (card_distinctPrefixes_le_length (P n)).trans (hlen n).le
  rw [hlen n] at hb
  simp only [tlmbScanSteps, tlmbLayer1InitSteps]
  omega

/-- Two-variable `(n, k)` exact operation bound for `tlmbTopK P k`:
`256 ^ 3 + 515 * P.length + (distinctIPs P).card * (2 * (Nat.log 2 k + 2))`. -/
theorem tlmbTopK_steps_le (P : List IPv4) (k : ℕ) :
    (tlmbTopK P k).2 ≤
      256 ^ 3 + 515 * P.length + (distinctIPs P).card * (2 * (Nat.log 2 k + 2)) := by
  dsimp [tlmbTopK]
  have hb := tlmbBuild_steps_le P
  have hl2 : (tlmbBuild P).1.layer2.length ≤ P.length := by
    rw [tlmbBuild_layer2_length]
    exact card_distinctPrefixes_le_length P
  have hheap := topKHeapRun_cost_le k (tlmbNonzeroEntries (tlmbBuild P).1)
  have hlen_entries : (tlmbNonzeroEntries (tlmbBuild P).1).length = (distinctIPs P).card := by
    rw [(tlmbNonzeroEntries_perm P).length_eq, length_ipCountPairs]
  rw [hlen_entries] at hheap
  simp only [tlmbScanSteps, tlmbLayer1InitSteps] at *
  omega

/-- Bounded-IPv4 refinement of `tlmbTopK_steps_le` replacing `(distinctIPs P).card` with
`min P.length (256 ^ 4)`. -/
theorem tlmbTopK_steps_le_min (P : List IPv4) (k : ℕ) :
    (tlmbTopK P k).2 ≤
      256 ^ 3 + 515 * P.length + min P.length (256 ^ 4) * (2 * (Nat.log 2 k + 2)) := by
  have hcard1 : (distinctIPs P).card ≤ P.length := card_distinctIPs_le_length P
  have hcard2 : (distinctIPs P).card ≤ 256 ^ 4 := by
    calc
      (distinctIPs P).card ≤ Fintype.card IPv4 := Finset.card_le_univ _
      _ = 256 ^ 4 := card_ipv4
  have hmin : (distinctIPs P).card ≤ min P.length (256 ^ 4) := le_min hcard1 hcard2
  exact (tlmbTopK_steps_le P k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmin) _)

/-- For any fixed target `k : ℕ`, the full `tlmbTopK` pipeline has `O(n)` step complexity across
every length-`n` IPv4 stream family `P`. -/
theorem tlmbTopK_isBigO_fixed_k (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n) (k : ℕ) :
    (fun n ↦ ((tlmbTopK (P n) k).2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine isBigO_nat_linear_plus_const (A := 515 + 2 * (Nat.log 2 k + 2)) (B := 256 ^ 3)
    fun n ↦ ?_
  have hstep := tlmbTopK_steps_le (P n) k
  have hcard : (distinctIPs (P n)).card ≤ n := by
    simpa [hlen n] using card_distinctIPs_le_length (P n)
  have hmul : (distinctIPs (P n)).card * (2 * (Nat.log 2 k + 2)) ≤
      (2 * (Nat.log 2 k + 2)) * n := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2 * (Nat.log 2 k + 2)) hcard
  rw [hlen n] at hstep
  rw [Nat.add_mul]
  omega

/-- For any fixed target `k : ℕ`, the full `tlmbTopK` pipeline also satisfies the printed
`O(k log k + n)` asymptotic bound across every length-`n` IPv4 stream family `P`. -/
theorem tlmbTopK_isBigO_k_log_k_add_n (P : ℕ → List IPv4) (hlen : ∀ n, (P n).length = n)
    (k : ℕ) :
    (fun n ↦ ((tlmbTopK (P n) k).2 : ℝ)) =O[atTop]
      fun n : ℕ ↦ (k : ℝ) * Real.log k + (n : ℝ) := by
  refine (tlmbTopK_isBigO_fixed_k P hlen k).trans
    (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
  have hklog : 0 ≤ (k : ℝ) * Real.log k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hk1)
  have hrhs : 0 ≤ (k : ℝ) * Real.log k + (n : ℝ) := add_nonneg hklog (Nat.cast_nonneg n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg hrhs]
  linarith

/-- Erratum 3c refutation (`ess.tex` lines 245, 247): when `k = Nat.sqrt n ≪ n` grows with `n`
and `m = n` nonzero items enter a size-`k` min-heap, `n * log (Nat.sqrt n)` is not
`O(Nat.sqrt n * log (Nat.sqrt n) + n)`. -/
theorem tlmb_erratum_heap_not_isBigO :
    ¬ (fun n : ℕ ↦ (n : ℝ) * Real.log (Nat.sqrt n)) =O[atTop]
      fun n : ℕ ↦ (Nat.sqrt n : ℝ) * Real.log (Nat.sqrt n) + (n : ℝ) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (Real.exp (2 * |C|)) (max (N : ℝ) 2))
  have hm_exp : Real.exp (2 * |C|) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hm_N_real : (N : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
  have hm_two_real : (2 : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
  have hm_N : N ≤ m := by
    have : N < m := by exact_mod_cast hm_N_real
    exact le_of_lt this
  have hm_two : 2 ≤ m := by
    have : (2 : ℕ) < m := by exact_mod_cast hm_two_real
    exact le_of_lt this
  let n : ℕ := m * m
  have hn_ge_N : N ≤ n := le_trans hm_N (Nat.le_mul_self m)
  have hsqrt : Nat.sqrt n = m := Nat.sqrt_eq m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_one
  have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hsqrt_le_n : (m : ℝ) * Real.log (m : ℝ) ≤ (n : ℝ) := by
    have hmul : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le_m hm_pos.le
    have hcast : ((n : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by
      simp [n]
    linarith
  have hbound := hN n hn_ge_N
  rw [hsqrt] at hbound
  have hnorm_lhs : ‖(n : ℝ) * Real.log (m : ℝ)‖ = (n : ℝ) * Real.log (m : ℝ) :=
    Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_nonneg)
  have hnorm_rhs : ‖(m : ℝ) * Real.log (m : ℝ) + (n : ℝ)‖ = (m : ℝ) * Real.log (m : ℝ) + (n : ℝ) :=
    Real.norm_of_nonneg (add_nonneg (mul_nonneg hm_pos.le hlog_nonneg) hn_pos.le)
  rw [hnorm_lhs, hnorm_rhs] at hbound
  have hrhs_le : C * ((m : ℝ) * Real.log (m : ℝ) + (n : ℝ)) ≤ |C| * (2 * (n : ℝ)) := by
    have h1 : C * ((m : ℝ) * Real.log (m : ℝ) + (n : ℝ)) ≤
        |C| * ((m : ℝ) * Real.log (m : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C)
        (add_nonneg (mul_nonneg hm_pos.le hlog_nonneg) hn_pos.le)
    have h2 : |C| * ((m : ℝ) * Real.log (m : ℝ) + (n : ℝ)) ≤ |C| * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    exact le_trans h1 h2
  have hle_n : (n : ℝ) * Real.log (m : ℝ) ≤ (n : ℝ) * (2 * |C|) := by
    have htmp := le_trans hbound hrhs_le
    linarith
  have hlog_le_C : Real.log (m : ℝ) ≤ 2 * |C| :=
    (mul_le_mul_iff_right₀ hn_pos).mp hle_n
  have hC_lt_log : 2 * |C| < Real.log (m : ℝ) :=
    (Real.lt_log_iff_exp_lt hm_pos).mpr hm_exp
  linarith

end MemoryAndComplexity

end Papers.arxiv_2108_04000
