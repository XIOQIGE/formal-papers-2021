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

public import CslibFrontier.Foundations.Data.List.SortedAssoc.Scan
public import Papers.arxiv_2106_00323.Defs

/-!
# Algorithm 1: Search With Sentinel Array and Correctness

Formalizes Algorithm 1 (*Search With Sentinel Array*, `alg:search`, `main.tex:228-244`) and its
dual maximum-key sentinel search (`main.tex:111`) from Chongnan Ye and Chundong Wang, *Boosting
the Search Performance of B+-tree for Non-volatile Memory with Sentinels* (`arXiv:2106.00323`).

Given a target `key`, Algorithm 1 initializes `begin_index = 0` and iterates `i = 1, 2, ...`
while `i < ⌈n / count_in_line⌉` (equivalently `i * count_in_line < n`), breaking as soon as
`key < sentinel_array[i]` and otherwise incrementing `begin_index` by `count_in_line`. Searching
then proceeds in the single cache line starting at `begin_index` (`sentinelSearchLine`, matching
`main.tex:114, 160, 165, 226`), or equivalently via sorted linear scan starting at `begin_index`
(`sentinelSearchLineSorted`, `sentinelSearchSuffix`).

## Main definitions

- `Papers.arxiv_2106_00323.alg1Loop` and `Papers.arxiv_2106_00323.alg1BeginIndex`: literal
  formalization of lines 1–8 of Algorithm 1 (`main.tex:234-241`).
- `Papers.arxiv_2106_00323.sentinelProbeLine`: closed-form cache-line index chosen by
  Algorithm 1.
- `Papers.arxiv_2106_00323.sentinelSearchLine`,
  `Papers.arxiv_2106_00323.sentinelSearchLineSorted`, and
  `Papers.arxiv_2106_00323.sentinelSearchSuffix`: full Algorithm 1 search operations.
- `Papers.arxiv_2106_00323.maxSentinelProbeLine` and
  `Papers.arxiv_2106_00323.maxSentinelSearchLine`: dual search using maximum-key sentinels
  (`main.tex:111`).

## Main results

- `Papers.arxiv_2106_00323.alg1BeginIndex_eq`: exact equivalence between the iterative loop of
  Algorithm 1 and `sentinelProbeLine sentinels key * c`.
- `Papers.arxiv_2106_00323.alg1_key_range_lower` and
  `Papers.arxiv_2106_00323.alg1_key_range_upper`: every key in cache lines before the chosen
  line is strictly `< key`, and every key in cache lines after it is strictly `> key`.
- `Papers.arxiv_2106_00323.alg1_locates_cacheLine`: whenever `entries[j].1 = key`, Algorithm 1
  lands on the exact cache line `j / c` (`begin_index = (j / c) * c`).
- `Papers.arxiv_2106_00323.alg1_search_eq_lookup`,
  `Papers.arxiv_2106_00323.alg1_search_eq_some_iff`,
  `Papers.arxiv_2106_00323.alg1_searchSorted_eq_lookup`, and
  `Papers.arxiv_2106_00323.alg1_suffix_search_eq_lookup`: complete search soundness and
  completeness relative to `List.lookup` and `Cslib.SortedAssoc.lookupM`.
- `Papers.arxiv_2106_00323.maxSentinelSearch_eq_lookup`: soundness and completeness of the
  dual maximum-key sentinel search.
-/

public section

namespace Papers.arxiv_2106_00323

universe u v

/-! ### Private `takeWhile` Indexing Helpers -/

private theorem length_takeWhile_le {γ : Type*} (p : γ → Bool) (l : List γ) :
    (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_prefix p).length_le

private theorem getElem_takeWhile_true {γ : Type*} (p : γ → Bool) :
    ∀ (l : List γ) {k : ℕ} (hk : k < (l.takeWhile p).length),
      p (l[k]'(lt_of_lt_of_le hk (length_takeWhile_le p l))) = true
  | [], _, hk => by simp at hk
  | x :: xs, k, hk => by
    cases hx : p x with
    | false =>
      simp [hx] at hk
    | true =>
      cases k with
      | zero => simpa using hx
      | succ k =>
        have hk' : k < (xs.takeWhile p).length := by
          simpa [List.takeWhile_cons, hx] using hk
        simpa using getElem_takeWhile_true p xs hk'

private theorem getElem_length_takeWhile_false {γ : Type*} (p : γ → Bool) :
    ∀ (l : List γ) (hk : (l.takeWhile p).length < l.length),
      p (l[(l.takeWhile p).length]'hk) = false
  | [], hk => by simp at hk
  | x :: xs, hk => by
    cases hx : p x with
    | false =>
      simp [hx]
    | true =>
      have hk' : (xs.takeWhile p).length < xs.length := by
        simpa [List.takeWhile_cons, hx] using hk
      simpa [List.takeWhile_cons, hx] using getElem_length_takeWhile_false p xs hk'

/-! ### Algorithm 1 Iterative Loop and Probe Index -/

/-- Literal iterative loop of Algorithm 1 (`alg:search`, `main.tex:234-241`):
starting from `(i, beginIndex)`, advances `beginIndex` by `c` while `i < sentinels.length`
and `¬ (key < sentinels[i])`, breaking as soon as `key < sentinels[i]`. -/
@[expose] def alg1Loop {α : Type u} [LinearOrder α] (c : ℕ) (sentinels : List α) (key : α)
    (i beginIndex : ℕ) : ℕ :=
  if h : i < sentinels.length then
    if key < sentinels[i] then
      beginIndex
    else
      alg1Loop c sentinels key (i + 1) (beginIndex + c)
  else
    beginIndex
termination_by sentinels.length - i

/-- Starting offset `begin_index` computed by lines 1–8 of Algorithm 1 (`main.tex:234-241`). -/
@[expose] def alg1BeginIndex {α : Type u} [LinearOrder α] (c : ℕ) (sentinels : List α)
    (key : α) : ℕ :=
  alg1Loop c sentinels key 1 0

/-- Cache-line index selected by Algorithm 1's sentinel scan (`main.tex:235-241`). -/
@[expose] def sentinelProbeLine {α : Type u} [LinearOrder α] (sentinels : List α)
    (key : α) : ℕ :=
  ((sentinels.drop 1).takeWhile fun s ↦ decide (¬ key < s)).length

/-- Closed-form characterization of `alg1Loop` via `List.takeWhile`. -/
theorem alg1Loop_eq {α : Type u} [LinearOrder α] (c : ℕ) (sentinels : List α) (key : α)
    (i beginIndex : ℕ) :
    alg1Loop c sentinels key i beginIndex =
      beginIndex + ((sentinels.drop i).takeWhile fun s ↦ decide (¬ key < s)).length * c := by
  unfold alg1Loop
  split_ifs with h hlt
  · rw [List.drop_eq_getElem_cons h, List.takeWhile_cons]
    simp [hlt]
  · rw [List.drop_eq_getElem_cons h, List.takeWhile_cons]
    have hdec : decide (¬ key < sentinels[i]) = true := by simp [hlt]
    rw [hdec]
    simp only [↓reduceIte, List.length_cons]
    rw [alg1Loop_eq c sentinels key (i + 1) (beginIndex + c)]
    have hmul :
        (((sentinels.drop (i + 1)).takeWhile fun s ↦ decide (¬ key < s)).length + 1) * c =
          ((sentinels.drop (i + 1)).takeWhile fun s ↦ decide (¬ key < s)).length * c + c :=
      Nat.add_one_mul _ _
    omega
  · have hle : sentinels.length ≤ i := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hle]
    simp
termination_by sentinels.length - i

/-- Algorithm 1's `begin_index` equals `sentinelProbeLine sentinels key * c`. -/
theorem alg1BeginIndex_eq {α : Type u} [LinearOrder α] (c : ℕ) (sentinels : List α) (key : α) :
    alg1BeginIndex c sentinels key = sentinelProbeLine sentinels key * c := by
  unfold alg1BeginIndex sentinelProbeLine
  rw [alg1Loop_eq, Nat.zero_add]

/-- When `sentinels` is non-empty, `sentinelProbeLine sentinels key < sentinels.length`. -/
theorem sentinelProbeLine_lt {α : Type u} [LinearOrder α] {sentinels : List α}
    (hne : sentinels ≠ []) (key : α) :
    sentinelProbeLine sentinels key < sentinels.length := by
  unfold sentinelProbeLine
  have hle := length_takeWhile_le (fun s ↦ decide (¬ key < s)) (sentinels.drop 1)
  have hpos : 0 < sentinels.length := List.length_pos_iff_ne_nil.2 hne
  rw [List.length_drop] at hle
  omega

/-- Every sentinel at index `1 ≤ i ≤ sentinelProbeLine sentinels key` satisfies
`sentinels[i] ≤ key`. -/
theorem sentinel_le_of_le_probeLine {α : Type u} [LinearOrder α] (sentinels : List α) (key : α)
    {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ sentinelProbeLine sentinels key) :
    sentinels[i]'(by
      have hle := length_takeWhile_le (fun s ↦ decide (¬ key < s)) (sentinels.drop 1)
      rw [List.length_drop] at hle
      unfold sentinelProbeLine at hib
      omega) ≤ key := by
  have hlt : i - 1 < ((sentinels.drop 1).takeWhile fun s ↦ decide (¬ key < s)).length := by
    unfold sentinelProbeLine at hib
    omega
  have hpred := getElem_takeWhile_true (fun s ↦ decide (¬ key < s)) (sentinels.drop 1) hlt
  have hidx : 1 + (i - 1) = i := by omega
  simp only [List.getElem_drop, hidx, decide_eq_true_eq] at hpred
  exact le_of_not_gt hpred

/-- If `sentinelProbeLine sentinels key + 1 < sentinels.length`, then the loop broke at that
sentinel, so `key < sentinels[sentinelProbeLine sentinels key + 1]`. -/
theorem lt_sentinel_of_probeLine_succ {α : Type u} [LinearOrder α] (sentinels : List α) (key : α)
    (h : sentinelProbeLine sentinels key + 1 < sentinels.length) :
    key < sentinels[sentinelProbeLine sentinels key + 1]'h := by
  have hb : ((sentinels.drop 1).takeWhile fun s ↦ decide (¬ key < s)).length <
      (sentinels.drop 1).length := by
    change sentinelProbeLine sentinels key < (sentinels.drop 1).length
    rw [List.length_drop]
    omega
  have hfalse := getElem_length_takeWhile_false (fun s ↦ decide (¬ key < s)) (sentinels.drop 1) hb
  have hidx :
      1 + ((sentinels.drop 1).takeWhile fun s ↦ decide (¬ key < s)).length =
        sentinelProbeLine sentinels key + 1 := by
    unfold sentinelProbeLine
    omega
  simp only [List.getElem_drop, hidx, decide_eq_false_iff_not, not_not] at hfalse
  exact hfalse

/-! ### Algorithm 1 Search Operations and Exact Correctness -/

/-- Algorithm 1 single-cache-line search (`main.tex:114, 160, 165, 226, 228-244`):
computes `begin_index` from the Sentinel Array and scans the single target cache line
`[begin_index, begin_index + c)`. -/
@[expose] def sentinelSearchLine {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) : Option β :=
  let beginIndex := alg1BeginIndex c sentinels key
  List.lookup key ((entries.drop beginIndex).take c)

/-- Semantic characterization of `sentinelSearchLine`: it performs `List.lookup key` on the single
cache line `cacheLine c entries (sentinelProbeLine sentinels key)`. -/
theorem sentinelSearchLine_eq_lookup_cacheLine {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) :
    sentinelSearchLine c entries sentinels key =
      List.lookup key (cacheLine c entries (sentinelProbeLine sentinels key)) := by
  unfold sentinelSearchLine
  rw [alg1BeginIndex_eq]
  rfl

/-- Algorithm 1 single-cache-line search using `Cslib.SortedAssoc.lookupM` early-stopping linear
scan on the target cache line. -/
@[expose] def sentinelSearchLineSorted {α β : Type} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) : Option β :=
  let beginIndex := alg1BeginIndex c sentinels key
  Id.run (Cslib.SortedAssoc.lookupM Cslib.SortedAssoc.leI key ((entries.drop beginIndex).take c))

/-- Algorithm 1 suffix linear search (`main.tex:242`, *"Search the node's array begin with
`begin_index`"*): scans `entries.drop begin_index` starting at `begin_index`. -/
@[expose] def sentinelSearchSuffix {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) : Option β :=
  let beginIndex := alg1BeginIndex c sentinels key
  List.lookup key (entries.drop beginIndex)

/-- Every KV pair in a cache line strictly preceding
`sentinelProbeLine (sentinelArray c entries) key` has key strictly less than `key`. -/
theorem alg1_key_range_lower {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) {i : ℕ}
    (hi : i < sentinelProbeLine (sentinelArray c entries) key)
    {p : α × β} (hp : p ∈ cacheLine c entries i) :
    p.1 < key := by
  set b := sentinelProbeLine (sentinelArray c entries) key
  have hb1 : 1 ≤ b := by omega
  have hblt : b < (sentinelArray c entries).length := by
    have hlen :=
      length_takeWhile_le (fun s ↦ decide (¬ key < s)) ((sentinelArray c entries).drop 1)
    rw [List.length_drop] at hlen
    change b ≤ (sentinelArray c entries).length - 1 at hlen
    omega
  have hsent_le : (sentinelArray c entries)[b]'hblt ≤ key :=
    sentinel_le_of_le_probeLine (sentinelArray c entries) key hb1 le_rfl
  rcases List.mem_map.1 (sentinelArray_isMin_of_cacheLine hc h hblt).1 with ⟨q, hq, hqeq⟩
  have hpq : p.1 < q.1 := cacheLines_strictly_increasing h hi hp hq
  rw [hqeq] at hpq
  exact lt_of_lt_of_le hpq hsent_le

/-- Every KV pair in a cache line strictly following
`sentinelProbeLine (sentinelArray c entries) key` has key strictly greater than `key`. -/
theorem alg1_key_range_upper {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) {j : ℕ}
    (hj : sentinelProbeLine (sentinelArray c entries) key < j)
    {q : α × β} (hq : q ∈ cacheLine c entries j) :
    key < q.1 := by
  set b := sentinelProbeLine (sentinelArray c entries) key
  have hjne : cacheLine c entries j ≠ [] := List.ne_nil_of_mem hq
  have hjlt : j < lineCount c entries.length := (cacheLine_ne_nil_iff hc entries j).1 hjne
  have hsucc : b + 1 < (sentinelArray c entries).length := by
    rw [sentinelArray_length hc]
    omega
  have hkey_lt : key < (sentinelArray c entries)[b + 1]'hsucc :=
    lt_sentinel_of_probeLine_succ (sentinelArray c entries) key hsucc
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt
  · rw [← heq] at hq
    exact lt_of_lt_of_le hkey_lt ((sentinelArray_isMin_of_cacheLine hc h hsucc).2 q hq)
  · rcases List.mem_map.1 (sentinelArray_isMin_of_cacheLine hc h hsucc).1 with ⟨p, hp, hpeq⟩
    have hpq : p.1 < q.1 := cacheLines_strictly_increasing h hlt hp hq
    rw [hpeq] at hpq
    exact lt_trans hkey_lt hpq

/-- Exact cache-line localization (`main.tex:112-114, 160, 226`): if `entries[j].1 = key` in a
sorted node with `c > 0`, Algorithm 1 selects cache line `j / c` (`begin_index = (j / c) * c`). -/
theorem alg1_locates_cacheLine {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) {j : ℕ} (hj : j < entries.length)
    {key : α} (hk : entries[j].1 = key) :
    sentinelProbeLine (sentinelArray c entries) key = j / c ∧
      alg1BeginIndex c (sentinelArray c entries) key = (j / c) * c := by
  set b := sentinelProbeLine (sentinelArray c entries) key
  have hmem : entries[j] ∈ cacheLine c entries (j / c) := getElem_mem_cacheLine hc entries hj
  have hbe : b = j / c := by
    rcases lt_trichotomy (j / c) b with hlt | heq | hgt
    · have hbad := alg1_key_range_lower hc h key hlt hmem
      rw [hk] at hbad
      exact absurd hbad (lt_irrefl key)
    · exact heq.symm
    · have hbad := alg1_key_range_upper hc h key hgt hmem
      rw [hk] at hbad
      exact absurd hbad (lt_irrefl key)
  exact ⟨hbe, by rw [alg1BeginIndex_eq]; exact congrArg (· * c) hbe⟩

/-- Membership equivalence: a KV pair `(key, v)` belongs to `entries` if and only if it belongs
to the single cache line chosen by Algorithm 1. -/
theorem mem_alg1_cacheLine_iff {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) (v : β) :
    (key, v) ∈ cacheLine c entries (sentinelProbeLine (sentinelArray c entries) key) ↔
      (key, v) ∈ entries := by
  constructor
  · exact fun hp ↦ (cacheLine_sublist c entries _).subset hp
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hget⟩
    have hk : entries[j].1 = key := by rw [hget]
    have hloc := (alg1_locates_cacheLine hc h hj hk).1
    rw [hloc, ← hget]
    exact getElem_mem_cacheLine hc entries hj

/-- Main Correctness Theorem for Algorithm 1 (`alg:search`, `main.tex:228-244`):
searching a sorted node via the Sentinel Array and the single target cache line returns the
exact same result as `List.lookup key entries`. -/
theorem alg1_search_eq_lookup {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    sentinelSearchLine c entries (sentinelArray c entries) key = List.lookup key entries := by
  unfold sentinelSearchLine
  rw [alg1BeginIndex_eq]
  set b := sentinelProbeLine (sentinelArray c entries) key
  change List.lookup key (cacheLine c entries b) = List.lookup key entries
  have hline : (cacheLine c entries b).IsSortedAssoc := cacheLine_isSortedAssoc h b
  cases hL : List.lookup key (cacheLine c entries b) with
  | none =>
    cases hR : List.lookup key entries with
    | none => rfl
    | some v =>
      have hmem : (key, v) ∈ entries := h.lookup_eq_some_iff.1 hR
      have hmemL : (key, v) ∈ cacheLine c entries b :=
        (mem_alg1_cacheLine_iff hc h key v).2 hmem
      have hsome := hline.lookup_eq_some_iff.2 hmemL
      rw [hL] at hsome
      cases hsome
  | some v =>
    have hmemL : (key, v) ∈ cacheLine c entries b := hline.lookup_eq_some_iff.1 hL
    have hmem : (key, v) ∈ entries := (mem_alg1_cacheLine_iff hc h key v).1 hmemL
    exact (h.lookup_eq_some_iff.2 hmem).symm

/-- Soundness and completeness of Algorithm 1 in membership form:
`sentinelSearchLine` returns `some v` if and only if `(key, v) ∈ entries`. -/
theorem alg1_search_eq_some_iff {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) (v : β) :
    sentinelSearchLine c entries (sentinelArray c entries) key = some v ↔ (key, v) ∈ entries := by
  rw [alg1_search_eq_lookup hc h key, h.lookup_eq_some_iff]

/-- Correctness of Algorithm 1 using `Cslib.SortedAssoc.lookupM` early-stopping linear scan on
the selected cache line. -/
theorem alg1_searchSorted_eq_lookup {α β : Type} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    sentinelSearchLineSorted c entries (sentinelArray c entries) key = List.lookup key entries := by
  unfold sentinelSearchLineSorted
  rw [alg1BeginIndex_eq]
  change Id.run (Cslib.SortedAssoc.lookupM Cslib.SortedAssoc.leI key
      (cacheLine c entries (sentinelProbeLine (sentinelArray c entries) key))) =
    List.lookup key entries
  rw [Cslib.SortedAssoc.idRun_lookupM (cacheLine_isSortedAssoc h _)]
  have hbase := alg1_search_eq_lookup hc h key
  unfold sentinelSearchLine at hbase
  rw [alg1BeginIndex_eq] at hbase
  exact hbase

/-- Correctness of Algorithm 1 with suffix linear search starting at `begin_index`
(`main.tex:242`). -/
theorem alg1_suffix_search_eq_lookup {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    sentinelSearchSuffix c entries (sentinelArray c entries) key = List.lookup key entries := by
  unfold sentinelSearchSuffix
  rw [alg1BeginIndex_eq]
  set b := sentinelProbeLine (sentinelArray c entries) key
  have hsplit : entries = entries.take (b * c) ++ entries.drop (b * c) :=
    (List.take_append_drop (b * c) entries).symm
  have hlt : ∀ p ∈ entries.take (b * c), p.1 < key := by
    intro p hp
    rw [← flatMap_cacheLine_range_eq_take] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨i, hi, hpcl⟩
    rw [List.mem_range] at hi
    exact alg1_key_range_lower hc h key hi hpcl
  conv_rhs => rw [hsplit]
  exact (List.lookup_append_of_forall_lt hlt).symm

/-! ### Dual Maximum-Key Sentinel Search (`main.tex:111`) -/

/-- Cache-line index selected by scanning a maximum-key Sentinel Array (`main.tex:111`):
counts how many cache lines have maximum key strictly smaller than `key`. -/
@[expose] def maxSentinelProbeLine {α : Type u} [LinearOrder α] (sentinels : List α)
    (key : α) : ℕ :=
  (sentinels.takeWhile fun s ↦ decide (s < key)).length

/-- Single-cache-line search using the dual maximum-key Sentinel Array (`main.tex:111`). -/
@[expose] def maxSentinelSearchLine {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ)
    (entries : List (α × β)) (sentinels : List α) (key : α) : Option β :=
  let lineIdx := maxSentinelProbeLine sentinels key
  List.lookup key (cacheLine c entries lineIdx)

/-- Exact cache-line localization for the dual maximum-key Sentinel Array (`main.tex:111`). -/
theorem maxSentinel_locates_cacheLine {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) {j : ℕ} (hj : j < entries.length)
    {key : α} (hk : entries[j].1 = key) :
    maxSentinelProbeLine (maxSentinelArray c entries) key = j / c := by
  set ms := maxSentinelArray c entries
  set b := maxSentinelProbeLine ms key
  have hjline : j / c < ms.length := by
    rw [maxSentinelArray_length hc]
    exact div_lt_lineCount hc hj
  have hmem : entries[j] ∈ cacheLine c entries (j / c) := getElem_mem_cacheLine hc entries hj
  have hle_max : key ≤ ms[j / c]'hjline := by
    rw [← hk]
    exact (maxSentinelArray_isMax_of_cacheLine hc h hjline).2 _ hmem
  rcases lt_trichotomy b (j / c) with hlt | heq | hgt
  · have hb_lt : b < ms.length := lt_trans hlt hjline
    have hfalse := getElem_length_takeWhile_false (fun s ↦ decide (s < key)) ms hb_lt
    simp only [decide_eq_false_iff_not, not_lt] at hfalse
    rcases List.mem_map.1 (maxSentinelArray_isMax_of_cacheLine hc h hb_lt).1 with ⟨q, hq, hqeq⟩
    have hqlt : q.1 < entries[j].1 := cacheLines_strictly_increasing h hlt hq hmem
    rw [hqeq, hk] at hqlt
    exact absurd (lt_of_le_of_lt hfalse hqlt) (lt_irrefl key)
  · exact heq
  · have hpred := getElem_takeWhile_true (fun s ↦ decide (s < key)) ms hgt
    simp only [decide_eq_true_eq] at hpred
    exact absurd (lt_of_le_of_lt hle_max hpred) (lt_irrefl key)

/-- Correctness of the dual maximum-key sentinel search (`main.tex:111`):
searching the single cache line selected by `maxSentinelArray` agrees identically with
`List.lookup key entries`. -/
theorem maxSentinelSearch_eq_lookup {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (key : α) :
    maxSentinelSearchLine c entries (maxSentinelArray c entries) key = List.lookup key entries := by
  unfold maxSentinelSearchLine
  set b := maxSentinelProbeLine (maxSentinelArray c entries) key
  have hline : (cacheLine c entries b).IsSortedAssoc := cacheLine_isSortedAssoc h b
  have hiff : ∀ v, (key, v) ∈ cacheLine c entries b ↔ (key, v) ∈ entries := by
    intro v
    constructor
    · exact fun hp ↦ (cacheLine_sublist c entries b).subset hp
    · intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨j, hj, hget⟩
      have hk : entries[j].1 = key := by rw [hget]
      have hloc := maxSentinel_locates_cacheLine hc h hj hk
      change (key, v) ∈ cacheLine c entries b
      rw [show b = j / c from hloc, ← hget]
      exact getElem_mem_cacheLine hc entries hj
  cases hL : List.lookup key (cacheLine c entries b) with
  | none =>
    cases hR : List.lookup key entries with
    | none => rfl
    | some v =>
      have hsome := hline.lookup_eq_some_iff.2 ((hiff v).2 (h.lookup_eq_some_iff.1 hR))
      rw [hL] at hsome
      cases hsome
  | some v =>
    exact (h.lookup_eq_some_iff.2 ((hiff v).1 (hline.lookup_eq_some_iff.1 hL))).symm

end Papers.arxiv_2106_00323
