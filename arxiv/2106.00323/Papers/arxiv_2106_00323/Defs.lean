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

public import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Cache-Line Partitioning and Sentinel Arrays for Sorted B+-Tree Nodes

Formalizes the cache-line layout and Sentinel Array construction for sorted B+-tree leaf nodes
from Chongnan Ye and Chundong Wang, *Boosting the Search Performance of B+-tree for Non-volatile
Memory with Sentinels* (`arXiv:2106.00323`, Section 1, Section 2.3, and Section 3).

A sorted B+-tree node stores a strictly increasing association list `entries : List (α × β)`
(`List.IsSortedAssoc`, imported from `CslibFrontier.Foundations.Data.List.SortedAssoc`) spanning
contiguous cache lines of capacity `c` (`count_in_line > 0`) KV pairs each. Each non-empty cache
line is represented by a uniform sentinel key—primarily its minimum key (`sentinelArray`,
Section 3, `main.tex:165`), and dually its maximum key (`maxSentinelArray`, Section 1,
`main.tex:111`).

## Main definitions

- `Papers.arxiv_2106_00323.lineCount`: number of cache lines `⌈n / c⌉` spanned by `n` items
  at `c` items per cache line.
- `Papers.arxiv_2106_00323.cacheLine`: the `i`-th contiguous cache line of KV pairs in a node.
- `Papers.arxiv_2106_00323.sentinelArray`: array of minimum keys from each non-empty cache line.
- `Papers.arxiv_2106_00323.maxSentinelArray`: dual array of maximum keys from each cache line.

## Main results

- `Papers.arxiv_2106_00323.flatMap_cacheLine_range`: the cache lines partition `entries` in order.
- `Papers.arxiv_2106_00323.cacheLines_strictly_increasing`: keys strictly increase across
  successive cache lines of a sorted node.
- `Papers.arxiv_2106_00323.sentinelArray_isMin_of_cacheLine`: every sentinel is the minimum key
  of its corresponding cache line.
- `Papers.arxiv_2106_00323.sentinelArray_pairwise_lt` and
  `Papers.arxiv_2106_00323.maxSentinelArray_pairwise_lt`: both sentinel arrays are strictly
  monotonically increasing.
- `Papers.arxiv_2106_00323.cacheLine_key_bounds` and
  `Papers.arxiv_2106_00323.maxSentinel_lt_next_sentinel`: exact cache-line key-range bracketing.
-/

public section

namespace Papers.arxiv_2106_00323

universe u v

/-! ### Cache-Line Count Arithmetic -/

/-- The number of cache lines `⌈n / c⌉` required to store `n` elements when each cache line holds
`c` elements (`main.tex:165, 235`). Returns `0` when `n = 0` or `c = 0`. -/
@[expose] def lineCount (c n : ℕ) : ℕ :=
  (n + c - 1) / c

/-- Zero elements occupy zero cache lines. -/
@[simp] theorem lineCount_zero (c : ℕ) : lineCount c 0 = 0 := by
  unfold lineCount
  rcases c with _ | c
  · simp
  · exact Nat.div_eq_of_lt (by omega)

/-- For `c > 0`, a cache-line index `i` is valid (`i < lineCount c n`) if and only if
`i * c < n`, matching the mathematical bound `i < n / count_in_line` (`main.tex:235`). -/
theorem lt_lineCount_iff {c n i : ℕ} (hc : 0 < c) :
    i < lineCount c n ↔ i * c < n := by
  unfold lineCount
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
  have hmul : (i + 1) * c = i * c + c := Nat.add_one_mul i c
  omega

/-- For `c > 0`, `lineCount c n ≤ k` if and only if `n ≤ k * c`. -/
theorem lineCount_le_iff {c n k : ℕ} (hc : 0 < c) :
    lineCount c n ≤ k ↔ n ≤ k * c := by
  rw [← not_lt, lt_lineCount_iff hc, not_lt]

/-- `lineCount c` is monotone in the element count. -/
@[gcongr] theorem lineCount_mono {c n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    lineCount c n₁ ≤ lineCount c n₂ := by
  unfold lineCount
  exact Nat.div_le_div_right (by omega)

/-- For `c > 0`, `lineCount c n = 0` if and only if `n = 0`. -/
theorem lineCount_eq_zero_iff {c n : ℕ} (hc : 0 < c) :
    lineCount c n = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, lineCount_le_iff hc]
  simp

/-- For `c > 0`, `0 < lineCount c n` if and only if `0 < n`. -/
theorem lineCount_pos_iff {c n : ℕ} (hc : 0 < c) :
    0 < lineCount c n ↔ 0 < n := by
  rw [lt_lineCount_iff hc]
  simp

/-- Exact multiple of cache-line capacity: `m * c` elements occupy exactly `m` cache lines. -/
theorem lineCount_mul {c m : ℕ} (hc : 0 < c) : lineCount c (m * c) = m := by
  apply le_antisymm
  · exact (lineCount_le_iff hc).2 le_rfl
  · by_contra hlt
    have h1 : lineCount c (m * c) < m := Nat.lt_of_not_le hlt
    have h2 : lineCount c (m * c) + 1 ≤ m := h1
    have h3 : m * c ≤ lineCount c (m * c) * c := (lineCount_le_iff hc).1 le_rfl
    have h4 : (lineCount c (m * c) + 1) * c ≤ m * c := Nat.mul_le_mul_right c h2
    have h5 : (lineCount c (m * c) + 1) * c = lineCount c (m * c) * c + c :=
      Nat.add_one_mul _ _
    omega

/-- When `c ∣ n`, `lineCount c n` coincides with integer division `n / c`. -/
theorem lineCount_eq_div_of_dvd {c n : ℕ} (hc : 0 < c) (hdvd : c ∣ n) :
    lineCount c n = n / c := by
  rcases hdvd with ⟨m, rfl⟩
  rw [Nat.mul_comm, lineCount_mul hc, Nat.mul_div_cancel _ hc]

/-- Upper bound `lineCount c n ≤ n / c + 1` for every `c > 0`. -/
theorem lineCount_le_div_add_one {c n : ℕ} (hc : 0 < c) :
    lineCount c n ≤ n / c + 1 := by
  rw [lineCount_le_iff hc]
  have hmod : n % c < c := Nat.mod_lt n hc
  have hdiv : n = c * (n / c) + n % c := (Nat.div_add_mod n c).symm
  have hmul : (n / c + 1) * c = c * (n / c) + c := by
    rw [Nat.add_one_mul, Nat.mul_comm]
  omega

/-- Every valid element index `j < n` maps to a valid cache-line index `j / c < lineCount c n`. -/
theorem div_lt_lineCount {c n j : ℕ} (hc : 0 < c) (hj : j < n) :
    j / c < lineCount c n := by
  rw [lt_lineCount_iff hc]
  have hle : j / c * c ≤ j := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le j c
  omega

/-- For `c > 0` and `n > 0`, `lineCount c n = (n - 1) / c + 1` (the cache-line index of the last
element plus `1`). -/
theorem lineCount_eq_sub_one_div_add_one {c n : ℕ} (hc : 0 < c) (hn : 0 < n) :
    lineCount c n = (n - 1) / c + 1 := by
  unfold lineCount
  have heq : n + c - 1 = (n - 1) + c := by omega
  rw [heq, Nat.add_div_right _ hc]

/-- Every element count `n` is bounded by `lineCount c n * c`. -/
theorem le_lineCount_mul {c n : ℕ} (hc : 0 < c) : n ≤ lineCount c n * c :=
  (lineCount_le_iff hc).1 le_rfl

/-- Exact threshold for `lineCount s m + 1 < m` when `m ≥ 2` and `s > 0` (`main.tex:165`):
the Sentinel Array worst-case miss bound `⌈m / s⌉ + 1` strictly improves on linear scan `m`
if and only if `m ≤ (m - 2) * s`. -/
theorem lineCount_add_one_lt_iff {s m : ℕ} (hs : 0 < s) (hm : 2 ≤ m) :
    lineCount s m + 1 < m ↔ m ≤ (m - 2) * s := by
  have hle : lineCount s m + 1 < m ↔ lineCount s m ≤ m - 2 := by omega
  rw [hle, lineCount_le_iff hs]

/-! ### Cache-Line Partition of a Sorted Node -/

/-- The `i`-th contiguous cache line of KV pairs in a node storing `c` KV pairs per cache line
(`main.tex:165, 226`). -/
@[expose] def cacheLine {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) (i : ℕ) :
    List (α × β) :=
  (entries.drop (i * c)).take c

/-- The length of cache line `i` is `min c (entries.length - i * c)`. -/
theorem cacheLine_length {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) (i : ℕ) :
    (cacheLine c entries i).length = min c (entries.length - i * c) := by
  simp [cacheLine]

/-- Each cache line contains at most `c` KV pairs. -/
theorem cacheLine_length_le {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) (i : ℕ) :
    (cacheLine c entries i).length ≤ c := by
  rw [cacheLine_length]
  exact Nat.min_le_left _ _

/-- For `c > 0`, cache line `i` is non-empty if and only if `i < lineCount c entries.length`. -/
theorem cacheLine_ne_nil_iff {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) (i : ℕ) :
    cacheLine c entries i ≠ [] ↔ i < lineCount c entries.length := by
  rw [← List.length_pos_iff_ne_nil, cacheLine_length, lt_lineCount_iff hc]
  omega

/-- Indexing into `cacheLine c entries i` accesses `entries[i * c + k]`. -/
theorem cacheLine_getElem {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) (i k : ℕ)
    (hk : k < (cacheLine c entries i).length) :
    (cacheLine c entries i)[k] =
      entries[i * c + k]'(by rw [cacheLine_length] at hk; omega) := by
  simp [cacheLine]

/-- Every cache line is a sublist of the full node entry list. -/
theorem cacheLine_sublist {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) (i : ℕ) :
    (cacheLine c entries i).Sublist entries :=
  (List.take_sublist c _).trans (List.drop_sublist (i * c) entries)

/-- Every cache line of a sorted node is itself a sorted association list. -/
theorem cacheLine_isSortedAssoc {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    {entries : List (α × β)} (h : entries.IsSortedAssoc) (i : ℕ) :
    (cacheLine c entries i).IsSortedAssoc :=
  h.sublist (cacheLine_sublist c entries i)

/-- Every entry `entries[j]` belongs to cache line `j / c`. -/
theorem getElem_mem_cacheLine {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) {j : ℕ} (hj : j < entries.length) :
    entries[j] ∈ cacheLine c entries (j / c) := by
  have hmod : j % c < c := Nat.mod_lt j hc
  have hdecomp : j / c * c + j % c = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j c
  have hk : j % c < (cacheLine c entries (j / c)).length := by
    rw [cacheLine_length]
    omega
  have hget := cacheLine_getElem c entries (j / c) (j % c) hk
  have heq : entries[j / c * c + j % c]'(by omega) = entries[j] := by
    congr 1
  rw [← heq, ← hget]
  exact List.getElem_mem hk

/-- Membership in `cacheLine c entries i` corresponds to an index in `[i * c, i * c + c)`. -/
theorem mem_cacheLine_iff {α : Type u} {β : Type v} {c : ℕ} {entries : List (α × β)} {i : ℕ}
    {p : α × β} :
    p ∈ cacheLine c entries i ↔
      ∃ k < c, ∃ h : i * c + k < entries.length, entries[i * c + k]'h = p := by
  constructor
  · intro hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, hget⟩
    have hlen := cacheLine_length c entries i
    refine ⟨k, by omega, by omega, ?_⟩
    rw [← hget, cacheLine_getElem]
  · rintro ⟨k, hkc, hlt, rfl⟩
    have hk : k < (cacheLine c entries i).length := by
      rw [cacheLine_length]
      omega
    rw [← cacheLine_getElem c entries i k hk]
    exact List.getElem_mem hk

/-- Concatenating the first `k` cache lines yields `entries.take (k * c)`. -/
theorem flatMap_cacheLine_range_eq_take {α : Type u} {β : Type v} (c : ℕ)
    (entries : List (α × β)) (k : ℕ) :
    (List.range k).flatMap (cacheLine c entries) = entries.take (k * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, cacheLine,
      Nat.add_one_mul, List.take_add]

/-- The `lineCount c entries.length` contiguous cache lines partition `entries` in exact order. -/
theorem flatMap_cacheLine_range {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) :
    (List.range (lineCount c entries.length)).flatMap (cacheLine c entries) = entries := by
  rw [flatMap_cacheLine_range_eq_take, List.take_of_length_le (le_lineCount_mul hc)]

/-- Strictly increasing trend across cache lines (`main.tex:53-54, 110-112`): for `i < j`,
every key in cache line `i` is strictly less than every key in cache line `j`. -/
theorem cacheLines_strictly_increasing {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    {entries : List (α × β)} (h : entries.IsSortedAssoc) {i j : ℕ} (hij : i < j)
    {p q : α × β} (hp : p ∈ cacheLine c entries i) (hq : q ∈ cacheLine c entries j) :
    p.1 < q.1 := by
  rw [mem_cacheLine_iff] at hp hq
  rcases hp with ⟨k₁, hk₁, hlt₁, rfl⟩
  rcases hq with ⟨k₂, hk₂, hlt₂, rfl⟩
  have hidx : i * c + k₁ < j * c + k₂ := by
    have hmul : (i + 1) * c ≤ j * c := Nat.mul_le_mul_right c hij
    have hexp : (i + 1) * c = i * c + c := Nat.add_one_mul i c
    omega
  exact List.pairwise_iff_getElem.1 h.pairwise (i * c + k₁) (j * c + k₂) hlt₁ hlt₂ hidx

/-! ### Minimum-Key and Maximum-Key Sentinel Arrays -/

/-- The Sentinel Array of a sorted B+-tree node (`main.tex:56-57, 160, 165`), containing the
minimum (first) key of each non-empty cache line. -/
@[expose] def sentinelArray {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) : List α :=
  (List.range (lineCount c entries.length)).filterMap fun i ↦
    (cacheLine c entries i).head?.map Prod.fst

/-- The dual maximum-key Sentinel Array (`main.tex:111`), containing the maximum (last) key of each
non-empty cache line. -/
@[expose] def maxSentinelArray {α : Type u} {β : Type v} (c : ℕ) (entries : List (α × β)) :
    List α :=
  (List.range (lineCount c entries.length)).filterMap fun i ↦
    (cacheLine c entries i).getLast?.map Prod.fst

/-- The Sentinel Array of an empty node is empty. -/
@[simp] theorem sentinelArray_nil {α : Type u} {β : Type v} (c : ℕ) :
    sentinelArray c ([] : List (α × β)) = [] := by
  simp [sentinelArray]

/-- The maximum-key Sentinel Array of an empty node is empty. -/
@[simp] theorem maxSentinelArray_nil {α : Type u} {β : Type v} (c : ℕ) :
    maxSentinelArray c ([] : List (α × β)) = [] := by
  simp [maxSentinelArray]

private theorem filterMap_range_eq_ofFn {γ : Type*} :
    ∀ {m : ℕ} (g : ℕ → Option γ) (f : Fin m → γ),
      (∀ i : Fin m, g i.1 = some (f i)) →
      (List.range m).filterMap g = List.ofFn f
  | 0, _, _, _ => by simp
  | m + 1, g, f, h => by
    rw [List.range_succ_eq_map, List.filterMap_cons, h ⟨0, Nat.zero_lt_succ m⟩,
      List.filterMap_map, List.ofFn_succ]
    simp only [Function.comp_def]
    exact congrArg (f 0 :: ·)
      (filterMap_range_eq_ofFn (fun i ↦ g (i + 1)) (fun i ↦ f i.succ) (fun i ↦ h i.succ))

/-- Exact indexed representation of `sentinelArray`: for `c > 0`, sentinel `i` is
`entries[i * c].1`. -/
theorem sentinelArray_eq_ofFn {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) :
    sentinelArray c entries =
      List.ofFn fun i : Fin (lineCount c entries.length) ↦
        (entries[i.1 * c]'((lt_lineCount_iff hc).1 i.2)).1 := by
  unfold sentinelArray
  refine filterMap_range_eq_ofFn _ _ fun i ↦ ?_
  have hi : i.1 * c < entries.length := (lt_lineCount_iff hc).1 i.2
  have hlen : 0 < (cacheLine c entries i.1).length := by
    rw [cacheLine_length]
    omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.map_some, cacheLine_getElem]
  simp

/-- For `c > 0`, the Sentinel Array has exactly one sentinel per cache line:
`(sentinelArray c entries).length = lineCount c entries.length`. -/
theorem sentinelArray_length {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) :
    (sentinelArray c entries).length = lineCount c entries.length := by
  rw [sentinelArray_eq_ofFn hc, List.length_ofFn]

/-- For `c > 0`, the `i`-th entry of `sentinelArray c entries` is `entries[i * c].1`. -/
theorem sentinelArray_getElem {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) {i : ℕ} (hi : i < (sentinelArray c entries).length) :
    (sentinelArray c entries)[i] =
      (entries[i * c]'((lt_lineCount_iff hc).1 (by rwa [sentinelArray_length hc] at hi))).1 := by
  have hi' : i < lineCount c entries.length := by rwa [sentinelArray_length hc] at hi
  simp [sentinelArray_eq_ofFn hc]

/-- Minimum-key property of the Sentinel Array (`main.tex:160, 165`): for a sorted node and `c > 0`,
each sentinel is an element of its cache line and is `≤` every key in that cache line. -/
theorem sentinelArray_isMin_of_cacheLine {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) {entries : List (α × β)} (h : entries.IsSortedAssoc) {i : ℕ}
    (hi : i < (sentinelArray c entries).length) :
    (sentinelArray c entries)[i] ∈ (cacheLine c entries i).map Prod.fst ∧
      ∀ p ∈ cacheLine c entries i, (sentinelArray c entries)[i] ≤ p.1 := by
  have hi' : i < lineCount c entries.length := by rwa [sentinelArray_length hc] at hi
  have hlt : i * c < entries.length := (lt_lineCount_iff hc).1 hi'
  rw [sentinelArray_getElem hc entries hi]
  constructor
  · refine List.mem_map.2 ⟨entries[i * c]'hlt, ?_, rfl⟩
    rw [mem_cacheLine_iff]
    exact ⟨0, hc, by simpa using hlt, by simp⟩
  · intro p hp
    rw [mem_cacheLine_iff] at hp
    rcases hp with ⟨k, _, hltp, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · exact le_of_lt (List.pairwise_iff_getElem.1 h.pairwise (i * c) (i * c + k) hlt hltp
        (by omega))

/-- Exact indexed representation of `maxSentinelArray`: for `c > 0`, the `i`-th maximum sentinel is
the last key of cache line `i`. -/
theorem maxSentinelArray_eq_ofFn {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) :
    maxSentinelArray c entries =
      List.ofFn fun i : Fin (lineCount c entries.length) ↦
        (entries[min ((i.1 + 1) * c) entries.length - 1]'(by
          have := (lt_lineCount_iff hc).1 i.2
          have _hmul : (i.1 + 1) * c = i.1 * c + c := Nat.add_one_mul i.1 c
          omega)).1 := by
  unfold maxSentinelArray
  refine filterMap_range_eq_ofFn _ _ fun i ↦ ?_
  have hi : i.1 * c < entries.length := (lt_lineCount_iff hc).1 i.2
  have hne : cacheLine c entries i.1 ≠ [] := (cacheLine_ne_nil_iff hc entries i.1).2 i.2
  rw [List.getLast?_eq_some_getLast hne, Option.map_some, List.getLast_eq_getElem,
    cacheLine_getElem]
  have hlen : (cacheLine c entries i.1).length = min c (entries.length - i.1 * c) :=
    cacheLine_length c entries i.1
  have hmul : (i.1 + 1) * c = i.1 * c + c := Nat.add_one_mul i.1 c
  have hidx :
      i.1 * c + ((cacheLine c entries i.1).length - 1) =
        min ((i.1 + 1) * c) entries.length - 1 := by
    rw [hlen, hmul]
    omega
  simp [hidx]

/-- For `c > 0`, `(maxSentinelArray c entries).length = lineCount c entries.length`. -/
theorem maxSentinelArray_length {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) :
    (maxSentinelArray c entries).length = lineCount c entries.length := by
  rw [maxSentinelArray_eq_ofFn hc, List.length_ofFn]

/-- For `c > 0`, the `i`-th entry of `maxSentinelArray c entries` is the last key of cache line `i`.
-/
theorem maxSentinelArray_getElem {α : Type u} {β : Type v} {c : ℕ} (hc : 0 < c)
    (entries : List (α × β)) {i : ℕ} (hi : i < (maxSentinelArray c entries).length) :
    (maxSentinelArray c entries)[i] =
      (entries[min ((i + 1) * c) entries.length - 1]'(by
        have hi' : i < lineCount c entries.length := by rwa [maxSentinelArray_length hc] at hi
        have := (lt_lineCount_iff hc).1 hi'
        have _hmul : (i + 1) * c = i * c + c := Nat.add_one_mul i c
        omega)).1 := by
  have hi' : i < lineCount c entries.length := by rwa [maxSentinelArray_length hc] at hi
  simp [maxSentinelArray_eq_ofFn hc]

/-- Maximum-key property of `maxSentinelArray` (`main.tex:111`): each maximum sentinel belongs to
its cache line and is `≥` every key in that cache line. -/
theorem maxSentinelArray_isMax_of_cacheLine {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) {entries : List (α × β)} (h : entries.IsSortedAssoc) {i : ℕ}
    (hi : i < (maxSentinelArray c entries).length) :
    (maxSentinelArray c entries)[i] ∈ (cacheLine c entries i).map Prod.fst ∧
      ∀ p ∈ cacheLine c entries i, p.1 ≤ (maxSentinelArray c entries)[i] := by
  have hi' : i < lineCount c entries.length := by rwa [maxSentinelArray_length hc] at hi
  have hlt : i * c < entries.length := (lt_lineCount_iff hc).1 hi'
  have hmul : (i + 1) * c = i * c + c := Nat.add_one_mul i c
  have hlast : min ((i + 1) * c) entries.length - 1 < entries.length := by omega
  rw [maxSentinelArray_getElem hc entries hi]
  constructor
  · refine List.mem_map.2 ⟨entries[min ((i + 1) * c) entries.length - 1]'hlast, ?_, rfl⟩
    rw [mem_cacheLine_iff]
    refine ⟨min ((i + 1) * c) entries.length - 1 - i * c, by omega, by omega, ?_⟩
    congr 1
    omega
  · intro p hp
    rw [mem_cacheLine_iff] at hp
    rcases hp with ⟨k, hkc, hltp, rfl⟩
    have hidxle : i * c + k ≤ min ((i + 1) * c) entries.length - 1 := by omega
    rcases eq_or_lt_of_le hidxle with heq | hidxlt
    · simp [heq]
    · exact le_of_lt (List.pairwise_iff_getElem.1 h.pairwise _ _ hltp hlast hidxlt)

/-- The minimum-key Sentinel Array is strictly monotonically increasing (`main.tex:53-54, 110-112`).
-/
theorem sentinelArray_pairwise_lt {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) :
    (sentinelArray c entries).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [sentinelArray_getElem hc entries hi, sentinelArray_getElem hc entries hj]
  have hi' : i < lineCount c entries.length := by rwa [sentinelArray_length hc] at hi
  have hj' : j < lineCount c entries.length := by rwa [sentinelArray_length hc] at hj
  have hlti : i * c < entries.length := (lt_lineCount_iff hc).1 hi'
  have hltj : j * c < entries.length := (lt_lineCount_iff hc).1 hj'
  exact List.pairwise_iff_getElem.1 h.pairwise (i * c) (j * c) hlti hltj
    (Nat.mul_lt_mul_of_pos_right hij hc)

/-- The maximum-key Sentinel Array is strictly monotonically increasing (`main.tex:111`). -/
theorem maxSentinelArray_pairwise_lt {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) :
    (maxSentinelArray c entries).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [maxSentinelArray_getElem hc entries hi, maxSentinelArray_getElem hc entries hj]
  have hi' : i < lineCount c entries.length := by rwa [maxSentinelArray_length hc] at hi
  have hj' : j < lineCount c entries.length := by rwa [maxSentinelArray_length hc] at hj
  have hlti : i * c < entries.length := (lt_lineCount_iff hc).1 hi'
  have hltj : j * c < entries.length := (lt_lineCount_iff hc).1 hj'
  have hmuli : (i + 1) * c = i * c + c := Nat.add_one_mul i c
  have hmulj : (j + 1) * c = j * c + c := Nat.add_one_mul j c
  have hstep : (i + 1) * c ≤ j * c := Nat.mul_le_mul_right c hij
  have hidx : min ((i + 1) * c) entries.length - 1 < min ((j + 1) * c) entries.length - 1 := by
    omega
  exact List.pairwise_iff_getElem.1 h.pairwise _ _ (by omega) (by omega) hidx

/-- Every key in cache line `i` is bracketed between its minimum and maximum sentinels
(`main.tex:110-112`). -/
theorem cacheLine_key_bounds {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) {i : ℕ}
    (hi : i < lineCount c entries.length) {p : α × β} (hp : p ∈ cacheLine c entries i) :
    (sentinelArray c entries)[i]'(by rwa [sentinelArray_length hc]) ≤ p.1 ∧
      p.1 ≤ (maxSentinelArray c entries)[i]'(by rwa [maxSentinelArray_length hc]) :=
  ⟨(sentinelArray_isMin_of_cacheLine hc h (by rwa [sentinelArray_length hc])).2 p hp,
   (maxSentinelArray_isMax_of_cacheLine hc h (by rwa [maxSentinelArray_length hc])).2 p hp⟩

/-- Successive cache-line key ranges are strictly separated: the maximum key of cache line `i` is
strictly smaller than the minimum key of cache line `i + 1` (`main.tex:110-112`). -/
theorem maxSentinel_lt_next_sentinel {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ} (hc : 0 < c)
    {entries : List (α × β)} (h : entries.IsSortedAssoc) {i : ℕ}
    (hi : i + 1 < lineCount c entries.length) :
    (maxSentinelArray c entries)[i]'(by rw [maxSentinelArray_length hc]; omega) <
      (sentinelArray c entries)[i + 1]'(by rwa [sentinelArray_length hc]) := by
  have hi₀ : i < (maxSentinelArray c entries).length := by
    rw [maxSentinelArray_length hc]; omega
  have hi₁ : i + 1 < (sentinelArray c entries).length := by
    rwa [sentinelArray_length hc]
  rcases List.mem_map.1 (maxSentinelArray_isMax_of_cacheLine hc h hi₀).1 with ⟨p, hp, hpeq⟩
  rcases List.mem_map.1 (sentinelArray_isMin_of_cacheLine hc h hi₁).1 with ⟨q, hq, hqeq⟩
  rw [← hpeq, ← hqeq]
  exact cacheLines_strictly_increasing h (Nat.lt_succ_self i) hp hq

/-- Modifying values without changing keys leaves the Sentinel Array completely unchanged
(`main.tex:356`). -/
theorem sentinelArray_map_values {α : Type u} {β : Type v} {γ : Type*} (c : ℕ)
    (entries : List (α × β)) (f : α × β → γ) :
    sentinelArray c (entries.map fun p ↦ (p.1, f p)) = sentinelArray c entries := by
  unfold sentinelArray cacheLine
  simp only [List.length_map, ← List.map_drop, ← List.map_take, List.head?_map, Option.map_map]
  rfl

end Papers.arxiv_2106_00323
