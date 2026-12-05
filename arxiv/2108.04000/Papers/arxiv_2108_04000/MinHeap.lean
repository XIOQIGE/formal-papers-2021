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

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log

/-!
# Array-Backed Binary Minimum Heap and Bounded Top-`k` Selection

Formalizes an array-backed (list-backed) binary minimum heap parameterized by a key map
`key : β → γ`, together with bounded size-`k` streaming top-`k` extraction, logarithmic depth
and cost bounds, two-stage partition-merge correctness, and the heap-memory erratum witness
from Chen and Mao (`arXiv:2108.04000`, Sections 3.3.1, 3.3.2, 3.4, and 4.1).

## Main declarations

* `Papers.arxiv_2108_04000.listSwap`: index swap on `List β` preserving length and permutation
  equivalence.
* `Papers.arxiv_2108_04000.IsMinHeapBy`, `Papers.arxiv_2108_04000.IsMinHeap`,
  `Papers.arxiv_2108_04000.isMinHeapBy_root_le`: array-indexed binary min-heap predicate and
  root-minimum property.
* `Papers.arxiv_2108_04000.siftUpBy`, `Papers.arxiv_2108_04000.siftDownBy`: executable sift-up and
  sift-down returning both the updated heap and exact comparison/swap step count, with restoration
  and $O(\log n)$ depth bounds.
* `Papers.arxiv_2108_04000.heapPushBy`, `Papers.arxiv_2108_04000.heapReplaceRootBy`,
  `Papers.arxiv_2108_04000.heapPopMinBy`, `Papers.arxiv_2108_04000.heapExtractAscBy`,
  `Papers.arxiv_2108_04000.heapExtractDescBy`, `Papers.arxiv_2108_04000.heapBuildBy`:
  heap operations preserving `IsMinHeapBy` and `List.Perm`, sorted ascending/descending
  extraction, and $O(n \log n)$ extraction cost bound.
* `Papers.arxiv_2108_04000.topKStep`, `Papers.arxiv_2108_04000.topKHeapRun`,
  `Papers.arxiv_2108_04000.IsTopKPairs`, `Papers.arxiv_2108_04000.topKHeapRun_correct`,
  `Papers.arxiv_2108_04000.topKHeapRun_one_eq_max`, `Papers.arxiv_2108_04000.topKHeapRun_cost_le`,
  `Papers.arxiv_2108_04000.topKExtractSorted`,
  `Papers.arxiv_2108_04000.isTopKPairs_partition_merge`: bounded size-`k` streaming top-`k`
  correctness, $O(n \log k)$ step bound, $k = 1$ maximum specialization, and partition-merge
  preservation.
* `Papers.arxiv_2108_04000.heapNodeMinBytes`, `Papers.arxiv_2108_04000.heapNodeAlignedBytes`,
  `Papers.arxiv_2108_04000.heapBytes_gt_printed_of_two_le`: lower-bound witness against the
  `(k + 8)`-byte heap-size formula.

## Source correspondence

* `ess.tex` Section 3.3.1 (Algorithm 1, lines 187–189, 209):
  `k = 1` maximum scan and size-`k` binary minimum heap for top-`k` IP-count extraction.
* `ess.tex` Section 3.3.2 (Algorithm 2, lines 235–242):
  bounded size-`k` heap updates across partitioned subsets.
* `ess.tex` Section 3.4 (line 245): $O(k \log k)$ heap
  construction/extraction bound and `(k + 8)`-byte heap-size witness.
* `ess.tex` Section 4.1 (line 339): two-stage partition-merge
  top-`k` correctness (`isTopKPairs_partition_merge`).
-/

@[expose] public section

namespace Papers.arxiv_2108_04000

section ListSwap

/-- Swap elements at indices `i` and `j` in a list `l`; leaves `l` unchanged if either index is
out of bounds. -/
def listSwap {β : Type*} (l : List β) (i j : ℕ) : List β :=
  l.swap i j

/-- Definitional unfolding of `listSwap` in terms of `List.swap`. -/
theorem listSwap_def {β : Type*} (l : List β) (i j : ℕ) :
    listSwap l i j = l.swap i j := rfl

@[simp]
theorem listSwap_length {β : Type*} (l : List β) (i j : ℕ) :
    (listSwap l i j).length = l.length :=
  List.length_swap

/-- Swapping two indices yields a permutation of the original list. -/
theorem listSwap_perm {β : Type*} (l : List β) (i j : ℕ) :
    (listSwap l i j).Perm l :=
  List.swap_perm l i j

/-- Element at index `i` after `listSwap l i j` equals `l[j]` when both indices are in bounds. -/
theorem listSwap_getElem_left {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    (listSwap l i j)[i]'(by simpa using hi) = l[j] := by
  simp [listSwap, hj]

/-- Element at index `j` after `listSwap l i j` equals `l[i]` when both indices are in bounds. -/
theorem listSwap_getElem_right {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    (listSwap l i j)[j]'(by simpa using hj) = l[i] := by
  simp [listSwap, hi]

/-- Elements at indices `k ∉ {i, j}` are unchanged by `listSwap l i j`. -/
theorem listSwap_getElem_of_ne {β : Type*} {l : List β} {i j k : ℕ}
    (hk : k < l.length) (hik : k ≠ i) (hjk : k ≠ j) :
    (listSwap l i j)[k]'(by simpa using hk) = l[k] := by
  simp [listSwap, List.getElem_swap_of_ne hik hjk]

end ListSwap

section PrivateHelpers

private lemma log2_two_mul {n : ℕ} (hn : n ≠ 0) : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
  have h2 : 2 ≤ 2 * n := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [Nat.log_of_one_lt_of_le (by omega) h2, hdiv]

private lemma log2_two_mul_add_one {n : ℕ} (hn : n ≠ 0) :
    Nat.log 2 (2 * n + 1) = Nat.log 2 n + 1 := by
  have h2 : 2 ≤ 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [Nat.log_of_one_lt_of_le (by omega) h2, hdiv]

private lemma log2_succ_parent {idx : ℕ} (hidx : 0 < idx) :
    Nat.log 2 ((idx - 1) / 2 + 1) + 1 = Nat.log 2 (idx + 1) := by
  have h2 : 2 ≤ idx + 1 := by omega
  have hdiv : (idx - 1) / 2 + 1 = (idx + 1) / 2 := by omega
  rw [hdiv, Nat.log_of_one_lt_of_le (by omega) h2]

private lemma one_le_log2_succ_of_pos {idx : ℕ} (hidx : 0 < idx) :
    1 ≤ Nat.log 2 (idx + 1) :=
  Nat.log_pos (by omega) (by omega)

private lemma log2_child_eq {idx child : ℕ}
    (hc : child = 2 * idx + 1 ∨ child = 2 * idx + 2) :
    Nat.log 2 (child + 1) = Nat.log 2 (idx + 1) + 1 := by
  rcases hc with rfl | rfl
  · have hmul : 2 * idx + 1 + 1 = 2 * (idx + 1) := by omega
    rw [hmul, log2_two_mul (by omega)]
  · have hmul : 2 * idx + 2 + 1 = 2 * (idx + 1) + 1 := by omega
    rw [hmul, log2_two_mul_add_one (by omega)]

private lemma nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub List.mem_cons_self
    have hsub' : t ⊆ l₂.erase a := fun x hx ↦
      (List.mem_erase_of_ne (fun hxa ↦ by subst hxa; exact hnd.1 hx)).mpr
        (hsub (List.mem_cons_of_mem a hx))
    have hlen := ih hnd.2 hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

private lemma subset_of_nodup_subset_of_length_ge {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) (hlen : l₂.length ≤ l₁.length) :
    l₂ ⊆ l₁ := by
  classical
  intro x hx; by_contra hnx
  have hsub' : l₁ ⊆ l₂.erase x := fun y hy ↦
    (List.mem_erase_of_ne (fun hyx ↦ by subst hyx; exact hnx hy)).mpr (hsub hy)
  have hle := nodup_length_le_of_subset hnd hsub'
  have herase : (l₂.erase x).length + 1 = l₂.length := by
    rw [List.length_erase_of_mem hx]
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx
    omega
  omega

private lemma unique_fst_of_nodup {α : Type*} {l : List (α × ℕ)}
    (hnd : (l.map Prod.fst).Nodup) {a b : α × ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (heq : a.1 = b.1) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.mem_cons] at ha hb
    rcases ha with rfl | haxs <;> rcases hb with rfl | hbxs
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hbxs) hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem haxs) hnd.1
    · exact ih hnd.2 haxs hbxs

private lemma mem_le_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · simp
    · exact le_trans (ih ht) (by simp)

end PrivateHelpers

section MinHeapPredicate

/-- Array-backed binary min-heap property with respect to a key function `key : β → γ`:
every node at index `i` has key at most the keys of its left child `2 * i + 1` and right child
`2 * i + 2`, whenever those indices are within bounds. -/
def IsMinHeapBy {β γ : Type*} [LE γ] (key : β → γ) (h : List β) : Prop :=
  ∀ i : ℕ, (hi : i < h.length) →
    (∀ h1 : 2 * i + 1 < h.length, key h[i] ≤ key h[2 * i + 1]) ∧
    (∀ h2 : 2 * i + 2 < h.length, key h[i] ≤ key h[2 * i + 2])

/-- Specialization of `IsMinHeapBy` to key-count pairs `(α × ℕ)` ordered by count `Prod.snd`. -/
def IsMinHeap {α : Type*} (h : List (α × ℕ)) : Prop :=
  IsMinHeapBy Prod.snd h

/-- Unfolding characterization of `IsMinHeap` in terms of `IsMinHeapBy Prod.snd`. -/
theorem isMinHeap_def {α : Type*} (h : List (α × ℕ)) :
    IsMinHeap h ↔ IsMinHeapBy Prod.snd h := Iff.rfl

@[simp]
theorem isMinHeapBy_nil {β γ : Type*} [LE γ] (key : β → γ) : IsMinHeapBy key [] :=
  fun _ hi ↦ absurd hi (by simp)

@[simp]
theorem isMinHeapBy_singleton {β γ : Type*} [LE γ] (key : β → γ) (x : β) :
    IsMinHeapBy key [x] := by
  intro i hi; rw [List.length_singleton] at hi
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;> rw [List.length_singleton] at * <;> omega

/-- Every index in a nonempty binary min-heap has key at least the root key. -/
theorem isMinHeapBy_root_le_getElem {β γ : Type*} [Preorder γ] {key : β → γ}
    {h : List β} (hh : IsMinHeapBy key h) (hpos : 0 < h.length) :
    ∀ i : ℕ, (hi : i < h.length) → key (h[0]'hpos) ≤ key (h[i]'hi) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · let p := (i - 1) / 2
      have hp_lt_i : p < i := by omega
      have hp_lt : p < h.length := lt_trans hp_lt_i hi
      have hroot_le_p := ih p hp_lt_i hp_lt
      rcases (by omega : i = 2 * p + 1 ∨ i = 2 * p + 2) with h1 | h2
      · exact le_trans hroot_le_p (by simpa [h1] using (hh p hp_lt).1 (by omega))
      · exact le_trans hroot_le_p (by simpa [h2] using (hh p hp_lt).2 (by omega))

/-- In a nonempty binary min-heap over a preorder, the root key is at most the key of every
element in the heap. -/
theorem isMinHeapBy_root_le {β γ : Type*} [Preorder γ] {key : β → γ}
    {h : List β} (hh : IsMinHeapBy key h) (hne : h ≠ []) :
    ∀ x ∈ h, key (h[0]'(List.length_pos_iff.mpr hne)) ≤ key x := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact isMinHeapBy_root_le_getElem hh (List.length_pos_iff.mpr hne) i hi

end MinHeapPredicate

section SiftOperations

/-- Sift the element at index `idx` upward in `h` until the min-heap invariant holds with respect
to `key`, returning `(updatedHeap, stepCount)`. -/
def siftUpBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) : List β × ℕ :=
  if hpos : 0 < idx then
    if hlen : idx < h.length then
      let parent := (idx - 1) / 2
      have hp : parent < h.length := by omega
      if key h[idx] < key h[parent] then
        let res := siftUpBy key (listSwap h parent idx) parent
        (res.1, res.2 + 1)
      else
        (h, 1)
    else
      (h, 0)
  else
    (h, 0)
termination_by idx
decreasing_by omega

private def IsMinHeapExceptUp {β γ : Type*} [LE γ] (key : β → γ)
    (h : List β) (idx : ℕ) : Prop :=
  (∀ i : ℕ, (hi : i < h.length) →
    (∀ h1 : 2 * i + 1 < h.length, 2 * i + 1 ≠ idx → key h[i] ≤ key h[2 * i + 1]) ∧
    (∀ h2 : 2 * i + 2 < h.length, 2 * i + 2 ≠ idx → key h[i] ≤ key h[2 * i + 2])) ∧
  (0 < idx → idx < h.length →
    (∀ h1 : 2 * idx + 1 < h.length, key h[(idx - 1) / 2] ≤ key h[2 * idx + 1]) ∧
    (∀ h2 : 2 * idx + 2 < h.length, key h[(idx - 1) / 2] ≤ key h[2 * idx + 2]))

private lemma isMinHeapBy_of_isMinHeapExceptUp_zero {β γ : Type*} [LE γ] (key : β → γ)
    {h : List β} (hex : IsMinHeapExceptUp key h 0) :
    IsMinHeapBy key h := by
  intro i hi
  exact ⟨fun h1 ↦ (hex.1 i hi).1 h1 (by omega), fun h2 ↦ (hex.1 i hi).2 h2 (by omega)⟩

private lemma isMinHeapBy_of_isMinHeapExceptUp_ge {β γ : Type*} [LE γ] (key : β → γ)
    {h : List β} {idx : ℕ} (hge : h.length ≤ idx) (hex : IsMinHeapExceptUp key h idx) :
    IsMinHeapBy key h := by
  intro i hi
  exact ⟨fun h1 ↦ (hex.1 i hi).1 h1 (by omega), fun h2 ↦ (hex.1 i hi).2 h2 (by omega)⟩

private lemma isMinHeapBy_of_isMinHeapExceptUp_stop {β γ : Type*} [LinearOrder γ]
    (key : β → γ) {h : List β} {idx : ℕ} (hpos : 0 < idx) (hlen : idx < h.length)
    (hle : key h[(idx - 1) / 2] ≤ key h[idx]) (hex : IsMinHeapExceptUp key h idx) :
    IsMinHeapBy key h := by
  intro i hi
  constructor
  · intro h1
    by_cases heq : 2 * i + 1 = idx
    · have hip : i = (idx - 1) / 2 := by omega
      subst hip
      simpa [heq] using hle
    · exact (hex.1 i hi).1 h1 heq
  · intro h2
    by_cases heq : 2 * i + 2 = idx
    · have hip : i = (idx - 1) / 2 := by omega
      subst hip
      simpa [heq] using hle
    · exact (hex.1 i hi).2 h2 heq

private lemma isMinHeapExceptUp_swap {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} {idx : ℕ} (hpos : 0 < idx) (hlen : idx < h.length)
    (hlt : key h[idx] < key h[(idx - 1) / 2]) (hex : IsMinHeapExceptUp key h idx) :
    IsMinHeapExceptUp key (listSwap h ((idx - 1) / 2) idx) ((idx - 1) / 2) := by
  set p := (idx - 1) / 2
  have hp_lt_idx : p < idx := by omega
  have hp_len : p < h.length := lt_trans hp_lt_idx hlen
  set h' := listSwap h p idx
  have hlen' : h'.length = h.length := listSwap_length h p idx
  have hget_p : key (h'[p]'(by omega)) = key h[idx] := by
    simp [h', listSwap_getElem_left hp_len hlen]
  have hget_idx : key (h'[idx]'(by omega)) = key h[p] := by
    simp [h', listSwap_getElem_right hp_len hlen]
  have hget_ne : ∀ k (hk : k < h.length), k ≠ p → k ≠ idx →
      key (h'[k]'(by omega)) = key h[k] := by
    intro k hk hkp hki
    simp [h', listSwap_getElem_of_ne hk hkp hki]
  have check_edge : ∀ i (hi : i < h'.length) c (hc : c < h'.length),
      (c = 2 * i + 1 ∨ c = 2 * i + 2) → c ≠ p → key h'[i] ≤ key h'[c] := by
    intro i hi c hc hrel hc_ne_p
    have hi0 : i < h.length := hlen' ▸ hi
    have hc0 : c < h.length := hlen' ▸ hc
    have hi_lt_c : i < c := by omega
    by_cases hip : i = p
    · simp only [hip, hget_p]
      by_cases hci : c = idx
      · simp only [hci, hget_idx]; exact le_of_lt hlt
      · rw [hget_ne c hc0 (by omega) hci]
        rcases hrel with h1 | h2
        · exact le_trans (le_of_lt hlt)
            (by simpa [hip, h1] using (hex.1 p hp_len).1 (by omega) (by omega))
        · exact le_trans (le_of_lt hlt)
            (by simpa [hip, h2] using (hex.1 p hp_len).2 (by omega) (by omega))
    · by_cases hii : i = idx
      · simp only [hii, hget_idx]
        rw [hget_ne c hc0 (by omega) (by omega)]
        rcases hrel with h1 | h2
        · exact by simpa [hii, h1] using (hex.2 hpos hlen).1 (by omega)
        · exact by simpa [hii, h2] using (hex.2 hpos hlen).2 (by omega)
      · rw [hget_ne i hi0 hip hii, hget_ne c hc0 hc_ne_p (by intro hci; exact hip (by omega))]
        rcases hrel with h1 | h2
        · exact by simpa [h1] using (hex.1 i hi0).1 (by omega) (by omega)
        · exact by simpa [h2] using (hex.1 i hi0).2 (by omega) (by omega)
  constructor
  · intro i hi
    exact ⟨fun h1 hne ↦ check_edge i hi (2 * i + 1) h1 (Or.inl rfl) hne,
      fun h2 hne ↦ check_edge i hi (2 * i + 2) h2 (Or.inr rfl) hne⟩
  · intro hp_pos hp_len'
    have hp_len0 : p < h.length := hlen' ▸ hp_len'
    set gp := (p - 1) / 2
    have hgp_len : gp < h.length := lt_trans (by omega) hp_len0
    have hgp_p : key h[gp] ≤ key h[p] := by
      rcases (by omega : p = 2 * gp + 1 ∨ p = 2 * gp + 2) with h1 | h2
      · simpa [← h1] using (hex.1 gp hgp_len).1 (h1 ▸ hp_len0) (by omega)
      · simpa [← h2] using (hex.1 gp hgp_len).2 (h2 ▸ hp_len0) (by omega)
    have hget_gp : key (h'[gp]'(by omega)) = key h[gp] :=
      hget_ne gp hgp_len (by omega) (by omega)
    have hchild_p : ∀ c (hc : c < h'.length), (c = 2 * p + 1 ∨ c = 2 * p + 2) →
        key (h'[gp]'(by omega)) ≤ key (h'[c]'hc) := by
      intro c hc hrel
      have hc0 : c < h.length := hlen' ▸ hc
      rw [hget_gp]
      by_cases hci : c = idx
      · simpa [hci, hget_idx] using hgp_p
      · rw [hget_ne c hc0 (by omega) hci]
        rcases hrel with h1 | h2
        · exact le_trans hgp_p (by simpa [h1] using (hex.1 p hp_len0).1 (by omega) (by omega))
        · exact le_trans hgp_p (by simpa [h2] using (hex.1 p hp_len0).2 (by omega) (by omega))
    exact ⟨fun h1 ↦ hchild_p (2 * p + 1) h1 (Or.inl rfl),
      fun h2 ↦ hchild_p (2 * p + 2) h2 (Or.inr rfl)⟩

private lemma siftUpBy_spec {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftUpBy key h idx).1.length = h.length ∧
    (siftUpBy key h idx).1.Perm h ∧
    (siftUpBy key h idx).2 ≤ Nat.log 2 (idx + 1) ∧
    (idx < h.length → (siftUpBy key h idx).2 ≤ Nat.log 2 h.length) ∧
    (IsMinHeapExceptUp key h idx → IsMinHeapBy key (siftUpBy key h idx).1) := by
  induction idx using Nat.strong_induction_on generalizing h with
  | ind idx ih =>
    rw [siftUpBy.eq_1]
    by_cases hpos : 0 < idx
    · rw [dite_eq_left hpos]
      by_cases hlen : idx < h.length
      · rw [dite_eq_left hlen]
        dsimp only
        have hmono : Nat.log 2 (idx + 1) ≤ Nat.log 2 h.length :=
          @Nat.log_mono_right 2 _ _ (by omega)
        by_cases hlt : key h[idx] < key h[(idx - 1) / 2]
        · rw [ite_eq_left hlt]
          have hp : (idx - 1) / 2 < idx := by omega
          have ihp := ih ((idx - 1) / 2) hp (listSwap h ((idx - 1) / 2) idx)
          have hlogp : Nat.log 2 ((idx - 1) / 2 + 1) + 1 = Nat.log 2 (idx + 1) :=
            log2_succ_parent hpos
          dsimp only
          refine ⟨by simpa using ihp.1, ihp.2.1.trans (listSwap_perm _ _ _), ?_, ?_, ?_⟩
          · have h1 := ihp.2.2.1
            omega
          · intro _
            have h1 := ihp.2.2.1
            omega
          · exact fun hex ↦ ihp.2.2.2.2 (isMinHeapExceptUp_swap key hpos hlen hlt hex)
        · rw [ite_eq_right hlt]
          have h1 : 1 ≤ Nat.log 2 (idx + 1) := one_le_log2_succ_of_pos hpos
          exact ⟨rfl, List.Perm.refl _, h1, fun _ ↦ h1.trans hmono,
            fun hex ↦ isMinHeapBy_of_isMinHeapExceptUp_stop key hpos hlen (not_lt.mp hlt) hex⟩
      · rw [dite_eq_right hlen]
        exact ⟨rfl, List.Perm.refl _, Nat.zero_le _, fun hi ↦ absurd hi hlen,
          fun hex ↦ isMinHeapBy_of_isMinHeapExceptUp_ge key (not_lt.mp hlen) hex⟩
    · rw [dite_eq_right hpos]
      have h0 : idx = 0 := by omega
      subst h0
      exact ⟨rfl, List.Perm.refl _, Nat.zero_le _, fun _ ↦ Nat.zero_le _,
        fun hex ↦ isMinHeapBy_of_isMinHeapExceptUp_zero key hex⟩

@[simp]
theorem siftUpBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftUpBy key h idx).1.length = h.length :=
  (siftUpBy_spec key h idx).1

/-- `siftUpBy` returns a permutation of the input list. -/
theorem siftUpBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftUpBy key h idx).1.Perm h :=
  (siftUpBy_spec key h idx).2.1

/-- Number of comparison/swap steps performed by `siftUpBy` is at most `Nat.log 2 h.length + 1`. -/
theorem siftUpBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftUpBy key h idx).2 ≤ Nat.log 2 h.length + 1 := by
  rcases lt_or_ge idx h.length with hi | hi
  · exact Nat.le_trans ((siftUpBy_spec key h idx).2.2.2.1 hi) (Nat.le_succ _)
  · rw [siftUpBy.eq_1]
    by_cases hpos : 0 < idx
    · rw [dite_eq_left hpos, dite_eq_right (not_lt.mpr hi)]
      exact Nat.zero_le _
    · rw [dite_eq_right hpos]
      exact Nat.zero_le _

/-- Sifting index `h.length` upward in `h ++ [x]` restores `IsMinHeapBy` whenever `h` is a
min-heap. -/
theorem isMinHeapBy_siftUpBy_append {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hh : IsMinHeapBy key h) (x : β) :
    IsMinHeapBy key (siftUpBy key (h ++ [x]) h.length).1 := by
  refine (siftUpBy_spec key (h ++ [x]) h.length).2.2.2.2 ⟨fun i hi ↦ ?_, fun _ _ ↦ ?_⟩
  · refine ⟨fun h1 _ ↦ ?_, fun h2 _ ↦ ?_⟩
    · have h1_lt : 2 * i + 1 < h.length := by simp at h1; omega
      have hi0 : i < h.length := by omega
      rw [List.getElem_append_left hi0, List.getElem_append_left h1_lt]
      exact (hh i hi0).1 h1_lt
    · have h2_lt : 2 * i + 2 < h.length := by simp at h2; omega
      have hi0 : i < h.length := by omega
      rw [List.getElem_append_left hi0, List.getElem_append_left h2_lt]
      exact (hh i hi0).2 h2_lt
  · exact ⟨fun h1 ↦ by simp at h1; omega, fun h2 ↦ by simp at h2; omega⟩

/-- Sift the element at index `idx` downward in `h` until the min-heap invariant holds with
respect to `key`, returning `(updatedHeap, stepCount)`. -/
def siftDownBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) : List β × ℕ :=
  let left := 2 * idx + 1
  if hl : left < h.length then
    have hidx : idx < h.length := by omega
    let right := 2 * idx + 2
    if hr : right < h.length then
      let best := if key h[right] < key h[left] then right else left
      have hbest : best < h.length := by
        dsimp [best]
        split_ifs <;> assumption
      if key h[best] < key h[idx] then
        let res := siftDownBy key (listSwap h idx best) best
        (res.1, res.2 + 2)
      else
        (h, 2)
    else
      if key h[left] < key h[idx] then
        let res := siftDownBy key (listSwap h idx left) left
        (res.1, res.2 + 1)
      else
        (h, 1)
  else
    (h, 0)
termination_by h.length - idx
decreasing_by
  · simp only [listSwap_length]; dsimp [best, right, left]; split_ifs <;> omega
  · simp only [listSwap_length]; omega

private def IsMinHeapExceptDown {β γ : Type*} [LE γ] (key : β → γ)
    (h : List β) (idx : ℕ) : Prop :=
  (∀ i : ℕ, (hi : i < h.length) → i ≠ idx →
    (∀ h1 : 2 * i + 1 < h.length, key h[i] ≤ key h[2 * i + 1]) ∧
    (∀ h2 : 2 * i + 2 < h.length, key h[i] ≤ key h[2 * i + 2])) ∧
  (0 < idx → idx < h.length →
    (∀ h1 : 2 * idx + 1 < h.length, key h[(idx - 1) / 2] ≤ key h[2 * idx + 1]) ∧
    (∀ h2 : 2 * idx + 2 < h.length, key h[(idx - 1) / 2] ≤ key h[2 * idx + 2]))

private lemma isMinHeapExceptDown_swap {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} {idx best : ℕ} (hidx : idx < h.length) (hbest : best < h.length)
    (hchild : best = 2 * idx + 1 ∨ best = 2 * idx + 2)
    (hlt : key h[best] < key h[idx])
    (hmin_left : ∀ h1 : 2 * idx + 1 < h.length, key h[best] ≤ key h[2 * idx + 1])
    (hmin_right : ∀ h2 : 2 * idx + 2 < h.length, key h[best] ≤ key h[2 * idx + 2])
    (hex : IsMinHeapExceptDown key h idx) :
    IsMinHeapExceptDown key (listSwap h idx best) best := by
  set h' := listSwap h idx best
  have hlen' : h'.length = h.length := listSwap_length h idx best
  have hidx_lt_best : idx < best := by omega
  have hget_idx : key (h'[idx]'(by omega)) = key h[best] := by
    simp [h', listSwap_getElem_left hidx hbest]
  have hget_best : key (h'[best]'(by omega)) = key h[idx] := by
    simp [h', listSwap_getElem_right hidx hbest]
  have hget_ne : ∀ k (hk : k < h.length), k ≠ idx → k ≠ best →
      key (h'[k]'(by omega)) = key h[k] := by
    intro k hk hki hkb
    simp [h', listSwap_getElem_of_ne hk hki hkb]
  have check_edge : ∀ i (hi : i < h'.length) (hine : i ≠ best) c (hc : c < h'.length),
      (c = 2 * i + 1 ∨ c = 2 * i + 2) → key h'[i] ≤ key h'[c] := by
    intro i hi hine c hc hrel
    have hi0 : i < h.length := hlen' ▸ hi
    have hc0 : c < h.length := hlen' ▸ hc
    have hi_lt_c : i < c := by omega
    by_cases hii : i = idx
    · simp only [hii, hget_idx]
      by_cases hcb : c = best
      · simp only [hcb, hget_best]; exact le_of_lt hlt
      · rw [hget_ne c hc0 (by omega) hcb]
        rcases hrel with h1 | h2
        · exact by simpa [hii, h1] using hmin_left (by omega)
        · exact by simpa [hii, h2] using hmin_right (by omega)
    · rw [hget_ne i hi0 hii hine]
      have hc_ne_best : c ≠ best := fun hcb ↦ hii (by omega)
      by_cases hci : c = idx
      · have hidx_pos : 0 < idx := by omega
        have hip : i = (idx - 1) / 2 := by omega
        simp only [hci, hget_idx]
        rcases hchild with hb1 | hb2
        · exact by simpa [hip, hb1] using (hex.2 hidx_pos hidx).1 (hb1 ▸ hbest)
        · exact by simpa [hip, hb2] using (hex.2 hidx_pos hidx).2 (hb2 ▸ hbest)
      · rw [hget_ne c hc0 hci hc_ne_best]
        rcases hrel with h1 | h2
        · exact by simpa [h1] using (hex.1 i hi0 hii).1 (by omega)
        · exact by simpa [h2] using (hex.1 i hi0 hii).2 (by omega)
  refine ⟨fun i hi hine ↦ ⟨fun h1 ↦ check_edge i hi hine (2 * i + 1) h1 (Or.inl rfl),
    fun h2 ↦ check_edge i hi hine (2 * i + 2) h2 (Or.inr rfl)⟩, fun _ hbest' ↦ ?_⟩
  have hbp : (best - 1) / 2 = idx := by omega
  simp only [hbp, hget_idx]
  exact ⟨fun h1 ↦ by
    have hc0 : 2 * best + 1 < h.length := hlen' ▸ h1
    rw [hget_ne (2 * best + 1) hc0 (by omega) (by omega)]
    exact (hex.1 best hbest (by omega)).1 hc0,
    fun h2 ↦ by
    have hc0 : 2 * best + 2 < h.length := hlen' ▸ h2
    rw [hget_ne (2 * best + 2) hc0 (by omega) (by omega)]
    exact (hex.1 best hbest (by omega)).2 hc0⟩

private lemma siftDownBy_spec {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftDownBy key h idx).1.length = h.length ∧
    (siftDownBy key h idx).1.Perm h ∧
    (siftDownBy key h idx).2 ≤ 2 * (Nat.log 2 h.length - Nat.log 2 (idx + 1)) ∧
    (IsMinHeapExceptDown key h idx → IsMinHeapBy key (siftDownBy key h idx).1) := by
  have hmain : ∀ d (h : List β) (idx : ℕ), h.length - idx = d →
      (siftDownBy key h idx).1.length = h.length ∧
      (siftDownBy key h idx).1.Perm h ∧
      (siftDownBy key h idx).2 ≤ 2 * (Nat.log 2 h.length - Nat.log 2 (idx + 1)) ∧
      (IsMinHeapExceptDown key h idx → IsMinHeapBy key (siftDownBy key h idx).1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro h idx hd
      rw [siftDownBy.eq_1]
      dsimp only
      by_cases hl : 2 * idx + 1 < h.length
      · rw [dite_eq_left hl]
        have hidx : idx < h.length := by omega
        have hlogl : Nat.log 2 ((2 * idx + 1) + 1) = Nat.log 2 (idx + 1) + 1 :=
          log2_child_eq (Or.inl rfl)
        have hmonol : Nat.log 2 ((2 * idx + 1) + 1) ≤ Nat.log 2 h.length :=
          @Nat.log_mono_right 2 _ _ (by omega)
        by_cases hr : 2 * idx + 2 < h.length
        · rw [dite_eq_left hr]
          set best :=
            if key h[2 * idx + 2] < key h[2 * idx + 1] then 2 * idx + 2 else 2 * idx + 1
          have hchild : best = 2 * idx + 1 ∨ best = 2 * idx + 2 := by
            dsimp [best]; split_ifs <;> simp
          have hbest : best < h.length := by
            rcases hchild with hb | hb <;> rw [hb] <;> assumption
          have hmin_left : ∀ h1 : 2 * idx + 1 < h.length,
              key h[best] ≤ key h[2 * idx + 1] := by
            intro _; dsimp [best]; split_ifs with hrl
            · exact le_of_lt hrl
            · exact le_rfl
          have hmin_right : ∀ h2 : 2 * idx + 2 < h.length,
              key h[best] ≤ key h[2 * idx + 2] := by
            intro _; dsimp [best]; split_ifs with hrl
            · exact le_rfl
            · exact not_lt.mp hrl
          by_cases hlt : key h[best] < key h[idx]
          · rw [ite_eq_left hlt]
            have hbd : (listSwap h idx best).length - best < d := by
              rw [listSwap_length]; omega
            have ihb := ih _ hbd (listSwap h idx best) best rfl
            have hlogb : Nat.log 2 (best + 1) = Nat.log 2 (idx + 1) + 1 := log2_child_eq hchild
            have hmono : Nat.log 2 (best + 1) ≤ Nat.log 2 h.length :=
              @Nat.log_mono_right 2 _ _ (by omega)
            refine ⟨by simpa using ihb.1, ihb.2.1.trans (listSwap_perm _ _ _), ?_, ?_⟩
            · change (siftDownBy key (listSwap h idx best) best).2 + 2 ≤ _
              have h2 := ihb.2.2.1
              rw [listSwap_length] at h2
              omega
            · exact fun hex ↦ ihb.2.2.2
                (isMinHeapExceptDown_swap key hidx hbest hchild hlt hmin_left hmin_right hex)
          · rw [ite_eq_right hlt]
            dsimp only
            refine ⟨rfl, List.Perm.refl _, by omega, fun hex i hi ↦ ?_⟩
            by_cases hii : i = idx
            · subst hii
              have hidx_le_best : key h[i] ≤ key h[best] := not_lt.mp hlt
              exact ⟨fun h1 ↦ le_trans hidx_le_best (hmin_left h1),
                fun h2 ↦ le_trans hidx_le_best (hmin_right h2)⟩
            · exact hex.1 i hi hii
        · rw [dite_eq_right hr]
          by_cases hlt : key h[2 * idx + 1] < key h[idx]
          · rw [ite_eq_left hlt]
            have hmin_left : ∀ h1 : 2 * idx + 1 < h.length,
                key h[2 * idx + 1] ≤ key h[2 * idx + 1] := fun _ ↦ le_rfl
            have hmin_right : ∀ h2 : 2 * idx + 2 < h.length,
                key h[2 * idx + 1] ≤ key h[2 * idx + 2] := fun h2 ↦ absurd h2 hr
            have hld : (listSwap h idx (2 * idx + 1)).length - (2 * idx + 1) < d := by
              rw [listSwap_length]; omega
            have ihl := ih _ hld (listSwap h idx (2 * idx + 1)) (2 * idx + 1) rfl
            refine ⟨by simpa using ihl.1, ihl.2.1.trans (listSwap_perm _ _ _), ?_, ?_⟩
            · change (siftDownBy key (listSwap h idx (2 * idx + 1)) (2 * idx + 1)).2 + 1 ≤ _
              have h2 := ihl.2.2.1
              rw [listSwap_length] at h2
              omega
            · exact fun hex ↦ ihl.2.2.2
                (isMinHeapExceptDown_swap key hidx hl (Or.inl rfl) hlt hmin_left hmin_right hex)
          · rw [ite_eq_right hlt]
            dsimp only
            refine ⟨rfl, List.Perm.refl _, by omega, fun hex i hi ↦ ?_⟩
            by_cases hii : i = idx
            · subst hii; exact ⟨fun _ ↦ not_lt.mp hlt, fun h2 ↦ absurd h2 hr⟩
            · exact hex.1 i hi hii
      · rw [dite_eq_right hl]
        dsimp only
        refine ⟨rfl, List.Perm.refl _, by simp, fun hex i hi ↦ ?_⟩
        by_cases hii : i = idx
        · subst hii; exact ⟨fun h1 ↦ absurd h1 hl, fun h2 ↦ absurd h2 (by omega)⟩
        · exact hex.1 i hi hii
  exact hmain (h.length - idx) h idx rfl

@[simp]
theorem siftDownBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftDownBy key h idx).1.length = h.length :=
  (siftDownBy_spec key h idx).1

/-- `siftDownBy` returns a permutation of the input list. -/
theorem siftDownBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftDownBy key h idx).1.Perm h :=
  (siftDownBy_spec key h idx).2.1

/-- Number of comparison/swap steps performed by `siftDownBy` is at most
`2 * (Nat.log 2 h.length + 1)`. -/
theorem siftDownBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (idx : ℕ) :
    (siftDownBy key h idx).2 ≤ 2 * (Nat.log 2 h.length + 1) := by
  have hle := (siftDownBy_spec key h idx).2.2.1
  omega

/-- Sifting index `0` downward restores `IsMinHeapBy` whenever every positive index `i > 0`
already satisfies the heap inequalities. -/
theorem isMinHeapBy_siftDownBy_root {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β}
    (htail : ∀ i : ℕ, (hi : i < h.length) → 0 < i →
      (∀ h1 : 2 * i + 1 < h.length, key h[i] ≤ key h[2 * i + 1]) ∧
      (∀ h2 : 2 * i + 2 < h.length, key h[i] ≤ key h[2 * i + 2])) :
    IsMinHeapBy key (siftDownBy key h 0).1 :=
  (siftDownBy_spec key h 0).2.2.2
    ⟨fun i hi hne ↦ htail i hi (Nat.pos_of_ne_zero hne), fun h0 ↦ absurd h0 (by omega)⟩

end SiftOperations

section HeapOperations

/-- Insert `x` into min-heap `h` by appending at the end and sifting up, returning
`(updatedHeap, stepCount)`. -/
def heapPushBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) : List β × ℕ :=
  let res := siftUpBy key (h ++ [x]) h.length
  (res.1, res.2 + 1)

@[simp]
theorem heapPushBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapPushBy key h x).1.length = h.length + 1 := by
  simp [heapPushBy]

/-- Pushing `x` onto `h` yields a permutation of `x :: h`. -/
theorem heapPushBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapPushBy key h x).1.Perm (x :: h) := by
  dsimp [heapPushBy]
  exact (siftUpBy_perm key (h ++ [x]) h.length).trans (List.perm_append_singleton x h)

/-- `heapPushBy` preserves the `IsMinHeapBy` invariant. -/
theorem isMinHeapBy_heapPushBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hh : IsMinHeapBy key h) (x : β) :
    IsMinHeapBy key (heapPushBy key h x).1 :=
  isMinHeapBy_siftUpBy_append key hh x

/-- Number of steps taken by `heapPushBy` is at most `Nat.log 2 (h.length + 1) + 1`. -/
theorem heapPushBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapPushBy key h x).2 ≤ Nat.log 2 (h.length + 1) + 1 := by
  dsimp [heapPushBy]; have hlog := (siftUpBy_spec key (h ++ [x]) h.length).2.2.1; omega

/-- Replace the root of a nonempty heap `h` with `x` and restore the min-heap invariant via
`siftDownBy`, returning `(updatedHeap, stepCount)`. Returns `([], 0)` if `h = []`. -/
def heapReplaceRootBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) : List β × ℕ :=
  match h with
  | [] => ([], 0)
  | _ :: xs =>
    let res := siftDownBy key (x :: xs) 0
    (res.1, res.2 + 1)

@[simp]
theorem heapReplaceRootBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapReplaceRootBy key h x).1.length = h.length := by
  cases h <;> simp [heapReplaceRootBy]

/-- Replacing the root of `h` with `x` yields a permutation of `h.set 0 x`. -/
theorem heapReplaceRootBy_perm_set {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapReplaceRootBy key h x).1.Perm (h.set 0 x) := by
  cases h with
  | nil => simp [heapReplaceRootBy]
  | cons y xs => simpa [heapReplaceRootBy] using siftDownBy_perm key (x :: xs) 0

/-- For nonempty `h`, prepending the evicted root `h[0]` to the result of `heapReplaceRootBy`
yields a permutation of `x :: h`. -/
theorem heapReplaceRootBy_perm_cons {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hne : h ≠ []) (x : β) :
    ((h[0]'(List.length_pos_iff.mpr hne)) :: (heapReplaceRootBy key h x).1).Perm (x :: h) := by
  cases h with
  | nil => exact absurd rfl hne
  | cons y xs =>
    have hp : (heapReplaceRootBy key (y :: xs) x).1.Perm (x :: xs) := by
      simpa [heapReplaceRootBy] using siftDownBy_perm key (x :: xs) 0
    exact (hp.cons y).trans (List.Perm.swap x y xs)

/-- `heapReplaceRootBy` preserves the `IsMinHeapBy` invariant. -/
theorem isMinHeapBy_heapReplaceRootBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hh : IsMinHeapBy key h) (x : β) :
    IsMinHeapBy key (heapReplaceRootBy key h x).1 := by
  cases h with
  | nil => simp [heapReplaceRootBy]
  | cons y xs =>
    refine isMinHeapBy_siftDownBy_root key fun i hi hipos ↦ ?_
    have hi0 : i < (y :: xs).length := by simpa using hi
    have hget_i : (x :: xs)[i]'hi = (y :: xs)[i]'hi0 := by cases i <;> [omega; rfl]
    exact ⟨fun h1 ↦ by
      have h1_0 : 2 * i + 1 < (y :: xs).length := by simpa using h1
      rw [hget_i]; exact (hh i hi0).1 h1_0,
      fun h2 ↦ by
      have h2_0 : 2 * i + 2 < (y :: xs).length := by simpa using h2
      rw [hget_i]; exact (hh i hi0).2 h2_0⟩

/-- Number of steps taken by `heapReplaceRootBy` is at most `2 * Nat.log 2 h.length + 1`. -/
theorem heapReplaceRootBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) (x : β) :
    (heapReplaceRootBy key h x).2 ≤ 2 * Nat.log 2 h.length + 1 := by
  cases h with
  | nil => simp [heapReplaceRootBy]
  | cons y xs =>
    dsimp [heapReplaceRootBy]
    have hle := (siftDownBy_spec key (x :: xs) 0).2.2.1
    simp only [Nat.zero_add, Nat.log_one_right, Nat.sub_zero, List.length_cons] at hle ⊢
    omega

/-- Pop the root (minimum-key element) from `h`, returning `none` if empty or
`some (minElem, remainingHeap, stepCount)` if nonempty. -/
def heapPopMinBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) : Option (β × List β × ℕ) :=
  match h with
  | [] => none
  | [x] => some (x, [], 1)
  | x :: y :: xs =>
    let tail := y :: xs
    let last := tail.getLast (List.cons_ne_nil y xs)
    let rest := tail.dropLast
    let res := siftDownBy key (last :: rest) 0
    some (x, res.1, res.2 + 1)

/-- `heapPopMinBy` returns `none` if and only if the heap is empty. -/
theorem heapPopMinBy_eq_none_iff {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    heapPopMinBy key h = none ↔ h = [] := by
  cases h with
  | nil => simp [heapPopMinBy]
  | cons x xs =>
    cases xs with
    | nil => simp [heapPopMinBy]
    | cons y ys => simp [heapPopMinBy]

private lemma heapPopMinBy_spec {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    h'.length + 1 = h.length ∧ (m :: h').Perm h ∧
      (∃ hne : h ≠ [], m = h[0]'(List.length_pos_iff.mpr hne)) ∧
      c ≤ 2 * (Nat.log 2 h.length + 1) ∧
      (IsMinHeapBy key h → IsMinHeapBy key h') := by
  cases h with
  | nil => simp [heapPopMinBy] at hpop
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [heapPopMinBy, Option.some.injEq, Prod.mk.injEq] at hpop
      rcases hpop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, List.Perm.refl _, ⟨List.cons_ne_nil _ _, rfl⟩,
        by simp, fun _ ↦ isMinHeapBy_nil key⟩
    | cons y ys =>
      simp only [heapPopMinBy, Option.some.injEq, Prod.mk.injEq] at hpop
      rcases hpop with ⟨rfl, rfl, rfl⟩
      set tail := y :: ys
      set last := tail.getLast (List.cons_ne_nil y ys)
      set rest := tail.dropLast
      have hs := siftDownBy_spec key (last :: rest) 0
      have hlen_lr : (last :: rest).length = tail.length := by
        have htp : 0 < tail.length := by simp [tail]
        simp only [List.length_cons, rest, List.length_dropLast]
        omega
      have hlast : (last :: rest).Perm tail := by
        have hcat : rest ++ [last] = tail := List.dropLast_concat_getLast (List.cons_ne_nil y ys)
        exact (List.perm_append_singleton last rest).symm.trans (hcat ▸ List.Perm.refl _)
      have hmono : Nat.log 2 (last :: rest).length ≤ Nat.log 2 (x :: tail).length :=
        @Nat.log_mono_right 2 _ _ (by simp [hlen_lr])
      have hcost : (siftDownBy key (last :: rest) 0).2 + 1 ≤
          2 * (Nat.log 2 (x :: tail).length + 1) := by
        have h2 := hs.2.2.1
        simp only [Nat.zero_add, Nat.log_one_right, Nat.sub_zero] at h2
        omega
      refine ⟨by simpa [hs.1, tail] using hlen_lr, (hs.2.1.trans hlast).cons x,
        ⟨List.cons_ne_nil _ _, rfl⟩, hcost,
        fun hh ↦ isMinHeapBy_siftDownBy_root key fun i hi hipos ↦ ?_⟩
      have hlen_lt : (last :: rest).length < (x :: tail).length := by simp [hlen_lr]
      have hget : ∀ k (hk : k < (last :: rest).length), 0 < k →
          (last :: rest)[k]'hk = (x :: tail)[k]'(lt_trans hk hlen_lt) := by
        intro k hk hkpos
        cases k with
        | zero => omega
        | succ j => simp only [List.getElem_cons_succ, rest, List.getElem_dropLast]
      exact ⟨fun h1 ↦ by
        rw [hget i hi hipos, hget (2 * i + 1) h1 (by omega)]
        exact (hh i (lt_trans hi hlen_lt)).1 (lt_trans h1 hlen_lt),
        fun h2 ↦ by
        rw [hget i hi hipos, hget (2 * i + 2) h2 (by omega)]
        exact (hh i (lt_trans hi hlen_lt)).2 (lt_trans h2 hlen_lt)⟩

/-- Popping the minimum reduces the heap length by one. -/
theorem heapPopMinBy_length {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    h'.length + 1 = h.length :=
  (heapPopMinBy_spec hpop).1

/-- Prepending the popped element `m` to the remaining heap `h'` yields a permutation of `h`. -/
theorem heapPopMinBy_perm {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    (m :: h').Perm h :=
  (heapPopMinBy_spec hpop).2.1

/-- `heapPopMinBy` preserves the `IsMinHeapBy` invariant on the remaining heap. -/
theorem isMinHeapBy_heapPopMinBy {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} (hh : IsMinHeapBy key h) {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    IsMinHeapBy key h' :=
  (heapPopMinBy_spec hpop).2.2.2.2 hh

/-- The element returned by `heapPopMinBy` on a min-heap has key at most every remaining
element. -/
theorem heapPopMinBy_min {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} (hh : IsMinHeapBy key h) {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    ∀ y ∈ h', key m ≤ key y := by
  rcases (heapPopMinBy_spec hpop).2.2.1 with ⟨hne, rfl⟩
  intro y hy
  exact isMinHeapBy_root_le hh hne y ((heapPopMinBy_perm hpop).subset (List.mem_cons_of_mem _ hy))

/-- Number of steps taken by `heapPopMinBy` is at most `2 * (Nat.log 2 h.length + 1)`. -/
theorem heapPopMinBy_steps_le {β γ : Type*} [LinearOrder γ] {key : β → γ}
    {h : List β} {m : β} {h' : List β} {c : ℕ}
    (hpop : heapPopMinBy key h = some (m, h', c)) :
    c ≤ 2 * (Nat.log 2 h.length + 1) :=
  (heapPopMinBy_spec hpop).2.2.2.1

/-- Extract all elements from a min-heap in nondecreasing `key` order by repeated `heapPopMinBy`,
returning `(sortedList, totalStepCount)`. -/
def heapExtractAscBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) : List β × ℕ :=
  go h.length h
where
  /-- Fuel-bounded auxiliary extraction loop for `heapExtractAscBy`. -/
  go : ℕ → List β → List β × ℕ
  | 0, _ => ([], 0)
  | n + 1, l =>
    match heapPopMinBy key l with
    | none => ([], 0)
    | some (m, l', c) =>
      let res := go n l'
      (m :: res.1, c + res.2)

private lemma heapExtractAscBy_go_spec {β γ : Type*} [LinearOrder γ] (key : β → γ) :
    ∀ n (h : List β), h.length ≤ n →
      (heapExtractAscBy.go key n h).1.Perm h ∧
      (IsMinHeapBy key h →
        (heapExtractAscBy.go key n h).1.Pairwise (fun x y ↦ key x ≤ key y)) ∧
      (heapExtractAscBy.go key n h).2 ≤ h.length * (2 * (Nat.log 2 h.length + 2))
  | 0, h, hle => by
    have heq : h = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst heq
    simp [heapExtractAscBy.go]
  | n + 1, h, hle => by
    simp only [heapExtractAscBy.go]
    cases hpop : heapPopMinBy key h with
    | none =>
      have hemp : h = [] := (heapPopMinBy_eq_none_iff key h).mp hpop
      subst hemp
      simp
    | some val =>
      rcases val with ⟨m, h', c⟩
      have hlen : h'.length + 1 = h.length := heapPopMinBy_length hpop
      have ih := heapExtractAscBy_go_spec key n h' (by omega)
      have hstep : c ≤ 2 * (Nat.log 2 h.length + 1) := heapPopMinBy_steps_le hpop
      have hmono : Nat.log 2 h'.length ≤ Nat.log 2 h.length :=
        @Nat.log_mono_right 2 _ _ (by omega)
      refine ⟨(ih.1.cons m).trans (heapPopMinBy_perm hpop), fun hh ↦ ?_, ?_⟩
      · dsimp only
        rw [List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, ih.2.1 (isMinHeapBy_heapPopMinBy hh hpop)⟩
        exact heapPopMinBy_min hh hpop y (ih.1.subset hy)
      · have ih' : (heapExtractAscBy.go key n h').2 ≤
            h'.length * (2 * (Nat.log 2 h.length + 2)) :=
          le_trans ih.2.2 (Nat.mul_le_mul_left _ (by omega))
        dsimp only
        calc
          c + (heapExtractAscBy.go key n h').2
              ≤ 2 * (Nat.log 2 h.length + 2) + h'.length * (2 * (Nat.log 2 h.length + 2)) := by
            omega
          _ = (h'.length + 1) * (2 * (Nat.log 2 h.length + 2)) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          _ = h.length * (2 * (Nat.log 2 h.length + 2)) := by
            rw [hlen]

/-- `heapExtractAscBy` returns a permutation of `h`. -/
theorem heapExtractAscBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractAscBy key h).1.Perm h :=
  (heapExtractAscBy_go_spec key h.length h le_rfl).1

@[simp]
theorem heapExtractAscBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractAscBy key h).1.length = h.length :=
  (heapExtractAscBy_perm key h).length_eq

/-- `heapExtractAscBy` extracts a list sorted in nondecreasing `key` order when given a
min-heap. -/
theorem heapExtractAscBy_pairwise {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hh : IsMinHeapBy key h) :
    (heapExtractAscBy key h).1.Pairwise (fun x y ↦ key x ≤ key y) :=
  (heapExtractAscBy_go_spec key h.length h le_rfl).2.1 hh

/-- Total comparison/swap steps of `heapExtractAscBy` on `h` are at most
`h.length * (2 * (Nat.log 2 h.length + 2))`. -/
theorem heapExtractAscBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractAscBy key h).2 ≤ h.length * (2 * (Nat.log 2 h.length + 2)) :=
  (heapExtractAscBy_go_spec key h.length h le_rfl).2.2

/-- Extract all elements from a min-heap in nonincreasing `key` order, returning
`(descendingList, totalStepCount)`. -/
def heapExtractDescBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) : List β × ℕ :=
  let res := heapExtractAscBy key h
  (res.1.reverse, res.2)

/-- `heapExtractDescBy` returns a permutation of `h`. -/
theorem heapExtractDescBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractDescBy key h).1.Perm h :=
  (List.reverse_perm _).trans (heapExtractAscBy_perm key h)

@[simp]
theorem heapExtractDescBy_length {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractDescBy key h).1.length = h.length :=
  (heapExtractDescBy_perm key h).length_eq

/-- `heapExtractDescBy` extracts a list sorted in nonincreasing `key` order when given a
min-heap. -/
theorem heapExtractDescBy_pairwise {β γ : Type*} [LinearOrder γ] (key : β → γ)
    {h : List β} (hh : IsMinHeapBy key h) :
    (heapExtractDescBy key h).1.Pairwise (fun x y ↦ key y ≤ key x) := by
  dsimp [heapExtractDescBy]
  rw [List.pairwise_reverse]
  exact heapExtractAscBy_pairwise key hh

/-- Total comparison/swap steps of `heapExtractDescBy` on `h` are at most
`h.length * (2 * (Nat.log 2 h.length + 2))`. -/
theorem heapExtractDescBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (h : List β) :
    (heapExtractDescBy key h).2 ≤ h.length * (2 * (Nat.log 2 h.length + 2)) :=
  heapExtractAscBy_steps_le key h

/-- Build a binary min-heap from an arbitrary list `l` by repeated `heapPushBy`, returning
`(heap, totalStepCount)`. -/
def heapBuildBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (l : List β) : List β × ℕ :=
  l.foldl
    (fun acc x ↦
      let step := heapPushBy key acc.1 x
      (step.1, acc.2 + step.2))
    ([], 0)

private lemma heapBuildBy_fold_aux {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (l : List β) (h : List β) (c : ℕ) (hh : IsMinHeapBy key h) :
    let res := l.foldl
      (fun acc x ↦
        let step := heapPushBy key acc.1 x
        (step.1, acc.2 + step.2))
      (h, c)
    IsMinHeapBy key res.1 ∧ res.1.Perm (h ++ l) ∧
      res.2 ≤ c + l.length * (Nat.log 2 (h.length + l.length) + 1) := by
  induction l generalizing h c with
  | nil => simp [hh]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    set step := heapPushBy key h x
    have hheap' : IsMinHeapBy key step.1 := isMinHeapBy_heapPushBy key hh x
    have hlen' : step.1.length = h.length + 1 := heapPushBy_length key h x
    have hcost : step.2 ≤ Nat.log 2 (h.length + 1) + 1 := heapPushBy_steps_le key h x
    have hmono : Nat.log 2 (h.length + 1) ≤ Nat.log 2 (h.length + (xs.length + 1)) :=
      @Nat.log_mono_right 2 _ _ (by omega)
    have hres := ih step.1 (c + step.2) hheap'
    refine ⟨hres.1, ?_, ?_⟩
    · have hperm_step : step.1.Perm (x :: h) := heapPushBy_perm key h x
      have hperm_app : (x :: h ++ xs).Perm (h ++ x :: xs) := by
        simpa [List.cons_append] using List.perm_middle.symm
      exact hres.2.1.trans ((hperm_step.append_right xs).trans hperm_app)
    · have hmul : c + step.2 + xs.length * (Nat.log 2 (step.1.length + xs.length) + 1) ≤
          c + (xs.length + 1) * (Nat.log 2 (h.length + (xs.length + 1)) + 1) := by
        rw [hlen']
        have heq : h.length + 1 + xs.length = h.length + (xs.length + 1) := by omega
        rw [heq, Nat.add_one_mul]
        omega
      exact le_trans hres.2.2 hmul

/-- `heapBuildBy` produces a valid binary min-heap. -/
theorem isMinHeapBy_heapBuildBy {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (l : List β) :
    IsMinHeapBy key (heapBuildBy key l).1 :=
  (heapBuildBy_fold_aux key l [] 0 (isMinHeapBy_nil key)).1

/-- `heapBuildBy` returns a permutation of the input list. -/
theorem heapBuildBy_perm {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (l : List β) :
    (heapBuildBy key l).1.Perm l := by
  simpa [heapBuildBy] using (heapBuildBy_fold_aux key l [] 0 (isMinHeapBy_nil key)).2.1

/-- Total steps of `heapBuildBy` are at most `l.length * (Nat.log 2 l.length + 1)`. -/
theorem heapBuildBy_steps_le {β γ : Type*} [LinearOrder γ] (key : β → γ)
    (l : List β) :
    (heapBuildBy key l).2 ≤ l.length * (Nat.log 2 l.length + 1) := by
  simpa [heapBuildBy] using (heapBuildBy_fold_aux key l [] 0 (isMinHeapBy_nil key)).2.2

end HeapOperations

section TopKHeap

/-- Single streaming step maintaining a bounded size-`k` min-heap `h` of `(key, count)` pairs,
returning `(updatedHeap, stepCount)`. -/
def topKStep {α : Type*} (k : ℕ) (h : List (α × ℕ)) (entry : α × ℕ) :
    List (α × ℕ) × ℕ :=
  if hk : k = 0 then ([], 0)
  else if hlt : h.length < k then
    heapPushBy Prod.snd h entry
  else if (h[0]'(by omega)).2 < entry.2 then
    let res := heapReplaceRootBy Prod.snd h entry
    (res.1, res.2 + 1)
  else
    (h, 1)

/-- Stream all `(key, count)` entries through a bounded size-`k` min-heap, returning
`(finalHeap, totalStepCount)`. -/
def topKHeapRun {α : Type*} (k : ℕ) (entries : List (α × ℕ)) :
    List (α × ℕ) × ℕ :=
  entries.foldl
    (fun acc entry ↦
      let step := topKStep k acc.1 entry
      (step.1, acc.2 + step.2))
    ([], 0)

/-- Exact top-`k` selection specification on `(α × ℕ)` pairs: `res` has distinct keys, draws all
entries from `entries`, has length `min k entries.length`, and every excluded key in `entries`
has count at most every count in `res`. -/
def IsTopKPairs {α : Type*} (entries : List (α × ℕ)) (k : ℕ) (res : List (α × ℕ)) : Prop :=
  (res.map Prod.fst).Nodup ∧
  (∀ e ∈ res, e ∈ entries) ∧
  res.length = min k entries.length ∧
  (∀ e ∈ res, ∀ p ∈ entries, p.1 ∉ res.map Prod.fst → p.2 ≤ e.2)

/-- `IsTopKPairs` is invariant under permutations of the input `entries` list. -/
theorem IsTopKPairs.perm_left {α : Type*} {entries₁ entries₂ : List (α × ℕ)}
    (hperm : entries₁.Perm entries₂) {k : ℕ} {res : List (α × ℕ)}
    (h : IsTopKPairs entries₁ k res) :
    IsTopKPairs entries₂ k res := by
  rcases h with ⟨hnd, hmem, hlen, hdom⟩
  refine ⟨hnd, fun e he ↦ hperm.subset (hmem e he), ?_, ?_⟩
  · simpa [hperm.length_eq] using hlen
  · intro e he p hp hpnot
    exact hdom e he p (hperm.symm.subset hp) hpnot

/-- `IsTopKPairs` is invariant under permutations of the output `res` list. -/
theorem IsTopKPairs.perm_right {α : Type*} {entries : List (α × ℕ)} {k : ℕ}
    {res₁ res₂ : List (α × ℕ)} (hperm : res₁.Perm res₂)
    (h : IsTopKPairs entries k res₁) :
    IsTopKPairs entries k res₂ := by
  rcases h with ⟨hnd, hmem, hlen, hdom⟩
  refine ⟨(hperm.map Prod.fst).nodup_iff.mp hnd,
    fun e he ↦ hmem e (hperm.symm.subset he), ?_, ?_⟩
  · simpa [hperm.length_eq] using hlen
  · intro e he p hp hpnot
    have hpnot1 : p.1 ∉ res₁.map Prod.fst := fun hm ↦ hpnot ((hperm.map Prod.fst).subset hm)
    exact hdom e (hperm.symm.subset he) p hp hpnot1

private lemma topKStep_uncond {α : Type*} (k n : ℕ) {h : List (α × ℕ)}
    (hh : IsMinHeapBy Prod.snd h) (hlen : h.length = min k n) (entry : α × ℕ) :
    IsMinHeapBy Prod.snd (topKStep k h entry).1 ∧
      (topKStep k h entry).1.length = min k (n + 1) ∧
      (topKStep k h entry).2 ≤ 2 * (Nat.log 2 k + 2) := by
  rw [topKStep]
  by_cases hk : k = 0
  · rw [dite_eq_left hk]; subst hk; exact ⟨isMinHeapBy_nil Prod.snd, by simp, by simp⟩
  · rw [dite_eq_right hk]
    by_cases hlt : h.length < k
    · rw [dite_eq_left hlt]
      have hc := heapPushBy_steps_le Prod.snd h entry
      have hm : Nat.log 2 (h.length + 1) ≤ Nat.log 2 k := @Nat.log_mono_right 2 _ _ (by omega)
      exact ⟨isMinHeapBy_heapPushBy Prod.snd hh entry, by simp [heapPushBy_length]; omega, by omega⟩
    · rw [dite_eq_right hlt]
      split_ifs
      · dsimp only
        have hc := heapReplaceRootBy_steps_le Prod.snd h entry
        have hm : Nat.log 2 h.length ≤ Nat.log 2 k := @Nat.log_mono_right 2 _ _ (by omega)
        exact ⟨isMinHeapBy_heapReplaceRootBy Prod.snd hh entry,
          by simp [heapReplaceRootBy_length]; omega, by omega⟩
      · dsimp only; exact ⟨hh, by omega, by omega⟩

private lemma topKHeapRun_fold_uncond {α : Type*} (k : ℕ)
    (suff : List (α × ℕ)) (n : ℕ) (h : List (α × ℕ)) (c : ℕ)
    (hh : IsMinHeapBy Prod.snd h) (hlen : h.length = min k n) :
    let res := suff.foldl
      (fun acc entry ↦ let step := topKStep k acc.1 entry; (step.1, acc.2 + step.2)) (h, c)
    IsMinHeapBy Prod.snd res.1 ∧
      res.1.length = min k (n + suff.length) ∧
      res.2 ≤ c + suff.length * (2 * (Nat.log 2 k + 2)) := by
  induction suff generalizing n h c with
  | nil => simp [hh, hlen]
  | cons entry rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    set step := topKStep k h entry
    set bound := 2 * (Nat.log 2 k + 2)
    have hstep := topKStep_uncond k n hh hlen entry
    have ihres := ih (n + 1) step.1 (c + step.2) hstep.1 hstep.2.1
    refine ⟨ihres.1, ?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using ihres.2.1
    · have hmul : c + step.2 + rest.length * bound ≤ c + (rest.length + 1) * bound := by
        have h2 : step.2 ≤ bound := hstep.2.2
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact le_trans ihres.2.2 hmul

/-- The list returned by `topKHeapRun` always satisfies the binary min-heap invariant on counts. -/
theorem isMinHeap_topKHeapRun {α : Type*} (k : ℕ) (entries : List (α × ℕ)) :
    IsMinHeapBy Prod.snd (topKHeapRun k entries).1 :=
  (topKHeapRun_fold_uncond k entries 0 [] 0 (isMinHeapBy_nil Prod.snd) (by simp)).1

/-- The heap size produced by `topKHeapRun` equals `min k entries.length`. -/
theorem topKHeapRun_length {α : Type*} (k : ℕ) (entries : List (α × ℕ)) :
    (topKHeapRun k entries).1.length = min k entries.length := by
  simpa [topKHeapRun] using
    (topKHeapRun_fold_uncond k entries 0 [] 0 (isMinHeapBy_nil Prod.snd) (by simp)).2.1

/-- Total comparison/swap steps performed by `topKHeapRun` are at most
`entries.length * (2 * (Nat.log 2 k + 2))`. -/
theorem topKHeapRun_cost_le {α : Type*} (k : ℕ) (entries : List (α × ℕ)) :
    (topKHeapRun k entries).2 ≤ entries.length * (2 * (Nat.log 2 k + 2)) := by
  simpa [topKHeapRun] using
    (topKHeapRun_fold_uncond k entries 0 [] 0 (isMinHeapBy_nil Prod.snd) (by simp)).2.2

private lemma topKStep_correct {α : Type*} {k : ℕ} {pref : List (α × ℕ)}
    {h : List (α × ℕ)} {entry : α × ℕ}
    (hnd : ((pref ++ [entry]).map Prod.fst).Nodup)
    (hh : IsMinHeapBy Prod.snd h) (htop : IsTopKPairs pref k h) :
    IsTopKPairs (pref ++ [entry]) k (topKStep k h entry).1 := by
  rcases htop with ⟨hnd_h, hmem_h, hlen_h, hdom_h⟩
  have hnd_split : (pref.map Prod.fst).Nodup ∧ entry.1 ∉ pref.map Prod.fst := by
    rw [List.map_append, List.map_singleton, List.nodup_append] at hnd
    exact ⟨hnd.1, fun hm ↦ hnd.2.2 entry.1 hm entry.1 List.mem_cons_self rfl⟩
  have hentry_not_h : entry.1 ∉ h.map Prod.fst := by
    intro hm; rcases List.mem_map.mp hm with ⟨e, he, heq⟩
    exact hnd_split.2 (heq ▸ List.mem_map_of_mem (hmem_h e he))
  rw [topKStep]
  by_cases hk : k = 0
  · rw [dite_eq_left hk]; subst hk
    exact ⟨List.nodup_nil, fun e he ↦ by simp at he, by simp, fun e he ↦ by simp at he⟩
  · rw [dite_eq_right hk]
    by_cases hlt : h.length < k
    · rw [dite_eq_left hlt]
      have hperm := heapPushBy_perm Prod.snd h entry
      refine ⟨(hperm.map Prod.fst).nodup_iff.mpr (List.nodup_cons.mpr ⟨hentry_not_h, hnd_h⟩),
        fun e he ↦ ?_, by simp; omega, fun e _ p hp hpnot ↦ ?_⟩
      · rcases List.mem_cons.mp (hperm.subset he) with rfl | heh
        · exact List.mem_append_right pref List.mem_cons_self
        · exact List.mem_append_left [entry] (hmem_h e heh)
      · exfalso
        have hsub_map : h.map Prod.fst ⊆ pref.map Prod.fst := fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact List.mem_map_of_mem (hmem_h q hq)
        have hcov := subset_of_nodup_subset_of_length_ge hnd_h hsub_map (by simp; omega)
        have hp1 : p.1 ∈ entry.1 :: h.map Prod.fst := by
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with hpp | rfl
          · exact List.mem_cons_of_mem entry.1 (hcov (List.mem_map_of_mem hpp))
          · exact List.mem_cons_self
        exact hpnot ((hperm.map Prod.fst).symm.subset hp1)
    · rw [dite_eq_right hlt]
      have hne : h ≠ [] := by intro hemp; subst hemp; simp at hlt; omega
      have hpos : 0 < h.length := List.length_pos_iff.mpr hne
      by_cases hcmp : (h[0]'hpos).2 < entry.2
      · rw [ite_eq_left hcmp]; dsimp only
        set root := h[0]'hpos
        have hroot_mem : root ∈ h := List.getElem_mem hpos
        have hperm := heapReplaceRootBy_perm_cons Prod.snd hne entry
        refine ⟨?_, fun e he ↦ ?_, by simp; omega, fun e he p hp hpnot ↦ ?_⟩
        · have hnd_rh := (hperm.map Prod.fst).nodup_iff.mpr
            (List.nodup_cons.mpr ⟨hentry_not_h, hnd_h⟩)
          exact (List.nodup_cons.mp (by simpa using hnd_rh)).2
        · rcases List.mem_cons.mp (hperm.subset (List.mem_cons_of_mem root he)) with rfl | heh
          · exact List.mem_append_right pref List.mem_cons_self
          · exact List.mem_append_left [entry] (hmem_h e heh)
        · have hroot_le_e : root.2 ≤ e.2 := by
            rcases List.mem_cons.mp (hperm.subset (List.mem_cons_of_mem root he)) with rfl | heh
            · exact le_of_lt hcmp
            · exact isMinHeapBy_root_le hh hne e heh
          have hp_le_root : p.2 ≤ root.2 := by
            have hp_ne_entry : p ≠ entry := by
              intro hpeq
              rcases List.mem_cons.mp (hperm.symm.subset List.mem_cons_self) with heq | hh'
              · exact hnd_split.2 (heq ▸ List.mem_map_of_mem (hmem_h root hroot_mem))
              · exact hpnot ((congrArg Prod.fst hpeq).symm ▸ List.mem_map_of_mem hh')
            have hp_pref : p ∈ pref := by
              simp only [List.mem_append, List.mem_singleton] at hp
              exact hp.resolve_right hp_ne_entry
            by_cases hp_h : p.1 ∈ h.map Prod.fst
            · rcases List.mem_map.mp hp_h with ⟨q, hq, hqp⟩
              rcases List.mem_cons.mp (hperm.symm.subset (List.mem_cons_of_mem entry hq)) with
                hqr | hq_h'
              · exact (unique_fst_of_nodup hnd_split.1 hp_pref (hmem_h q hq) hqp.symm) ▸
                  hqr ▸ le_rfl
              · exact absurd (hqp ▸ List.mem_map_of_mem hq_h') hpnot
            · exact hdom_h root hroot_mem p hp_pref hp_h
          exact le_trans hp_le_root hroot_le_e
      · rw [ite_eq_right hcmp]; dsimp only
        refine ⟨hnd_h, fun e he ↦ List.mem_append_left [entry] (hmem_h e he),
          by simp; omega, fun e he p hp hpnot ↦ ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp_pref | rfl
        · exact hdom_h e he p hp_pref hpnot
        · exact le_trans (not_lt.mp hcmp) (isMinHeapBy_root_le hh hne e he)

private lemma topKHeapRun_fold_correct {α : Type*} (k : ℕ)
    (pref suff : List (α × ℕ)) (h : List (α × ℕ)) (c : ℕ)
    (hnd : ((pref ++ suff).map Prod.fst).Nodup)
    (hh : IsMinHeapBy Prod.snd h) (htop : IsTopKPairs pref k h) :
    IsTopKPairs (pref ++ suff) k
      (suff.foldl
        (fun acc entry ↦ let step := topKStep k acc.1 entry; (step.1, acc.2 + step.2))
        (h, c)).1 := by
  induction suff generalizing pref h c with
  | nil => simpa using htop
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    have hsub : List.Sublist ((pref ++ [entry]).map Prod.fst)
        ((pref ++ entry :: rest).map Prod.fst) :=
      List.Sublist.map _ (List.Sublist.append (List.Sublist.refl pref)
        (List.cons_sublist_cons.mpr (List.nil_sublist rest)))
    have hnd_step : ((pref ++ [entry]).map Prod.fst).Nodup := hnd.sublist hsub
    have hh' := (topKStep_uncond k pref.length hh htop.2.2.1 entry).1
    have hnd' : (((pref ++ [entry]) ++ rest).map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hnd
    simpa [List.append_assoc] using ih (pref ++ [entry]) (topKStep k h entry).1
      (c + (topKStep k h entry).2) hnd' hh' (topKStep_correct hnd_step hh htop)

/-- If `entries` has distinct keys (`(entries.map Prod.fst).Nodup`), `topKHeapRun k entries`
returns a valid top-`k` selection satisfying `IsTopKPairs entries k`. -/
theorem topKHeapRun_correct {α : Type*} (k : ℕ) {entries : List (α × ℕ)}
    (hnd : (entries.map Prod.fst).Nodup) :
    IsTopKPairs entries k (topKHeapRun k entries).1 := by
  refine topKHeapRun_fold_correct k [] entries [] 0 hnd (isMinHeapBy_nil Prod.snd) ?_
  exact ⟨List.nodup_nil, fun _ he ↦ by simp at he, by simp, fun _ he ↦ by simp at he⟩

private lemma topKStep_one_singleton {α : Type*} (m y : α × ℕ) :
    (topKStep 1 [m] y).1 = [if m.2 < y.2 then y else m] := by
  rw [topKStep, dite_eq_right (by omega), dite_eq_right (by simp)]
  by_cases hcmp : m.2 < y.2 <;> simp [hcmp, heapReplaceRootBy, siftDownBy]

private lemma topKHeapRun_one_fold {α : Type*} (suff : List (α × ℕ)) (m : α × ℕ) (c : ℕ) :
    ∃ m', (suff.foldl
      (fun acc entry ↦ let step := topKStep 1 acc.1 entry; (step.1, acc.2 + step.2))
      ([m], c)).1 = [m'] ∧ (m' = m ∨ m' ∈ suff) ∧ m.2 ≤ m'.2 ∧
      (∀ p ∈ suff, p.2 ≤ m'.2) := by
  induction suff generalizing m c with
  | nil => exact ⟨m, rfl, Or.inl rfl, le_rfl, fun _ hp ↦ by simp at hp⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]; rw [topKStep_one_singleton m y]
    set m1 := if m.2 < y.2 then y else m
    rcases ih m1 (c + (topKStep 1 [m] y).2) with ⟨m', heq, hm1, hm1_le, hall⟩
    refine ⟨m', heq, ?_,
      le_trans (by dsimp [m1]; split_ifs with h <;> [exact le_of_lt h; exact le_rfl]) hm1_le, ?_⟩
    · rcases hm1 with rfl | hys
      · dsimp [m1]; split_ifs <;> [exact Or.inr List.mem_cons_self; exact Or.inl rfl]
      · exact Or.inr (List.mem_cons_of_mem y hys)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpys
      · exact le_trans
          (by dsimp [m1]; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]) hm1_le
      · exact hall p hpys

/-- When `k = 1` and `entries` is nonempty, `topKHeapRun 1 entries` returns a singleton heap
whose unique entry attains the maximum count in `entries`. -/
theorem topKHeapRun_one_eq_max {α : Type*} {entries : List (α × ℕ)} (hne : entries ≠ []) :
    ∃ m, (topKHeapRun 1 entries).1 = [m] ∧ m ∈ entries ∧ ∀ p ∈ entries, p.2 ≤ m.2 := by
  cases entries with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [topKHeapRun, List.foldl_cons, Nat.zero_add]
    have hstep0 : (topKStep 1 [] x).1 = [x] := by simp [topKStep, heapPushBy, siftUpBy]
    rw [hstep0]
    rcases topKHeapRun_one_fold xs x (topKStep 1 [] x).2 with ⟨m', heq, hm', hx_le, hall⟩
    refine ⟨m', heq, hm'.elim (fun h ↦ h ▸ List.mem_cons_self) (List.mem_cons_of_mem x), ?_⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | hpxs <;> [exact hx_le; exact hall p hpxs]

/-- Run `topKHeapRun k entries` and extract the resulting top-`k` pairs in nonincreasing count
order via `heapExtractDescBy`. -/
def topKExtractSorted {α : Type*} (k : ℕ) (entries : List (α × ℕ)) : List (α × ℕ) :=
  (heapExtractDescBy Prod.snd (topKHeapRun k entries).1).1

/-- `topKExtractSorted` satisfies `IsTopKPairs entries k` whenever `entries` has distinct keys. -/
theorem topKExtractSorted_correct {α : Type*} (k : ℕ) {entries : List (α × ℕ)}
    (hnd : (entries.map Prod.fst).Nodup) :
    IsTopKPairs entries k (topKExtractSorted k entries) :=
  (topKHeapRun_correct k hnd).perm_right
    (heapExtractDescBy_perm Prod.snd (topKHeapRun k entries).1).symm

/-- `topKExtractSorted` returns pairs ordered in nonincreasing count order. -/
theorem topKExtractSorted_pairwise {α : Type*} (k : ℕ) (entries : List (α × ℕ)) :
    (topKExtractSorted k entries).Pairwise (fun x y ↦ y.2 ≤ x.2) :=
  heapExtractDescBy_pairwise Prod.snd (isMinHeap_topKHeapRun k entries)

/-- Two-stage partition-merge correctness (`ess.tex` Section 4.1): if `entries` has distinct keys
and is a permutation of `groups.flatten`, and `f g` is a valid top-`k` selection for each group
`g ∈ groups`, then any top-`k` selection `res` from the merged list `(groups.map f).flatten` is a
valid top-`k` selection for `entries`. -/
theorem isTopKPairs_partition_merge {α : Type*} {entries : List (α × ℕ)}
    (hnd : (entries.map Prod.fst).Nodup)
    {groups : List (List (α × ℕ))} (hperm : entries.Perm groups.flatten)
    {k : ℕ} (f : List (α × ℕ) → List (α × ℕ))
    (hf : ∀ g ∈ groups, IsTopKPairs g k (f g))
    {res : List (α × ℕ)} (hres : IsTopKPairs (groups.map f).flatten k res) :
    IsTopKPairs entries k res := by
  rcases hres with ⟨hnd_res, hmem_res, hlen_res, hdom_res⟩
  have hmem_entries : ∀ e ∈ res, e ∈ entries := by
    intro e he
    rcases List.mem_flatten.mp (hmem_res e he) with ⟨fg, hfg, hefg⟩
    rcases List.mem_map.mp hfg with ⟨g, hg, rfl⟩
    exact hperm.symm.subset (List.mem_flatten.mpr ⟨g, hg, (hf g hg).2.1 e hefg⟩)
  have hlen_eq : min k (groups.map f).flatten.length = min k groups.flatten.length := by
    by_cases hall : ∀ g ∈ groups, g.length ≤ k
    · have hsum : (groups.map f).flatten.length = groups.flatten.length := by
        simp only [List.length_flatten, List.map_map]; congr 1
        refine List.map_congr_left fun g hg ↦ ?_
        have hglen := (hf g hg).2.2.1; have hle := hall g hg; dsimp [Function.comp]; omega
      rw [hsum]
    · push Not at hall
      rcases hall with ⟨g0, hg0, hk_lt⟩
      have hg0_f : (f g0).length = k := by have := (hf g0 hg0).2.2.1; omega
      have hk_f : k ≤ (groups.map f).flatten.length := by
        have hle : (f g0).length ≤ (groups.map f).flatten.length := by
          rw [List.length_flatten]; exact mem_le_sum (List.mem_map_of_mem (List.mem_map_of_mem hg0))
        omega
      have hk_g : k ≤ groups.flatten.length := by
        have hle : g0.length ≤ groups.flatten.length := by
          rw [List.length_flatten]; exact mem_le_sum (List.mem_map_of_mem hg0)
        omega
      omega
  refine ⟨hnd_res, hmem_entries,
    by rw [hlen_res, hlen_eq, hperm.length_eq], fun e he p hp hpnot ↦ ?_⟩
  rcases List.mem_flatten.mp (hperm.subset hp) with ⟨g, hg, hpg⟩
  rcases hf g hg with ⟨hnd_fg, hmem_fg, hlen_fg, hdom_fg⟩
  by_cases hp_fg : p.1 ∈ (f g).map Prod.fst
  · rcases List.mem_map.mp hp_fg with ⟨q, hq_fg, hqp⟩
    have hq_entries := hperm.symm.subset (List.mem_flatten.mpr ⟨g, hg, hmem_fg q hq_fg⟩)
    have hpq : p = q := unique_fst_of_nodup hnd hp hq_entries hqp.symm
    exact hdom_res e he p (List.mem_flatten.mpr ⟨f g, List.mem_map_of_mem hg, hpq ▸ hq_fg⟩) hpnot
  · have hk_lt_g : k < g.length := by
      by_contra hge
      have hsub_map : (f g).map Prod.fst ⊆ g.map Prod.fst := fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact List.mem_map_of_mem (hmem_fg q hq)
      have hglen : g.length ≤ k := Nat.le_of_not_lt hge
      have hcov := subset_of_nodup_subset_of_length_ge hnd_fg hsub_map
        (by simp [hlen_fg, hglen])
      exact hp_fg (hcov (List.mem_map_of_mem hpg))
    have hfg_k : (f g).length = k := by omega
    by_cases hex_out : ∃ q ∈ f g, q.1 ∉ res.map Prod.fst
    · rcases hex_out with ⟨q, hq_fg, hq_not⟩
      have hq_merged := List.mem_flatten.mpr ⟨f g, List.mem_map_of_mem hg, hq_fg⟩
      exact le_trans (hdom_fg q hq_fg p hpg hp_fg) (hdom_res e he q hq_merged hq_not)
    · push Not at hex_out
      have hsub_res : (f g).map Prod.fst ⊆ res.map Prod.fst := fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact hex_out q hq
      have hlen_res_le : (res.map Prod.fst).length ≤ ((f g).map Prod.fst).length := by
        simp only [List.length_map, hlen_res, hfg_k]; exact min_le_left _ _
      have hcov_fg := subset_of_nodup_subset_of_length_ge hnd_fg hsub_res hlen_res_le
      rcases List.mem_map.mp (hcov_fg (List.mem_map_of_mem he)) with ⟨e', he'_fg, he'_eq⟩
      have he'_entries := hperm.symm.subset (List.mem_flatten.mpr ⟨g, hg, hmem_fg e' he'_fg⟩)
      have hee' := unique_fst_of_nodup hnd (hmem_entries e he) he'_entries he'_eq.symm
      exact hdom_fg e (hee' ▸ he'_fg) p hpg hp_fg

end TopKHeap

section ErratumWitness

/-- Minimum unaligned byte size of a single heap node storing a `4`-byte IPv4 address and an
`8`-byte 64-bit occurrence counter (`ess.tex` Section 3.3 and Section 3.4 line 245). -/
def heapNodeMinBytes : ℕ := 12

/-- Aligned byte size of a single heap node storing an `8`-byte address/slot and an `8`-byte
64-bit occurrence counter (`ess.tex` Section 3.3 and Section 3.4 line 245). -/
def heapNodeAlignedBytes : ℕ := 16

/-- Refutation witness for the `(k + 8)`-byte heap-memory formula in `ess.tex` line 245: for
every `k ≥ 2`, `k + 8` is strictly less than both `heapNodeMinBytes * k` and
`heapNodeAlignedBytes * k`. -/
theorem heapBytes_gt_printed_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    k + 8 < heapNodeMinBytes * k ∧ k + 8 < heapNodeAlignedBytes * k := by
  simp only [heapNodeMinBytes, heapNodeAlignedBytes]
  omega

end ErratumWitness

end Papers.arxiv_2108_04000
