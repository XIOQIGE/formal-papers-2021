module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Peter Lehmann, Lorenz
   Hübschle-Schneider, Peter Sanders, "Weighted Random Sampling on GPUs", arXiv:2106.12270,
   https://arxiv.org/abs/2106.12270. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial `p`-ary Search (Algorithm 1)

This module formalizes the *partial `p`-ary search* algorithm (Algorithm 1, `alg:partialParySearch`)
introduced in Section 4.1 of Lehmann, Hübschle-Schneider, and Sanders,
*Weighted Random Sampling on GPUs* (`arXiv:2106.12270`, `main.tex:132–164`).

In Phase 1, `p ≥ 2` threads evaluate equally spaced pivots `s_t = a + t * (b - a) / (p - 1)` in
parallel against the extreme keys `x_0` and `x_{p-1}` of a sorted batch of queries, classifying each
pivot as `smaller`, `within`, or `larger` and narrowing `[a, b]` to `[s_m, s_n]` where `m` is the
largest `smaller` index and `n` is the smallest `larger` index. Once the range stops contracting
(or `n - m` reaches a threshold), Phase 2 finishes each thread's query with standard binary search
via `Cslib.Algorithms.Lean.lowerBound` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`).

## Main definitions

- `Papers.arxiv_2106_12270.PivotState`: the three thread pivot states `smaller`, `within`,
  `larger` (`main.tex:150–159`).
- `Papers.arxiv_2106_12270.rangeBinarySearch`: Phase-2 binary search reusing
  `Cslib.Algorithms.Lean.lowerBound`.
- `Papers.arxiv_2106_12270.partialParyStep`: one synchronous Phase-1 narrowing round.
- `Papers.arxiv_2106_12270.partialParyPhase`: full Phase-1 narrowing loop.
- `Papers.arxiv_2106_12270.partialParySearch`: complete Algorithm 1 (`main.tex:138–164`).

## Main results

- `Papers.arxiv_2106_12270.partialParyStep_preserves_target`: every Phase-1 narrowing step
  preserves the upper-bound position of every key `y ∈ [xMin, xMax]`.
- `Papers.arxiv_2106_12270.partialParyStep_width_le`: exact interval-width bound
  `b' - a' ≤ (n - m) * (b - a) / (p - 1) + 1`, specializing to the `1 / (p - 1)` contraction of
  plain `p`-ary search (`partialParyStep_plain_pary_width_le`).
- `Papers.arxiv_2106_12270.partialParySearch_eq_rangeBinarySearch` and
  `Papers.arxiv_2106_12270.partialParySearch_spec`: for every sorted array `l`, sorted query batch
  `x`, and thread `t`, partial `p`-ary search returns the exact same upper-bound index as full-range
  binary search.
- `Papers.arxiv_2106_12270.partialParySearch_phase2_queries_le`: Phase-2 query bound via
  `Cslib.Query.countQueries_lowerBoundQ_le`.
- `Papers.arxiv_2106_12270.literal_alg1_binarySearch_loop_vacuous`: records that the literal
  pseudocode typo `a - b > 1` on `main.tex:141` never enters the loop for `a ≤ b`.
-/

public section

namespace Papers.arxiv_2106_12270

/-! ### Phase 2: Binary search via `Cslib.Algorithms.Lean.lowerBound` -/

/-- Boolean test `l_i ≤ x` for `i < N` (and `false` for `i ≥ N`), matching the branch condition
`if l_s > x then b := s else a := s + 1` in Algorithm 1 (`main.tex:143`). -/
@[expose] def leKeyPred {α : Type*} [LinearOrder α] {N : ℕ} (l : Fin N → α) (x : α)
    (i : ℕ) : Bool :=
  if h : i < N then decide (l ⟨i, h⟩ ≤ x) else false

/-- Phase-2 binary search on half-open `[a, b)`, delegating to `Cslib.Algorithms.Lean.lowerBound`
(`main.tex:139–144`). -/
@[expose] def rangeBinarySearch {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (x : α) (a b : ℕ) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound (leKeyPred l x) a b

/-- `leKeyPred l x` is antitone on `[a, b)` whenever `l` is monotone and `b ≤ N`. -/
theorem leKeyPred_antitone {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) (x : α) {a b : ℕ} (hb : b ≤ N) :
    ∀ m m', a ≤ m → m ≤ m' → m' < b → leKeyPred l x m' = true → leKeyPred l x m = true := by
  intro m m' _ hmm' hm'b htrue
  have hm'N : m' < N := lt_of_lt_of_le hm'b hb
  have hmN : m < N := lt_of_le_of_lt hmm' hm'N
  simp only [leKeyPred, hm'N, ↓reduceDIte, decide_eq_true_eq] at htrue
  simp only [leKeyPred, hmN, ↓reduceDIte, decide_eq_true_eq]
  exact le_trans (hl (Fin.mk_le_mk.mpr hmm')) htrue

/-- Specification of full-range binary search on `[0, N)`: returns the unique index `k ≤ N` such
that `l_i ≤ x` for all `i < k` and `x < l_i` for all `i ≥ k`. -/
theorem rangeBinarySearch_full_spec {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) (x : α) :
    let k := rangeBinarySearch l x 0 N
    k ≤ N ∧ (∀ i : Fin N, i.val < k → l i ≤ x) ∧ (∀ i : Fin N, k ≤ i.val → x < l i) := by
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec (leKeyPred l x)
    (leKeyPred_antitone hl x (a := 0) (b := N) le_rfl)
  obtain ⟨_, hle, hlt, hge⟩ := hspec
  have hmax : max 0 N = N := Nat.max_eq_right (Nat.zero_le N)
  rw [hmax] at hle
  refine ⟨hle, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have ht := hlt i.val (Nat.zero_le _) hi
    simpa [leKeyPred, i.isLt] using ht
  · have hf := hge i.val hi i.isLt
    simpa [leKeyPred, i.isLt] using hf

/-- Uniqueness of the upper-bound split index in a monotone array. -/
theorem eq_rangeBinarySearch_full {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) (x : α) {k : ℕ} (hk : k ≤ N)
    (hle : ∀ i : Fin N, i.val < k → l i ≤ x) (hgt : ∀ i : Fin N, k ≤ i.val → x < l i) :
    k = rangeBinarySearch l x 0 N := by
  obtain ⟨hk', hle', hgt'⟩ := rangeBinarySearch_full_spec hl x
  apply le_antisymm
  · by_contra hnot
    push Not at hnot
    have hlt : rangeBinarySearch l x 0 N < N := lt_of_lt_of_le hnot hk
    let i : Fin N := ⟨rangeBinarySearch l x 0 N, hlt⟩
    have h1 : l i ≤ x := hle i hnot
    have h2 : x < l i := hgt' i le_rfl
    exact not_lt_of_ge h1 h2
  · by_contra hnot
    push Not at hnot
    have hlt : k < N := lt_of_lt_of_le hnot hk'
    let i : Fin N := ⟨k, hlt⟩
    have h1 : l i ≤ x := hle' i hnot
    have h2 : x < l i := hgt i le_rfl
    exact not_lt_of_ge h1 h2

/-- Restricting binary search to any subinterval `[a, b]` containing the full-range target index
`k = rangeBinarySearch l x 0 N` returns the exact same index `k`. -/
theorem rangeBinarySearch_eq_full_of_mem {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) (x : α) {a b : ℕ} (hb : b ≤ N)
    (ha : a ≤ rangeBinarySearch l x 0 N) (hkb : rangeBinarySearch l x 0 N ≤ b) :
    rangeBinarySearch l x a b = rangeBinarySearch l x 0 N := by
  have hab : a ≤ b := le_trans ha hkb
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec (leKeyPred l x)
    (leKeyPred_antitone hl x (a := a) (b := b) hb)
  obtain ⟨_, hle_max, hlt_sub, hge_sub⟩ := hspec
  rw [Nat.max_eq_right hab] at hle_max
  obtain ⟨_, hle_full, hgt_full⟩ := rangeBinarySearch_full_spec hl x
  let k := rangeBinarySearch l x 0 N
  let k' := rangeBinarySearch l x a b
  change k' = k
  apply le_antisymm
  · by_contra hnot
    push Not at hnot
    have hk_lt_b : k < b := lt_of_lt_of_le hnot hle_max
    have hk_lt_N : k < N := lt_of_lt_of_le hk_lt_b hb
    have h1 : leKeyPred l x k = true := hlt_sub k ha hnot
    have h2 : x < l ⟨k, hk_lt_N⟩ := hgt_full ⟨k, hk_lt_N⟩ le_rfl
    simp only [leKeyPred, hk_lt_N, ↓reduceDIte, decide_eq_true_eq] at h1
    exact not_lt_of_ge h1 h2
  · by_contra hnot
    push Not at hnot
    have hk'_lt_b : k' < b := lt_of_lt_of_le hnot hkb
    have hk'_lt_N : k' < N := lt_of_lt_of_le hk'_lt_b hb
    have h1 : leKeyPred l x k' = false := hge_sub k' le_rfl hk'_lt_b
    have h2 : l ⟨k', hk'_lt_N⟩ ≤ x := hle_full ⟨k', hk'_lt_N⟩ hnot
    simp only [leKeyPred, hk'_lt_N, ↓reduceDIte, decide_eq_false_iff_not, not_le] at h1
    exact not_lt_of_ge h2 h1

/-! ### Phase 1: Partial `p`-ary narrowing (`main.tex:146–163`) -/

/-- State `r_t` of thread `t` in Algorithm 1 (`main.tex:150–159`). -/
inductive PivotState where
  /-- `l_{s_t} < x_0`: pivot lies strictly below the entire query batch. -/
  | smaller
  /-- `x_0 ≤ l_{s_t} ≤ x_{p-1}`: pivot lies within the query batch range. -/
  | within
  /-- `x_{p-1} < l_{s_t}` (or sentinel `s_t ≥ N`): pivot lies strictly above the query batch. -/
  | larger
  deriving DecidableEq, Repr

/-- Equally spaced pivot index `s_t = a + t * (b - a) / (p - 1)` (`main.tex:153`). -/
@[expose] def pivotPos (p a b t : ℕ) : ℕ :=
  a + t * (b - a) / (p - 1)

/-- Monotonicity of `pivotPos` in the thread index `t`. -/
theorem pivotPos_mono (p a b : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pivotPos p a b t₁ ≤ pivotPos p a b t₂ := by
  unfold pivotPos
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)) a

/-- Every thread's pivot lies in `[a, b]` whenever `2 ≤ p`, `a ≤ b`, and `t < p`. -/
theorem pivotPos_mem_range {p a b t : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) (ht : t < p) :
    a ≤ pivotPos p a b t ∧ pivotPos p a b t ≤ b := by
  unfold pivotPos
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have htp : t ≤ p - 1 := by omega
  have hmul : t * (b - a) ≤ (p - 1) * (b - a) := Nat.mul_le_mul_right _ htp
  have hdiv : t * (b - a) / (p - 1) ≤ b - a := by
    calc t * (b - a) / (p - 1)
        ≤ (p - 1) * (b - a) / (p - 1) := Nat.div_le_div_right hmul
      _ = b - a := Nat.mul_div_right (b - a) (by omega)
  omega

/-- Classify pivot position `s` against extreme query keys `xMin ≤ xMax` (`main.tex:154–159`). -/
@[expose] def classifyPivot {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (xMin xMax : α) (s : ℕ) : PivotState :=
  if h : s < N then
    if l ⟨s, h⟩ < xMin then .smaller
    else if xMax < l ⟨s, h⟩ then .larger
    else .within
  else
    .larger

/-- Maximum thread index `m` whose pivot has state `smaller` (`main.tex:160`). -/
@[expose] def maxSmallerIdx {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (xMin xMax : α) (p a b : ℕ) : Option (Fin p) :=
  (List.finRange p).reverse.find? fun t ↦
    classifyPivot l xMin xMax (pivotPos p a b t.val) == .smaller

/-- Minimum thread index `n` whose pivot has state `larger` (`main.tex:161`). -/
@[expose] def minLargerIdx {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (xMin xMax : α) (p a b : ℕ) : Option (Fin p) :=
  (List.finRange p).find? fun t ↦
    classifyPivot l xMin xMax (pivotPos p a b t.val) == .larger

private theorem maxSmallerIdx_spec {α : Type*} [LinearOrder α] {N : ℕ}
    {l : Fin N → α} {xMin xMax : α} {p a b : ℕ} {m : Fin p}
    (hm : maxSmallerIdx l xMin xMax p a b = some m) :
    classifyPivot l xMin xMax (pivotPos p a b m.val) = .smaller := by
  unfold maxSmallerIdx at hm
  have hpred := List.find?_some hm
  simpa using hpred

private theorem minLargerIdx_spec {α : Type*} [LinearOrder α] {N : ℕ}
    {l : Fin N → α} {xMin xMax : α} {p a b : ℕ} {n : Fin p}
    (hn : minLargerIdx l xMin xMax p a b = some n) :
    classifyPivot l xMin xMax (pivotPos p a b n.val) = .larger := by
  unfold minLargerIdx at hn
  have hpred := List.find?_some hn
  simpa using hpred

/-- If `maxSmallerIdx` returns `some m`, then no thread `t > m` has state `smaller`. -/
theorem maxSmallerIdx_maximal {α : Type*} [LinearOrder α] {N : ℕ}
    {l : Fin N → α} {xMin xMax : α} {p a b : ℕ} {m : Fin p}
    (hm : maxSmallerIdx l xMin xMax p a b = some m) {t : Fin p} (hmt : m.val < t.val) :
    classifyPivot l xMin xMax (pivotPos p a b t.val) ≠ .smaller := by
  unfold maxSmallerIdx at hm
  rw [List.find?_eq_some_iff_getElem] at hm
  obtain ⟨_, i, hi, hget_m, hnot⟩ := hm
  simp only [List.length_reverse, List.length_finRange] at hi
  have hi_val : m.val = p - 1 - i := by
    have h1 := congrArg Fin.val hget_m
    rw [List.getElem_reverse] at h1
    simpa only [List.length_finRange, List.getElem_finRange, Fin.val_cast] using h1.symm
  let j : ℕ := p - 1 - t.val
  have hj_lt : j < i := by omega
  have hfalse := hnot j hj_lt
  have hget_t : ((List.finRange p).reverse)[j]'(by simp; omega) = t := by
    rw [List.getElem_reverse]
    ext
    simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast]
    omega
  rw [hget_t] at hfalse
  intro hsm
  simp [hsm] at hfalse

/-- If `minLargerIdx` returns `some n`, then no thread `t < n` has state `larger`. -/
theorem minLargerIdx_minimal {α : Type*} [LinearOrder α] {N : ℕ}
    {l : Fin N → α} {xMin xMax : α} {p a b : ℕ} {n : Fin p}
    (hn : minLargerIdx l xMin xMax p a b = some n) {t : Fin p} (htn : t.val < n.val) :
    classifyPivot l xMin xMax (pivotPos p a b t.val) ≠ .larger := by
  unfold minLargerIdx at hn
  rw [List.find?_eq_some_iff_getElem] at hn
  obtain ⟨_, i, hi, hget_n, hnot⟩ := hn
  have hi_val : i = n.val := by
    have h1 := congrArg Fin.val hget_n
    simpa only [List.getElem_finRange, Fin.val_cast] using h1
  have hfalse := hnot t.val (by omega)
  have hget_t : (List.finRange p)[t.val]'(by simp) = t := by
    ext; simp
  rw [hget_t] at hfalse
  intro hlg
  simp [hlg] at hfalse

/-- One synchronous Phase-1 narrowing step of partial `p`-ary search (`main.tex:153–161`). -/
@[expose] def partialParyStep {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (xMin xMax : α) (p a b : ℕ) : ℕ × ℕ :=
  let a' := match maxSmallerIdx l xMin xMax p a b with
    | some m => pivotPos p a b m.val
    | none => a
  let b' := match minLargerIdx l xMin xMax p a b with
    | some n => pivotPos p a b n.val
    | none => b
  (a', b')

/-- Any `smaller` pivot strictly precedes any `larger` pivot when `l` is monotone and
`xMin ≤ xMax`. -/
theorem smaller_lt_larger {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) {xMin xMax : α} (hxmin : xMin ≤ xMax) {s₁ s₂ : ℕ}
    (h1 : classifyPivot l xMin xMax s₁ = .smaller)
    (h2 : classifyPivot l xMin xMax s₂ = .larger) : s₁ < s₂ := by
  unfold classifyPivot at h1 h2
  split_ifs at h1 with hs₁ hlt₁
  by_contra hnot
  push Not at hnot
  have hs₂ : s₂ < N := lt_of_le_of_lt hnot hs₁
  simp only [hs₂, ↓reduceDIte] at h2
  split_ifs at h2 with hlt₂ hgt₂
  have hle : l ⟨s₂, hs₂⟩ ≤ l ⟨s₁, hs₁⟩ := hl (Fin.mk_le_mk.mpr hnot)
  exact not_lt_of_ge (le_trans (le_trans hxmin hgt₂.le) hle) hlt₁

/-- A single Phase-1 step keeps `(a', b')` nested inside `[a, b]` with `a' ≤ b'`. -/
theorem partialParyStep_bounds {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) {xMin xMax : α} (hxmin : xMin ≤ xMax) {p a b : ℕ}
    (hp : 2 ≤ p) (hab : a ≤ b) :
    let r := partialParyStep l xMin xMax p a b
    a ≤ r.1 ∧ r.1 ≤ r.2 ∧ r.2 ≤ b := by
  dsimp only [partialParyStep]
  cases hm : maxSmallerIdx l xMin xMax p a b with
  | none =>
    cases hn : minLargerIdx l xMin xMax p a b with
    | none => exact ⟨le_rfl, hab, le_rfl⟩
    | some n =>
      obtain ⟨h1, h2⟩ := pivotPos_mem_range hp hab n.isLt
      exact ⟨le_rfl, h1, h2⟩
  | some m =>
    obtain ⟨hm1, hm2⟩ := pivotPos_mem_range hp hab m.isLt
    cases hn : minLargerIdx l xMin xMax p a b with
    | none => exact ⟨hm1, hm2, le_rfl⟩
    | some n =>
      obtain ⟨_, hn2⟩ := pivotPos_mem_range hp hab n.isLt
      have hlt := smaller_lt_larger hl hxmin (maxSmallerIdx_spec hm) (minLargerIdx_spec hn)
      exact ⟨hm1, le_of_lt hlt, hn2⟩

/-- Core invariant of Algorithm 1: a Phase-1 narrowing step preserves containment of the binary
search target `rangeBinarySearch l y 0 N` for every key `y ∈ [xMin, xMax]`. -/
theorem partialParyStep_preserves_target {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) {xMin xMax y : α} (hly : xMin ≤ y) (huy : y ≤ xMax) {p a b : ℕ}
    (ha : a ≤ rangeBinarySearch l y 0 N) (hb : rangeBinarySearch l y 0 N ≤ b) :
    let r := partialParyStep l xMin xMax p a b
    r.1 ≤ rangeBinarySearch l y 0 N ∧ rangeBinarySearch l y 0 N ≤ r.2 := by
  obtain ⟨hkN, _, hgt⟩ := rangeBinarySearch_full_spec hl y
  dsimp only [partialParyStep]
  constructor
  · cases hm : maxSmallerIdx l xMin xMax p a b with
    | none => exact ha
    | some m =>
      have hsm := maxSmallerIdx_spec hm
      unfold classifyPivot at hsm
      split_ifs at hsm with hs hlt
      by_contra hnot
      push Not at hnot
      have h1 : y < l ⟨pivotPos p a b m.val, hs⟩ := hgt ⟨pivotPos p a b m.val, hs⟩ hnot.le
      exact not_lt_of_ge (le_trans hly h1.le) hlt
  · cases hn : minLargerIdx l xMin xMax p a b with
    | none => exact hb
    | some n =>
      have hlg := minLargerIdx_spec hn
      unfold classifyPivot at hlg
      split_ifs at hlg with hs _ hgt_n
      · by_contra hnot
        push Not at hnot
        obtain ⟨_, hle, _⟩ := rangeBinarySearch_full_spec hl y
        have h1 : l ⟨pivotPos p a b n.val, hs⟩ ≤ y := hle ⟨pivotPos p a b n.val, hs⟩ hnot
        exact not_lt_of_ge (le_trans h1 huy) hgt_n
      · exact le_trans hkN (Nat.le_of_not_lt hs)

/-- Exact interval-width contraction bound for one Phase-1 step (`main.tex:136, 160–162`):
when `m` is the last `smaller` thread and `n` is the first `larger` thread, the new range width is
at most `(n - m) * (b - a) / (p - 1) + 1`. -/
theorem partialParyStep_width_le {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) {xMin xMax : α} (hxmin : xMin ≤ xMax) {p a b : ℕ} (hp : 2 ≤ p)
    {m n : Fin p}
    (hm : maxSmallerIdx l xMin xMax p a b = some m)
    (hn : minLargerIdx l xMin xMax p a b = some n) :
    let r := partialParyStep l xMin xMax p a b
    r.2 - r.1 ≤ (n.val - m.val) * (b - a) / (p - 1) + 1 := by
  have hlt_pos := smaller_lt_larger hl hxmin (maxSmallerIdx_spec hm) (minLargerIdx_spec hn)
  have hmn : m.val < n.val := by
    by_contra hnot
    push Not at hnot
    have hle := pivotPos_mono p a b hnot
    omega
  dsimp only [partialParyStep]
  rw [hm, hn]
  unfold pivotPos
  set d := b - a
  set q := p - 1
  have hq : 0 < q := by omega
  have hsub : a + n.val * d / q - (a + m.val * d / q) = n.val * d / q - m.val * d / q := by omega
  rw [hsub]
  have hnm : n.val * d = (n.val - m.val) * d + m.val * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hmn.le]
  have hdiv_add : ((n.val - m.val) * d + m.val * d) / q ≤
      (n.val - m.val) * d / q + m.val * d / q + 1 := by
    have h1 := Nat.div_add_mod ((n.val - m.val) * d) q
    have h2 := Nat.div_add_mod (m.val * d) q
    have hr1 : (n.val - m.val) * d % q < q := Nat.mod_lt _ hq
    have hr2 : m.val * d % q < q := Nat.mod_lt _ hq
    have hle : (n.val - m.val) * d + m.val * d <
        q * ((n.val - m.val) * d / q + m.val * d / q + 2) := by
      have : q * ((n.val - m.val) * d / q + m.val * d / q + 2) =
          q * ((n.val - m.val) * d / q) + q * (m.val * d / q) + q + q := by ring
      omega
    have hlt := Nat.div_lt_of_lt_mul hle
    omega
  rw [hnm]
  exact Nat.sub_le_of_le_add (by omega)

/-- Plain `p`-ary search specialization (`main.tex:136`): when all threads search for a single key
`x` (`xMin = xMax = x`) in a strictly increasing array `l`, if no pivot hits `x` exactly, then
`n - m = 1` and the interval width shrinks to at most `(b - a) / (p - 1) + 1` in a single round. -/
theorem partialParyStep_plain_pary_width_le {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : StrictMono l) (x : α) {p a b : ℕ} (hp : 2 ≤ p)
    {m n : Fin p}
    (hm : maxSmallerIdx l x x p a b = some m)
    (hn : minLargerIdx l x x p a b = some n)
    (hnohit : ∀ t : Fin p, classifyPivot l x x (pivotPos p a b t.val) ≠ .within) :
    let r := partialParyStep l x x p a b
    r.2 - r.1 ≤ (b - a) / (p - 1) + 1 := by
  have hlt_pos :=
    smaller_lt_larger hl.monotone le_rfl (maxSmallerIdx_spec hm) (minLargerIdx_spec hn)
  have hmn : m.val < n.val := by
    by_contra hnot
    push Not at hnot
    have := pivotPos_mono p a b hnot
    omega
  have hstep : n.val - m.val = 1 := by
    by_contra hne
    have hmid : m.val + 1 < n.val := by omega
    let t : Fin p := ⟨m.val + 1, lt_trans hmid n.isLt⟩
    have hnsm := maxSmallerIdx_maximal hm (t := t) (by simp [t])
    have hnlg := minLargerIdx_minimal hn (t := t) hmid
    have hnwi := hnohit t
    cases hc : classifyPivot l x x (pivotPos p a b t.val) with
    | smaller => exact hnsm hc
    | within => exact hnwi hc
    | larger => exact hnlg hc
  have hle := partialParyStep_width_le hl.monotone le_rfl hp hm hn
  simpa [hstep] using hle

/-- Full Phase-1 loop of partial `p`-ary search (`main.tex:152–162`): iterates `partialParyStep`
while the interval strictly shrinks and the pivot span `n - m` remains below `maxSpan`. -/
def partialParyPhase {α : Type*} [LinearOrder α] {N : ℕ}
    (l : Fin N → α) (xMin xMax : α) (p maxSpan a b : ℕ) : ℕ × ℕ :=
  let r := partialParyStep l xMin xMax p a b
  let span := match maxSmallerIdx l xMin xMax p a b, minLargerIdx l xMin xMax p a b with
    | some m, some n => n.val - m.val
    | _, _ => p
  if _h : r.1 ≤ r.2 ∧ r.2 - r.1 < b - a ∧ span < maxSpan then
    partialParyPhase l xMin xMax p maxSpan r.1 r.2
  else
    r
termination_by b - a
decreasing_by exact _h.2.1

/-- Phase 1 preserves nested bounds and target containment for every key `y ∈ [xMin, xMax]`. -/
theorem partialParyPhase_preserves_target {α : Type*} [LinearOrder α] {N : ℕ} {l : Fin N → α}
    (hl : Monotone l) {xMin xMax y : α} (hly : xMin ≤ y) (huy : y ≤ xMax) {p maxSpan a b : ℕ}
    (hp : 2 ≤ p) (hbN : b ≤ N) (ha : a ≤ rangeBinarySearch l y 0 N)
    (hb : rangeBinarySearch l y 0 N ≤ b) :
    let r := partialParyPhase l xMin xMax p maxSpan a b
    r.1 ≤ rangeBinarySearch l y 0 N ∧ rangeBinarySearch l y 0 N ≤ r.2 ∧ r.2 ≤ b := by
  have hab : a ≤ b := le_trans ha hb
  have hxmin : xMin ≤ xMax := le_trans hly huy
  rw [partialParyPhase]
  have hstep_b := partialParyStep_bounds hl hxmin hp hab
  have hstep_t := partialParyStep_preserves_target (p := p) hl hly huy ha hb
  dsimp only
  split_ifs with hcond
  · have ih := partialParyPhase_preserves_target hl hly huy (maxSpan := maxSpan) hp
      (le_trans hstep_b.2.2 hbN) hstep_t.1 hstep_t.2
    exact ⟨ih.1, ih.2.1, le_trans ih.2.2 hstep_b.2.2⟩
  · exact ⟨hstep_t.1, hstep_t.2, hstep_b.2.2⟩
termination_by b - a
decreasing_by exact hcond.2.1

/-- Complete Algorithm 1: Partial `p`-ary search (`main.tex:138–164`). Phase 1 narrows `[0, N]`
using the extreme query keys `x_0` and `x_{p-1}`, and Phase 2 locates `x_t` via binary search. -/
def partialParySearch {α : Type*} [LinearOrder α] {N p : ℕ} (hp : 2 ≤ p)
    (l : Fin N → α) (x : Fin p → α) (maxSpan : ℕ) (t : Fin p) : ℕ :=
  let xMin := x ⟨0, by omega⟩
  let xMax := x ⟨p - 1, by omega⟩
  let r := partialParyPhase l xMin xMax p maxSpan 0 N
  rangeBinarySearch l (x t) r.1 r.2

/-- Main correctness theorem for Algorithm 1 (`main.tex:136–164`): for any monotone array `l` and
monotone batch of queries `x`, partial `p`-ary search returns the exact same upper-bound index as
full-range binary search for every thread `t : Fin p`. -/
theorem partialParySearch_eq_rangeBinarySearch {α : Type*} [LinearOrder α] {N p : ℕ}
    (hp : 2 ≤ p) {l : Fin N → α} (hl : Monotone l) {x : Fin p → α} (hx : Monotone x)
    (maxSpan : ℕ) (t : Fin p) :
    partialParySearch hp l x maxSpan t = rangeBinarySearch l (x t) 0 N := by
  unfold partialParySearch
  have hly : x ⟨0, by omega⟩ ≤ x t := hx (Fin.mk_le_mk.mpr (Nat.zero_le t.val))
  have huy : x t ≤ x ⟨p - 1, by omega⟩ := hx (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨hkN, _, _⟩ := rangeBinarySearch_full_spec hl (x t)
  have hph := partialParyPhase_preserves_target hl hly huy hp (maxSpan := maxSpan)
    (a := 0) (b := N) le_rfl (Nat.zero_le _) hkN
  exact rangeBinarySearch_eq_full_of_mem hl (x t) hph.2.2 hph.1 hph.2.1

/-- Direct specification of Algorithm 1 (`main.tex:136–164`): the returned index `k` satisfies
`k ≤ N`, `l_i ≤ x_t` for all `i < k`, and `x_t < l_i` for all `i ≥ k`. -/
theorem partialParySearch_spec {α : Type*} [LinearOrder α] {N p : ℕ} (hp : 2 ≤ p)
    {l : Fin N → α} (hl : Monotone l) {x : Fin p → α} (hx : Monotone x)
    (maxSpan : ℕ) (t : Fin p) :
    let k := partialParySearch hp l x maxSpan t
    k ≤ N ∧ (∀ i : Fin N, i.val < k → l i ≤ x t) ∧ (∀ i : Fin N, k ≤ i.val → x t < l i) := by
  rw [partialParySearch_eq_rangeBinarySearch hp hl hx maxSpan t]
  exact rangeBinarySearch_full_spec hl (x t)

/-- Query-complexity bound for Phase 2 of Algorithm 1 via `Cslib.Query.lowerBoundQ`: after Phase 1
narrows `[0, N]` to `(a*, b*)`, thread `t`'s binary search evaluates to `partialParySearch` using
at most `Nat.log 2 (b* - a*) + 1` oracle probes. -/
theorem partialParySearch_phase2_queries_le {α : Type*} [LinearOrder α] {N p : ℕ} (hp : 2 ≤ p)
    (l : Fin N → α) (x : Fin p → α) (maxSpan : ℕ) (t : Fin p) :
    let r := partialParyPhase l (x ⟨0, by omega⟩) (x ⟨p - 1, by omega⟩) p maxSpan 0 N
    (Cslib.Query.lowerBoundQ r.1 r.2).eval (Cslib.Query.ProbeQuery.oracleOf (leKeyPred l (x t))) =
        partialParySearch hp l x maxSpan t ∧
      (Cslib.Query.lowerBoundQ r.1 r.2).countQueries
        (Cslib.Query.ProbeQuery.oracleOf (leKeyPred l (x t))) ≤ Nat.log 2 (r.2 - r.1) + 1 := by
  dsimp only
  refine ⟨?_, Cslib.Query.countQueries_lowerBoundQ_le _ _ _⟩
  rw [Cslib.Query.eval_lowerBoundQ]
  simp only [Cslib.Query.ProbeQuery.oracleOf_probe]
  rfl

/-- Formalization note witness (`main.tex:141`): the literal pseudocode loop guard `while a - b > 1`
in Algorithm 1 is always false whenever `a ≤ b` (including the initial range `(0, N)`), so the
loop never executes unless written `b - a > 0` (`a < b`). -/
theorem literal_alg1_binarySearch_loop_vacuous {a b : ℕ} (hab : a ≤ b) :
    ¬ ((a : ℤ) - (b : ℤ) > 1) := by
  omega

/-! ### Non-degenerate joint-hypothesis witness -/

/-- Non-degenerate witness on a 10-element strictly increasing array with 4 parallel threads
searching a clustered batch `[22, 24, 26, 28]`: Phase 1 narrows `[0, 10]` to a strict subinterval
and every thread locates index `3` (`l_2 = 20 ≤ x_t < 30 = l_3`). -/
theorem partialParySearch_nonvacuity_witness :
    let l : Fin 10 → ℕ := fun i ↦ 10 * i.val
    let x : Fin 4 → ℕ := fun i ↦ 22 + 2 * i.val
    Monotone l ∧ Monotone x ∧
      (partialParyPhase l (x 0) (x 3) 4 3 0 10).2 -
        (partialParyPhase l (x 0) (x 3) 4 3 0 10).1 < 10 ∧
      ∀ t : Fin 4, partialParySearch (by omega : 2 ≤ 4) l x 3 t = 3 := by
  intro l x
  have hl : Monotone l := fun i j h ↦ by dsimp [l]; exact Nat.mul_le_mul_left 10 h
  have hx : Monotone x := fun i j h ↦ by
    dsimp [x]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 22
  have hnarrow : (partialParyPhase l (x 0) (x 3) 4 3 0 10).2 -
      (partialParyPhase l (x 0) (x 3) 4 3 0 10).1 < 10 := by
    have hstep : partialParyStep l (x 0) (x 3) 4 0 10 = (0, 3) := by
      unfold partialParyStep maxSmallerIdx minLargerIdx classifyPivot pivotPos
      decide
    have hbound : (partialParyPhase l (x 0) (x 3) 4 3 0 10).2 ≤ 3 := by
      rw [partialParyPhase]
      simp only [hstep]
      split_ifs
      · have hk3 : rangeBinarySearch l (x 0) 0 10 = 3 := by
          symm
          refine eq_rangeBinarySearch_full hl (x 0) (by omega) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · dsimp [l, x]; omega
          · dsimp [l, x]; omega
        have h03 : (0 : Fin 4) ≤ 3 := by decide
        have hph := partialParyPhase_preserves_target hl le_rfl (hx h03)
          (p := 4) (maxSpan := 3) (a := 0) (b := 3) (by omega) (by omega) (by omega)
          (by rw [hk3])
        exact hph.2.2
      · omega
    omega
  refine ⟨hl, hx, hnarrow, fun t ↦ ?_⟩
  rw [partialParySearch_eq_rangeBinarySearch (by omega) hl hx 3 t]
  symm
  refine eq_rangeBinarySearch_full hl (x t) (by omega) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · dsimp [l, x]; have := t.isLt; omega
  · dsimp [l, x]; have := t.isLt; omega

end Papers.arxiv_2106_12270
