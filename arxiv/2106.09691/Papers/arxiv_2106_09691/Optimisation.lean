module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Gedda, Larisa Beilina, and Ruomu
   Tan, "Interactive Change Point Detection using optimisation approach and Bayesian statistics
   applied to real world applications", arXiv:2106.09691v1 (submitted 2021-06-17),
   https://arxiv.org/abs/2106.09691v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimisation-Based Change Point Detection, PELT Pruning, and Window Discrepancy

This module formalizes the discrete segmentation framework, penalized and regularized
optimisation objectives, the Pruned Exact Linear Time (PELT) pruning rule and exact dynamic
programming recursion, and the Window-Sliding (WIN) discrepancy and peak-detection criteria
for offline change point detection.

## Main declarations

- `ChangePoint.Segmentation`: a set of interior change points in `(0, n)` with boundary list,
  consecutive segments, length/cover/partition theorems, extension/splitting equivalences, and
  finite enumeration `ChangePoint.Segmentation.allSegmentations`.
- `ChangePoint.segCost`, `ChangePoint.penalizedObj`, `ChangePoint.regularizedObj`,
  `ChangePoint.optVal`: segment cost, linearly penalized and regularized objectives, optimal
  objective value, Bellman/optimal-partitioning recursion (`optVal_eq_min_split`), penalty
  monotonicity (`optimal_card_anti_penalty`), zero-penalty superadditive optimality, and
  large-penalty uniqueness.
- `ChangePoint.sourceSumCost` and `ChangePoint.erratum_opt_problem_missing_first_segment`:
  explicit comparison and counterexample for the summation range `j = 1, ..., K` in the source
  objective formulas.
- `ChangePoint.IsSuperadditive`, `ChangePoint.pelt_pruning_sound`,
  `ChangePoint.pelt_pruning_strict`, `ChangePoint.peltState`, `ChangePoint.peltDP`,
  `ChangePoint.peltDP_eq_optVal`: superadditivity, PELT pruning soundness, strict pruning
  impossibility, explicit PELT dynamic programming, and exactness.
- `ChangePoint.winDiscrepancy`, `ChangePoint.IsThresholdPeak`, `ChangePoint.peakDistance_ge`:
  window-sliding discrepancy, nonnegativity under superadditivity, and peak separation.

## Source correspondence

Corresponds to Sections 2.1, 2.2, and 2.2.1 (Equations (2.3)–(2.4), PELT pruning rule, and WIN
discrepancy) and Section 3.3 (`find_peaks` threshold and distance parameters) of
`arXiv:2106.09691v1` (submitted 2021-06-17).

## Formalization notes

In Equations (2.3) and (2.4) of Section 2.2 (`arXiv:2106.09691v1`, submitted 2021-06-17), the
segment cost sum is written `\sum_{j=1}^K c(y_{\tau_j:\tau_{j+1}})`, omitting the initial segment
`[\tau_0, \tau_1]`. Formalized and contrasted via `sourceSumCost` and
`erratum_opt_problem_missing_first_segment`; the complete sum over all `K + 1` segments
`j = 0, ..., K` is used in `segCost` and subsequent optimisation theorems.
-/

public section

namespace Papers.arxiv_2106_09691

namespace ChangePoint

/-! ### Consecutive-pair list helpers -/

private def consecPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: l => (a, b) :: consecPairs (b :: l)

private lemma consecPairs_eq_zip_tail : ∀ l : List ℕ, consecPairs l = l.zip l.tail
  | [] | [_] => rfl
  | a :: b :: t => by simp [consecPairs, consecPairs_eq_zip_tail (b :: t)]

private lemma consecPairs_length : ∀ {l : List ℕ}, l ≠ [] → (consecPairs l).length = l.length - 1
  | [], hl => absurd rfl hl
  | [_], _ => rfl
  | a :: b :: t, _ => by simp [consecPairs, consecPairs_length (List.cons_ne_nil b t)]

private lemma consecPairs_append_singleton :
    ∀ {l : List ℕ} (hl : l ≠ []) (x : ℕ),
      consecPairs (l ++ [x]) = consecPairs l ++ [(l.getLast hl, x)]
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => rfl
  | a :: b :: t, _, x => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := consecPairs_append_singleton hbt x
    rw [List.cons_append, List.cons_append, consecPairs, ← List.cons_append, ih, consecPairs,
      List.cons_append, List.getLast_cons hbt]

private lemma consecPairs_strict_lt :
    ∀ {l : List ℕ}, l.IsChain (· < ·) → ∀ p ∈ consecPairs l, p.1 < p.2
  | [], _, _ => by simp [consecPairs]
  | [_], _, _ => by simp [consecPairs]
  | a :: b :: t, h, p => by
    rw [List.isChain_cons_cons] at h
    intro hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact consecPairs_strict_lt h.2 p hp

private lemma isChain_head_le_getLast :
    ∀ {l : List ℕ} (hl : l ≠ []), l.IsChain (· < ·) → l.head hl ≤ l.getLast hl
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => le_rfl
  | a :: b :: t, _, h => by
    rw [List.isChain_cons_cons] at h
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    simpa [List.head_cons, List.getLast_cons hbt] using
      le_trans (le_of_lt h.1) (isChain_head_le_getLast hbt h.2)

private lemma consecPairs_sum_sub :
    ∀ {l : List ℕ} (hl : l ≠ []), l.IsChain (· < ·) →
      ((consecPairs l).map (fun p ↦ p.2 - p.1)).sum = l.getLast hl - l.head hl
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp [consecPairs]
  | a :: b :: t, _, h => by
    rw [List.isChain_cons_cons] at h
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := consecPairs_sum_sub hbt h.2
    have hle := isChain_head_le_getLast hbt h.2
    simp only [consecPairs, List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons hbt]
    rw [ih]
    simp only [List.head_cons] at hle ⊢
    omega

private lemma consecPairs_head_le :
    ∀ {l : List ℕ} (hl : l ≠ []), l.IsChain (· < ·) → ∀ p ∈ consecPairs l, l.head hl ≤ p.1
  | [], hl, _, _ => absurd rfl hl
  | [_], _, _, _ => by simp [consecPairs]
  | a :: b :: u, _, h, p => by
    rw [List.isChain_cons_cons] at h
    intro hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_rfl
    · exact le_trans (le_of_lt h.1) (consecPairs_head_le (List.cons_ne_nil b u) h.2 p hp)

private lemma consecPairs_existsUnique_cover :
    ∀ {l : List ℕ} (hl : l ≠ []), l.IsChain (· < ·) → ∀ t : ℕ,
      l.head hl < t → t ≤ l.getLast hl → ∃! p, p ∈ consecPairs l ∧ p.1 < t ∧ t ≤ p.2
  | [], hl, _, _, _, _ => absurd rfl hl
  | [_], _, _, _, h1, h2 => by simp at h1 h2; omega
  | a :: b :: u, _, h, t, h1, h2 => by
    rw [List.isChain_cons_cons] at h
    have hbu : b :: u ≠ [] := List.cons_ne_nil b u
    simp only [List.head_cons, List.getLast_cons hbu] at h1 h2
    by_cases htb : t ≤ b
    · refine ⟨(a, b), ⟨by simp [consecPairs], h1, htb⟩, fun p ⟨hp, hp1, _⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · have := consecPairs_head_le hbu h.2 p hp; simp at this; omega
    · push Not at htb
      obtain ⟨p, ⟨hpm, hp1, hp2⟩, huniq⟩ := consecPairs_existsUnique_cover hbu h.2 t htb h2
      refine ⟨p, ⟨by simp [consecPairs, hpm], hp1, hp2⟩, fun q ⟨hq, hq1, hq2⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact huniq q ⟨hq, hq1, hq2⟩

private lemma list_sum_nonneg : ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => le_rfl
  | a :: _, h => add_nonneg (h a (List.mem_cons_self ..))
      (list_sum_nonneg fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-! ### Segmentations -/

/-- A change-point segmentation of the discrete time horizon `[0, n]`, given by a finite set `pts`
of interior change points strictly between `0` and `n`. -/
@[ext]
structure Segmentation (n : ℕ) where
  /-- Interior change points `τ₁ < ... < τ_K` in `(0, n)`. -/
  pts : Finset ℕ
  /-- Every interior change point lies strictly between `0` and `n`. -/
  subset_Ioo : pts ⊆ Finset.Ioo 0 n

namespace Segmentation

variable {n : ℕ}

/-- Every change point in a segmentation of `[0, n]` is strictly positive. -/
lemma pos_of_mem (𝒯 : Segmentation n) {x : ℕ} (hx : x ∈ 𝒯.pts) : 0 < x :=
  (Finset.mem_Ioo.mp (𝒯.subset_Ioo hx)).1

/-- Every change point in a segmentation of `[0, n]` is strictly less than `n`. -/
lemma lt_of_mem (𝒯 : Segmentation n) {x : ℕ} (hx : x ∈ 𝒯.pts) : x < n :=
  (Finset.mem_Ioo.mp (𝒯.subset_Ioo hx)).2

/-- The ordered boundary list `0 :: sort(pts) ++ [n]`, representing
`τ₀ = 0, τ₁, ..., τ_K, τ_{K+1} = n`. -/
@[expose] def boundaries (𝒯 : Segmentation n) : List ℕ :=
  0 :: 𝒯.pts.sort (· ≤ ·) ++ [n]

lemma boundaries_def (𝒯 : Segmentation n) :
    𝒯.boundaries = 0 :: 𝒯.pts.sort (· ≤ ·) ++ [n] := rfl

/-- The list of consecutive segments `(τ_j, τ_{j+1})` for `j = 0, ..., K`. -/
@[expose] def segments (𝒯 : Segmentation n) : List (ℕ × ℕ) :=
  𝒯.boundaries.zip 𝒯.boundaries.tail

lemma segments_def (𝒯 : Segmentation n) :
    𝒯.segments = 𝒯.boundaries.zip 𝒯.boundaries.tail := rfl

private lemma boundaries_ne_nil (𝒯 : Segmentation n) : 𝒯.boundaries ≠ [] := by
  simp [boundaries]

private lemma boundaries_head (𝒯 : Segmentation n) :
    𝒯.boundaries.head 𝒯.boundaries_ne_nil = 0 := by
  simp [boundaries]

private lemma boundaries_getLast (𝒯 : Segmentation n) :
    𝒯.boundaries.getLast 𝒯.boundaries_ne_nil = n := by
  simp [boundaries]

private lemma boundaries_isChain_lt (𝒯 : Segmentation n) (hn : 0 < n) :
    𝒯.boundaries.IsChain (· < ·) := by
  have hsort : (𝒯.pts.sort (· ≤ ·)).IsChain (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp (𝒯.pts.pairwise_sort (· ≤ ·)) i j hi hj hij)
        fun heq ↦ ne_of_lt hij <| congrArg Fin.val <|
          (List.nodup_iff_injective_getElem.mp (𝒯.pts.sort_nodup (· ≤ ·))) (a₁ := ⟨i, hi⟩)
            (a₂ := ⟨j, hj⟩) heq).isChain
  have h0 : (0 :: 𝒯.pts.sort (· ≤ ·)).IsChain (· < ·) := by
    cases hs : 𝒯.pts.sort (· ≤ ·) with
    | nil => simp
    | cons a l =>
      rw [List.isChain_cons_cons]
      exact ⟨𝒯.pos_of_mem ((Finset.mem_sort (· ≤ ·)).mp (by simp [hs])), by simpa [hs] using hsort⟩
  exact List.IsChain.append h0 (List.isChain_singleton n) fun x hx y hy ↦ by
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst hy
    rcases List.mem_cons.mp (List.mem_of_getLast? hx) with rfl | hx'
    · exact hn
    · exact 𝒯.lt_of_mem ((Finset.mem_sort (· ≤ ·)).mp hx')

/-- A segmentation with `K = 𝒯.pts.card` interior change points has `K + 1` segments. -/
@[simp, grind =]
theorem segments_length (𝒯 : Segmentation n) : 𝒯.segments.length = 𝒯.pts.card + 1 := by
  rw [segments, ← consecPairs_eq_zip_tail, consecPairs_length 𝒯.boundaries_ne_nil]
  simp [boundaries, Finset.length_sort]

/-- For `0 < n`, every segment `(a, b)` of `𝒯` has positive length (`a < b`). -/
theorem segments_strict_lt (𝒯 : Segmentation n) (hn : 0 < n) :
    ∀ p ∈ 𝒯.segments, p.1 < p.2 := by
  rw [segments, ← consecPairs_eq_zip_tail]
  exact consecPairs_strict_lt (𝒯.boundaries_isChain_lt hn)

/-- For `0 < n`, the segment lengths sum to the horizon `n`. -/
theorem segments_sum_len (𝒯 : Segmentation n) (hn : 0 < n) :
    (𝒯.segments.map (fun p ↦ p.2 - p.1)).sum = n := by
  rw [segments, ← consecPairs_eq_zip_tail,
    consecPairs_sum_sub 𝒯.boundaries_ne_nil (𝒯.boundaries_isChain_lt hn)]
  simp [boundaries_head, boundaries_getLast]

/-- For `0 < n`, every time index `t ∈ {1, ..., n}` belongs to a unique half-open segment
`(a, b]` of `𝒯`. -/
theorem segments_disjoint_cover (𝒯 : Segmentation n) (hn : 0 < n) (t : ℕ)
    (h1 : 1 ≤ t) (h2 : t ≤ n) :
    ∃! p, p ∈ 𝒯.segments ∧ p.1 < t ∧ t ≤ p.2 := by
  rw [segments, ← consecPairs_eq_zip_tail]
  exact consecPairs_existsUnique_cover 𝒯.boundaries_ne_nil (𝒯.boundaries_isChain_lt hn) t
    (by rw [boundaries_head]; omega) (by rw [boundaries_getLast]; exact h2)

/-- The trivial segmentation with no interior change points (`pts = ∅`). -/
@[expose] def empty (n : ℕ) : Segmentation n where
  pts := ∅
  subset_Ioo := Finset.empty_subset _

@[simp, grind =]
lemma empty_pts (n : ℕ) : (empty n).pts = ∅ := rfl

@[simp, grind =]
lemma empty_segments (n : ℕ) : (empty n).segments = [(0, n)] := by
  simp [segments, boundaries, empty]

/-- The finest segmentation containing every interior index `1, ..., n - 1`. -/
@[expose] def full (n : ℕ) : Segmentation n where
  pts := Finset.Ioo 0 n
  subset_Ioo := Finset.Subset.refl _

@[simp, grind =]
lemma full_pts (n : ℕ) : (full n).pts = Finset.Ioo 0 n := rfl

/-- The full segmentation of `[0, n]` has `n - 1` interior change points. -/
lemma full_pts_card (n : ℕ) : (full n).pts.card = n - 1 := by
  simp [full, Nat.card_Ioo]

/-- Extend a segmentation `𝒯` of `[0, s]` to `[0, t]` by appending a new final change point at
`s` (`0 < s < t`) and the terminal segment `(s, t)`. -/
@[expose]
def extend {s t : ℕ} (𝒯 : Segmentation s) (hs : 0 < s) (hst : s < t) : Segmentation t where
  pts := insert s 𝒯.pts
  subset_Ioo := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Ioo.mpr ⟨hs, hst⟩
    · exact Finset.mem_Ioo.mpr ⟨𝒯.pos_of_mem hx, lt_trans (𝒯.lt_of_mem hx) hst⟩

@[simp, grind =]
lemma extend_pts {s t : ℕ} (𝒯 : Segmentation s) (hs : 0 < s) (hst : s < t) :
    (𝒯.extend hs hst).pts = insert s 𝒯.pts := rfl

/-- No index `x ≥ s` belongs to a segmentation of `[0, s]`. -/
lemma notMem_pts_of_le {s : ℕ} (𝒯 : Segmentation s) {x : ℕ} (hx : s ≤ x) : x ∉ 𝒯.pts :=
  fun h ↦ not_lt_of_ge hx (𝒯.lt_of_mem h)

/-- Extending a segmentation of `[0, s]` to `[0, t]` increments the number of change points
by `1`. -/
@[grind =]
lemma extend_pts_card {s t : ℕ} (𝒯 : Segmentation s) (hs : 0 < s) (hst : s < t) :
    (𝒯.extend hs hst).pts.card = 𝒯.pts.card + 1 := by
  rw [extend_pts, Finset.card_insert_of_notMem (𝒯.notMem_pts_of_le le_rfl)]

private lemma sort_insert_of_gt {S : Finset ℕ} {s : ℕ} (hgt : ∀ x ∈ S, x < s) :
    (insert s S).sort (· ≤ ·) = S.sort (· ≤ ·) ++ [s] := by
  have hpw : (S.sort (· ≤ ·) ++ [s]).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨S.pairwise_sort (· ≤ ·), List.pairwise_singleton _ _,
      fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact le_of_lt (hgt a ((Finset.mem_sort (· ≤ ·)).mp ha))⟩
  have hnd : (S.sort (· ≤ ·) ++ [s]).Nodup :=
    List.nodup_append.mpr ⟨S.sort_nodup (· ≤ ·), List.nodup_singleton s,
      fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact ne_of_lt (hgt a ((Finset.mem_sort (· ≤ ·)).mp ha))⟩
  have hperm : List.Perm ((insert s S).sort (· ≤ ·)) (S.sort (· ≤ ·) ++ [s]) :=
    (List.perm_ext_iff_of_nodup ((insert s S).sort_nodup (· ≤ ·)) hnd).mpr fun x ↦ by
      simp [Finset.mem_sort, or_comm]
  exact hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx ↦ le_antisymm hxy hyx)
    ((insert s S).pairwise_sort (· ≤ ·)) hpw

/-- Extending a segmentation appends the new endpoint `t` to its boundary list. -/
lemma extend_boundaries {s t : ℕ} (𝒯 : Segmentation s) (hs : 0 < s) (hst : s < t) :
    (𝒯.extend hs hst).boundaries = 𝒯.boundaries ++ [t] := by
  simp only [boundaries, extend_pts]
  rw [sort_insert_of_gt (fun x hx ↦ 𝒯.lt_of_mem hx)]
  simp [List.cons_append, List.append_assoc]

/-- Extending a segmentation `𝒯` of `[0, s]` to `[0, t]` appends `(s, t)` to its segment list. -/
@[simp, grind =]
theorem extend_segments {s t : ℕ} (𝒯 : Segmentation s) (hs : 0 < s) (hst : s < t) :
    (𝒯.extend hs hst).segments = 𝒯.segments ++ [(s, t)] := by
  rw [segments, segments, ← consecPairs_eq_zip_tail, ← consecPairs_eq_zip_tail,
    extend_boundaries, consecPairs_append_singleton 𝒯.boundaries_ne_nil t,
    𝒯.boundaries_getLast]

/-- Remove the largest interior change point `s = 𝒯.pts.max' hne` from a nonempty segmentation
`𝒯` of `[0, t]`, producing a segmentation of `[0, s]`. -/
@[expose] def splitLast {t : ℕ} (𝒯 : Segmentation t) (hne : 𝒯.pts.Nonempty) :
    Segmentation (𝒯.pts.max' hne) where
  pts := 𝒯.pts.erase (𝒯.pts.max' hne)
  subset_Ioo := fun x hx ↦ by
    rw [Finset.mem_erase] at hx
    exact Finset.mem_Ioo.mpr
      ⟨𝒯.pos_of_mem hx.2, lt_of_le_of_ne (Finset.le_max' _ _ hx.2) hx.1⟩

/-- The largest interior change point of a nonempty segmentation is strictly positive. -/
lemma splitLast_pos {t : ℕ} (𝒯 : Segmentation t) (hne : 𝒯.pts.Nonempty) :
    0 < 𝒯.pts.max' hne :=
  𝒯.pos_of_mem (Finset.max'_mem _ hne)

/-- The largest interior change point of a nonempty segmentation of `[0, t]` is strictly less
than `t`. -/
lemma splitLast_lt {t : ℕ} (𝒯 : Segmentation t) (hne : 𝒯.pts.Nonempty) :
    𝒯.pts.max' hne < t :=
  𝒯.lt_of_mem (Finset.max'_mem _ hne)

/-- Every segmentation with at least one interior change point splits canonically as the
extension of its prefix `splitLast` by its last change point `max'`. -/
theorem extend_splitLast {t : ℕ} (𝒯 : Segmentation t) (hne : 𝒯.pts.Nonempty) :
    (𝒯.splitLast hne).extend (𝒯.splitLast_pos hne) (𝒯.splitLast_lt hne) = 𝒯 := by
  ext x
  simp only [extend_pts, splitLast, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ Finset.max'_mem _ hne) And.right,
    fun hx ↦ if h : x = 𝒯.pts.max' hne then Or.inl h else Or.inr ⟨h, hx⟩⟩

/-- Decidable equality on `Segmentation n`, inherited from equality of underlying `Finset ℕ`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (Segmentation n) := fun a b ↦
  decidable_of_iff (a.pts = b.pts) Segmentation.ext_iff.symm

/-- Constructive finite enumeration of all segmentations of `[0, n]`. -/
@[expose] def allSegmentations (n : ℕ) : Finset (Segmentation n) :=
  (Finset.Ioo 0 n).powerset.attach.image
    (fun s ↦ ⟨s.1, Finset.mem_powerset.mp s.2⟩)

/-- Every segmentation of `[0, n]` belongs to `allSegmentations n`. -/
lemma mem_allSegmentations (𝒯 : Segmentation n) : 𝒯 ∈ allSegmentations n := by
  simp only [allSegmentations, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨𝒯.pts, Finset.mem_powerset.mpr 𝒯.subset_Ioo, rfl⟩

/-- `allSegmentations n` is always nonempty, since it contains `empty n`. -/
lemma allSegmentations_nonempty (n : ℕ) : (allSegmentations n).Nonempty :=
  ⟨empty n, mem_allSegmentations (empty n)⟩

/-- `Fintype` instance on `Segmentation n` backed by `allSegmentations n`. -/
instance instFintype (n : ℕ) : Fintype (Segmentation n) where
  elems := allSegmentations n
  complete := mem_allSegmentations

end Segmentation

/-! ### Segment Cost, Penalized and Regularized Objectives -/

section Objectives

/-- Total segment cost `V(𝒯) = ∑_{j=0}^K c(τ_j, τ_{j+1})` over all `K + 1` segments of `𝒯`. -/
@[expose] def segCost (c : ℕ → ℕ → ℝ) {n : ℕ} (𝒯 : Segmentation n) : ℝ :=
  (𝒯.segments.map (fun p ↦ c p.1 p.2)).sum

lemma segCost_def (c : ℕ → ℕ → ℝ) {n : ℕ} (𝒯 : Segmentation n) :
    segCost c 𝒯 = (𝒯.segments.map (fun p ↦ c p.1 p.2)).sum := rfl

@[simp, grind =]
lemma segCost_empty (c : ℕ → ℕ → ℝ) (n : ℕ) :
    segCost c (Segmentation.empty n) = c 0 n := by simp [segCost]

@[simp, grind =]
lemma segCost_extend (c : ℕ → ℕ → ℝ) {s t : ℕ} (𝒯 : Segmentation s)
    (hs : 0 < s) (hst : s < t) :
    segCost c (𝒯.extend hs hst) = segCost c 𝒯 + c s t := by simp [segCost]

/-- Linearly penalized objective `V(𝒯) + β |𝒯|` for change point detection. -/
@[expose] def penalizedObj (c : ℕ → ℕ → ℝ) (β : ℝ) {n : ℕ} (𝒯 : Segmentation n) : ℝ :=
  segCost c 𝒯 + β * (𝒯.pts.card : ℝ)

lemma penalizedObj_def (c : ℕ → ℕ → ℝ) (β : ℝ) {n : ℕ} (𝒯 : Segmentation n) :
    penalizedObj c β 𝒯 = segCost c 𝒯 + β * (𝒯.pts.card : ℝ) := rfl

@[simp, grind =]
lemma penalizedObj_empty (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) :
    penalizedObj c β (Segmentation.empty n) = c 0 n := by simp [penalizedObj]

@[simp, grind =]
lemma penalizedObj_extend (c : ℕ → ℕ → ℝ) (β : ℝ) {s t : ℕ} (𝒯 : Segmentation s)
    (hs : 0 < s) (hst : s < t) :
    penalizedObj c β (𝒯.extend hs hst) = penalizedObj c β 𝒯 + c s t + β := by
  simp only [penalizedObj, segCost_extend, Segmentation.extend_pts_card, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Regularized objective `V(𝒯) + β |𝒯| + γ · reg(𝒯)` for change point detection. -/
@[expose] def regularizedObj (c : ℕ → ℕ → ℝ) (β γ : ℝ) {n : ℕ} (reg : Segmentation n → ℝ)
    (𝒯 : Segmentation n) : ℝ :=
  segCost c 𝒯 + β * (𝒯.pts.card : ℝ) + γ * reg 𝒯

lemma regularizedObj_def (c : ℕ → ℕ → ℝ) (β γ : ℝ) {n : ℕ} (reg : Segmentation n → ℝ)
    (𝒯 : Segmentation n) :
    regularizedObj c β γ reg 𝒯 = segCost c 𝒯 + β * (𝒯.pts.card : ℝ) + γ * reg 𝒯 := rfl

@[simp, grind =]
lemma regularizedObj_zero_gamma (c : ℕ → ℕ → ℝ) (β : ℝ) {n : ℕ} (reg : Segmentation n → ℝ)
    (𝒯 : Segmentation n) :
    regularizedObj c β 0 reg 𝒯 = penalizedObj c β 𝒯 := by
  calc
    regularizedObj c β 0 reg 𝒯
        = segCost c 𝒯 + β * (𝒯.pts.card : ℝ) + 0 * reg 𝒯 := rfl
    _ = penalizedObj c β 𝒯 := by simp [penalizedObj]

/-- Segment cost restricted to the tail segments `j = 1, ..., K`, omitting the initial segment
`[0, τ₁]`. -/
@[expose] def sourceSumCost (c : ℕ → ℕ → ℝ) {n : ℕ} (𝒯 : Segmentation n) : ℝ :=
  (𝒯.segments.tail.map (fun p ↦ c p.1 p.2)).sum

/-- Definitional unfolding of `ChangePoint.sourceSumCost`. -/
lemma sourceSumCost_def (c : ℕ → ℕ → ℝ) {n : ℕ} (𝒯 : Segmentation n) :
    sourceSumCost c 𝒯 = (𝒯.segments.tail.map (fun p ↦ c p.1 p.2)).sum := rfl

/-- Counterexample showing that summing only over tail segments `j = 1, ..., K` omits the initial
segment `[0, τ₁]`: for `n = 4`, length cost `c(a, b) = b - a`, and the empty segmentation `𝒯 = ∅`,
`sourceSumCost` evaluates to `0` while the full segment cost `segCost` evaluates to `4 ≠ 0`. -/
theorem erratum_opt_problem_missing_first_segment :
    let c : ℕ → ℕ → ℝ := fun a b ↦ (b - a : ℝ)
    sourceSumCost c (Segmentation.empty 4) = 0 ∧
      segCost c (Segmentation.empty 4) = 4 ∧
      sourceSumCost c (Segmentation.empty 4) ≠ segCost c (Segmentation.empty 4) := by
  simp [sourceSumCost, segCost]

/-- Optimal penalized objective value `F(n) = min_{𝒯} (V(𝒯) + β |𝒯|)` over all segmentations
of `[0, n]`. -/
@[expose] noncomputable def optVal (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (Segmentation.allSegmentations n).inf' (Segmentation.allSegmentations_nonempty n)
    (penalizedObj c β)

lemma optVal_def (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) :
    optVal c β n = (Segmentation.allSegmentations n).inf'
      (Segmentation.allSegmentations_nonempty n) (penalizedObj c β) := rfl

/-- The optimal value `optVal c β n` is a lower bound on the penalized objective of every
segmentation of `[0, n]`. -/
theorem optVal_le (c : ℕ → ℕ → ℝ) (β : ℝ) {n : ℕ} (𝒯 : Segmentation n) :
    optVal c β n ≤ penalizedObj c β 𝒯 :=
  Finset.inf'_le _ (Segmentation.mem_allSegmentations 𝒯)

/-- The optimal value `optVal c β n` is bounded above by the single-segment cost `c 0 n`. -/
lemma optVal_le_cost (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) :
    optVal c β n ≤ c 0 n := by
  simpa using optVal_le c β (Segmentation.empty n)

/-- Since there are finitely many segmentations of `[0, n]`, an optimal segmentation achieving
`optVal c β n` always exists. -/
theorem exists_optimal_segmentation (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) :
    ∃ 𝒯 : Segmentation n, penalizedObj c β 𝒯 = optVal c β n := by
  obtain ⟨𝒯, _, h𝒯⟩ := Finset.exists_mem_eq_inf' (Segmentation.allSegmentations_nonempty n)
    (penalizedObj c β)
  exact ⟨𝒯, h𝒯.symm⟩

/-- Bellman / Optimal Partitioning recursion: `optVal c β n` equals the minimum of the
no-change-point cost `c 0 n` and `inf_{0 < s < n} (optVal c β s + c s n + β)` when
`(0, n)` is nonempty, and `c 0 n` otherwise. -/
theorem optVal_eq_min_split (c : ℕ → ℕ → ℝ) (β : ℝ) (n : ℕ) :
    optVal c β n =
      if h : (Finset.Ioo 0 n).Nonempty then
        min (c 0 n) ((Finset.Ioo 0 n).inf' h (fun s ↦ optVal c β s + c s n + β))
      else
        c 0 n := by
  split_ifs with h
  · apply le_antisymm
    · rw [le_min_iff]
      refine ⟨optVal_le_cost c β n, ?_⟩
      rw [Finset.le_inf'_iff]
      intro s hs
      obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation c β s
      have hs' := Finset.mem_Ioo.mp hs
      calc optVal c β n ≤ penalizedObj c β (𝒯.extend hs'.1 hs'.2) := optVal_le c β _
        _ = optVal c β s + c s n + β := by rw [penalizedObj_extend, h𝒯]
    · obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation c β n
      rw [← h𝒯]
      by_cases hne : 𝒯.pts.Nonempty
      · refine le_trans (min_le_right _ _) (le_trans (Finset.inf'_le
          (fun s ↦ optVal c β s + c s n + β)
          (Finset.mem_Ioo.mpr ⟨𝒯.splitLast_pos hne, 𝒯.splitLast_lt hne⟩)) ?_)
        have hobj : penalizedObj c β 𝒯 =
            penalizedObj c β (𝒯.splitLast hne) + c (𝒯.pts.max' hne) n + β := by
          conv_lhs => rw [← 𝒯.extend_splitLast hne]
          exact penalizedObj_extend c β _ _ _
        linarith [optVal_le c β (𝒯.splitLast hne)]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have heq : 𝒯 = Segmentation.empty n := by ext x; simp [hne]
        rw [heq, penalizedObj_empty]
        exact min_le_left _ _
  · apply le_antisymm (optVal_le_cost c β n)
    obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation c β n
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have heq : 𝒯 = Segmentation.empty n := by
      ext x; simp only [Segmentation.empty_pts, Finset.notMem_empty, iff_false]
      exact fun hx ↦ by have := 𝒯.subset_Ioo hx; simp [h] at this
    rw [← h𝒯, heq, penalizedObj_empty]

/-- Monotonicity of the optimal change-point count in the linear penalty parameter: increasing
`β` cannot increase the number of change points in an optimal segmentation. -/
theorem optimal_card_anti_penalty {c : ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {n : ℕ}
    {𝒯₁ 𝒯₂ : Segmentation n}
    (h1 : penalizedObj c β₁ 𝒯₁ = optVal c β₁ n)
    (h2 : penalizedObj c β₂ 𝒯₂ = optVal c β₂ n)
    (hβ : β₁ < β₂) :
    𝒯₂.pts.card ≤ 𝒯₁.pts.card := by
  have hle1 : penalizedObj c β₁ 𝒯₁ ≤ penalizedObj c β₁ 𝒯₂ := h1 ▸ optVal_le c β₁ 𝒯₂
  have hle2 : penalizedObj c β₂ 𝒯₂ ≤ penalizedObj c β₂ 𝒯₁ := h2 ▸ optVal_le c β₂ 𝒯₁
  simp only [penalizedObj] at hle1 hle2
  have hmul : (β₂ - β₁) * ((𝒯₂.pts.card : ℝ) - (𝒯₁.pts.card : ℝ)) ≤ 0 := by linarith
  exact_mod_cast sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hβ))

/-- Superadditivity of a segment cost function with constant `K`: splitting `(a, d)` at any
intermediate point `b` reduces the cost by at least `K`, i.e., `c(a, b) + c(b, d) + K ≤ c(a, d)`. -/
def IsSuperadditive (c : ℕ → ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ a b d : ℕ, a < b → b < d → c a b + c b d + K ≤ c a d

lemma isSuperadditive_iff (c : ℕ → ℕ → ℝ) (K : ℝ) :
    IsSuperadditive c K ↔ ∀ a b d : ℕ, a < b → b < d → c a b + c b d + K ≤ c a d := Iff.rfl

private lemma segCost_full_le_single {c : ℕ → ℕ → ℝ} (hc : IsSuperadditive c 0) :
    ∀ {a b : ℕ}, a < b →
      ((List.range (b - a)).map (fun k ↦ c (a + k) (a + k + 1))).sum ≤ c a b := by
  intro a b hab
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m + 1 := ⟨b - a - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : a + (m + 1) + 1 - a = (m + 1) + 1 := by omega
    rw [hsub, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hih : ((List.range (m + 1)).map (fun k ↦ c (a + k) (a + k + 1))).sum ≤
        c a (a + m + 1) := by
      have hm : a + m + 1 - a = m + 1 := by omega
      simpa [hm] using ih (by omega)
    have hsup := hc a (a + m + 1) (a + (m + 1) + 1) (by omega) (by omega)
    have hc_eq : c (a + (m + 1)) (a + (m + 1) + 1) = c (a + m + 1) (a + (m + 1) + 1) :=
      congrArg₂ c (by omega) rfl
    linarith

private lemma full_segments_eq_range (n : ℕ) (hn : 0 < n) :
    (Segmentation.full n).segments = (List.range n).map (fun k ↦ (k, k + 1)) := by
  have hioo : (Finset.Ioo 0 n).sort (· ≤ ·) = (List.range (n - 1)).map (· + 1) := by
    have hpw : ((List.range (n - 1)).map (· + 1)).Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ by omega)
    have hnd : ((List.range (n - 1)).map (· + 1)).Nodup :=
      List.nodup_range.map fun _ _ h ↦ by omega
    have hperm : List.Perm ((Finset.Ioo 0 n).sort (· ≤ ·))
        ((List.range (n - 1)).map (· + 1)) :=
      (List.perm_ext_iff_of_nodup ((Finset.Ioo 0 n).sort_nodup (· ≤ ·)) hnd).mpr fun x ↦ by
        simp only [Finset.mem_sort, Finset.mem_Ioo, List.mem_map, List.mem_range]
        exact ⟨fun ⟨h0, hxn⟩ ↦ ⟨x - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx ↦ le_antisymm hxy hyx)
      ((Finset.Ioo 0 n).pairwise_sort (· ≤ ·)) hpw
  have hbound : (Segmentation.full n).boundaries = List.range (n + 1) := by
    simp only [Segmentation.boundaries, Segmentation.full_pts, hioo]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    rw [List.range_succ, hr]
  rw [Segmentation.segments, ← consecPairs_eq_zip_tail, hbound]
  clear hioo hbound hn
  induction n with
  | zero => simp [consecPairs]
  | succ m ih =>
    have hne : List.range (m + 1) ≠ [] := by simp
    have hlast : (List.range (m + 1)).getLast hne = m := by simp [List.range_succ]
    rw [List.range_succ (n := m + 1), consecPairs_append_singleton hne (m + 1), hlast, ih,
      List.range_succ (n := m), List.map_append, List.map_singleton]

private lemma range_split_sum (f : ℕ → ℝ) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    ((List.range (d - a)).map (fun k ↦ f (a + k))).sum =
      ((List.range (b - a)).map (fun k ↦ f (a + k))).sum +
      ((List.range (d - b)).map (fun k ↦ f (b + k))).sum := by
  have hlen : d - a = (b - a) + (d - b) := by omega
  rw [hlen, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 2
  exact List.map_congr_left fun k _ ↦ by simp only [Function.comp_def]; congr 1; omega

private lemma segCost_full_le_any {c : ℕ → ℕ → ℝ} (hc : IsSuperadditive c 0) :
    ∀ {n : ℕ}, 0 < n → ∀ (𝒯 : Segmentation n),
      segCost c (Segmentation.full n) ≤ segCost c 𝒯 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn 𝒯
    have hfull : ∀ m (hm : 0 < m), segCost c (Segmentation.full m) =
        ((List.range m).map (fun k ↦ c k (k + 1))).sum := fun m hm ↦ by
      simp [segCost, full_segments_eq_range m hm, List.map_map, Function.comp_def]
    rw [hfull n hn]
    by_cases hne : 𝒯.pts.Nonempty
    · let s := 𝒯.pts.max' hne
      have hs0 := 𝒯.splitLast_pos hne
      have hsn := 𝒯.splitLast_lt hne
      have hcost : segCost c 𝒯 = segCost c (𝒯.splitLast hne) + c s n := by
        conv_lhs => rw [← 𝒯.extend_splitLast hne]
        exact segCost_extend c _ hs0 hsn
      rw [hcost]
      have hih := ih s hsn hs0 (𝒯.splitLast hne)
      rw [hfull s hs0] at hih
      have htail := segCost_full_le_single hc hsn
      have hsum := range_split_sum (fun k ↦ c k (k + 1)) (Nat.zero_le s) (le_of_lt hsn)
      simp only [Nat.sub_zero, zero_add] at hsum
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have heq : 𝒯 = Segmentation.empty n := by ext x; simp [hne]
      rw [heq, segCost_empty]
      simpa using segCost_full_le_single hc hn

/-- Under zero penalty (`β = 0`) and superadditivity (`IsSuperadditive c 0`), the full
segmentation inserting every interior point achieves the optimal objective value. -/
theorem full_optimal_of_superadditive_zero_penalty {c : ℕ → ℕ → ℝ} {n : ℕ}
    (hc : IsSuperadditive c 0) (hn : 0 < n) :
    penalizedObj c 0 (Segmentation.full n) = optVal c 0 n := by
  apply le_antisymm _ (optVal_le c 0 (Segmentation.full n))
  obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation c 0 n
  rw [← h𝒯]
  simpa [penalizedObj] using segCost_full_le_any hc hn 𝒯

/-- If segment costs are nonnegative on positive-length intervals and `c 0 n < β`, then the
empty segmentation is the unique minimizer of `penalizedObj c β`. -/
theorem empty_unique_optimal_of_large_penalty {c : ℕ → ℕ → ℝ} {β : ℝ} {n : ℕ}
    (hnonneg : ∀ a b : ℕ, a < b → 0 ≤ c a b) (hn : 0 < n) (hβ : c 0 n < β) :
    penalizedObj c β (Segmentation.empty n) = optVal c β n ∧
      ∀ 𝒯 : Segmentation n, penalizedObj c β 𝒯 = optVal c β n →
        𝒯 = Segmentation.empty n := by
  have hstrict : ∀ 𝒯 : Segmentation n, 𝒯 ≠ Segmentation.empty n →
      penalizedObj c β (Segmentation.empty n) < penalizedObj c β 𝒯 := by
    intro 𝒯 hne
    have hcard : (1 : ℝ) ≤ (𝒯.pts.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Finset.card_ne_zero.mpr <|
        Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hne (by ext x; simp [hempty])
    have hseg_nonneg : 0 ≤ segCost c 𝒯 :=
      list_sum_nonneg fun r hr ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact hnonneg p.1 p.2 (𝒯.segments_strict_lt hn p hp)
    have hβ_pos : 0 < β := lt_of_le_of_lt (hnonneg 0 n hn) hβ
    rw [penalizedObj_empty, penalizedObj]
    nlinarith
  have hopt : penalizedObj c β (Segmentation.empty n) = optVal c β n := by
    apply le_antisymm _ (optVal_le c β (Segmentation.empty n))
    obtain ⟨𝒯, h𝒯⟩ := exists_optimal_segmentation c β n
    rw [← h𝒯]
    exact if heq : 𝒯 = Segmentation.empty n then by rw [heq] else le_of_lt (hstrict 𝒯 heq)
  exact ⟨hopt, fun 𝒯 h𝒯 ↦ by_contra fun hne ↦ by linarith [hstrict 𝒯 hne]⟩

end Objectives

/-! ### PELT Pruning Rule and Exact PELT Dynamic Programming -/

section PELT

/-- PELT pruning soundness: under `IsSuperadditive c K`, if `F(s) + c(s, t) + K ≥ F(t)` for
`s < t < u`, then extending from `t` to `u` is no worse than extending from `s` to `u`. -/
theorem pelt_pruning_sound {c : ℕ → ℕ → ℝ} {β K : ℝ} {s t u : ℕ}
    (hc : IsSuperadditive c K) (hst : s < t) (htu : t < u)
    (hprune : optVal c β t ≤ optVal c β s + c s t + K) :
    optVal c β t + c t u + β ≤ optVal c β s + c s u + β := by
  linarith [hc s t u hst htu]

/-- Strict PELT pruning: under `IsSuperadditive c K`, if `F(t) < F(s) + c(s, t) + K` for
`0 < s < t < u`, then `s` cannot be the last change point (`max'`) of any optimal segmentation
of `[0, u]`. -/
theorem pelt_pruning_strict {c : ℕ → ℕ → ℝ} {β K : ℝ} {s t u : ℕ}
    (hc : IsSuperadditive c K) (hs : 0 < s) (hst : s < t) (htu : t < u)
    (hprune : optVal c β t < optVal c β s + c s t + K)
    (𝒯 : Segmentation u) (hne : 𝒯.pts.Nonempty) (hlast : 𝒯.pts.max' hne = s) :
    optVal c β u < penalizedObj c β 𝒯 := by
  obtain ⟨𝒯t, h𝒯t⟩ := exists_optimal_segmentation c β t
  have hcand : optVal c β u ≤ optVal c β t + c t u + β := by
    calc optVal c β u ≤ penalizedObj c β (𝒯t.extend (lt_trans hs hst) htu) := optVal_le c β _
      _ = optVal c β t + c t u + β := by rw [penalizedObj_extend, h𝒯t]
  have hobj : penalizedObj c β 𝒯 =
      penalizedObj c β (𝒯.splitLast hne) + c (𝒯.pts.max' hne) u + β := by
    conv_lhs => rw [← 𝒯.extend_splitLast hne]
    exact penalizedObj_extend c β _ _ _
  have hpre : optVal c β s ≤ penalizedObj c β (𝒯.splitLast hne) :=
    hlast ▸ optVal_le c β (𝒯.splitLast hne)
  have hcs : c (𝒯.pts.max' hne) u = c s u := congrArg (fun x ↦ c x u) hlast
  linarith [hc s t u hst htu]

/-- One step of the PELT candidate-set dynamic program, evaluating `F(t)` from the active
candidate set `R` and updating `R` by pruning all `s ∈ R` with `F(s) + c(s, t) + K ≥ F(t)`
before inserting `t`. -/
@[expose] noncomputable def peltStep (c : ℕ → ℕ → ℝ) (β K : ℝ) (t : ℕ)
    (st : (ℕ → ℝ) × Finset ℕ) : (ℕ → ℝ) × Finset ℕ :=
  let F := st.1
  let R := st.2
  let ft : ℝ :=
    if h : R.Nonempty then min (c 0 t) (R.inf' h (fun s ↦ F s + c s t + β)) else c 0 t
  (Function.update F t ft, insert t (R.filter (fun s ↦ F s + c s t + K < ft)))

/-- State `(F_n, R_n)` of the PELT dynamic program after processing time indices `1, ..., n`,
where `F_n(t)` stores the computed optimal value for `1 ≤ t ≤ n` and `R_n ⊆ {1, ..., n}` is the
unpruned set of candidate last change points for future horizons `u > n`. -/
@[expose] noncomputable def peltState (c : ℕ → ℕ → ℝ) (β K : ℝ) : ℕ → (ℕ → ℝ) × Finset ℕ
  | 0 => (fun _ ↦ 0, ∅)
  | n + 1 => peltStep c β K (n + 1) (peltState c β K n)

@[simp, grind =]
lemma peltState_zero (c : ℕ → ℕ → ℝ) (β K : ℝ) :
    peltState c β K 0 = (fun _ ↦ 0, ∅) := rfl

lemma peltState_succ (c : ℕ → ℕ → ℝ) (β K : ℝ) (n : ℕ) :
    peltState c β K (n + 1) = peltStep c β K (n + 1) (peltState c β K n) := rfl

/-- The PELT dynamic programming value at horizon `t`. -/
@[expose] noncomputable def peltDP (c : ℕ → ℕ → ℝ) (β K : ℝ) (t : ℕ) : ℝ :=
  (peltState c β K t).1 t

lemma peltDP_def (c : ℕ → ℕ → ℝ) (β K : ℝ) (t : ℕ) :
    peltDP c β K t = (peltState c β K t).1 t := rfl

private lemma peltState_invariant {c : ℕ → ℕ → ℝ} {β K : ℝ} (hc : IsSuperadditive c K) :
    ∀ n : ℕ,
      (∀ t : ℕ, 1 ≤ t → t ≤ n → (peltState c β K n).1 t = optVal c β t) ∧
      ((peltState c β K n).2 ⊆ Finset.Icc 1 n) ∧
      (∀ u : ℕ, n < u → ∀ s ∈ Finset.Icc 1 n,
        ∃ r ∈ (peltState c β K n).2,
          optVal c β r + c r u + β ≤ optVal c β s + c s u + β) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun t h1 h0 ↦ by omega, by simp [peltState], fun u _ s hs ↦ by simp at hs⟩
  | succ n ih =>
    rcases ih with ⟨ihF, ihSub, ihDom⟩
    rcases hst : peltState c β K n with ⟨F, R⟩
    rw [hst] at ihF ihSub ihDom
    rw [peltState_succ, hst]
    have hft_eq : (peltStep c β K (n + 1) (F, R)).1 (n + 1) = optVal c β (n + 1) := by
      simp only [peltStep, Function.update_self]
      rw [optVal_eq_min_split c β (n + 1)]
      have hR_Ioo : R ⊆ Finset.Ioo 0 (n + 1) := fun s hs ↦ by
        have := Finset.mem_Icc.mp (ihSub hs); exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      have hR_F : ∀ s ∈ R, F s = optVal c β s := fun s hs ↦ by
        have := Finset.mem_Icc.mp (ihSub hs); exact ihF s this.1 this.2
      by_cases hR : R.Nonempty
      · have hIoo : (Finset.Ioo 0 (n + 1)).Nonempty := hR.mono hR_Ioo
        rw [dite_eq_left_of_eq_true (eq_true hR), dite_eq_left_of_eq_true (eq_true hIoo)]
        congr 1
        apply le_antisymm
        · rw [Finset.le_inf'_iff]
          intro s hs
          have hsIcc : s ∈ Finset.Icc 1 n := by
            rw [Finset.mem_Ioo] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          obtain ⟨r, hrR, hdom⟩ := ihDom (n + 1) (Nat.lt_succ_self n) s hsIcc
          have hle := Finset.inf'_le (fun x ↦ F x + c x (n + 1) + β) hrR
          rw [hR_F r hrR] at hle
          exact le_trans hle hdom
        · rw [Finset.le_inf'_iff]
          intro r hr
          rw [hR_F r hr]
          exact Finset.inf'_le (fun s ↦ optVal c β s + c s (n + 1) + β) (hR_Ioo hr)
      · have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
        have hn0 : n = 0 := by_contra fun hne ↦ by
          obtain ⟨r, hr, _⟩ := ihDom (n + 1) (Nat.lt_succ_self n) 1
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          simp [hR_empty] at hr
        subst hn0
        have hIoo_empty : ¬ (Finset.Ioo 0 1).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_Ioo] at hx; omega
        rw [dite_eq_right_of_eq_false (eq_false hR),
          dite_eq_right_of_eq_false (eq_false hIoo_empty)]
    refine ⟨fun t h1 ht ↦ ?_, fun x hx ↦ ?_, fun u hu s hs ↦ ?_⟩
    · by_cases htn : t = n + 1
      · exact htn ▸ hft_eq
      · simp only [peltStep, Function.update_of_ne htn]
        exact ihF t h1 (by omega)
    · simp only [peltStep, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | ⟨hxR, _⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have := Finset.mem_Icc.mp (ihSub hxR); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · rw [Finset.mem_Icc] at hs
      by_cases hsn : s = n + 1
      · exact ⟨n + 1, by simp [peltStep], hsn ▸ le_rfl⟩
      · obtain ⟨r, hrR, hdom⟩ := ihDom u (by omega) s (Finset.mem_Icc.mpr ⟨hs.1, by omega⟩)
        have hrIcc := Finset.mem_Icc.mp (ihSub hrR)
        have hFr : F r = optVal c β r := ihF r hrIcc.1 hrIcc.2
        have hft_val : (if h : R.Nonempty then
            min (c 0 (n + 1)) (R.inf' h (fun s ↦ F s + c s (n + 1) + β)) else c 0 (n + 1)) =
            optVal c β (n + 1) := by simpa [peltStep] using hft_eq
        by_cases hkeep : F r + c r (n + 1) + K < optVal c β (n + 1)
        · exact ⟨r, by
            simp only [peltStep, Finset.mem_insert, Finset.mem_filter]
            exact Or.inr ⟨hrR, by rwa [hft_val]⟩, hdom⟩
        · push Not at hkeep
          rw [hFr] at hkeep
          exact ⟨n + 1, by simp [peltStep],
            le_trans (pelt_pruning_sound hc (β := β) (by omega) hu hkeep) hdom⟩

/-- Exact optimality of PELT: under `IsSuperadditive c K`, the pruned dynamic program `peltDP`
computes the exact optimal penalized objective value `optVal c β t` for every `t ≥ 1`. -/
theorem peltDP_eq_optVal {c : ℕ → ℕ → ℝ} {β K : ℝ} (hc : IsSuperadditive c K)
    {t : ℕ} (ht : 1 ≤ t) :
    peltDP c β K t = optVal c β t :=
  (peltState_invariant hc t).1 t ht le_rfl

end PELT

/-! ### Window-Sliding (WIN) Discrepancy and Peak Detection -/

section WindowSliding

/-- Window-sliding discrepancy `Disc(y_{t-w:t}, y_{t:t+w}) = c(t-w, t+w) - (c(t-w, t) + c(t, t+w))`
for half-window width `w` centered at `t`. -/
@[expose] def winDiscrepancy (c : ℕ → ℕ → ℝ) (w t : ℕ) : ℝ :=
  c (t - w) (t + w) - (c (t - w) t + c t (t + w))

lemma winDiscrepancy_def (c : ℕ → ℕ → ℝ) (w t : ℕ) :
    winDiscrepancy c w t = c (t - w) (t + w) - (c (t - w) t + c t (t + w)) := rfl

/-- Under superadditivity (`IsSuperadditive c 0`), the window-sliding discrepancy is nonnegative
for every positive half-window `w ≤ t`. -/
theorem winDiscrepancy_nonneg_of_superadditive {c : ℕ → ℕ → ℝ} {w t : ℕ}
    (hc : IsSuperadditive c 0) (hw : 0 < w) (hwt : w ≤ t) :
    0 ≤ winDiscrepancy c w t := by
  have hsup := hc (t - w) t (t + w) (by omega) (by omega)
  simp only [winDiscrepancy, add_zero] at hsup ⊢
  linarith

/-- Splitting the window `[t - w, t + w]` at its midpoint `t` reduces the cost by exactly
`winDiscrepancy c w t`. -/
theorem winDiscrepancy_eq_cost_reduction (c : ℕ → ℕ → ℝ) (w t : ℕ) :
    c (t - w) t + c t (t + w) = c (t - w) (t + w) - winDiscrepancy c w t := by
  simp only [winDiscrepancy]; ring

/-- A time index `t` is a thresholded local peak of score `f` with threshold `θ` and minimum
separation radius `dist` if `f(t) > θ` and `f(s) ≤ f(t)` for every `s ≠ t` with `|s - t| < dist`. -/
def IsThresholdPeak (f : ℕ → ℝ) (θ : ℝ) (dist : ℕ) (t : ℕ) : Prop :=
  θ < f t ∧ ∀ s : ℕ, s ≠ t → Int.natAbs ((s : ℤ) - (t : ℤ)) < dist → f s ≤ f t

lemma isThresholdPeak_iff (f : ℕ → ℝ) (θ : ℝ) (dist : ℕ) (t : ℕ) :
    IsThresholdPeak f θ dist t ↔
      θ < f t ∧ ∀ s : ℕ, s ≠ t → Int.natAbs ((s : ℤ) - (t : ℤ)) < dist → f s ≤ f t := Iff.rfl

/-- Strict thresholded local peak: `f(t) > θ` and `f(s) < f(t)` for every `s ≠ t` within distance
strictly less than `dist`. -/
def IsStrictThresholdPeak (f : ℕ → ℝ) (θ : ℝ) (dist : ℕ) (t : ℕ) : Prop :=
  θ < f t ∧ ∀ s : ℕ, s ≠ t → Int.natAbs ((s : ℤ) - (t : ℤ)) < dist → f s < f t

lemma isStrictThresholdPeak_iff (f : ℕ → ℝ) (θ : ℝ) (dist : ℕ) (t : ℕ) :
    IsStrictThresholdPeak f θ dist t ↔
      θ < f t ∧ ∀ s : ℕ, s ≠ t → Int.natAbs ((s : ℤ) - (t : ℤ)) < dist → f s < f t := Iff.rfl

/-- Every strict thresholded local peak is a thresholded local peak. -/
lemma IsStrictThresholdPeak.isThresholdPeak {f : ℕ → ℝ} {θ : ℝ} {dist t : ℕ}
    (h : IsStrictThresholdPeak f θ dist t) : IsThresholdPeak f θ dist t :=
  ⟨h.1, fun s hs hdist ↦ le_of_lt (h.2 s hs hdist)⟩

/-- Any two distinct strict local peaks of radius `dist` are separated by at least `dist`. -/
theorem peakDistance_ge {f : ℕ → ℝ} {θ : ℝ} {dist s t : ℕ}
    (hs : IsStrictThresholdPeak f θ dist s) (ht : IsStrictThresholdPeak f θ dist t)
    (hne : s ≠ t) :
    dist ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  by_contra hlt
  push Not at hlt
  have h1 : f s < f t := ht.2 s hne hlt
  have hsym : Int.natAbs ((t : ℤ) - (s : ℤ)) = Int.natAbs ((s : ℤ) - (t : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : f t < f s := hs.2 t hne.symm (by rwa [hsym])
  linarith

end WindowSliding

end ChangePoint

end Papers.arxiv_2106_09691
