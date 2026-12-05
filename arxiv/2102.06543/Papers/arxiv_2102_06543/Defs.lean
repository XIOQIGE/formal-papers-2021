module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Sym.Sym2
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Link Streams, Snapshots, and Temporal Paths

This module formalizes Section 2 (`sec:preliminaries`) of Frédéric Simard, Clémence Magnien, and
Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`).

## Main definitions

* `ClosedSeg`: a nonempty closed real time interval `[lo, hi]`.
* `LinkStream V`: a link stream `L = (T, V, E)` on a finite vertex type `V` with time domain
  `T = [alpha, omega]` and link presence sets `T_{uv}` given as strictly separated finite lists of
  maximal closed intervals in `T`.
* `LinkStream.eventTimes`, `LinkStream.numIntervals`, `LinkStream.totalIntervals`: event times
  `𝒯`, per-pair interval counts `m̄_{uv}`, and total maximal interval count `m̄`.
* `LinkStream.snapshot`, `LinkStream.snapshotRight`, `LinkStream.snapshotLeft`,
  `LinkStream.snapshotOpen`: instantaneous snapshot graphs `G_t`, right/left limit graphs
  `G^+_t`, `G^-_t`, and open-interval graphs on `]t₁, t₂[`.
* `TemporalSeq V`: a sequence `v₀, t₁, v₁, ..., tₖ, vₖ` of vertices and timestamps.
* `LinkStream.IsPath`, `LinkStream.Reachable`, `LinkStream.edist`, `LinkStream.latency`,
  `LinkStream.IsShortestPath`, `LinkStream.IsFastestPath`, `LinkStream.IsShortestFastestPath`:
  temporal paths, reachability, distance, latency, shortest/fastest/shortest-fastest paths.

## Main results

* `LinkStream.card_eventTimes_le`: `|𝒯| ≤ 2 · m̄` (Section 6, line 810).
* `LinkStream.card_snapshotEdges_le`, `LinkStream.card_inducedEdges_le`: `m_t ≤ m̄` and `m ≤ m̄`.
* `LinkStream.snapshot_eq_snapshotRight_of_mem_Ioo`: constancy of `G_τ` between consecutive event
  times (`G_τ = G^+_t = G^-_{t'}`), and `snapshotRight_le_snapshot` / `snapshotLeft_le_snapshot`.
* `LinkStream.exists_fastestPath`: every reachable pair admits a fastest path (via finite
  event-time tightening) and every shortest path is simple.
-/

public section

namespace Papers.arxiv_2102_06543

/-- A nonempty closed real time interval `[lo, hi]`. -/
@[ext]
public structure ClosedSeg where
  /-- Left endpoint of the closed interval. -/
  lo : ℝ
  /-- Right endpoint of the closed interval. -/
  hi : ℝ
  /-- Proof that `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi

/-- Membership of a timestamp `t` in a closed segment `[I.lo, I.hi]`. -/
public def ClosedSeg.mem (I : ClosedSeg) (t : ℝ) : Prop :=
  I.lo ≤ t ∧ t ≤ I.hi

/-- A link stream `L = (T, V, E)` on a finite vertex set `V` over time interval
`T = [alpha, omega]`, where for each unordered pair `uv ∈ V ⊗ V` the presence set `T_{uv}` is a
finite union of pairwise disjoint (strictly separated) closed intervals in `T`. -/
@[ext]
public structure LinkStream (V : Type*) [Fintype V] where
  /-- Start time `α` of the time domain `T = [α, ω]`. -/
  alpha : ℝ
  /-- End time `ω` of the time domain `T = [α, ω]`. -/
  omega : ℝ
  /-- Proof that `α ≤ ω`. -/
  alpha_le_omega : alpha ≤ omega
  /-- Strictly separated maximal closed presence intervals for each unordered pair of vertices. -/
  intervals : Sym2 V → List ClosedSeg
  /-- No self-loops: diagonal pairs have empty presence lists. -/
  intervals_diag : ∀ u : V, intervals s(u, u) = []
  /-- Every presence interval lies inside `[α, ω]`. -/
  intervals_subset : ∀ (e : Sym2 V) (I : ClosedSeg), I ∈ intervals e →
    alpha ≤ I.lo ∧ I.hi ≤ omega
  /-- Presence intervals for the same edge are strictly ordered and separated (`I.hi < J.lo`),
  hence pairwise disjoint and maximal. -/
  intervals_pairwise : ∀ e : Sym2 V, (intervals e).Pairwise (fun I J ↦ I.hi < J.lo)

namespace LinkStream

variable {V : Type*} [Fintype V]

/-- The time domain `T = [α, ω]` of a link stream. -/
@[expose]
public def timeDomain (L : LinkStream V) : Set ℝ :=
  Set.Icc L.alpha L.omega

/-- The set `T_{uv}` of time instants at which `u` and `v` are linked in `L`. -/
public def linkTimes (L : LinkStream V) (u v : V) : Set ℝ :=
  {t : ℝ | ∃ I ∈ L.intervals s(u, v), I.mem t}

/-- The finite set `𝒯` of event times: all endpoints of maximal intervals in `E`. -/
public noncomputable def eventTimes (L : LinkStream V) : Finset ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  Finset.univ.biUnion fun e : Sym2 V ↦
    ((L.intervals e).flatMap fun I ↦ [I.lo, I.hi]).toFinset

/-- Membership characterization for `LinkStream.eventTimes`. -/
public theorem mem_eventTimes_iff (L : LinkStream V) (t : ℝ) :
    t ∈ L.eventTimes ↔
      ∃ (e : Sym2 V) (I : ClosedSeg), I ∈ L.intervals e ∧ (t = I.lo ∨ t = I.hi) := by
  classical
  simp only [eventTimes, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- Every event time lies in the time domain `[α, ω]`. -/
public theorem eventTimes_subset_timeDomain (L : LinkStream V) {t : ℝ} (ht : t ∈ L.eventTimes) :
    t ∈ L.timeDomain := by
  rw [mem_eventTimes_iff] at ht
  rcases ht with ⟨e, I, hI, rfl | rfl⟩
  · exact ⟨(L.intervals_subset e I hI).1, I.lo_le_hi.trans (L.intervals_subset e I hI).2⟩
  · exact ⟨(L.intervals_subset e I hI).1.trans I.lo_le_hi, (L.intervals_subset e I hI).2⟩

/-- Number `m̄_{uv}` of maximal presence intervals for the unordered pair `{u, v}`. -/
public def numIntervals (L : LinkStream V) (u v : V) : ℕ :=
  (L.intervals s(u, v)).length

/-- Total number `m̄` of maximal presence intervals in `E`. -/
public def totalIntervals (L : LinkStream V) : ℕ :=
  ∑ e : Sym2 V, (L.intervals e).length

/-- The number of event times is at most `2 · m̄` (Section 6). -/
public theorem card_eventTimes_le (L : LinkStream V) :
    L.eventTimes.card ≤ 2 * L.totalIntervals := by
  classical
  calc
    L.eventTimes.card
        ≤ ∑ e : Sym2 V, (((L.intervals e).flatMap fun I ↦ [I.lo, I.hi]).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ e : Sym2 V, ((L.intervals e).flatMap fun I ↦ [I.lo, I.hi]).length := by
      gcongr with e
      exact List.toFinset_card_le _
    _ = ∑ e : Sym2 V, 2 * (L.intervals e).length := by
      congr 1; ext e
      induction L.intervals e with
      | nil => simp
      | cons I rest ih => simp [List.flatMap_cons, ih]; omega
    _ = 2 * L.totalIntervals := by
      rw [totalIntervals, Finset.mul_sum]

/-- The instantaneous snapshot graph `G_t = (V, E_t)` at time `t`. -/
public def snapshot (L : LinkStream V) (t : ℝ) : SimpleGraph V where
  Adj u v := ∃ I ∈ L.intervals s(u, v), I.mem t
  symm := ⟨fun _ _ ↦ by rw [Sym2.eq_swap]; exact id⟩
  loopless := ⟨fun u ⟨I, hI, _⟩ ↦ by rw [L.intervals_diag] at hI; cases hI⟩

/-- Every active edge at time `t` forces `t ∈ [α, ω]`. -/
public theorem time_mem_timeDomain_of_snapshot_adj (L : LinkStream V) {t : ℝ} {u v : V}
    (h : (L.snapshot t).Adj u v) : t ∈ L.timeDomain := by
  rcases h with ⟨I, hI, hlo, hhi⟩
  have hsub := L.intervals_subset s(u, v) I hI
  exact ⟨hsub.1.trans hlo, hhi.trans hsub.2⟩

/-- The right-limit graph `G^+_t`: edges present throughout some right neighborhood `]t, t + ε[`. -/
public def snapshotRight (L : LinkStream V) (t : ℝ) : SimpleGraph V where
  Adj u v := ∃ I ∈ L.intervals s(u, v), I.lo ≤ t ∧ t < I.hi
  symm := ⟨fun _ _ ↦ by rw [Sym2.eq_swap]; exact id⟩
  loopless := ⟨fun u ⟨I, hI, _⟩ ↦ by rw [L.intervals_diag] at hI; cases hI⟩

/-- The left-limit graph `G^-_t`: edges present throughout some left neighborhood `]t - ε, t[`. -/
public def snapshotLeft (L : LinkStream V) (t : ℝ) : SimpleGraph V where
  Adj u v := ∃ I ∈ L.intervals s(u, v), I.lo < t ∧ t ≤ I.hi
  symm := ⟨fun _ _ ↦ by rw [Sym2.eq_swap]; exact id⟩
  loopless := ⟨fun u ⟨I, hI, _⟩ ↦ by rw [L.intervals_diag] at hI; cases hI⟩

/-- Edges present throughout the entire closed interval `[t₁, t₂]`. -/
public def snapshotOpen (L : LinkStream V) (t₁ t₂ : ℝ) : SimpleGraph V where
  Adj u v := ∃ I ∈ L.intervals s(u, v), I.lo ≤ t₁ ∧ t₂ ≤ I.hi
  symm := ⟨fun _ _ ↦ by rw [Sym2.eq_swap]; exact id⟩
  loopless := ⟨fun u ⟨I, hI, _⟩ ↦ by rw [L.intervals_diag] at hI; cases hI⟩

/-- `G^+_t` is a subgraph of `G_t`. -/
public theorem snapshotRight_le_snapshot (L : LinkStream V) (t : ℝ) :
    L.snapshotRight t ≤ L.snapshot t := fun _ _ ⟨I, hI, hlo, hhi⟩ ↦
  ⟨I, hI, hlo, le_of_lt hhi⟩

/-- `G^-_t` is a subgraph of `G_t`. -/
public theorem snapshotLeft_le_snapshot (L : LinkStream V) (t : ℝ) :
    L.snapshotLeft t ≤ L.snapshot t := fun _ _ ⟨I, hI, hlo, hhi⟩ ↦
  ⟨I, hI, le_of_lt hlo, hhi⟩

/-- `G^+_ω = ⊥` since no interval extends past `ω`. -/
public theorem snapshotRight_omega (L : LinkStream V) :
    L.snapshotRight L.omega = ⊥ := by
  ext u v
  simp only [snapshotRight, SimpleGraph.bot_adj, iff_false, not_exists, not_and, not_lt]
  intro I hI _
  exact (L.intervals_subset s(u, v) I hI).2

/-- `G^-_α = ⊥` since no interval starts before `α`. -/
public theorem snapshotLeft_alpha (L : LinkStream V) :
    L.snapshotLeft L.alpha = ⊥ := by
  ext u v
  simp only [snapshotLeft, SimpleGraph.bot_adj, iff_false, not_exists, not_and, not_le]
  intro I hI hlt
  linarith [(L.intervals_subset s(u, v) I hI).1]

/-- When no event time lies strictly between `t₁` and `t₂` (`t₁ < t₂`), every `τ ∈ ]t₁, t₂[` has
`G_τ = G^+_{t₁} = G^-_{t₂} = snapshotOpen t₁ t₂`. -/
public theorem snapshot_eq_snapshotOpen_of_no_event (L : LinkStream V) {t₁ t₂ τ : ℝ}
    (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) (hτ₁ : t₁ < τ) (hτ₂ : τ < t₂) :
    L.snapshot τ = L.snapshotOpen t₁ t₂ := by
  ext u v
  constructor
  · rintro ⟨I, hI, hlo, hhi⟩
    refine ⟨I, hI, ?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      exact hno I.lo ((L.mem_eventTimes_iff _).mpr ⟨s(u, v), I, hI, Or.inl rfl⟩)
        ⟨hgt, lt_of_le_of_lt hlo hτ₂⟩
    · by_contra hlt
      push Not at hlt
      exact hno I.hi ((L.mem_eventTimes_iff _).mpr ⟨s(u, v), I, hI, Or.inr rfl⟩)
        ⟨lt_of_lt_of_le hτ₁ hhi, hlt⟩
  · rintro ⟨I, hI, hlo, hhi⟩
    exact ⟨I, hI, hlo.trans (le_of_lt hτ₁), (le_of_lt hτ₂).trans hhi⟩

/-- When `t₁ < t₂` have no event time strictly between them, `G^+_{t₁} = snapshotOpen t₁ t₂`. -/
public theorem snapshotRight_eq_snapshotOpen_of_no_event (L : LinkStream V) {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) :
    L.snapshotRight t₁ = L.snapshotOpen t₁ t₂ := by
  ext u v
  constructor
  · rintro ⟨I, hI, hlo, hhi⟩
    refine ⟨I, hI, hlo, ?_⟩
    by_contra hlt'
    push Not at hlt'
    exact hno I.hi ((L.mem_eventTimes_iff _).mpr ⟨s(u, v), I, hI, Or.inr rfl⟩) ⟨hhi, hlt'⟩
  · rintro ⟨I, hI, hlo, hhi⟩
    exact ⟨I, hI, hlo, lt_of_lt_of_le hlt hhi⟩

/-- When `t₁ < t₂` have no event time strictly between them, `G^-_{t₂} = snapshotOpen t₁ t₂`. -/
public theorem snapshotLeft_eq_snapshotOpen_of_no_event (L : LinkStream V) {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) :
    L.snapshotLeft t₂ = L.snapshotOpen t₁ t₂ := by
  ext u v
  constructor
  · rintro ⟨I, hI, hlo, hhi⟩
    refine ⟨I, hI, ?_, hhi⟩
    by_contra hgt'
    push Not at hgt'
    exact hno I.lo ((L.mem_eventTimes_iff _).mpr ⟨s(u, v), I, hI, Or.inl rfl⟩) ⟨hgt', hlo⟩
  · rintro ⟨I, hI, hlo, hhi⟩
    exact ⟨I, hI, lt_of_le_of_lt hlo hlt, hhi⟩

/-- For any `τ ∈ ]t₁, t₂[` with no event times in `]t₁, t₂[`, `G_τ = G^+_{t₁}`. -/
public theorem snapshot_eq_snapshotRight_of_mem_Ioo (L : LinkStream V) {t₁ t₂ τ : ℝ}
    (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) (hτ₁ : t₁ < τ) (hτ₂ : τ < t₂) :
    L.snapshot τ = L.snapshotRight t₁ := by
  rw [L.snapshot_eq_snapshotOpen_of_no_event hno hτ₁ hτ₂,
    L.snapshotRight_eq_snapshotOpen_of_no_event (hτ₁.trans hτ₂) hno]

/-- For any `τ ∈ ]t₁, t₂[` with no event times in `]t₁, t₂[`, `G_τ = G^-_{t₂}`. -/
public theorem snapshot_eq_snapshotLeft_of_mem_Ioo (L : LinkStream V) {t₁ t₂ τ : ℝ}
    (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) (hτ₁ : t₁ < τ) (hτ₂ : τ < t₂) :
    L.snapshot τ = L.snapshotLeft t₂ := by
  rw [L.snapshot_eq_snapshotOpen_of_no_event hno hτ₁ hτ₂,
    L.snapshotLeft_eq_snapshotOpen_of_no_event (hτ₁.trans hτ₂) hno]

/-- When `t₁ < t₂` have no event times between them, `G^+_{t₁} ≤ G_{t₂}`. -/
public theorem snapshotRight_le_snapshot_of_no_event (L : LinkStream V) {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) :
    L.snapshotRight t₁ ≤ L.snapshot t₂ := by
  rw [L.snapshotRight_eq_snapshotOpen_of_no_event hlt hno,
    ← L.snapshotLeft_eq_snapshotOpen_of_no_event hlt hno]
  exact L.snapshotLeft_le_snapshot t₂

/-- For any `t`, there exists `ε > 0` such that `G_τ = G^+_t` on `]t, t + ε[`. -/
public theorem exists_pos_snapshot_eq_snapshotRight (L : LinkStream V) (t : ℝ) :
    ∃ ε > 0, ∀ τ, t < τ → τ < t + ε → L.snapshot τ = L.snapshotRight t := by
  classical
  let above := L.eventTimes.filter (fun e ↦ t < e)
  by_cases hne : above.Nonempty
  · let m := above.min' hne
    have hm : t < m := (Finset.mem_filter.mp (Finset.min'_mem above hne)).2
    refine ⟨m - t, sub_pos.mpr hm, fun τ hτ₁ hτ₂ ↦ ?_⟩
    have hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < m) := by
      intro e he ⟨hlt, hgt⟩
      have hmem : e ∈ above := Finset.mem_filter.mpr ⟨he, hlt⟩
      exact not_le_of_gt hgt (Finset.min'_le above e hmem)
    exact L.snapshot_eq_snapshotRight_of_mem_Ioo hno hτ₁ (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun τ hτ₁ hτ₂ ↦ ?_⟩
    have hno : ∀ e ∈ L.eventTimes, ¬ (t < e ∧ e < t + 1) := by
      intro e he ⟨hlt, _⟩
      have : e ∈ above := Finset.mem_filter.mpr ⟨he, hlt⟩
      rw [hne] at this; simp at this
    exact L.snapshot_eq_snapshotRight_of_mem_Ioo hno hτ₁ hτ₂

/-- For any `t`, there exists `ε > 0` such that `G_τ = G^-_t` on `]t - ε, t[`. -/
public theorem exists_pos_snapshot_eq_snapshotLeft (L : LinkStream V) (t : ℝ) :
    ∃ ε > 0, ∀ τ, t - ε < τ → τ < t → L.snapshot τ = L.snapshotLeft t := by
  classical
  let below := L.eventTimes.filter (fun e ↦ e < t)
  by_cases hne : below.Nonempty
  · let m := below.max' hne
    have hm : m < t := (Finset.mem_filter.mp (Finset.max'_mem below hne)).2
    refine ⟨t - m, sub_pos.mpr hm, fun τ hτ₁ hτ₂ ↦ ?_⟩
    have hno : ∀ e ∈ L.eventTimes, ¬ (m < e ∧ e < t) := by
      intro e he ⟨hlt, hgt⟩
      have hmem : e ∈ below := Finset.mem_filter.mpr ⟨he, hgt⟩
      exact not_le_of_gt hlt (Finset.le_max' below e hmem)
    exact L.snapshot_eq_snapshotLeft_of_mem_Ioo hno (by linarith) hτ₂
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun τ hτ₁ hτ₂ ↦ ?_⟩
    have hno : ∀ e ∈ L.eventTimes, ¬ (t - 1 < e ∧ e < t) := by
      intro e he ⟨_, hgt⟩
      have : e ∈ below := Finset.mem_filter.mpr ⟨he, hgt⟩
      rw [hne] at this; simp at this
    exact L.snapshot_eq_snapshotLeft_of_mem_Ioo hno hτ₁ hτ₂

/-- Number `m_t` of edges in the snapshot graph `G_t` is at most `m̄` (Section 6). -/
public theorem card_snapshotEdges_le (L : LinkStream V) (t : ℝ) :
    let _ : DecidableRel (L.snapshot t).Adj := Classical.decRel _
    (L.snapshot t).edgeFinset.card ≤ L.totalIntervals := by
  classical
  rw [totalIntervals]
  calc
    (L.snapshot t).edgeFinset.card
        = ∑ _e ∈ (L.snapshot t).edgeFinset, 1 := by simp
    _ ≤ ∑ e ∈ (L.snapshot t).edgeFinset, (L.intervals e).length := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨I, hI, _⟩ := he
        exact List.length_pos_of_mem hI
    _ ≤ ∑ e : Sym2 V, (L.intervals e).length :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- The induced static graph of `L`: edges that appear at least once during `T`. -/
public def inducedGraph (L : LinkStream V) : SimpleGraph V where
  Adj u v := (L.intervals s(u, v)).length ≠ 0
  symm := ⟨fun _ _ ↦ by rw [Sym2.eq_swap]; exact id⟩
  loopless := ⟨fun u h ↦ by simp [L.intervals_diag] at h⟩

/-- The number `m` of edges in the induced graph is at most `m̄` (Section 6). -/
public theorem card_inducedEdges_le (L : LinkStream V) :
    let _ : DecidableRel L.inducedGraph.Adj := Classical.decRel _
    L.inducedGraph.edgeFinset.card ≤ L.totalIntervals := by
  classical
  rw [totalIntervals]
  calc
    L.inducedGraph.edgeFinset.card
        = ∑ _e ∈ L.inducedGraph.edgeFinset, 1 := by simp
    _ ≤ ∑ e ∈ L.inducedGraph.edgeFinset, (L.intervals e).length := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact Nat.pos_of_ne_zero he
    _ ≤ ∑ e : Sym2 V, (L.intervals e).length :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Number `σ_t(u, v)` of shortest paths from `u` to `v` in `G_t`, reusing
`SimpleGraph.shortestPathCount` from `PaperLib`. -/
@[expose]
public noncomputable def spCountAt (L : LinkStream V) (t : ℝ) (u v : V) : ℕ :=
  (L.snapshot t).shortestPathCount u v

/-- `spCountAt` evaluates to `(L.snapshot t).shortestPathCount u v`. -/
public theorem spCountAt_eq_shortestPathCount (L : LinkStream V) (t : ℝ) (u v : V) :
    L.spCountAt t u v = (L.snapshot t).shortestPathCount u v := rfl

/-- Number `σ^+_t(u, v)` of shortest paths from `u` to `v` in `G^+_t`. -/
@[expose]
public noncomputable def spCountRight (L : LinkStream V) (t : ℝ) (u v : V) : ℕ :=
  (L.snapshotRight t).shortestPathCount u v

/-- `spCountRight` evaluates to `(L.snapshotRight t).shortestPathCount u v`. -/
public theorem spCountRight_eq_shortestPathCount (L : LinkStream V) (t : ℝ) (u v : V) :
    L.spCountRight t u v = (L.snapshotRight t).shortestPathCount u v := rfl

/-- Adjacency characterization for `L.snapshot t`. -/
public theorem snapshot_adj_iff (L : LinkStream V) (t : ℝ) (u v : V) :
    (L.snapshot t).Adj u v ↔ ∃ I ∈ L.intervals s(u, v), I.lo ≤ t ∧ t ≤ I.hi :=
  Iff.rfl

end LinkStream

/-- A raw temporal sequence `v₀, t₁, v₁, t₂, v₂, ..., tₖ, vₖ` represented by its starting vertex
`head = v₀` and list `steps = [(t₁, v₁), ..., (tₖ, vₖ)]`. -/
@[ext]
public structure TemporalSeq (V : Type*) where
  /-- Starting vertex `v₀`. -/
  head : V
  /-- Transition steps `(t₁, v₁), ..., (tₖ, vₖ)`. -/
  steps : List (ℝ × V)

namespace TemporalSeq

variable {V : Type*}

/-- Number of edges `k` in the temporal sequence. -/
@[expose]
public def length (p : TemporalSeq V) : ℕ :=
  p.steps.length

/-- Length of a temporal sequence equals `p.steps.length`. -/
public theorem length_eq_steps_length (p : TemporalSeq V) : p.length = p.steps.length := rfl

/-- The final vertex `vₖ` of a temporal sequence (`v₀` when `k = 0`). -/
public def last (p : TemporalSeq V) : V :=
  match p.steps.getLast? with
  | none => p.head
  | some (_, v) => v

/-- The `r`-th vertex `v_r` (`0 ≤ r ≤ k`) of a temporal sequence, defaulting to `head` out of
bounds. -/
public def vertex (p : TemporalSeq V) (r : ℕ) : V :=
  match r with
  | 0 => p.head
  | m + 1 => (p.steps[m]?.map Prod.snd).getD p.head

/-- Vertex `0` is `head`. -/
@[simp]
public theorem vertex_zero (p : TemporalSeq V) :
    p.vertex 0 = p.head := by
  simp [vertex]

/-- Vertex `m + 1` for `m < p.steps.length` is `(p.steps[m]).2`. -/
public theorem vertex_succ (p : TemporalSeq V) {m : ℕ} (hm : m < p.steps.length) :
    p.vertex (m + 1) = (p.steps[m]'hm).2 := by
  simp [vertex, List.getElem?_eq_getElem hm]

/-- Vertex `p.steps.length` is `last`. -/
public theorem vertex_length (p : TemporalSeq V) :
    p.vertex p.steps.length = p.last := by
  rcases p with ⟨head, steps⟩
  cases steps with
  | nil => simp [vertex, last]
  | cons a rest =>
    have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
    simp only [List.length_cons, vertex_succ ⟨head, a :: rest⟩ (Nat.lt_succ_self _), last,
      List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp

/-- Length-0 sequence at a single vertex `u`. -/
@[expose, simps]
public def nil (u : V) : TemporalSeq V :=
  ⟨u, []⟩

/-- Single-step sequence `u, t, v`. -/
@[expose, simps]
public def single (u : V) (t : ℝ) (v : V) : TemporalSeq V :=
  ⟨u, [(t, v)]⟩

/-- Concatenation of two temporal sequences (assuming `p.last = q.head`). -/
@[expose, simps]
public def append (p q : TemporalSeq V) : TemporalSeq V :=
  ⟨p.head, p.steps ++ q.steps⟩

/-- Prefix of length `r` (`r ≤ p.length`). -/
@[expose, simps]
public def take (p : TemporalSeq V) (r : ℕ) : TemporalSeq V :=
  ⟨p.head, p.steps.take r⟩

/-- Suffix starting at vertex `r` (`r ≤ p.length`). -/
@[expose, simps]
public def drop (p : TemporalSeq V) (r : ℕ) : TemporalSeq V :=
  ⟨p.vertex r, p.steps.drop r⟩

/-- `last` of a sequence with empty `steps` is `head`. -/
public theorem last_of_steps_nil {p : TemporalSeq V} (h : p.steps = []) : p.last = p.head := by
  simp [last, h]

/-- `last` of a sequence with nonempty `steps` is the vertex of its final step. -/
public theorem last_of_steps_ne_nil {p : TemporalSeq V} (h : p.steps ≠ []) :
    p.last = (p.steps.getLast h).2 := by
  simp [last, List.getLast?_eq_some_getLast h]

/-- Duration `tₖ - t₁` of a temporal sequence (`0` when `k = 0`). -/
@[expose]
public def duration (p : TemporalSeq V) : ℝ :=
  match p.steps with
  | [] => 0
  | s :: rest => ((s :: rest).getLast (List.cons_ne_nil _ _)).1 - s.1

/-- First timestamp `t₁` of a nonempty temporal sequence. -/
@[expose]
public def startTime (p : TemporalSeq V) (h : p.steps ≠ []) : ℝ :=
  (p.steps.head h).1

/-- Final timestamp `tₖ` of a nonempty temporal sequence. -/
@[expose]
public def arrivalTime (p : TemporalSeq V) (h : p.steps ≠ []) : ℝ :=
  (p.steps.getLast h).1

/-- Duration of a zero-step sequence is `0`. -/
public theorem duration_of_steps_nil {p : TemporalSeq V} (h : p.steps = []) : p.duration = 0 := by
  simp [duration, h]

/-- `startTime` equals the timestamp of the first step. -/
public theorem startTime_eq_head (p : TemporalSeq V) (h : p.steps ≠ []) :
    p.startTime h = (p.steps.head h).1 := rfl

/-- `arrivalTime` equals the timestamp of the final step. -/
public theorem arrivalTime_eq_getLast (p : TemporalSeq V) (h : p.steps ≠ []) :
    p.arrivalTime h = (p.steps.getLast h).1 := rfl

/-- Duration of a nonempty temporal sequence is `arrivalTime - startTime`. -/
public theorem duration_eq_sub (p : TemporalSeq V) (h : p.steps ≠ []) :
    p.duration = p.arrivalTime h - p.startTime h := by
  rcases p with ⟨head, steps⟩
  cases steps with
  | nil => exact absurd rfl h
  | cons a rest => simp [duration, arrivalTime, startTime]

/-- `p.append q` has length `p.length + q.length`. -/
@[simp]
public theorem length_append (p q : TemporalSeq V) :
    (p.append q).length = p.length + q.length :=
  List.length_append

/-- `p.append q` ends at `q.last` when `p.last = q.head`. -/
public theorem last_append {p q : TemporalSeq V} (h : p.last = q.head) :
    (p.append q).last = q.last := by
  rcases q with ⟨qhead, qsteps⟩
  cases qsteps with
  | nil =>
    simp only [append, List.append_nil, last, List.getLast?_nil]
    exact h
  | cons a rest =>
    have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
    have hne' : p.steps ++ (a :: rest) ≠ [] := by simp
    simp only [append, last, List.getLast?_eq_some_getLast hne,
      List.getLast?_eq_some_getLast hne', List.getLast_append_of_ne_nil _ hne]

/-- Vertex of `p.append q` for `r ≤ p.steps.length`. -/
public theorem vertex_append_left (p q : TemporalSeq V) {r : ℕ} (hr : r ≤ p.steps.length) :
    (p.append q).vertex r = p.vertex r := by
  cases r with
  | zero => simp [append, vertex]
  | succ m =>
    have hm : m < p.steps.length := Nat.lt_of_succ_le hr
    have hm' : m < (p.append q).steps.length := by simp [append]; omega
    rw [vertex_succ _ hm', vertex_succ _ hm]
    simp [append, List.getElem_append_left hm]

/-- Vertex of `p.append q` for `p.steps.length ≤ r ≤ p.steps.length + q.steps.length`. -/
public theorem vertex_append_right {p q : TemporalSeq V} (h : p.last = q.head) {r : ℕ}
    (hr₁ : p.steps.length ≤ r) (hr₂ : r ≤ p.steps.length + q.steps.length) :
    (p.append q).vertex r = q.vertex (r - p.steps.length) := by
  rcases eq_or_lt_of_le hr₁ with rfl | hlt
  · rw [vertex_append_left _ _ le_rfl, p.vertex_length, h, Nat.sub_self, vertex_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hm : p.steps.length ≤ m := by omega
    have hm' : m < (p.append q).steps.length := by simp [append]; omega
    have hq : m - p.steps.length < q.steps.length := by omega
    have hsub : m + 1 - p.steps.length = (m - p.steps.length) + 1 := by omega
    rw [vertex_succ _ hm', hsub, vertex_succ _ hq]
    simp [append, List.getElem_append_right hm]

/-- Reassembling `p.take r` and `p.drop r` recovers `p`. -/
public theorem append_take_drop (p : TemporalSeq V) (r : ℕ) :
    (p.take r).append (p.drop r) = p :=
  TemporalSeq.ext rfl (List.take_append_drop r p.steps)

/-- Vertex of `p.take k` for `r ≤ k` and `r ≤ p.steps.length`. -/
public theorem vertex_take (p : TemporalSeq V) {k r : ℕ} (hrk : r ≤ k)
    (hr : r ≤ p.steps.length) : (p.take k).vertex r = p.vertex r := by
  cases r with
  | zero => simp [take, vertex]
  | succ m =>
    have hm : m < p.steps.length := Nat.lt_of_succ_le hr
    have hm' : m < (p.take k).steps.length := by simp [take]; omega
    rw [vertex_succ _ hm', vertex_succ _ hm]
    simp [take]

/-- Last vertex of `p.take r` equals `p.vertex r` when `r ≤ p.steps.length`. -/
public theorem last_take (p : TemporalSeq V) {r : ℕ} (hr : r ≤ p.steps.length) :
    (p.take r).last = p.vertex r := by
  rw [← (p.take r).vertex_length]
  have hlen : (p.take r).steps.length = r := List.length_take_of_le hr
  rw [hlen, vertex_take p le_rfl hr]

/-- Vertex of `p.drop k` for `k + r ≤ p.steps.length`. -/
public theorem vertex_drop (p : TemporalSeq V) {k r : ℕ} (hkr : k + r ≤ p.steps.length) :
    (p.drop k).vertex r = p.vertex (k + r) := by
  cases r with
  | zero => simp [drop, vertex]
  | succ m =>
    have hm : m < (p.drop k).steps.length := by simp [drop]; omega
    have hkm : k + m < p.steps.length := by omega
    rw [vertex_succ _ hm, show k + (m + 1) = (k + m) + 1 by omega, vertex_succ _ hkm]
    simp [drop]

/-- Last vertex of `p.drop k` equals `p.last` when `k ≤ p.steps.length`. -/
public theorem last_drop (p : TemporalSeq V) {k : ℕ} (hk : k ≤ p.steps.length) :
    (p.drop k).last = p.last := by
  rw [← (p.drop k).vertex_length, ← p.vertex_length]
  have hlen : (p.drop k).steps.length = p.steps.length - k := List.length_drop
  rw [hlen, vertex_drop p (by omega), Nat.add_sub_of_le hk]

/-- A nonempty temporal sequence `p` involves `(t, v)` (Section 2, line 153):
`(t, v) = (t₁, v₀)`, or `(t, v) = (tₖ, vₖ)`, or `v = v_m` with `t_m ≤ t ≤ t_{m+1}` for some
`1 ≤ m < k`. -/
@[expose]
public def Involves (p : TemporalSeq V) (t : ℝ) (v : V) : Prop :=
  ∃ h : p.steps ≠ [],
    (t = p.startTime h ∧ v = p.head) ∨
    (t = p.arrivalTime h ∧ v = p.last) ∨
    ∃ (r : ℕ) (hr : r + 1 < p.steps.length),
      v = (p.steps[r]'(by omega)).2 ∧
      (p.steps[r]'(by omega)).1 ≤ t ∧
      t ≤ (p.steps[r + 1]'hr).1

/-- Vertex sequence of a `TemporalSeq` as a list `[v₀, v₁, ..., vₖ]`. -/
public def vertices (p : TemporalSeq V) : List V :=
  p.head :: p.steps.map Prod.snd

/-- Timestamp sequence of a `TemporalSeq` as a list `[t₁, ..., tₖ]`. -/
public def times (p : TemporalSeq V) : List ℝ :=
  p.steps.map Prod.fst

end TemporalSeq

namespace LinkStream

variable {V : Type*} [Fintype V]

/-- `p` is a valid temporal path in `L` from `(i, u)` to `(j, w)` (Section 2, line 152):
`i ≤ j`, `v₀ = u`, `vₖ = w`, `i ≤ t₁ ≤ t₂ ≤ ... ≤ tₖ ≤ j`, and `(t_r, v_{r-1} v_r) ∈ E`. -/
@[expose]
public def IsPath (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : Prop :=
  i ≤ j ∧ p.head = u ∧ p.last = w ∧
  (∀ (r : ℕ) (hr : r < p.steps.length),
    (L.snapshot (p.steps[r]'hr).1).Adj (p.vertex r) (p.vertex (r + 1))) ∧
  (∀ (r : ℕ) (hr : r < p.steps.length), i ≤ (p.steps[r]'hr).1 ∧ (p.steps[r]'hr).1 ≤ j) ∧
  (∀ (r₁ r₂ : ℕ) (h₁ : r₁ < p.steps.length) (h₂ : r₂ < p.steps.length),
    r₁ ≤ r₂ → (p.steps[r₁]'h₁).1 ≤ (p.steps[r₂]'h₂).1)

/-- The empty sequence `TemporalSeq.nil u` is a path from `(i, u)` to `(j, u)` whenever `i ≤ j`. -/
public theorem isPath_nil {L : LinkStream V} {i j : ℝ} {u : V} (hij : i ≤ j) :
    L.IsPath i u j u (TemporalSeq.nil u) :=
  ⟨hij, rfl, rfl, fun _ hr ↦ by simp [TemporalSeq.nil] at hr,
    fun _ hr ↦ by simp [TemporalSeq.nil] at hr,
    fun _ _ h₁ _ _ ↦ by simp [TemporalSeq.nil] at h₁⟩

/-- Single edge `(t, uv) ∈ E` with `i ≤ t ≤ j` yields a length-1 path. -/
public theorem isPath_single {L : LinkStream V} {i j t : ℝ} {u v : V}
    (hi : i ≤ t) (hj : t ≤ j) (hadj : (L.snapshot t).Adj u v) :
    L.IsPath i u j v (TemporalSeq.single u t v) := by
  refine ⟨hi.trans hj, rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    have hr0 : r = 0 := by simp [TemporalSeq.single] at hr; omega
    subst hr0
    simpa [TemporalSeq.single, TemporalSeq.vertex] using hadj
  · intro r hr
    have hr0 : r = 0 := by simp [TemporalSeq.single] at hr; omega
    subst hr0
    exact ⟨hi, hj⟩
  · intro r₁ r₂ h₁ h₂ _
    have hr₁ : r₁ = 0 := by simp [TemporalSeq.single] at h₁; omega
    have hr₂ : r₂ = 0 := by simp [TemporalSeq.single] at h₂; omega
    subst hr₁; subst hr₂; exact le_rfl

/-- Weakening the time window of a valid path. -/
public theorem IsPath.mono {L : LinkStream V} {i i' j j' : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) (hi : i' ≤ i) (hj : j ≤ j') :
    L.IsPath i' u j' w p := by
  rcases hp with ⟨hij, hhead, hlast, hadj, hbounds, hmono⟩
  exact ⟨hi.trans (hij.trans hj), hhead, hlast, hadj,
    fun r hr ↦ ⟨hi.trans (hbounds r hr).1, (hbounds r hr).2.trans hj⟩, hmono⟩

/-- Concatenation of a path from `(i, u)` to `(t, v)` and a path from `(t, v)` to `(j, w)`. -/
public theorem IsPath.append {L : LinkStream V} {i t j : ℝ} {u v w : V}
    {p q : TemporalSeq V} (hp : L.IsPath i u t v p) (hq : L.IsPath t v j w q) :
    L.IsPath i u j w (p.append q) := by
  rcases hp with ⟨hit, hphead, hplast, hpadj, hpbounds, hpmono⟩
  rcases hq with ⟨htj, hqhead, hqlast, hqadj, hqbounds, hqmono⟩
  have hlink : p.last = q.head := hplast.trans hqhead.symm
  refine ⟨hit.trans htj, hphead, by rw [TemporalSeq.last_append hlink, hqlast], ?_, ?_, ?_⟩
  · intro r hr
    have hr_len : r < p.steps.length + q.steps.length := by simpa [TemporalSeq.append] using hr
    by_cases hlt : r < p.steps.length
    · rw [p.vertex_append_left q (le_of_lt hlt), p.vertex_append_left q (Nat.succ_le_of_lt hlt)]
      simp only [TemporalSeq.append, List.getElem_append_left hlt]
      exact hpadj r hlt
    · push Not at hlt
      have hqlt : r - p.steps.length < q.steps.length := by omega
      rw [TemporalSeq.vertex_append_right hlink hlt (le_of_lt hr_len),
        TemporalSeq.vertex_append_right hlink (by omega) (Nat.succ_le_of_lt hr_len),
        show r + 1 - p.steps.length = (r - p.steps.length) + 1 by omega]
      simp only [TemporalSeq.append, List.getElem_append_right hlt]
      exact hqadj (r - p.steps.length) hqlt
  · intro r hr
    have hr_len : r < p.steps.length + q.steps.length := by simpa [TemporalSeq.append] using hr
    by_cases hlt : r < p.steps.length
    · simp only [TemporalSeq.append, List.getElem_append_left hlt]
      exact ⟨(hpbounds r hlt).1, (hpbounds r hlt).2.trans htj⟩
    · push Not at hlt
      have hqlt : r - p.steps.length < q.steps.length := by omega
      simp only [TemporalSeq.append, List.getElem_append_right hlt]
      exact ⟨hit.trans (hqbounds (r - p.steps.length) hqlt).1,
        (hqbounds (r - p.steps.length) hqlt).2⟩
  · intro r₁ r₂ h₁ h₂ hle
    have h₁' : r₁ < p.steps.length + q.steps.length := by simpa [TemporalSeq.append] using h₁
    have h₂' : r₂ < p.steps.length + q.steps.length := by simpa [TemporalSeq.append] using h₂
    by_cases hr₁ : r₁ < p.steps.length <;> by_cases hr₂ : r₂ < p.steps.length
    · simp only [TemporalSeq.append, List.getElem_append_left hr₁, List.getElem_append_left hr₂]
      exact hpmono r₁ r₂ hr₁ hr₂ hle
    · push Not at hr₂
      have hq₂ : r₂ - p.steps.length < q.steps.length := by omega
      simp only [TemporalSeq.append, List.getElem_append_left hr₁, List.getElem_append_right hr₂]
      exact (hpbounds r₁ hr₁).2.trans (hqbounds (r₂ - p.steps.length) hq₂).1
    · omega
    · push Not at hr₁ hr₂
      have hq₁ : r₁ - p.steps.length < q.steps.length := by omega
      have hq₂ : r₂ - p.steps.length < q.steps.length := by omega
      simp only [TemporalSeq.append, List.getElem_append_right hr₁, List.getElem_append_right hr₂]
      exact hqmono (r₁ - p.steps.length) (r₂ - p.steps.length) hq₁ hq₂ (by omega)

/-- Prefix `p.take r` of a valid path is valid when all prefix timestamps are `≤ t`. -/
public theorem IsPath.take {L : LinkStream V} {i j t : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) {r : ℕ} (hr : r ≤ p.steps.length) (hit : i ≤ t)
    (hpre : ∀ (m : ℕ) (hm : m < p.steps.length), m < r → (p.steps[m]'hm).1 ≤ t) :
    L.IsPath i u t (p.vertex r) (p.take r) := by
  rcases hp with ⟨_, hhead, _, hadj, hbounds, hmono⟩
  refine ⟨hit, hhead, p.last_take hr, ?_, ?_, ?_⟩
  · intro m hm
    have hmr : m < r := by simp [TemporalSeq.take] at hm; omega
    have hmp : m < p.steps.length := lt_of_lt_of_le hmr hr
    rw [p.vertex_take (le_of_lt hmr) (le_of_lt hmp),
      p.vertex_take (Nat.succ_le_of_lt hmr) (Nat.succ_le_of_lt hmp)]
    simp only [TemporalSeq.take, List.getElem_take]
    exact hadj m hmp
  · intro m hm
    have hmr : m < r := by simp [TemporalSeq.take] at hm; omega
    have hmp : m < p.steps.length := lt_of_lt_of_le hmr hr
    simp only [TemporalSeq.take, List.getElem_take]
    exact ⟨(hbounds m hmp).1, hpre m hmp hmr⟩
  · intro m₁ m₂ h₁ h₂ hle
    have hm₁ : m₁ < p.steps.length := by simp [TemporalSeq.take] at h₁; omega
    have hm₂ : m₂ < p.steps.length := by simp [TemporalSeq.take] at h₂; omega
    simp only [TemporalSeq.take, List.getElem_take]
    exact hmono m₁ m₂ hm₁ hm₂ hle

/-- Suffix `p.drop r` of a valid path is valid when all suffix timestamps are `≥ t`. -/
public theorem IsPath.drop {L : LinkStream V} {i j t : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) {r : ℕ} (hr : r ≤ p.steps.length) (htj : t ≤ j)
    (hsuf : ∀ (m : ℕ) (hm : m < p.steps.length), r ≤ m → t ≤ (p.steps[m]'hm).1) :
    L.IsPath t (p.vertex r) j w (p.drop r) := by
  rcases hp with ⟨_, _, hlast, hadj, hbounds, hmono⟩
  refine ⟨htj, rfl, by rw [p.last_drop hr, hlast], ?_, ?_, ?_⟩
  · intro m hm
    have hrm : r + m < p.steps.length := by simp [TemporalSeq.drop] at hm; omega
    rw [p.vertex_drop (le_of_lt hrm), p.vertex_drop (by omega), ← Nat.add_assoc]
    simp only [TemporalSeq.drop, List.getElem_drop]
    exact hadj (r + m) hrm
  · intro m hm
    have hrm : r + m < p.steps.length := by simp [TemporalSeq.drop] at hm; omega
    simp only [TemporalSeq.drop, List.getElem_drop]
    exact ⟨hsuf (r + m) hrm (Nat.le_add_right r m), (hbounds (r + m) hrm).2⟩
  · intro m₁ m₂ h₁ h₂ hle
    have hm₁ : r + m₁ < p.steps.length := by simp [TemporalSeq.drop] at h₁; omega
    have hm₂ : r + m₂ < p.steps.length := by simp [TemporalSeq.drop] at h₂; omega
    simp only [TemporalSeq.drop, List.getElem_drop]
    exact hmono (r + m₁) (r + m₂) hm₁ hm₂ (Nat.add_le_add_left hle r)

/-- Reachability `(i, u) ⟶ (j, w)` in `L`. -/
@[expose]
public def Reachable (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Prop :=
  ∃ p : TemporalSeq V, L.IsPath i u j w p

/-- Reflexivity of reachability for `i ≤ j`. -/
public theorem reachable_refl {L : LinkStream V} {i j : ℝ} (hij : i ≤ j) (u : V) :
    L.Reachable i u j u :=
  ⟨TemporalSeq.nil u, isPath_nil hij⟩

/-- Transitivity of reachability. -/
public theorem Reachable.trans {L : LinkStream V} {i t j : ℝ} {u v w : V}
    (h1 : L.Reachable i u t v) (h2 : L.Reachable t v j w) : L.Reachable i u j w :=
  let ⟨p, hp⟩ := h1
  let ⟨q, hq⟩ := h2
  ⟨p.append q, hp.append hq⟩

/-- Monotonicity of reachability in the time window. -/
public theorem Reachable.mono {L : LinkStream V} {i i' j j' : ℝ} {u w : V}
    (h : L.Reachable i u j w) (hi : i' ≤ i) (hj : j ≤ j') : L.Reachable i' u j' w :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.mono hi hj⟩

/-- Reachability implies `i ≤ j`. -/
public theorem Reachable.le {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) : i ≤ j :=
  let ⟨_, hp⟩ := h
  hp.1

/-- Convert a walk in `G_t` to an instantaneous temporal path at time `t`. -/
@[expose]
public def ofSnapshotWalk {L : LinkStream V} {t : ℝ} :
    ∀ {u w : V}, (L.snapshot t).Walk u w → TemporalSeq V
  | u, _, .nil => TemporalSeq.nil u
  | u, _, .cons (v := v) _ p => ⟨u, (t, v) :: (ofSnapshotWalk p).steps⟩

/-- Head vertex of `ofSnapshotWalk p` is its starting vertex `u`. -/
public theorem ofSnapshotWalk_head {L : LinkStream V} {t : ℝ} {u w : V}
    (p : (L.snapshot t).Walk u w) : (ofSnapshotWalk p).head = u := by
  cases p <;> rfl

/-- Step list of `ofSnapshotWalk` on a cons walk. -/
public theorem ofSnapshotWalk_steps_cons {L : LinkStream V} {t : ℝ} {u v w : V}
    (h : (L.snapshot t).Adj u v) (p : (L.snapshot t).Walk v w) :
    (ofSnapshotWalk (SimpleGraph.Walk.cons h p)).steps = (t, v) :: (ofSnapshotWalk p).steps := rfl

/-- Length of `ofSnapshotWalk` equals the graph walk length. -/
@[simp]
public theorem length_ofSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V}
    (p : (L.snapshot t).Walk u w) : (ofSnapshotWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    change (ofSnapshotWalk p).length + 1 = p.length + 1
    rw [ih]

/-- `ofSnapshotWalk p` is a valid temporal path from `(t, u)` to `(t, w)`. -/
public theorem isPath_ofSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V}
    (p : (L.snapshot t).Walk u w) : L.IsPath t u t w (ofSnapshotWalk p) := by
  induction p with
  | nil => exact isPath_nil le_rfl
  | @cons a b c h p ih =>
    have h1 : L.IsPath t a t b (TemporalSeq.single a t b) := isPath_single le_rfl le_rfl h
    have happ := h1.append ih
    simpa [ofSnapshotWalk, TemporalSeq.append, TemporalSeq.single] using happ

/-- Recursive helper converting a list of instantaneous steps at time `t` into a walk in `G_t`. -/
private def toSnapshotWalkAux {L : LinkStream V} {t : ℝ} :
    ∀ (steps : List (ℝ × V)) (u w : V),
      L.IsPath t u t w ⟨u, steps⟩ → (L.snapshot t).Walk u w
  | [], u, w, hp => by
    have hlast : u = w := by simpa [TemporalSeq.last] using hp.2.2.1
    subst hlast
    exact .nil
  | s :: rest, u, w, hp => by
    have ht : s.1 = t := le_antisymm (hp.2.2.2.2.1 0 (by simp)).2 (hp.2.2.2.2.1 0 (by simp)).1
    have h0 : (L.snapshot t).Adj u s.2 := by
      have h := hp.2.2.2.1 0 (by simp)
      rw [TemporalSeq.vertex_zero, TemporalSeq.vertex_succ _ (by simp)] at h
      simpa [ht] using h
    have hdrop : L.IsPath t s.2 t w ⟨s.2, rest⟩ := by
      have hd := hp.drop (r := 1) (by simp) le_rfl (fun m hm _ ↦ (hp.2.2.2.2.1 m hm).1)
      have hv : (⟨u, s :: rest⟩ : TemporalSeq V).vertex 1 = s.2 := by
        rw [TemporalSeq.vertex_succ _ (by simp)]; rfl
      simpa [TemporalSeq.drop, hv] using hd
    exact .cons h0 (toSnapshotWalkAux rest s.2 w hdrop)

/-- Convert an instantaneous temporal path (all timestamps equal to `t`) into a walk in `G_t`. -/
public def toSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath t u t w p) : (L.snapshot t).Walk u w :=
  toSnapshotWalkAux p.steps u w (by
    have hhead : p = ⟨u, p.steps⟩ := TemporalSeq.ext hp.2.1 rfl
    exact hhead ▸ hp)

private theorem length_toSnapshotWalkAux {L : LinkStream V} {t : ℝ} :
    ∀ (steps : List (ℝ × V)) (u w : V) (hp : L.IsPath t u t w ⟨u, steps⟩),
      (toSnapshotWalkAux steps u w hp).length = steps.length
  | [], u, w, hp => by
    have hlast : u = w := by simpa [TemporalSeq.last] using hp.2.2.1
    subst hlast
    rfl
  | s :: rest, u, w, hp => by
    simp only [toSnapshotWalkAux, SimpleGraph.Walk.length_cons, List.length_cons]
    exact congrArg (· + 1) (length_toSnapshotWalkAux rest s.2 w _)

/-- Length of `toSnapshotWalk` equals `p.length`. -/
@[simp]
public theorem length_toSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath t u t w p) : (toSnapshotWalk hp).length = p.length :=
  length_toSnapshotWalkAux p.steps u w _

private theorem ofSnapshotWalk_toSnapshotWalkAux {L : LinkStream V} {t : ℝ} :
    ∀ (steps : List (ℝ × V)) (u w : V) (hp : L.IsPath t u t w ⟨u, steps⟩),
      ofSnapshotWalk (toSnapshotWalkAux steps u w hp) = ⟨u, steps⟩
  | [], u, w, hp => by
    have hlast : u = w := by simpa [TemporalSeq.last] using hp.2.2.1
    subst hlast
    rfl
  | (t₁, v₁) :: rest, u, w, hp => by
    have ht : t₁ = t := le_antisymm (hp.2.2.2.2.1 0 (by simp)).2 (hp.2.2.2.2.1 0 (by simp)).1
    subst ht
    simp only [toSnapshotWalkAux, ofSnapshotWalk]
    rw [ofSnapshotWalk_toSnapshotWalkAux]

/-- Round-trip: `ofSnapshotWalk (toSnapshotWalk hp) = p`. -/
public theorem ofSnapshotWalk_toSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V}
    {p : TemporalSeq V} (hp : L.IsPath t u t w p) :
    ofSnapshotWalk (toSnapshotWalk hp) = p := by
  rw [toSnapshotWalk, ofSnapshotWalk_toSnapshotWalkAux]
  exact TemporalSeq.ext hp.2.1.symm rfl

private theorem toSnapshotWalkAux_ofSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V}
    (p : (L.snapshot t).Walk u w) (hp : L.IsPath t u t w ⟨u, (ofSnapshotWalk p).steps⟩) :
    toSnapshotWalkAux (ofSnapshotWalk p).steps u w hp = p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofSnapshotWalk, toSnapshotWalkAux]
    exact congrArg (SimpleGraph.Walk.cons h) (ih _)

/-- Round-trip: `toSnapshotWalk (isPath_ofSnapshotWalk p) = p`. -/
public theorem toSnapshotWalk_ofSnapshotWalk {L : LinkStream V} {t : ℝ} {u w : V}
    (p : (L.snapshot t).Walk u w) :
    toSnapshotWalk (isPath_ofSnapshotWalk p) = p :=
  toSnapshotWalkAux_ofSnapshotWalk p _

/-- Instantaneous reachability `(t, u) ⟶ (t, w)` is equivalent to reachability in `G_t`. -/
public theorem reachable_self_iff {L : LinkStream V} {t : ℝ} {u w : V} :
    L.Reachable t u t w ↔ (L.snapshot t).Reachable u w :=
  ⟨fun ⟨_, hp⟩ ↦ ⟨toSnapshotWalk hp⟩, fun ⟨p⟩ ↦ ⟨ofSnapshotWalk p, isPath_ofSnapshotWalk p⟩⟩

/-- Extended distance `d((i, u), (j, w)) ∈ ℕ∞` (equals `⊤` iff unreachable). -/
public noncomputable def edist (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : ℕ∞ :=
  sInf ((fun p : TemporalSeq V ↦ (p.length : ℕ∞)) '' {p | L.IsPath i u j w p})

/-- `edist ≤ p.length` for any valid path `p`. -/
public theorem edist_le_length {L : LinkStream V} {i j : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) : L.edist i u j w ≤ p.length :=
  csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl⟩

/-- `edist ≠ ⊤` iff `(i, u) ⟶ (j, w)`. -/
public theorem edist_ne_top_iff_reachable (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    L.edist i u j w ≠ ⊤ ↔ L.Reachable i u j w := by
  constructor
  · intro h
    by_contra hnr
    have hemp : {p | L.IsPath i u j w p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ hnr ⟨p, hp⟩
    simp [edist, hemp] at h
  · rintro ⟨p, hp⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (L.edist_le_length hp)

/-- When reachable, the extended distance is attained by some path `p`. -/
public theorem exists_path_length_eq_edist {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) :
    ∃ p : TemporalSeq V, L.IsPath i u j w p ∧ (p.length : ℕ∞) = L.edist i u j w := by
  let S : Set ℕ := {n | ∃ p, L.IsPath i u j w p ∧ p.length = n}
  have hne : S.Nonempty := let ⟨p, hp⟩ := h; ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, hplen⟩ := Nat.sInf_mem hne
  refine ⟨p, hp, le_antisymm ?_ (L.edist_le_length hp)⟩
  refine le_csInf ⟨(p.length : ℕ∞), p, hp, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [hplen]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨q, hq, rfl⟩)

/-- Triangle inequality for temporal extended distance. -/
public theorem edist_triangle (L : LinkStream V) (i t j : ℝ) (u v w : V) :
    L.edist i u j w ≤ L.edist i u t v + L.edist t v j w := by
  by_cases h1 : L.Reachable i u t v
  · by_cases h2 : L.Reachable t v j w
    · obtain ⟨p, hp, hp_len⟩ := L.exists_path_length_eq_edist h1
      obtain ⟨q, hq, hq_len⟩ := L.exists_path_length_eq_edist h2
      rw [← hp_len, ← hq_len, ← Nat.cast_add, ← TemporalSeq.length_append]
      exact L.edist_le_length (hp.append hq)
    · rw [← L.edist_ne_top_iff_reachable, not_not] at h2
      simp [h2]
  · rw [← L.edist_ne_top_iff_reachable, not_not] at h1
    simp [h1]

/-- Monotonicity of `edist` in the time window (widening the window decreases distance). -/
public theorem edist_anti (L : LinkStream V) {i i' j j' : ℝ} (hi : i' ≤ i) (hj : j ≤ j')
    (u w : V) : L.edist i' u j' w ≤ L.edist i u j w := by
  by_cases h : L.Reachable i u j w
  · obtain ⟨p, hp, hp_len⟩ := L.exists_path_length_eq_edist h
    rw [← hp_len]
    exact L.edist_le_length (hp.mono hi hj)
  · rw [← L.edist_ne_top_iff_reachable, not_not] at h
    simp [h]

/-- At equal start and end times `t`, temporal `edist` equals snapshot graph `edist`. -/
public theorem edist_self_eq_snapshot_edist (L : LinkStream V) (t : ℝ) (u w : V) :
    L.edist t u t w = (L.snapshot t).edist u w := by
  apply le_antisymm
  · by_cases h : (L.snapshot t).Reachable u w
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
      rw [← hp, ← length_ofSnapshotWalk p]
      exact L.edist_le_length (isPath_ofSnapshotWalk p)
    · rw [SimpleGraph.edist_eq_top_of_not_reachable h]; exact le_top
  · by_cases h : L.Reachable t u t w
    · obtain ⟨p, hp, hp_len⟩ := L.exists_path_length_eq_edist h
      rw [← hp_len, ← length_toSnapshotWalk hp]
      exact SimpleGraph.edist_le (toSnapshotWalk hp)
    · rw [← L.edist_ne_top_iff_reachable, not_not] at h
      rw [h]; exact le_top

/-- `edist = 0` iff `i ≤ j` and `u = w`. -/
public theorem edist_eq_zero_iff (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) :
    L.edist i u j w = 0 ↔ i ≤ j ∧ u = w := by
  constructor
  · intro h
    have hr : L.Reachable i u j w := (L.edist_ne_top_iff_reachable i u j w).mp (by simp [h])
    obtain ⟨p, hp, hplen⟩ := L.exists_path_length_eq_edist hr
    rw [h, Nat.cast_eq_zero] at hplen
    have hnil : p.steps = [] := List.eq_nil_of_length_eq_zero hplen
    rcases hp with ⟨hij, hhead, hlast, _, _, _⟩
    simp only [TemporalSeq.last, hnil, List.getLast?_nil] at hlast
    exact ⟨hij, hhead.symm.trans hlast⟩
  · rintro ⟨hij, rfl⟩
    exact le_antisymm (L.edist_le_length (isPath_nil hij)) bot_le

/-- A shortest path from `(i, u)` to `(j, w)` (Section 2, line 157). -/
@[expose]
public def IsShortestPath (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : Prop :=
  L.IsPath i u j w p ∧ (p.length : ℕ∞) = L.edist i u j w

/-- The set `SP((i, u), (j, w))` of all shortest paths from `(i, u)` to `(j, w)`. -/
@[expose]
public def spSet (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Set (TemporalSeq V) :=
  {p | L.IsShortestPath i u j w p}

/-- Membership characterization of `spSet`. -/
public theorem mem_spSet_iff (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : p ∈ L.spSet i u j w ↔ L.IsShortestPath i u j w p := Iff.rfl

/-- Every shortest path visits each vertex at most once (simplicity). -/
public theorem IsShortestPath.vertex_injective {L : LinkStream V} {i j : ℝ} {u w : V}
    {p : TemporalSeq V} (hp : L.IsShortestPath i u j w p)
    {r₁ r₂ : ℕ} (h₁ : r₁ ≤ p.steps.length) (h₂ : r₂ ≤ p.steps.length)
    (hv : p.vertex r₁ = p.vertex r₂) : r₁ = r₂ := by
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this h₂ h₁ hv.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let t₀ : ℝ := if h0 : r₁ = 0 then i else (p.steps[r₁ - 1]'(by omega)).1
  have ht₀_i : i ≤ t₀ := by
    dsimp [t₀]; split_ifs with h0
    · exact le_rfl
    · exact (hp.1.2.2.2.2.1 (r₁ - 1) (by omega)).1
  have ht₀_j : t₀ ≤ j := by
    dsimp [t₀]; split_ifs with h0
    · exact hp.1.1
    · exact (hp.1.2.2.2.2.1 (r₁ - 1) (by omega)).2
  have htake : L.IsPath i u t₀ (p.vertex r₁) (p.take r₁) := by
    refine hp.1.take h₁ ht₀_i fun m hm hmr ↦ ?_
    dsimp [t₀]
    have hne0 : r₁ ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    exact hp.1.2.2.2.2.2 m (r₁ - 1) hm (by omega) (by omega)
  have hdrop : L.IsPath t₀ (p.vertex r₂) j w (p.drop r₂) := by
    refine hp.1.drop h₂ ht₀_j fun m hm hmr ↦ ?_
    dsimp [t₀]; split_ifs with h0
    · exact (hp.1.2.2.2.2.1 m hm).1
    · exact hp.1.2.2.2.2.2 (r₁ - 1) m (by omega) hm (by omega)
  rw [← hv] at hdrop
  have hshort := htake.append hdrop
  have hle : L.edist i u j w ≤ ((p.take r₁).append (p.drop r₂)).length :=
    L.edist_le_length hshort
  rw [← hp.2] at hle
  have hlen : ((p.take r₁).append (p.drop r₂)).length < p.length := by
    simp only [TemporalSeq.length, TemporalSeq.append, TemporalSeq.take, TemporalSeq.drop,
      List.length_append, List.length_take, List.length_drop]
    omega
  exact not_lt_of_ge (Nat.cast_le.mp hle) hlen

/-- Shifting all timestamps of a path `p` that lie strictly in `]t₁, t₂[` up to `t₂`. -/
@[expose]
public noncomputable def shiftUpInIoo (p : TemporalSeq V) (t₁ t₂ : ℝ) : TemporalSeq V :=
  let _ : DecidableRel (· < · : ℝ → ℝ → Prop) := Classical.decRel _
  ⟨p.head, p.steps.map fun s ↦ (if t₁ < s.1 ∧ s.1 < t₂ then t₂ else s.1, s.2)⟩

/-- Shifting all timestamps of a path `p` that lie strictly in `]t₁, t₂[` down to `t₁`. -/
@[expose]
public noncomputable def shiftDownInIoo (p : TemporalSeq V) (t₁ t₂ : ℝ) : TemporalSeq V :=
  let _ : DecidableRel (· < · : ℝ → ℝ → Prop) := Classical.decRel _
  ⟨p.head, p.steps.map fun s ↦ (if t₁ < s.1 ∧ s.1 < t₂ then t₁ else s.1, s.2)⟩

/-- `shiftUpInIoo` preserves path validity when `t₁ < t₂ ≤ j` and no event time lies in
`]t₁, t₂[`. -/
public theorem IsPath.shiftUpInIoo {L : LinkStream V} {i j t₁ t₂ : ℝ} {u w : V}
    {p : TemporalSeq V} (hp : L.IsPath i u j w p) (hlt : t₁ < t₂) (ht₂j : t₂ ≤ j)
    (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) :
    L.IsPath i u j w (LinkStream.shiftUpInIoo p t₁ t₂) := by
  classical
  rcases hp with ⟨hij, hhead, hlast, hadj, hbounds, hmono⟩
  have hv : ∀ r ≤ p.steps.length, (LinkStream.shiftUpInIoo p t₁ t₂).vertex r = p.vertex r := by
    intro r hr
    cases r with
    | zero => simp [LinkStream.shiftUpInIoo, TemporalSeq.vertex]
    | succ m =>
      have hm : m < p.steps.length := Nat.lt_of_succ_le hr
      have hm' : m < (LinkStream.shiftUpInIoo p t₁ t₂).steps.length := by
        simpa [LinkStream.shiftUpInIoo] using hm
      rw [TemporalSeq.vertex_succ _ hm', TemporalSeq.vertex_succ _ hm]
      simp [LinkStream.shiftUpInIoo]
  refine ⟨hij, hhead, ?_, ?_, ?_, ?_⟩
  · rw [← TemporalSeq.vertex_length,
      show (LinkStream.shiftUpInIoo p t₁ t₂).steps.length = p.steps.length by
        simp [LinkStream.shiftUpInIoo],
      hv _ le_rfl, p.vertex_length, hlast]
  · intro r hr
    have hr' : r < p.steps.length := by simpa [LinkStream.shiftUpInIoo] using hr
    rw [hv r (le_of_lt hr'), hv (r + 1) (Nat.succ_le_of_lt hr')]
    simp only [LinkStream.shiftUpInIoo, List.getElem_map]
    split_ifs with hmem
    · have h1 := hadj r hr'
      rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno hmem.1 hmem.2] at h1
      exact L.snapshotRight_le_snapshot_of_no_event hlt hno h1
    · exact hadj r hr'
  · intro r hr
    have hr' : r < p.steps.length := by simpa [LinkStream.shiftUpInIoo] using hr
    simp only [LinkStream.shiftUpInIoo, List.getElem_map]
    split_ifs with hmem
    · exact ⟨(hbounds r hr').1.trans (le_of_lt hmem.2), ht₂j⟩
    · exact hbounds r hr'
  · intro r₁ r₂ h₁ h₂ hle
    have hr₁ : r₁ < p.steps.length := by simpa [LinkStream.shiftUpInIoo] using h₁
    have hr₂ : r₂ < p.steps.length := by simpa [LinkStream.shiftUpInIoo] using h₂
    have h12 := hmono r₁ r₂ hr₁ hr₂ hle
    simp only [LinkStream.shiftUpInIoo, List.getElem_map]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · by_contra hlt'
      push Not at hlt'
      exact h2 ⟨lt_of_lt_of_le h1.1 h12, hlt'⟩
    · exact h12.trans (le_of_lt h2.2)
    · exact h12

/-- `shiftDownInIoo` preserves path validity when `i ≤ t₁` and no event time lies in `]t₁, t₂[`. -/
public theorem IsPath.shiftDownInIoo {L : LinkStream V} {i j t₁ t₂ : ℝ} {u w : V}
    {p : TemporalSeq V} (hp : L.IsPath i u j w p) (hit₁ : i ≤ t₁)
    (hno : ∀ e ∈ L.eventTimes, ¬ (t₁ < e ∧ e < t₂)) :
    L.IsPath i u j w (LinkStream.shiftDownInIoo p t₁ t₂) := by
  classical
  rcases hp with ⟨hij, hhead, hlast, hadj, hbounds, hmono⟩
  have hv : ∀ r ≤ p.steps.length, (LinkStream.shiftDownInIoo p t₁ t₂).vertex r = p.vertex r := by
    intro r hr
    cases r with
    | zero => simp [LinkStream.shiftDownInIoo, TemporalSeq.vertex]
    | succ m =>
      have hm : m < p.steps.length := Nat.lt_of_succ_le hr
      have hm' : m < (LinkStream.shiftDownInIoo p t₁ t₂).steps.length := by
        simpa [LinkStream.shiftDownInIoo] using hm
      rw [TemporalSeq.vertex_succ _ hm', TemporalSeq.vertex_succ _ hm]
      simp [LinkStream.shiftDownInIoo]
  refine ⟨hij, hhead, ?_, ?_, ?_, ?_⟩
  · rw [← TemporalSeq.vertex_length,
      show (LinkStream.shiftDownInIoo p t₁ t₂).steps.length = p.steps.length by
        simp [LinkStream.shiftDownInIoo],
      hv _ le_rfl, p.vertex_length, hlast]
  · intro r hr
    have hr' : r < p.steps.length := by simpa [LinkStream.shiftDownInIoo] using hr
    rw [hv r (le_of_lt hr'), hv (r + 1) (Nat.succ_le_of_lt hr')]
    simp only [LinkStream.shiftDownInIoo, List.getElem_map]
    split_ifs with hmem
    · have h1 := hadj r hr'
      rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno hmem.1 hmem.2] at h1
      exact L.snapshotRight_le_snapshot t₁ h1
    · exact hadj r hr'
  · intro r hr
    have hr' : r < p.steps.length := by simpa [LinkStream.shiftDownInIoo] using hr
    simp only [LinkStream.shiftDownInIoo, List.getElem_map]
    split_ifs with hmem
    · exact ⟨hit₁, (le_of_lt hmem.1).trans (hbounds r hr').2⟩
    · exact hbounds r hr'
  · intro r₁ r₂ h₁ h₂ hle
    have hr₁ : r₁ < p.steps.length := by simpa [LinkStream.shiftDownInIoo] using h₁
    have hr₂ : r₂ < p.steps.length := by simpa [LinkStream.shiftDownInIoo] using h₂
    have h12 := hmono r₁ r₂ hr₁ hr₂ hle
    simp only [LinkStream.shiftDownInIoo, List.getElem_map]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (le_of_lt h1.1).trans h12
    · by_contra hlt'
      push Not at hlt'
      exact h1 ⟨hlt', lt_of_le_of_lt h12 h2.2⟩
    · exact h12

/-- Duration of any valid path is nonnegative. -/
public theorem IsPath.duration_nonneg {L : LinkStream V} {i j : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) : 0 ≤ p.duration := by
  by_cases hne : p.steps = []
  · simp [TemporalSeq.duration, hne]
  · rw [p.duration_eq_sub hne, TemporalSeq.arrivalTime, TemporalSeq.startTime]
    have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    have h := hp.2.2.2.2.2 0 (p.steps.length - 1) hlen (by omega) (Nat.zero_le _)
    linarith

/-- Any non-event time `t` inside an active link interval is strictly bracketed by two consecutive
event times `t₁ < t < t₂`. -/
private theorem exists_event_bracket {L : LinkStream V} {t : ℝ} {e : Sym2 V} {I : ClosedSeg}
    (ht : t ∉ L.eventTimes) (hI : I ∈ L.intervals e) (hlo : I.lo ≤ t) (hhi : t ≤ I.hi) :
    ∃ t₁ t₂ : ℝ, t₁ ∈ L.eventTimes ∧ t₂ ∈ L.eventTimes ∧ t₁ < t ∧ t < t₂ ∧
      (∀ s ∈ L.eventTimes, s < t → s ≤ t₁) ∧
      (∀ s ∈ L.eventTimes, ¬ (t₁ < s ∧ s < t₂)) := by
  classical
  have hlo_mem : I.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
  have hhi_mem : I.hi ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inr rfl⟩
  let below := L.eventTimes.filter (· < t)
  let above := L.eventTimes.filter (t < ·)
  have hbne : below.Nonempty := ⟨I.lo, Finset.mem_filter.mpr
    ⟨hlo_mem, lt_of_le_of_ne hlo (fun h ↦ ht (h ▸ hlo_mem))⟩⟩
  have hane : above.Nonempty := ⟨I.hi, Finset.mem_filter.mpr
    ⟨hhi_mem, lt_of_le_of_ne hhi (fun h ↦ ht (h ▸ hhi_mem))⟩⟩
  refine ⟨below.max' hbne, above.min' hane,
    (Finset.mem_filter.mp (Finset.max'_mem below hbne)).1,
    (Finset.mem_filter.mp (Finset.min'_mem above hane)).1,
    (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2,
    (Finset.mem_filter.mp (Finset.min'_mem above hane)).2,
    fun s hs hlt ↦ Finset.le_max' below s (Finset.mem_filter.mpr ⟨hs, hlt⟩), ?_⟩
  intro s hs ⟨h1, h2⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact not_le_of_gt h1 (Finset.le_max' below s (Finset.mem_filter.mpr ⟨hs, hlt⟩))
  · exact ht (heq ▸ hs)
  · exact not_le_of_gt h2 (Finset.min'_le above s (Finset.mem_filter.mpr ⟨hs, hgt⟩))

/-- Any path `p` from `(i, u)` to `(j, w)` admits a path `q` from `(i, u)` to `(j, w)` with
`q.duration ≤ p.duration` whose duration is either `0` or `a - s` for some event times
`s, a ∈ L.eventTimes` with `s < a`. -/
public theorem exists_tightened_path {L : LinkStream V} {i j : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) :
    ∃ q : TemporalSeq V, L.IsPath i u j w q ∧ q.duration ≤ p.duration ∧
      (q.duration = 0 ∨
        ∃ (hq : q.steps ≠ []),
          q.startTime hq ∈ L.eventTimes ∧ q.arrivalTime hq ∈ L.eventTimes ∧
          q.startTime hq < q.arrivalTime hq) := by
  classical
  by_cases hd0 : p.duration = 0
  · exact ⟨p, hp, le_rfl, Or.inl hd0⟩
  have hne : p.steps ≠ [] := by intro h; simp [TemporalSeq.duration, h] at hd0
  have hdpos : 0 < p.duration := lt_of_le_of_ne hp.duration_nonneg (Ne.symm hd0)
  -- Step 1: tighten `startTime` to an event time (or collapse to duration 0).
  have hstep1 : ∃ p₁ : TemporalSeq V, L.IsPath i u j w p₁ ∧ p₁.duration ≤ p.duration ∧
      (p₁.duration = 0 ∨ ∃ h₁ : p₁.steps ≠ [], p₁.startTime h₁ ∈ L.eventTimes) := by
    by_cases hs : p.startTime hne ∈ L.eventTimes
    · exact ⟨p, hp, le_rfl, Or.inr ⟨hne, hs⟩⟩
    · have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
      rcases hp.2.2.2.1 0 hlen with ⟨I₀, hI₀, hlo₀, hhi₀⟩
      have hs_eq : (p.steps[0]'hlen).1 = p.startTime hne := by
        simp [TemporalSeq.startTime, List.head_eq_getElem_zero]
      rw [hs_eq] at hlo₀ hhi₀
      obtain ⟨t₁, t₂, _, ht₂_mem, ht₁, ht₂, _, hno⟩ := exists_event_bracket hs hI₀ hlo₀ hhi₀
      by_cases hcase : p.arrivalTime hne < t₂
      · let q : TemporalSeq V := ⟨p.head, p.steps.map fun s ↦ (p.startTime hne, s.2)⟩
        have hv : ∀ r ≤ p.steps.length, q.vertex r = p.vertex r := by
          intro r hr
          cases r with
          | zero => simp [q, TemporalSeq.vertex]
          | succ m =>
            have hm : m < p.steps.length := Nat.lt_of_succ_le hr
            rw [TemporalSeq.vertex_succ _ (by simpa [q] using hm), TemporalSeq.vertex_succ _ hm]
            simp [q]
        have hq : L.IsPath i u j w q := by
          rcases hp with ⟨hij, hhead, hlast, hadj, hbounds, hmono⟩
          refine ⟨hij, hhead, ?_, ?_, ?_, fun _ _ _ _ _ ↦ by simp [q]⟩
          · rw [← TemporalSeq.vertex_length, show q.steps.length = p.steps.length by simp [q],
              hv _ le_rfl, p.vertex_length, hlast]
          · intro r hr
            have hr' : r < p.steps.length := by simpa [q] using hr
            rw [hv r (le_of_lt hr'), hv (r + 1) (Nat.succ_le_of_lt hr')]
            simp only [q, List.getElem_map]
            have hr_ge : p.startTime hne ≤ (p.steps[r]'hr').1 := by
              rw [← hs_eq]; exact hmono 0 r hlen hr' (Nat.zero_le _)
            have hr_le : (p.steps[r]'hr').1 ≤ p.arrivalTime hne := by
              have hlast_eq : (p.steps[p.steps.length - 1]'(by omega)).1 = p.arrivalTime hne := by
                simp [TemporalSeq.arrivalTime, List.getLast_eq_getElem]
              rw [← hlast_eq]
              exact hmono r (p.steps.length - 1) hr' (by omega) (by omega)
            have h1 := hadj r hr'
            rw [L.snapshot_eq_snapshotRight_of_mem_Ioo hno (lt_of_lt_of_le ht₁ hr_ge)
              (lt_of_le_of_lt hr_le hcase),
              ← L.snapshot_eq_snapshotRight_of_mem_Ioo hno ht₁ ht₂] at h1
            exact h1
          · intro r _; simp only [q, List.getElem_map, ← hs_eq]; exact hbounds 0 hlen
        have hq_dur : q.duration = 0 := by
          rw [q.duration_eq_sub (by simp [q, hne])]
          simp [q, TemporalSeq.arrivalTime, TemporalSeq.startTime]
        exact ⟨q, hq, by linarith, Or.inl hq_dur⟩
      · push Not at hcase
        have ht₂_le_j : t₂ ≤ j := hcase.trans (by
          have hlast_eq : (p.steps[p.steps.length - 1]'(by omega)).1 = p.arrivalTime hne := by
            simp [TemporalSeq.arrivalTime, List.getLast_eq_getElem]
          rw [← hlast_eq]; exact (hp.2.2.2.2.1 (p.steps.length - 1) (by omega)).2)
        let q := shiftUpInIoo p t₁ t₂
        have hq : L.IsPath i u j w q := hp.shiftUpInIoo (ht₁.trans ht₂) ht₂_le_j hno
        have hq_ne : q.steps ≠ [] := by simp [q, shiftUpInIoo, hne]
        have hq_start : q.startTime hq_ne = t₂ := by
          simp only [q, shiftUpInIoo, TemporalSeq.startTime, List.head_map]
          have hcond : t₁ < (p.steps.head hne).1 ∧ (p.steps.head hne).1 < t₂ := ⟨ht₁, ht₂⟩
          simp [hcond]
        have hq_arr : q.arrivalTime hq_ne = p.arrivalTime hne := by
          simp only [q, shiftUpInIoo, TemporalSeq.arrivalTime, List.getLast_map]
          have hna : ¬ (t₁ < (p.steps.getLast hne).1 ∧ (p.steps.getLast hne).1 < t₂) :=
            fun h ↦ not_lt_of_ge hcase h.2
          simp [hna]
        have hq_dur : q.duration ≤ p.duration := by
          rw [q.duration_eq_sub hq_ne, p.duration_eq_sub hne, hq_start, hq_arr]; linarith
        exact ⟨q, hq, hq_dur, Or.inr ⟨hq_ne, hq_start ▸ ht₂_mem⟩⟩
  -- Step 2: tighten `arrivalTime` of `p₁` to an event time (or collapse to duration 0).
  rcases hstep1 with ⟨p₁, hp₁, hdur₁, hd₁0 | ⟨hne₁, hs₁⟩⟩
  · exact ⟨p₁, hp₁, hdur₁, Or.inl hd₁0⟩
  by_cases hd₁0 : p₁.duration = 0
  · exact ⟨p₁, hp₁, hdur₁, Or.inl hd₁0⟩
  have hst₁_lt : p₁.startTime hne₁ < p₁.arrivalTime hne₁ := by
    have hpos : 0 < p₁.duration := lt_of_le_of_ne hp₁.duration_nonneg (Ne.symm hd₁0)
    rw [p₁.duration_eq_sub hne₁] at hpos; linarith
  by_cases ha₁ : p₁.arrivalTime hne₁ ∈ L.eventTimes
  · exact ⟨p₁, hp₁, hdur₁, Or.inr ⟨hne₁, hs₁, ha₁, hst₁_lt⟩⟩
  · have hlen₁ : 0 < p₁.steps.length := List.length_pos_of_ne_nil hne₁
    rcases hp₁.2.2.2.1 (p₁.steps.length - 1) (by omega) with ⟨I₁, hI₁, hlo₁, hhi₁⟩
    have ha_eq : (p₁.steps[p₁.steps.length - 1]'(by omega)).1 = p₁.arrivalTime hne₁ := by
      simp [TemporalSeq.arrivalTime, List.getLast_eq_getElem]
    rw [ha_eq] at hlo₁ hhi₁
    obtain ⟨t₁, t₂, ht₁_mem, _, ht₁, ht₂, hle₁, hno⟩ := exists_event_bracket ha₁ hI₁ hlo₁ hhi₁
    have hs₁_le_t₁ : p₁.startTime hne₁ ≤ t₁ := hle₁ _ hs₁ hst₁_lt
    have hi_le_t₁ : i ≤ t₁ := by
      have h0 := (hp₁.2.2.2.2.1 0 hlen₁).1
      have h0eq : (p₁.steps[0]'hlen₁).1 = p₁.startTime hne₁ := by
        simp [TemporalSeq.startTime, List.head_eq_getElem_zero]
      linarith
    let q := shiftDownInIoo p₁ t₁ t₂
    have hq : L.IsPath i u j w q := hp₁.shiftDownInIoo hi_le_t₁ hno
    have hq_ne : q.steps ≠ [] := by simp [q, shiftDownInIoo, hne₁]
    have hq_start : q.startTime hq_ne = p₁.startTime hne₁ := by
      simp only [q, shiftDownInIoo, TemporalSeq.startTime, List.head_map]
      have hns : ¬ (t₁ < (p₁.steps.head hne₁).1 ∧ (p₁.steps.head hne₁).1 < t₂) :=
        fun h ↦ not_lt_of_ge hs₁_le_t₁ h.1
      simp [hns]
    have hq_arr : q.arrivalTime hq_ne = t₁ := by
      simp only [q, shiftDownInIoo, TemporalSeq.arrivalTime, List.getLast_map]
      have hcond : t₁ < (p₁.steps.getLast hne₁).1 ∧ (p₁.steps.getLast hne₁).1 < t₂ := ⟨ht₁, ht₂⟩
      simp [hcond]
    have hq_dur : q.duration ≤ p₁.duration := by
      rw [q.duration_eq_sub hq_ne, p₁.duration_eq_sub hne₁, hq_start, hq_arr]; linarith
    rcases eq_or_lt_of_le hs₁_le_t₁ with heq | hlt'
    · refine ⟨q, hq, hq_dur.trans hdur₁, Or.inl ?_⟩
      rw [q.duration_eq_sub hq_ne, hq_start, hq_arr, heq, sub_self]
    · exact ⟨q, hq, hq_dur.trans hdur₁, Or.inr ⟨hq_ne, hq_start ▸ hs₁, hq_arr ▸ ht₁_mem,
        by rw [hq_start, hq_arr]; exact hlt'⟩⟩

/-- Latency `ℓ((i, u), (j, w))` as the infimum of durations of all paths from `(i, u)` to
`(j, w)` (well-defined whenever `(i, u) ⟶ (j, w)`). -/
public noncomputable def latency (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : ℝ :=
  sInf (TemporalSeq.duration '' {p | L.IsPath i u j w p})

/-- Every path duration is at least `L.latency i u j w`. -/
public theorem latency_le_duration {L : LinkStream V} {i j : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsPath i u j w p) : L.latency i u j w ≤ p.duration :=
  csInf_le ⟨0, fun _ ⟨_, hq, h⟩ ↦ h ▸ hq.duration_nonneg⟩ ⟨p, hp, rfl⟩

/-- Every reachable pair `(i, u) ⟶ (j, w)` admits a fastest path attaining `L.latency`. -/
public theorem exists_fastestPath {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) :
    ∃ p : TemporalSeq V, L.IsPath i u j w p ∧ p.duration = L.latency i u j w := by
  classical
  let cand : Finset ℝ :=
    insert 0 ((L.eventTimes ×ˢ L.eventTimes).image fun sa ↦ sa.2 - sa.1)
  let realized := cand.filter fun d ↦ ∃ p, L.IsPath i u j w p ∧ p.duration = d
  have hne : realized.Nonempty := by
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq, _, hq0 | ⟨hqne, hs, ha, _⟩⟩ := L.exists_tightened_path hp
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, q, hq, hq0⟩⟩
    · refine ⟨q.duration, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, q, hq, rfl⟩⟩
      refine Finset.mem_image.mpr ⟨(q.startTime hqne, q.arrivalTime hqne),
        Finset.mem_product.mpr ⟨hs, ha⟩, (q.duration_eq_sub hqne).symm⟩
  obtain ⟨_, p₀, hp₀, hp₀_dur⟩ := Finset.mem_filter.mp (Finset.min'_mem realized hne)
  refine ⟨p₀, hp₀, le_antisymm ?_ (L.latency_le_duration hp₀)⟩
  rw [hp₀_dur]
  refine le_csInf (let ⟨p, hp⟩ := h; ⟨p.duration, p, hp, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqle, hq0 | ⟨hqne, hs, ha, _⟩⟩ := L.exists_tightened_path hp
  · have hmem : (0 : ℝ) ∈ realized :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, q, hq, hq0⟩
    exact (Finset.min'_le realized 0 hmem).trans (hq0 ▸ hqle)
  · have hmem : q.duration ∈ realized := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, q, hq, rfl⟩
      exact Finset.mem_image.mpr ⟨(q.startTime hqne, q.arrivalTime hqne),
        Finset.mem_product.mpr ⟨hs, ha⟩, (q.duration_eq_sub hqne).symm⟩
    exact (Finset.min'_le realized q.duration hmem).trans hqle

/-- Latency is nonnegative for reachable pairs. -/
public theorem latency_nonneg {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) : 0 ≤ L.latency i u j w := by
  obtain ⟨p, hp, hdur⟩ := L.exists_fastestPath h
  exact hdur ▸ hp.duration_nonneg

/-- Latency is at most `j - i` for reachable pairs. -/
public theorem latency_le_sub {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) : L.latency i u j w ≤ j - i := by
  obtain ⟨p, hp⟩ := h
  refine (L.latency_le_duration hp).trans ?_
  by_cases hne : p.steps = []
  · simp [TemporalSeq.duration, hne]; linarith [hp.1]
  · rw [p.duration_eq_sub hne]
    have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hne
    have h1 : i ≤ p.startTime hne := by
      simpa [TemporalSeq.startTime, List.head_eq_getElem_zero] using (hp.2.2.2.2.1 0 hlen).1
    have h2 : p.arrivalTime hne ≤ j := by
      simpa [TemporalSeq.arrivalTime, List.getLast_eq_getElem] using
        (hp.2.2.2.2.1 (p.steps.length - 1) (by omega)).2
    linarith

/-- Monotonicity of latency in the time window (widening the window decreases latency). -/
public theorem latency_anti {L : LinkStream V} {i i' j j' : ℝ} {u w : V}
    (h : L.Reachable i u j w) (hi : i' ≤ i) (hj : j ≤ j') :
    L.latency i' u j' w ≤ L.latency i u j w := by
  obtain ⟨p, hp, hdur⟩ := L.exists_fastestPath h
  rw [← hdur]
  exact L.latency_le_duration (hp.mono hi hj)

/-- A fastest path from `(i, u)` to `(j, w)` (Section 2, line 157). -/
@[expose]
public def IsFastestPath (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : Prop :=
  L.IsPath i u j w p ∧ p.duration = L.latency i u j w

/-- Minimum length among fastest paths from `(i, u)` to `(j, w)` (`⊤` iff unreachable). -/
public noncomputable def sfpEdist (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : ℕ∞ :=
  sInf ((fun p : TemporalSeq V ↦ (p.length : ℕ∞)) '' {p | L.IsFastestPath i u j w p})

/-- A shortest fastest path from `(i, u)` to `(j, w)` (Section 2, line 157): minimum length among
all fastest paths. -/
@[expose]
public def IsShortestFastestPath (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : Prop :=
  L.IsFastestPath i u j w p ∧ (p.length : ℕ∞) = L.sfpEdist i u j w

/-- The set `SFP((i, u), (j, w))` of all shortest fastest paths from `(i, u)` to `(j, w)`. -/
@[expose]
public def sfpSet (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V) : Set (TemporalSeq V) :=
  {p | L.IsShortestFastestPath i u j w p}

/-- The set `SFP((i, u), (j, w), (t, v))` of shortest fastest paths involving `(t, v)`. -/
@[expose]
public def sfpThroughSet (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (t : ℝ) (v : V) : Set (TemporalSeq V) :=
  {p | L.IsShortestFastestPath i u j w p ∧ p.Involves t v}

/-- Membership characterization of `sfpSet`. -/
public theorem mem_sfpSet_iff (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (p : TemporalSeq V) : p ∈ L.sfpSet i u j w ↔ L.IsShortestFastestPath i u j w p := Iff.rfl

/-- Membership characterization of `sfpThroughSet`. -/
public theorem mem_sfpThroughSet_iff (L : LinkStream V) (i : ℝ) (u : V) (j : ℝ) (w : V)
    (t : ℝ) (v : V) (p : TemporalSeq V) :
    p ∈ L.sfpThroughSet i u j w t v ↔ L.IsShortestFastestPath i u j w p ∧ p.Involves t v :=
  Iff.rfl

/-- Every fastest path has length at least `L.sfpEdist i u j w`. -/
public theorem sfpEdist_le_length {L : LinkStream V} {i j : ℝ} {u w : V} {p : TemporalSeq V}
    (hp : L.IsFastestPath i u j w p) : L.sfpEdist i u j w ≤ p.length :=
  csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl⟩

/-- Lower bound characterization of `L.sfpEdist`. -/
public theorem le_sfpEdist {L : LinkStream V} {i j : ℝ} {u w : V} {n : ℕ∞}
    (h : ∀ p, L.IsFastestPath i u j w p → n ≤ p.length) : n ≤ L.sfpEdist i u j w := by
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-- Every reachable pair admits a shortest fastest path. -/
public theorem exists_shortestFastestPath {L : LinkStream V} {i j : ℝ} {u w : V}
    (h : L.Reachable i u j w) :
    ∃ p : TemporalSeq V, L.IsShortestFastestPath i u j w p := by
  let S : Set ℕ := {n | ∃ p, L.IsFastestPath i u j w p ∧ p.length = n}
  have hne : S.Nonempty :=
    let ⟨p, hp, hdur⟩ := L.exists_fastestPath h
    ⟨p.length, p, ⟨hp, hdur⟩, rfl⟩
  obtain ⟨p, hp, hplen⟩ := Nat.sInf_mem hne
  refine ⟨p, hp, le_antisymm ?_ (csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl⟩)⟩
  refine le_csInf ⟨(p.length : ℕ∞), p, hp, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [hplen]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨q, hq, rfl⟩)

end LinkStream

end Papers.arxiv_2102_06543
