module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.SlidingWindowAMS
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Fintype.Grid
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Approximate Heavy Hitters (`alg:hh`, `thm:hh`, `arXiv:2109.01635`)

Formalizes Section 3 of Braverman–Wei–Zhou (`arXiv:2109.01635`), including the universe-masked
variant needed for Section 4's subsampled sliding-window streams:

- **Algorithm 2 (`alg:hh`, `main.tex:648-678`)**: one-pass sliding-window `ν`-approximate
  `η`-heavy hitters (`slidingWindowHHAlgMasked`, `slidingWindowHHAlg`, `slidingWindowHH`)
  combining `slidingWindowAMSAlgMasked`, a smooth histogram of `countSketchHHAlg` instances at
  threshold `ν * η / 32`, and deterministic `slidingWindowCounterAlg` instances for candidate
  heavy hitters.
- **Lemma `lem:hh:low` (`main.tex:682-686`)**: items with `f_i ≤ (η / 8) ‖f‖₂` are not reported.
- **Lemma `lem:hh:high` (`main.tex:696-701`)**: items with `f_i ≥ η ‖f‖₂` are reported, and every
  reported item satisfies `f̂_i ≤ f_i ≤ (1 + ν) f̂_i`.
- **Theorem `thm:hh` (`main.tex:310-316`)**: high-probability correctness
  (`solves_slidingWindowHH`, `solves_slidingWindowHHMasked`). Space bounds are proved in
  `Papers.arxiv_2109_01635.HeavyHittersSpace`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Cslib.Probability Finset
open scoped BigOperators

/-- Geometric decay ratio `(17 / 16) / (211 / 200) = 425 / 422 > 1` between checkpoints two steps
apart in Algorithm 2 (`alg:hh`). -/
@[expose]
noncomputable def hhDecayGamma : ℝ := 425 / 422

theorem hhDecayGamma_eq : hhDecayGamma = 425 / 422 := rfl

/-! ### Algorithm 2 (`alg:hh`, `main.tex:648-678`), masked and unmasked -/

/-- Shared random seed for Algorithm 2 (`alg:hh`): one sliding-window AMS seed and one shared
CountSketch heavy-hitters seed at threshold `ν * η / 32`. -/
abbrev HHSeed (n : ℕ) (ν η : ℝ) (r : ℕ) : Type :=
  AMSWindowSeed n r × CountSketchHHSeed n (csBucketBits (ν * η / 32)) r

/-- Memory state of Algorithm 2 (`alg:hh`). -/
structure HHState (n : ℕ) (ν η : ℝ) (r : ℕ) where
  /-- Sliding-window `L₂` smooth-histogram estimator state (`slidingWindowAMSAlgMasked`). -/
  amsState : AMSWindowState r
  /-- Surviving CountSketch heavy-hitter checkpoints `(a, csState_a)` (`≤ K_T`). -/
  checkpoints : List (ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r)
  /-- Tracked candidate items `(i, startTime, cntState)` (`≤ K_H`). -/
  counters : List (Fin n × ℕ × CounterState)

/-- Output of Algorithm 2 (`alg:hh`): a reported heavy-hitter set `H : Finset (Fin n)` together
with a frequency estimate `est : Fin n → ℝ`. -/
abbrev HHOutput (n : ℕ) : Type :=
  Finset (Fin n) × (Fin n → ℝ)

/-- Pruning predicate for the checkpoint list `T` in Algorithm 2 (`alg:hh`, line 661):
`X_a ≤ (17 / 16) * X_c`. -/
def keepHHMasked {n : ℕ} {ν η : ℝ} {r K_ams : ℕ} (mask : Fin n → Bool) (ω_ams : AMSWindowSeed n r)
    (amsSt : AMSWindowState r) (len : ℕ)
    (b₁ b₂ : ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r) : Prop :=
  (slidingWindowAMSAlgMasked n r K_ams mask ω_ams).output amsSt (len - b₁.1) ≤
    (17 / 16 : ℝ) * (slidingWindowAMSAlgMasked n r K_ams mask ω_ams).output amsSt (len - b₂.1)

/-- Union of heavy-hitter sets reported by all surviving `CountSketch` checkpoints. -/
noncomputable def checkpointsUnion {n : ℕ} {ν η : ℝ} {r : ℕ}
    (ω_cs : CountSketchHHSeed n (csBucketBits (ν * η / 32)) r)
    (cps : List (ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r)) : Finset (Fin n) :=
  cps.foldl (fun acc b ↦ acc ∪ (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2) ∅

private theorem mem_checkpointsUnion_iff {n : ℕ} {ν η : ℝ} {r : ℕ}
    (ω_cs : CountSketchHHSeed n (csBucketBits (ν * η / 32)) r)
    (cps : List (ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r)) (i : Fin n) :
    i ∈ checkpointsUnion ω_cs cps ↔
      ∃ b ∈ cps, i ∈ (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 := by
  have hgen : ∀ (acc : Finset (Fin n))
      (l : List (ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r)),
      i ∈ l.foldl (fun s b ↦ s ∪ (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2) acc ↔
        i ∈ acc ∨ ∃ b ∈ l, i ∈ (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons b tl ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      tauto
  simpa [checkpointsUnion] using hgen ∅ cps

/-- Update the tracked-item counter list when `u` arrives at time `t` and the active candidate set
is `H_union`: advance existing surviving counters, initialize new candidates from `[u]` at start
time `t`, and cap the list at `K_H` entries. -/
@[expose]
noncomputable def updateHHCounters (n : ℕ) (ν : ℝ) (K_H t : ℕ) (u : Fin n)
    (H_union : Finset (Fin n)) (old : List (Fin n × ℕ × CounterState)) :
    List (Fin n × ℕ × CounterState) := by
  classical
  let kept := (old.filter fun e ↦ e.1 ∈ H_union).map fun e ↦
    (e.1, e.2.1, (slidingWindowCounterAlg n e.1 ν).update e.2.2 u)
  let keptItems := kept.map Prod.fst
  let added := ((List.finRange n).filter fun i ↦ i ∈ H_union ∧ i ∉ keptItems).map fun i ↦
    (i, t, (slidingWindowCounterAlg n i ν).update (slidingWindowCounterAlg n i ν).init u)
  exact (kept ++ added).take K_H

private theorem updateHHCounters_step (n : ℕ) (ν : ℝ) (K_H t : ℕ) (u : Fin n)
    (H : Finset (Fin n)) (old : List (Fin n × ℕ × CounterState)) :
    (updateHHCounters n ν K_H t u H old).length ≤ K_H ∧
      ∀ e ∈ updateHHCounters n ν K_H t u H old,
        (∃ e₀ ∈ old, e = (e₀.1, e₀.2.1, (slidingWindowCounterAlg n e₀.1 ν).update e₀.2.2 u)) ∨
        ∃ i : Fin n, e = (i, t, (slidingWindowCounterAlg n i ν).update
          (slidingWindowCounterAlg n i ν).init u) := by
  classical
  dsimp only [updateHHCounters]
  refine ⟨List.length_take_le _ _, fun e he ↦ ?_⟩
  have he1 := List.mem_of_mem_take he
  simp only [List.mem_append, List.mem_map, List.mem_filter] at he1
  rcases he1 with ⟨e₀, ⟨he₀, _⟩, rfl⟩ | ⟨i, _, rfl⟩
  · exact Or.inl ⟨e₀, he₀, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Masked deterministic **Algorithm 2 (`alg:hh`, `main.tex:648-678`)** given universe mask
`mask : Fin n → Bool`, seed `ω`, window size `W`, threshold `η`, accuracy `ν`, sketch depth `r`,
and caps `(K_ams, K_T, K_H)`. On `mask u = false`, global time increments and expired checkpoints
and counters advance without modifying CountSketch sketches or starting new checkpoints, preserving
exact sliding-window expiration timestamps on `(activeWindow W s).filter mask`. -/
@[expose]
noncomputable def slidingWindowHHAlgMasked (n W : ℕ) (η ν : ℝ) (r K_ams K_T K_H : ℕ)
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) :
    Algorithm (HHState n ν η r) (Fin n) (HHOutput n) where
  init := ⟨(slidingWindowAMSAlgMasked n r K_ams mask ω.1).init, [], []⟩
  update q u := by
    classical
    let t := q.amsState.1
    let len := t + 1
    let ams' := (slidingWindowAMSAlgMasked n r K_ams mask ω.1).update q.amsState u
    if mask u then
      let csAlg := countSketchHHAlg n (ν * η / 32) r ω.2
      let cps0 := (q.checkpoints.map fun b ↦ (b.1, csAlg.update b.2 u)) ++
        [(t, csAlg.update csAlg.init u)]
      let cps1 := dropExpired (len - W) cps0
      let cps' := (pruneRightmost (keepHHMasked (K_ams := K_ams) mask ω.1 ams' len) cps1).take K_T
      let H_union := (checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true
      let cnts' := updateHHCounters n ν K_H t u H_union q.counters
      exact ⟨ams', cps', cnts'⟩
    else
      let cps' := (dropExpired (len - W) q.checkpoints).take K_T
      let H_union := (checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true
      let cnts' := updateHHCounters n ν K_H t u H_union q.counters
      exact ⟨ams', cps', cnts'⟩
  output q := by
    classical
    let F : ℝ := (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output q.amsState W
    let wStart : ℕ := q.amsState.1 - W
    let est : Fin n → ℝ := fun i ↦
      match q.counters.find? (fun e ↦ decide (e.1 = i)) with
      | some e => ((slidingWindowCounterAlg n e.1 ν).output e.2.2 (wStart - e.2.1) : ℝ)
      | none => 0
    let H : Finset (Fin n) :=
      @Finset.filter (Fin n) (fun i ↦ 0 < est i ∧ (η / 2) * F ≤ est i)
        (Classical.decPred _) Finset.univ
    exact (H, est)

theorem slidingWindowHHAlgMasked_init (n W : ℕ) (η ν : ℝ) (r K_ams K_T K_H : ℕ)
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) :
    (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).init =
      ⟨(slidingWindowAMSAlgMasked n r K_ams mask ω.1).init, [], []⟩ := rfl

theorem slidingWindowHHAlgMasked_update_step {n W : ℕ} {η ν : ℝ} {r K_ams K_T K_H : ℕ}
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) (q : HHState n ν η r) (u : Fin n) :
    let q' := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).update q u
    q'.amsState = (slidingWindowAMSAlgMasked n r K_ams mask ω.1).update q.amsState u ∧
    q'.checkpoints.length ≤ K_T ∧
    (∀ b ∈ q'.checkpoints,
      if mask u then
        (∃ b₀ ∈ q.checkpoints,
          b = (b₀.1, (countSketchHHAlg n (ν * η / 32) r ω.2).update b₀.2 u)) ∨
        b = (q.amsState.1, (countSketchHHAlg n (ν * η / 32) r ω.2).update
          (countSketchHHAlg n (ν * η / 32) r ω.2).init u)
      else b ∈ q.checkpoints) ∧
    q'.counters.length ≤ K_H ∧
    (∀ e ∈ q'.counters,
      (∃ e₀ ∈ q.counters, e = (e₀.1, e₀.2.1, (slidingWindowCounterAlg n e₀.1 ν).update e₀.2.2 u)) ∨
      ∃ i : Fin n, e = (i, q.amsState.1, (slidingWindowCounterAlg n i ν).update
        (slidingWindowCounterAlg n i ν).init u)) := by
  classical
  dsimp only [slidingWindowHHAlgMasked]
  by_cases hmu : mask u = true
  · simp only [eq_true hmu, ↓reduceDIte, ↓reduceIte, true_and]
    refine ⟨List.length_take_le _ _, fun b hb ↦ ?_,
      (updateHHCounters_step _ _ _ _ _ _ _).1, (updateHHCounters_step _ _ _ _ _ _ _).2⟩
    have hb3 := (dropExpired_sublist _ _).subset ((pruneRightmost_sublist _ _).subset
      (List.mem_of_mem_take hb))
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb3
    rcases hb3 with ⟨b₀, hb₀, rfl⟩ | rfl
    · exact Or.inl ⟨b₀, hb₀, rfl⟩
    · exact Or.inr rfl
  · simp only [eq_false hmu, ↓reduceDIte, ↓reduceIte, true_and]
    exact ⟨List.length_take_le _ _, fun b hb ↦
      (dropExpired_sublist _ _).subset (List.mem_of_mem_take hb),
      (updateHHCounters_step _ _ _ _ _ _ _).1, (updateHHCounters_step _ _ _ _ _ _ _).2⟩

/-- Deterministic **Algorithm 2 (`alg:hh`, `main.tex:648-678`)** given seed `ω`, window size `W`,
threshold `η`, accuracy `ν`, sketch depth `r`, and caps `(K_ams, K_T, K_H)`. -/
@[expose]
noncomputable def slidingWindowHHAlg (n W : ℕ) (η ν : ℝ) (r K_ams K_T K_H : ℕ)
    (ω : HHSeed n ν η r) :
    Algorithm (HHState n ν η r) (Fin n) (HHOutput n) :=
  slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H (fun _ ↦ true) ω

/-- Randomized **Algorithm 2 (`alg:hh`, `main.tex:648-678`)** with uniform seeds. -/
@[expose]
noncomputable def slidingWindowHH (n W : ℕ) (η ν : ℝ) (r K_ams K_T K_H : ℕ) :
    Randomized (HHState n ν η r) (Fin n) (HHOutput n) :=
  (PMF.uniformOfFintype (HHSeed n ν η r)).map (slidingWindowHHAlg n W η ν r K_ams K_T K_H)

theorem slidingWindowHH_eq (n W : ℕ) (η ν : ℝ) (r K_ams K_T K_H : ℕ) :
    slidingWindowHH n W η ν r K_ams K_T K_H =
      (PMF.uniformOfFintype (HHSeed n ν η r)).map (slidingWindowHHAlg n W η ν r K_ams K_T K_H) :=
  rfl

/-- Masked joint good-seed predicate for Algorithm 2 on `(mask, s)`. -/
@[expose]
def IsGoodHHSeedMasked {n : ℕ} {ν η : ℝ} {r : ℕ} (mask : Fin n → Bool) (s : List (Fin n))
    (ω : HHSeed n ν η r) : Prop :=
  IsGoodAMSSeedMasked mask s ω.1 ∧
    ∀ a b, a < b → b ≤ s.length → (listSeg s a b).filter mask ≠ [] →
      IsCountSketchHeavyHitters (ν * η / 32) ((listSeg s a b).filter mask)
        ((countSketchHHAlg n (ν * η / 32) r ω.2).run ((listSeg s a b).filter mask))

theorem isGoodHHSeedMasked_iff {n : ℕ} {ν η : ℝ} {r : ℕ} (mask : Fin n → Bool) (s : List (Fin n))
    (ω : HHSeed n ν η r) :
    IsGoodHHSeedMasked mask s ω ↔
      IsGoodAMSSeedMasked mask s ω.1 ∧
        ∀ a b, a < b → b ≤ s.length → (listSeg s a b).filter mask ≠ [] →
          IsCountSketchHeavyHitters (ν * η / 32) ((listSeg s a b).filter mask)
            ((countSketchHHAlg n (ν * η / 32) r ω.2).run ((listSeg s a b).filter mask)) :=
  Iff.rfl

/-- Unmasked joint good-seed predicate for Algorithm 2 on stream `s`. -/
def IsGoodHHSeed {n : ℕ} {ν η : ℝ} {r : ℕ} (s : List (Fin n)) (ω : HHSeed n ν η r) : Prop :=
  IsGoodAMSSeed s ω.1 ∧
    ∀ a b, a < b → b ≤ s.length →
      IsCountSketchHeavyHitters (ν * η / 32) (listSeg s a b)
        ((countSketchHHAlg n (ν * η / 32) r ω.2).run (listSeg s a b))

theorem isGoodHHSeedMasked_true_iff {n : ℕ} {ν η : ℝ} {r : ℕ} (s : List (Fin n))
    (ω : HHSeed n ν η r) :
    IsGoodHHSeedMasked (fun _ ↦ true) s ω ↔ IsGoodHHSeed s ω := by
  simp only [IsGoodHHSeedMasked, IsGoodHHSeed, isGoodAMSSeedMasked_true_iff, List.filter_true]
  exact and_congr_right fun _ ↦
    ⟨fun H a b hab hb ↦ H a b hab hb (listSeg_ne_nil hab hb), fun H a b hab hb _ ↦ H a b hab hb⟩

theorem isGoodHHSeedMasked_prefix {n : ℕ} {ν η : ℝ} {r : ℕ} {mask : Fin n → Bool}
    {s : List (Fin n)} {ω : HHSeed n ν η r} (hgood : IsGoodHHSeedMasked mask s ω)
    {u : ℕ} (hu : u ≤ s.length) :
    IsGoodHHSeedMasked mask (s.take u) ω := by
  refine ⟨isGoodAMSSeedMasked_prefix hgood.1 hu, fun a b hab hb hne ↦ ?_⟩
  have hbu : b ≤ u := by
    simp only [List.length_take, Nat.min_eq_left hu] at hb
    exact hb
  rw [listSeg_take_of_le s hbu] at hne ⊢
  exact hgood.2 a b hab (hbu.trans hu) hne

theorem isGoodHHSeed_prefix {n : ℕ} {ν η : ℝ} {r : ℕ} {s : List (Fin n)} {ω : HHSeed n ν η r}
    (hgood : IsGoodHHSeed s ω) {u : ℕ} (hu : u ≤ s.length) :
    IsGoodHHSeed (s.take u) ω := by
  rw [← isGoodHHSeedMasked_true_iff] at hgood ⊢
  exact isGoodHHSeedMasked_prefix hgood hu

/-! ### Inductive invariants of Algorithm 2 (masked) on good seeds -/

private structure HHInvMasked {n : ℕ} (W : ℕ) {η ν : ℝ} {r : ℕ} (K_ams K_T K_H : ℕ)
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) (s : List (Fin n)) (q : HHState n ν η r) : Prop
    where
  ams_eq : q.amsState = (slidingWindowAMSAlgMasked n r K_ams mask ω.1).state s
  cp_len : q.checkpoints.length ≤ K_T
  cp_entries : ∀ b ∈ q.checkpoints, b.1 < s.length ∧ (s.drop b.1).filter mask ≠ [] ∧
    b.2 = (countSketchHHAlg n (ν * η / 32) r ω.2).state ((s.drop b.1).filter mask)
  cp_sorted : (q.checkpoints.map Prod.fst).Pairwise (· < ·)
  cp_head_le : s.filter mask ≠ [] →
    ∃ b₀, q.checkpoints.head? = some b₀ ∧
      (b₀.1 ≤ s.length - W ∨ (listSeg s 0 b₀.1).filter mask = [])
  cp_last_eq : s.filter mask ≠ [] →
    ∃ t₁ st, q.checkpoints.getLast? = some (t₁, st) ∧ (listSeg s (t₁ + 1) s.length).filter mask = []
  cp_chain : q.checkpoints.IsChain fun b₁ b₂ ↦
    (listSeg s (b₁.1 + 1) b₂.1).filter mask = [] ∨
      ∃ c, b₂.1 < c ∧ c ≤ s.length ∧
        ‖freqVec ((listSeg s b₁.1 c).filter mask)‖ ≤
          (17 / 16 : ℝ) ^ 2 * ‖freqVec ((listSeg s b₂.1 c).filter mask)‖
  cnt_nodup : (q.counters.map Prod.fst).Nodup
  cnt_items : ∀ i : Fin n,
    (i ∈ checkpointsUnion ω.2 q.checkpoints ∧ mask i = true) ↔ ∃ e ∈ q.counters, e.1 = i
  cnt_entries : ∀ e ∈ q.counters, e.2.1 < s.length ∧ mask e.1 = true ∧
    e.2.2 = (slidingWindowCounterAlg n e.1 ν).state (s.drop e.2.1) ∧
    (0 < e.2.1 →
      e.1 ∉ checkpointsUnion ω.2
        ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state
          (s.take e.2.1)).checkpoints)

/-- Helper: if `e` is in `l` with `l.map Prod.fst` nodup and `e.1 = i`, then `find?` returns `e`. -/
private theorem find?_eq_some_of_nodup {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {e : α × β} (he : e ∈ l) :
    l.find? (fun x ↦ decide (x.1 = e.1)) = some e := by
  induction l with
  | nil => simp at he
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · simp
    · have hne : a.1 ≠ e.1 := fun heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨e, hmem, rfl⟩)
      simp only [hne, decide_false]
      exact ih hnd.2 hmem

private theorem card_checkpointsUnion_le_masked {n : ℕ} {ν η : ℝ} {r : ℕ} {mask : Fin n → Bool}
    (hν : 0 < ν) (hη : 0 < η) {ω_cs : CountSketchHHSeed n (csBucketBits (ν * η / 32)) r}
    {s : List (Fin n)} {cps : List (ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r)}
    (hgood_cs : ∀ a b, a < b → b ≤ s.length → (listSeg s a b).filter mask ≠ [] →
      IsCountSketchHeavyHitters (ν * η / 32) ((listSeg s a b).filter mask)
        ((countSketchHHAlg n (ν * η / 32) r ω_cs).run ((listSeg s a b).filter mask)))
    (hent : ∀ b ∈ cps, b.1 < s.length ∧ (s.drop b.1).filter mask ≠ [] ∧
      b.2 = (countSketchHHAlg n (ν * η / 32) r ω_cs).state ((s.drop b.1).filter mask)) :
    ((checkpointsUnion ω_cs cps).card : ℝ) ≤ (cps.length : ℝ) * (4096 / (ν * η) ^ 2) := by
  have hθ : 0 < ν * η / 32 := by positivity
  induction cps with
  | nil => simp [checkpointsUnion]
  | cons b tl ih =>
    have hsub : checkpointsUnion ω_cs (b :: tl) =
        (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 ∪ checkpointsUnion ω_cs tl := by
      ext i
      simp only [mem_checkpointsUnion_iff, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [hsub]
    have hcard_u : ((countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 ∪
        checkpointsUnion ω_cs tl).card ≤
        ((countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2).card +
          (checkpointsUnion ω_cs tl).card := Finset.card_union_le _ _
    obtain ⟨hb_lt, hb_ne, hb_st⟩ := hent b List.mem_cons_self
    have hne : (listSeg s b.1 s.length).filter mask ≠ [] := by rwa [listSeg_self_length]
    have hrun : (countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 =
        (countSketchHHAlg n (ν * η / 32) r ω_cs).run ((listSeg s b.1 s.length).filter mask) := by
      rw [hb_st, listSeg_self_length]; rfl
    have hb_card : (((countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2).card : ℝ) ≤
        4096 / (ν * η) ^ 2 := by
      rw [hrun]
      have h1 := card_lt_of_countSketchHeavyHitters hθ hne
        (hgood_cs b.1 s.length hb_lt le_rfl hne)
      have heq : 4 / (ν * η / 32) ^ 2 = 4096 / (ν * η) ^ 2 := by ring
      rwa [heq] at h1
    have htl := ih fun c hc ↦ hent c (List.mem_cons_of_mem b hc)
    have hcast : (((countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2 ∪
        checkpointsUnion ω_cs tl).card : ℝ) ≤
        (((countSketchHHAlg n (ν * η / 32) r ω_cs).output b.2).card : ℝ) +
          ((checkpointsUnion ω_cs tl).card : ℝ) := by exact_mod_cast hcard_u
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem updateHHCounters_spec {n : ℕ} {ν : ℝ} {K_H t : ℕ} {u : Fin n}
    {H_union : Finset (Fin n)} {old : List (Fin n × ℕ × CounterState)}
    (hnd : (old.map Prod.fst).Nodup) (hKH : H_union.card ≤ K_H) :
    let res := updateHHCounters n ν K_H t u H_union old
    (res.map Prod.fst).Nodup ∧
      (∀ i : Fin n, i ∈ H_union ↔ ∃ e ∈ res, e.1 = i) ∧
      ∀ e ∈ res,
        (∃ e₀ ∈ old, e₀.1 = e.1 ∧ e.2.1 = e₀.2.1 ∧
          e.2.2 = (slidingWindowCounterAlg n e.1 ν).update e₀.2.2 u) ∨
        (e.1 ∈ H_union ∧ (∀ e₀ ∈ old, e₀.1 ≠ e.1) ∧ e.2.1 = t ∧
          e.2.2 = (slidingWindowCounterAlg n e.1 ν).update
            (slidingWindowCounterAlg n e.1 ν).init u) := by
  classical
  let kept := (old.filter fun e ↦ e.1 ∈ H_union).map fun e ↦
    (e.1, e.2.1, (slidingWindowCounterAlg n e.1 ν).update e.2.2 u)
  let keptItems := kept.map Prod.fst
  let added := ((List.finRange n).filter fun i ↦ i ∈ H_union ∧ i ∉ keptItems).map fun i ↦
    (i, t, (slidingWindowCounterAlg n i ν).update (slidingWindowCounterAlg n i ν).init u)
  have hkept_fst : keptItems = (old.filter fun e ↦ e.1 ∈ H_union).map Prod.fst := by
    simp [keptItems, kept, List.map_map, Function.comp_def]
  have hkept_nd : keptItems.Nodup := by
    rw [hkept_fst]
    exact hnd.sublist ((List.filter_sublist).map Prod.fst)
  have hadded_fst : added.map Prod.fst =
      (List.finRange n).filter fun i ↦ i ∈ H_union ∧ i ∉ keptItems := by
    simp [added, List.map_map, Function.comp_def]
  have hadded_nd : (added.map Prod.fst).Nodup := by
    rw [hadded_fst]
    exact (List.nodup_finRange n).filter _
  have hdisj : ∀ i ∈ keptItems, i ∉ added.map Prod.fst := by
    intro i hi hmem
    rw [hadded_fst, List.mem_filter] at hmem
    simp only [decide_eq_true_eq] at hmem
    exact hmem.2.2 hi
  have hcat_nd : ((kept ++ added).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hkept_nd, hadded_nd, fun a ha b hb heq ↦ hdisj a ha (heq ▸ hb)⟩
  have hcat_mem : ∀ i : Fin n, i ∈ (kept ++ added).map Prod.fst ↔ i ∈ H_union := by
    intro i
    rw [List.map_append, List.mem_append, hadded_fst, List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (hi | ⟨_, hiH, _⟩)
      · change i ∈ keptItems at hi
        rw [hkept_fst, List.mem_map] at hi
        obtain ⟨e, he, rfl⟩ := hi
        have hf := (List.mem_filter.mp he).2
        simpa using hf
      · exact hiH
    · intro hiH
      by_cases hk : i ∈ keptItems
      · exact Or.inl hk
      · exact Or.inr ⟨List.mem_finRange i, hiH, hk⟩
  have hcat_len : (kept ++ added).length ≤ K_H := by
    have hlen_eq : (kept ++ added).length = ((kept ++ added).map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hcat_nd, List.length_map]
    have hfin_eq : ((kept ++ added).map Prod.fst).toFinset = H_union := by
      ext i
      rw [List.mem_toFinset, hcat_mem]
    rw [hlen_eq, hfin_eq]
    exact hKH
  have hres_eq : updateHHCounters n ν K_H t u H_union old = kept ++ added := by
    simp only [updateHHCounters, kept, keptItems, added]
    exact List.take_of_length_le hcat_len
  dsimp only
  rw [hres_eq]
  refine ⟨hcat_nd, fun i ↦ ?_, fun e he ↦ ?_⟩
  · rw [← hcat_mem i, List.mem_map]
  · rw [List.mem_append] at he
    rcases he with hk | ha
    · left
      simp only [kept, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
      obtain ⟨e₀, ⟨he₀, _⟩, rfl⟩ := hk
      exact ⟨e₀, he₀, rfl, rfl, rfl⟩
    · right
      simp only [added, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
      obtain ⟨i, ⟨_, hiH, hnot⟩, rfl⟩ := ha
      refine ⟨hiH, fun e₀ he₀ heq ↦ hnot ?_, rfl, rfl⟩
      rw [hkept_fst, List.mem_map]
      exact ⟨e₀, List.mem_filter.mpr ⟨he₀, by simp [heq, hiH]⟩, heq⟩

private theorem hhInvMasked_state_of_good {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    {mask : Fin n → Bool} (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ)) :
    HHInvMasked W K_ams K_T K_H mask ω s
      ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s) := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, Nat.zero_le _, by simp [Algorithm.state, slidingWindowHHAlgMasked],
      by simp [Algorithm.state, slidingWindowHHAlgMasked],
      fun h ↦ absurd rfl h, fun h ↦ absurd rfl h,
      by simp [Algorithm.state, slidingWindowHHAlgMasked],
      by simp [Algorithm.state, slidingWindowHHAlgMasked],
      by simp [Algorithm.state, slidingWindowHHAlgMasked, checkpointsUnion],
      by simp [Algorithm.state, slidingWindowHHAlgMasked]⟩
  | append_singleton s u ih =>
    have hgood_s : IsGoodHHSeedMasked mask s ω := by
      have htake : (s ++ [u]).take s.length = s := by simp
      have hg := isGoodHHSeedMasked_prefix hgood (u := s.length) (by simp)
      rwa [htake] at hg
    have hKa_s : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a := by
      have hle : (s.length : ℝ) ^ 2 ≤ ((s ++ [u]).length : ℝ) ^ 2 := by
        have hlen : (s.length : ℝ) ≤ ((s ++ [u]).length : ℝ) := by simp
        nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
      exact hle.trans_lt hKa
    have hKt_s : (s.length : ℝ) < hhDecayGamma ^ K_t := by
      have hlen : (s.length : ℝ) ≤ ((s ++ [u]).length : ℝ) := by simp
      exact hlen.trans_lt hKt
    have ihs := ih hgood_s hKa_s hKt_s
    have hst : (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state (s ++ [u]) =
        (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).update
          ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s) u := by
      rw [Algorithm.state_append]; rfl
    rw [hst]
    set q := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s
    have hams_s := ihs.ams_eq
    have htime_s : q.amsState.1 = s.length := by
      rw [hams_s]
      exact (slidingWindowAMSAlgMasked_state_bounds (K_max := K_ams) mask ω.1 s).1
    let ams' := (slidingWindowAMSAlgMasked n r K_ams mask ω.1).update q.amsState u
    have hams' : ams' = (slidingWindowAMSAlgMasked n r K_ams mask ω.1).state (s ++ [u]) := by
      dsimp only [ams']
      rw [hams_s, Algorithm.state_append]; rfl
    by_cases hmu : mask u = true
    · let csAlg := countSketchHHAlg n (ν * η / 32) r ω.2
      let cps0 := (q.checkpoints.map fun b ↦ (b.1, csAlg.update b.2 u)) ++
        [(q.amsState.1, csAlg.update csAlg.init u)]
      let cps1 := dropExpired (q.amsState.1 + 1 - W) cps0
      let pr := pruneRightmost (keepHHMasked (K_ams := K_ams) mask ω.1 ams' (q.amsState.1 + 1)) cps1
      have hent_cps0 : ∀ b ∈ cps0,
          b.1 < (s ++ [u]).length ∧ ((s ++ [u]).drop b.1).filter mask ≠ [] ∧
          b.2 = csAlg.state (((s ++ [u]).drop b.1).filter mask) := by
        intro b hb
        simp only [cps0, List.mem_append, List.mem_map, List.mem_singleton] at hb
        rcases hb with ⟨b₀, hb₀, rfl⟩ | rfl
        · obtain ⟨hlt, _, hcs⟩ := ihs.cp_entries b₀ hb₀
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [List.drop_append_of_le_length hlt.le, List.filter_append]; simp [hmu]
          · rw [hcs, List.drop_append_of_le_length hlt.le, List.filter_append]
            simp only [List.filter_cons, hmu, ↓reduceIte, List.filter_nil, Algorithm.state_append]
            rfl
        · refine ⟨by simp [htime_s], ?_, ?_⟩
          · rw [htime_s, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
            simp [hmu]
          · rw [htime_s, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
            simp only [List.filter_cons, hmu, ↓reduceIte, List.filter_nil]
            rfl
      have hsorted_cps0 : (cps0.map Prod.fst).Pairwise (· < ·) := by
        have hmap : cps0.map Prod.fst = q.checkpoints.map Prod.fst ++ [q.amsState.1] := by
          simp [cps0, List.map_map, Function.comp_def]
        rw [hmap, List.pairwise_append]
        refine ⟨ihs.cp_sorted, List.pairwise_singleton _ _, ?_⟩
        intro t ht t' ht'
        simp only [List.mem_singleton] at ht'
        subst ht'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        rw [htime_s]
        exact (ihs.cp_entries b hb).1
      have hpr_sub_cps0 : pr.Sublist cps0 :=
        (pruneRightmost_sublist _ cps1).trans (dropExpired_sublist _ cps0)
      have hams_est : ∀ a, a < (s ++ [u]).length →
          let F := (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
            ((q.amsState.1 + 1) - a)
          F ≤ ‖freqVec (((s ++ [u]).drop a).filter mask)‖ ∧
            ‖freqVec (((s ++ [u]).drop a).filter mask)‖ ≤ (211 / 200 : ℝ) * F := by
        intro a ha
        have hcor := slidingWindowAMS_correct_of_good_masked hgood.1 hKa hKams
          (u := (s ++ [u]).length) le_rfl ((s ++ [u]).length - a)
        rw [List.take_length] at hcor
        have hlen_eq : q.amsState.1 + 1 = (s ++ [u]).length := by simp [htime_s]
        have hact : activeWindow ((s ++ [u]).length - a) (s ++ [u]) = (s ++ [u]).drop a := by
          rw [activeWindow_eq_drop]; congr 1; omega
        rw [hact] at hcor
        simpa only [Algorithm.run, hams', hlen_eq] using hcor
      have hpr_len : pr.length ≤ K_T := by
        have hle2K : pr.length ≤ 2 * K_t := by
          by_contra hgt
          push Not at hgt
          have hskip : ∀ (i : ℕ) (hi : i + 2 < pr.length),
              hhDecayGamma * ‖freqVec (((s ++ [u]).drop (pr[i + 2]).1).filter mask)‖ ≤
                ‖freqVec (((s ++ [u]).drop (pr[i]).1).filter mask)‖ := by
            intro i hi
            have hnot : (17 / 16 : ℝ) *
                (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
                  (q.amsState.1 + 1 - (pr[i + 2]).1) <
                (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
                  (q.amsState.1 + 1 - (pr[i]).1) :=
              not_le.mp (pruneRightmost_skip_not_keep
                (keepHHMasked (K_ams := K_ams) mask ω.1 ams' (q.amsState.1 + 1)) cps1 i hi)
            have hlt1 := (hent_cps0 (pr[i]) (hpr_sub_cps0.subset (List.getElem_mem _))).1
            have hlt2 := (hent_cps0 (pr[i + 2]) (hpr_sub_cps0.subset (List.getElem_mem _))).1
            have hb1 := hams_est (pr[i]).1 hlt1
            have hb2 := hams_est (pr[i + 2]).1 hlt2
            dsimp only at hb1 hb2
            have hrat : hhDecayGamma * (211 / 200 : ℝ) = 17 / 16 := by norm_num [hhDecayGamma]
            nlinarith [hb1.1, hb2.2, hnot, hrat]
          have hgeom := geom_growth_of_skip pr
            (fun b ↦ ‖freqVec (((s ++ [u]).drop b.1).filter mask)‖)
            (by norm_num [hhDecayGamma]) hskip K_t (by omega)
          have hne_last := (hent_cps0 (pr[2 * K_t]) (hpr_sub_cps0.subset (List.getElem_mem _))).2.1
          have hge1 : (1 : ℝ) ≤ ‖freqVec (((s ++ [u]).drop (pr[2 * K_t]).1).filter mask)‖ :=
            one_le_norm_freqVec_of_ne_nil hne_last
          have hle_m :
              ‖freqVec (((s ++ [u]).drop (pr[0]).1).filter mask)‖ ≤ ((s ++ [u]).length : ℝ) := by
            have hsq :
                ‖freqVec (((s ++ [u]).drop (pr[0]).1).filter mask)‖ ^ 2 ≤
                  ((s ++ [u]).length : ℝ) ^ 2 := by
              rw [← listSeg_self_length]
              have h1 := norm_freqVec_sq_le_len_sq
                ((listSeg (s ++ [u]) (pr[0]).1 (s ++ [u]).length).filter mask)
              have hlen :
                  (((listSeg (s ++ [u]) (pr[0]).1 (s ++ [u]).length).filter mask).length : ℝ) ≤
                    ((s ++ [u]).length : ℝ) := by
                exact_mod_cast (List.length_filter_le _ _).trans (listSeg_length_le _ _ _)
              nlinarith [Nat.cast_nonneg (α := ℝ)
                ((listSeg (s ++ [u]) (pr[0]).1 (s ++ [u]).length).filter mask).length]
            nlinarith [norm_nonneg (freqVec (((s ++ [u]).drop (pr[0]).1).filter mask)),
              Nat.cast_nonneg (α := ℝ) (s ++ [u]).length]
          have hpow_le : hhDecayGamma ^ K_t ≤ ((s ++ [u]).length : ℝ) := by
            calc hhDecayGamma ^ K_t = hhDecayGamma ^ K_t * 1 := (mul_one _).symm
              _ ≤ hhDecayGamma ^ K_t *
                  ‖freqVec (((s ++ [u]).drop (pr[2 * K_t]).1).filter mask)‖ :=
                  mul_le_mul_of_nonneg_left hge1 (pow_nonneg (by norm_num [hhDecayGamma]) K_t)
              _ ≤ ‖freqVec (((s ++ [u]).drop (pr[0]).1).filter mask)‖ := hgeom
              _ ≤ ((s ++ [u]).length : ℝ) := hle_m
          linarith
        exact hle2K.trans hKT
      have htake_eq : pr.take K_T = pr := List.take_of_length_le hpr_len
      have hch_cps0 : cps0.IsChain fun b₁ b₂ ↦
          (listSeg (s ++ [u]) (b₁.1 + 1) b₂.1).filter mask = [] ∨
            ∃ c, b₂.1 < c ∧ c ≤ (s ++ [u]).length ∧
              ‖freqVec ((listSeg (s ++ [u]) b₁.1 c).filter mask)‖ ≤
                (17 / 16 : ℝ) ^ 2 * ‖freqVec ((listSeg (s ++ [u]) b₂.1 c).filter mask)‖ := by
        let f := fun b : ℕ × CountSketchHHState n (csBucketBits (ν * η / 32)) r ↦
          (b.1, csAlg.update b.2 u)
        have hch_map : (q.checkpoints.map f).IsChain fun b₁ b₂ ↦
            (listSeg (s ++ [u]) (b₁.1 + 1) b₂.1).filter mask = [] ∨
              ∃ c, b₂.1 < c ∧ c ≤ (s ++ [u]).length ∧
                ‖freqVec ((listSeg (s ++ [u]) b₁.1 c).filter mask)‖ ≤
                  (17 / 16 : ℝ) ^ 2 * ‖freqVec ((listSeg (s ++ [u]) b₂.1 c).filter mask)‖ := by
          rw [List.isChain_map, List.isChain_iff_getElem]
          intro i hi
          have hlt2 := (ihs.cp_entries (q.checkpoints[i + 1]) (List.getElem_mem _)).1
          rcases (List.isChain_iff_getElem.mp ihs.cp_chain) i hi with h1 | ⟨c, hltc, hlec, hnorm⟩
          · left
            simp only [f, listSeg_append_singleton_of_le s u hlt2.le]
            exact h1
          · right
            refine ⟨c, hltc, hlec.trans (by simp), ?_⟩
            simp only [f, listSeg_append_singleton_of_le s u hlec]
            exact hnorm
        rw [List.isChain_append]
        refine ⟨hch_map, List.isChain_singleton _, ?_⟩
        intro b₁ hb₁ b₂ hb₂
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb₂
        subst hb₂
        rw [List.getLast?_map] at hb₁
        by_cases hsf : s.filter mask = []
        · have hqnil : q.checkpoints = [] := by
            cases hqc : q.checkpoints with
            | nil => rfl
            | cons b tl =>
              have hne := (ihs.cp_entries b (by simp [hqc])).2.1
              have hdrop : (s.drop b.1).filter mask = [] := by
                rw [← listSeg_self_length]
                exact filter_listSeg_eq_nil_of_sub mask s (Nat.zero_le _)
                  (ihs.cp_entries b (by simp [hqc])).1.le le_rfl
                  (by simpa [listSeg_self_length] using hsf)
              exact absurd hdrop hne
          rw [hqnil] at hb₁
          simp at hb₁
        · obtain ⟨t₁, st_last, hlast, htail⟩ := ihs.cp_last_eq hsf
          rw [hlast] at hb₁
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hb₁
          subst hb₁
          left
          simp only [htime_s, listSeg_append_singleton_of_le s u le_rfl]
          exact htail
      have hH_card : ((checkpointsUnion ω.2 pr).filter fun i ↦ mask i = true).card ≤ K_H := by
        have h1 := card_checkpointsUnion_le_masked hν hη hgood.2 fun b hb ↦
          hent_cps0 b (hpr_sub_cps0.subset hb)
        have hlen_cast : (pr.length : ℝ) ≤ (K_T : ℝ) := by exact_mod_cast hpr_len
        have hfilt_le :
            (((checkpointsUnion ω.2 pr).filter fun i ↦ mask i = true).card : ℝ) ≤
              ((checkpointsUnion ω.2 pr).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        have h2 : (((checkpointsUnion ω.2 pr).filter fun i ↦ mask i = true).card : ℝ) ≤
            (K_H : ℝ) := by
          calc (((checkpointsUnion ω.2 pr).filter fun i ↦ mask i = true).card : ℝ)
              ≤ ((checkpointsUnion ω.2 pr).card : ℝ) := hfilt_le
            _ ≤ (pr.length : ℝ) * (4096 / (ν * η) ^ 2) := h1
            _ ≤ (K_T : ℝ) * (4096 / (ν * η) ^ 2) :=
                mul_le_mul_of_nonneg_right hlen_cast (by positivity)
            _ ≤ (K_H : ℝ) := hKH
        exact_mod_cast h2
      have hcnt := updateHHCounters_spec (n := n) (ν := ν) (K_H := K_H) (t := q.amsState.1)
        (u := u) ihs.cnt_nodup hH_card
      have hupd_eq : (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).update q u =
          ⟨ams', pr, updateHHCounters n ν K_H q.amsState.1 u
            ((checkpointsUnion ω.2 pr).filter fun i ↦ mask i = true) q.counters⟩ := by
        simp only [slidingWindowHHAlgMasked, hmu, ↓reduceDIte, ams', csAlg, cps0, cps1, pr,
          htake_eq]
      rw [hupd_eq]
      refine ⟨hams', hpr_len, fun b hb ↦ hent_cps0 b (hpr_sub_cps0.subset hb),
        hsorted_cps0.sublist (hpr_sub_cps0.map Prod.fst), ?_, ?_, ?_, hcnt.1, ?_, ?_⟩
      · intro _
        by_cases hsf : s.filter mask = []
        · have hqnil : q.checkpoints = [] := by
            cases hqc : q.checkpoints with
            | nil => rfl
            | cons b tl =>
              have hne := (ihs.cp_entries b (by simp [hqc])).2.1
              have hdrop : (s.drop b.1).filter mask = [] := by
                rw [← listSeg_self_length]
                exact filter_listSeg_eq_nil_of_sub mask s (Nat.zero_le _)
                  (ihs.cp_entries b (by simp [hqc])).1.le le_rfl
                  (by simpa [listSeg_self_length] using hsf)
              exact absurd hdrop hne
          refine ⟨(q.amsState.1, csAlg.update csAlg.init u), ?_, Or.inr ?_⟩
          · rw [pruneRightmost_head?]
            simp [cps1, cps0, hqnil, dropExpired_singleton]
          · simp only [htime_s, listSeg_append_singleton_of_le s u le_rfl, listSeg_self_length,
              List.drop_zero]
            exact hsf
        · obtain ⟨b₀, hhead, hcond⟩ := ihs.cp_head_le hsf
          cases hqc : q.checkpoints with
          | nil => rw [hqc] at hhead; simp at hhead
          | cons b rest =>
            rw [hqc, List.head?_cons] at hhead
            injection hhead with hb
            subst hb
            have hhead0 : cps0.head? = some (b.1, csAlg.update b.2 u) := by simp [cps0, hqc]
            by_cases hle0 : b.1 ≤ q.amsState.1 + 1 - W
            · obtain ⟨b', hhead1, hle1⟩ := dropExpired_head_le (q.amsState.1 + 1 - W) hhead0 hle0
              refine ⟨b', by rw [pruneRightmost_head?]; exact hhead1, Or.inl ?_⟩
              simp only [List.length_append, List.length_singleton, htime_s] at hle1 ⊢
              exact hle1
            · push Not at hle0
              have hpre : (listSeg s 0 b.1).filter mask = [] := by
                rcases hcond with hle_s | hpre
                · omega
                · exact hpre
              have hdrop_eq : cps1 = cps0 :=
                dropExpired_of_head_gt (q.amsState.1 + 1 - W) hsorted_cps0 hhead0 hle0
              have hb_lt := (ihs.cp_entries b (by simp [hqc])).1
              refine ⟨(b.1, csAlg.update b.2 u),
                by rw [pruneRightmost_head?, hdrop_eq]; exact hhead0, Or.inr ?_⟩
              dsimp only
              rw [listSeg_append_singleton_of_le s u hb_lt.le]
              exact hpre
      · intro _
        refine ⟨s.length, csAlg.update csAlg.init u, ?_, ?_⟩
        · rw [pruneRightmost_getLast?, dropExpired_getLast?]
          simp [cps0, htime_s]
        · rw [show s.length + 1 = (s ++ [u]).length from by simp, listSeg_self_length,
            List.drop_length, List.filter_nil]
      · have hpr_ch := pruneRightmost_chain (keep := keepHHMasked (K_ams := K_ams) mask ω.1 ams'
          (q.amsState.1 + 1)) (dropExpired_isChain (q.amsState.1 + 1 - W) hch_cps0)
        rw [List.isChain_iff_getElem] at hpr_ch ⊢
        intro i hi
        dsimp only at hi
        rcases hpr_ch i hi with h_old | h_keep
        · exact h_old
        · right
          set b₁ := pr[i]
          set b₂ := pr[i + 1]
          have hlt1 := (hent_cps0 b₁ (hpr_sub_cps0.subset (List.getElem_mem _))).1
          have hlt2 := (hent_cps0 b₂ (hpr_sub_cps0.subset (List.getElem_mem _))).1
          refine ⟨(s ++ [u]).length, hlt2, le_rfl, ?_⟩
          rw [listSeg_self_length, listSeg_self_length]
          have hb1 := hams_est b₁.1 hlt1
          have hb2 := hams_est b₂.1 hlt2
          have hkeep' :
              (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
                  (q.amsState.1 + 1 - b₁.1) ≤
                (17 / 16 : ℝ) *
                  (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
                    (q.amsState.1 + 1 - b₂.1) := h_keep
          have hF1_nn : 0 ≤ (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output ams'
              (q.amsState.1 + 1 - b₁.1) := by
            have hlen_eq : q.amsState.1 + 1 = (s ++ [u]).length := by simp [htime_s]
            rw [hams', hlen_eq]
            exact slidingWindowAMSAlgMasked_run_nonneg (K_max := K_ams) mask ω.1 (s ++ [u])
              ((s ++ [u]).length - b₁.1)
          nlinarith [hb1.2, hb2.1, hkeep']
      · intro i
        simpa only [Finset.mem_filter] using hcnt.2.1 i
      · intro e he
        rcases hcnt.2.2 e he with ⟨e₀, he₀, he1, he21, he22⟩ | ⟨he_memH, hnot, he21, he22⟩
        · obtain ⟨hlt0, hme0, hst0, hnot0⟩ := ihs.cnt_entries e₀ he₀
          refine ⟨by simp; omega, he1 ▸ hme0, ?_, fun hpos ↦ ?_⟩
          · rw [he22, he21, ← he1, hst0, List.drop_append_of_le_length hlt0.le,
              Algorithm.state_append]
            rfl
          · rw [he21, ← he1, List.take_append_of_le_length hlt0.le]
            exact hnot0 (he21 ▸ hpos)
        · have hme : mask e.1 = true := (Finset.mem_filter.mp he_memH).2
          refine ⟨by simp [htime_s, he21], hme, ?_, fun _ ↦ ?_⟩
          · rw [he22, he21, htime_s, List.drop_append_of_le_length le_rfl, List.drop_length,
              List.nil_append]
            rfl
          · rw [he21, htime_s, List.take_append_of_le_length le_rfl, List.take_length]
            intro hmem
            obtain ⟨e₀, he₀, heq⟩ := (ihs.cnt_items e.1).mp ⟨hmem, hme⟩
            exact hnot e₀ he₀ heq
    · have hmu_f : mask u = false := Bool.eq_false_iff.mpr hmu
      let cps' := dropExpired (q.amsState.1 + 1 - W) q.checkpoints
      have hcps'_sub : cps'.Sublist q.checkpoints := dropExpired_sublist _ _
      have hcps'_len : cps'.length ≤ K_T := hcps'_sub.length_le.trans ihs.cp_len
      have htake_eq : cps'.take K_T = cps' := List.take_of_length_le hcps'_len
      have hH_sub : ((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true) ⊆
          ((checkpointsUnion ω.2 q.checkpoints).filter fun i ↦ mask i = true) := by
        intro i hi
        obtain ⟨hiU, hmi⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨?_, hmi⟩
        rw [mem_checkpointsUnion_iff] at hiU ⊢
        obtain ⟨b, hb, hbi⟩ := hiU
        exact ⟨b, hcps'_sub.subset hb, hbi⟩
      have hH_card : ((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true).card ≤ K_H := by
        have h1 := card_checkpointsUnion_le_masked hν hη hgood_s.2 ihs.cp_entries
        have hlen_cast : (q.checkpoints.length : ℝ) ≤ (K_T : ℝ) := by exact_mod_cast ihs.cp_len
        have hfilt_le :
            (((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true).card : ℝ) ≤
              ((checkpointsUnion ω.2 q.checkpoints).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hH_sub).trans (Finset.card_filter_le _ _)
        have h2 : (((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true).card : ℝ) ≤
            (K_H : ℝ) := by
          calc (((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true).card : ℝ)
              ≤ ((checkpointsUnion ω.2 q.checkpoints).card : ℝ) := hfilt_le
            _ ≤ (q.checkpoints.length : ℝ) * (4096 / (ν * η) ^ 2) := h1
            _ ≤ (K_T : ℝ) * (4096 / (ν * η) ^ 2) :=
                mul_le_mul_of_nonneg_right hlen_cast (by positivity)
            _ ≤ (K_H : ℝ) := hKH
        exact_mod_cast h2
      have hcnt := updateHHCounters_spec (n := n) (ν := ν) (K_H := K_H) (t := q.amsState.1)
        (u := u) ihs.cnt_nodup hH_card
      have hupd_eq : (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).update q u =
          ⟨ams', cps', updateHHCounters n ν K_H q.amsState.1 u
            ((checkpointsUnion ω.2 cps').filter fun i ↦ mask i = true) q.counters⟩ := by
        simp only [slidingWindowHHAlgMasked, hmu_f, Bool.false_eq_true, ↓reduceDIte, ams', cps',
          htake_eq]
      rw [hupd_eq]
      refine ⟨hams', hcps'_len, ?_, ihs.cp_sorted.sublist (hcps'_sub.map Prod.fst), ?_, ?_, ?_,
        hcnt.1, fun i ↦ by simpa only [Finset.mem_filter] using hcnt.2.1 i, ?_⟩
      · intro b hb
        obtain ⟨hlt, hne, hcs⟩ := ihs.cp_entries b (hcps'_sub.subset hb)
        have hdrop : ((s ++ [u]).drop b.1).filter mask = (s.drop b.1).filter mask := by
          rw [List.drop_append_of_le_length hlt.le, List.filter_append]; simp [hmu_f]
        exact ⟨by simp; omega, hdrop ▸ hne, hdrop ▸ hcs⟩
      · intro hne_sa
        have hne_s : s.filter mask ≠ [] := by
          rw [List.filter_append] at hne_sa; simpa [hmu_f] using hne_sa
        obtain ⟨b₀, hhead, hcond⟩ := ihs.cp_head_le hne_s
        by_cases hle0 : b₀.1 ≤ q.amsState.1 + 1 - W
        · obtain ⟨b', hhead1, hle1⟩ := dropExpired_head_le (q.amsState.1 + 1 - W) hhead hle0
          refine ⟨b', hhead1, Or.inl ?_⟩
          simp only [List.length_append, List.length_singleton, htime_s] at hle1 ⊢
          exact hle1
        · push Not at hle0
          have hpre : (listSeg s 0 b₀.1).filter mask = [] := by
            rcases hcond with hle_s | hpre
            · omega
            · exact hpre
          have hdrop_eq : cps' = q.checkpoints :=
            dropExpired_of_head_gt (q.amsState.1 + 1 - W) ihs.cp_sorted hhead hle0
          have hb_lt := (ihs.cp_entries b₀ (List.mem_of_head? hhead)).1
          refine ⟨b₀, hdrop_eq ▸ hhead, Or.inr ?_⟩
          rw [listSeg_append_singleton_of_le s u hb_lt.le]
          exact hpre
      · intro hne_sa
        have hne_s : s.filter mask ≠ [] := by
          rw [List.filter_append] at hne_sa; simpa [hmu_f] using hne_sa
        obtain ⟨t₁, st₁, hlast, htail⟩ := ihs.cp_last_eq hne_s
        have ht1_lt := (ihs.cp_entries (t₁, st₁) (List.mem_of_getLast? hlast)).1
        refine ⟨t₁, st₁, by rw [dropExpired_getLast?]; exact hlast, ?_⟩
        rw [listSeg_self_length, List.drop_append_of_le_length (by omega), List.filter_append]
        simp only [List.filter_cons, hmu_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.append_nil, ← listSeg_self_length]
        exact htail
      · have hch_old := dropExpired_isChain (q.amsState.1 + 1 - W) ihs.cp_chain
        rw [List.isChain_iff_getElem] at hch_old ⊢
        intro i hi
        have hlt2 := (ihs.cp_entries (cps'[i + 1]) (hcps'_sub.subset (List.getElem_mem _))).1
        rcases hch_old i hi with h1 | ⟨c, hltc, hlec, hnorm⟩
        · left
          rw [listSeg_append_singleton_of_le s u hlt2.le]
          exact h1
        · right
          refine ⟨c, hltc, hlec.trans (by simp), ?_⟩
          rw [listSeg_append_singleton_of_le s u hlec, listSeg_append_singleton_of_le s u hlec]
          exact hnorm
      · intro e he
        rcases hcnt.2.2 e he with ⟨e₀, he₀, he1, he21, he22⟩ | ⟨he_memH, hnot, _, _⟩
        · obtain ⟨hlt0, hme0, hst0, hnot0⟩ := ihs.cnt_entries e₀ he₀
          refine ⟨by simp; omega, he1 ▸ hme0, ?_, fun hpos ↦ ?_⟩
          · rw [he22, he21, ← he1, hst0, List.drop_append_of_le_length hlt0.le,
              Algorithm.state_append]
            rfl
          · rw [he21, ← he1, List.take_append_of_le_length hlt0.le]
            exact hnot0 (he21 ▸ hpos)
        · obtain ⟨heU, hme⟩ := Finset.mem_filter.mp (hH_sub he_memH)
          obtain ⟨e₀, he₀, heq⟩ := (ihs.cnt_items e.1).mp ⟨heU, hme⟩
          exact absurd heq (hnot e₀ he₀)

/-! ### Lemma `lem:hh:low` (`main.tex:682-686`) and Lemma `lem:hh:high` (`main.tex:696-701`) -/

private theorem count_filter_eq_of_true {α : Type*} [DecidableEq α] {p : α → Bool} {a : α}
    (hp : p a = true) : ∀ l : List α, (l.filter p).count a = l.count a
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.count_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.count_cons, count_filter_eq_of_true hp xs]
    · have hne : x ≠ a := fun h ↦ hpx (h ▸ hp)
      have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpf, hne, count_filter_eq_of_true hp xs]

private theorem count_filter_eq_zero_of_false {α : Type*} [DecidableEq α] {p : α → Bool} {a : α}
    (hp : p a = false) : ∀ l : List α, (l.filter p).count a = 0
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    by_cases hpx : p x = true
    · have hne : x ≠ a := fun h ↦ by rw [h, hp] at hpx; exact Bool.false_ne_true hpx
      simp [hpx, hne, count_filter_eq_zero_of_false hp xs]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpf, count_filter_eq_zero_of_false hp xs]

/-- Under a good seed (masked), every item `i`'s estimated frequency `est i` is a deterministic
underestimate of `((activeWindow W s).filter mask).count i` (and is `0` when `mask i = false`). -/
theorem slidingWindowHHMasked_est_le_true {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    {mask : Fin n → Bool} (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ)) (i : Fin n) :
    ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).2 i ≤
      (((activeWindow W s).filter mask).count i : ℝ) := by
  have hinv := hhInvMasked_state_of_good (W := W) hη hν hgood hKa hKams hKt hKT hKH
  set q := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s
  change (match q.counters.find? (fun e ↦ decide (e.1 = i)) with
    | some e => ((slidingWindowCounterAlg n e.1 ν).output e.2.2 (q.amsState.1 - W - e.2.1) : ℝ)
    | none => 0) ≤ (((activeWindow W s).filter mask).count i : ℝ)
  cases hfind : q.counters.find? (fun e ↦ decide (e.1 = i)) with
  | none => exact Nat.cast_nonneg _
  | some e =>
    have he_mem : e ∈ q.counters := List.mem_of_find?_eq_some hfind
    have hdec : decide (e.1 = i) = true :=
      List.find?_some (p := fun x : Fin n × ℕ × CounterState ↦ decide (x.1 = i)) hfind
    have he1 : e.1 = i := of_decide_eq_true hdec
    obtain ⟨hlt, hme, hst, _⟩ := hinv.cnt_entries e he_mem
    have hmi : mask i = true := he1 ▸ hme
    have htime : q.amsState.1 = s.length := by
      rw [hinv.ams_eq]
      exact (slidingWindowAMSAlgMasked_state_bounds (K_max := K_ams) mask ω.1 s).1
    have hcor := (slidingWindowCounter_correct e.1 hν (s.drop e.2.1) (q.amsState.1 - W - e.2.1)).1
    rw [Algorithm.run, ← hst] at hcor
    have hdrop_eq : (s.drop e.2.1).drop (q.amsState.1 - W - e.2.1) =
        s.drop (max e.2.1 (s.length - W)) := by
      rw [List.drop_drop, htime]; congr 1; omega
    rw [hdrop_eq, he1] at hcor
    have hle_win : (s.drop (max e.2.1 (s.length - W))).count i ≤
        ((activeWindow W s).filter mask).count i := by
      rw [count_filter_eq_of_true hmi, activeWindow_eq_drop]
      have hge : s.length - W ≤ max e.2.1 (s.length - W) := le_max_right _ _
      have heq : s.drop (s.length - W) =
          (s.drop (s.length - W)).take (max e.2.1 (s.length - W) - (s.length - W)) ++
          (s.drop (s.length - W)).drop (max e.2.1 (s.length - W) - (s.length - W)) :=
        (List.take_append_drop _ _).symm
      rw [List.drop_drop, Nat.add_sub_of_le hge] at heq
      rw [heq, List.count_append]
      omega
    dsimp only
    rw [he1]
    exact_mod_cast hcor.trans hle_win

theorem slidingWindowHH_est_le_true {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeed s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ)) (i : Fin n) :
    ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).2 i ≤
      ((activeWindow W s).count i : ℝ) := by
  have h := slidingWindowHHMasked_est_le_true (W := W) (mask := fun _ ↦ true) hη hν
    ((isGoodHHSeedMasked_true_iff s ω).mpr hgood) hKa hKams hKt hKT hKH i
  simpa [slidingWindowHHAlg] using h

theorem mem_slidingWindowHHAlgMasked_run_fst_iff {n W : ℕ} {η ν : ℝ}
    {r K_ams K_T K_H : ℕ} (mask : Fin n → Bool) (ω : HHSeed n ν η r) (s : List (Fin n))
    (i : Fin n) :
    i ∈ ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).1 ↔
      0 < ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).2 i ∧
        (η / 2) * (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output
          ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).amsState W ≤
          ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).2 i := by
  simp only [Algorithm.run, slidingWindowHHAlgMasked, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Lemma `lem:hh:low` (Masked)**: on any good seed, if `f_i ≤ (η / 8) * ‖f‖₂` in the masked
active window `f = freqVec ((activeWindow W s).filter mask)`, then `i` is not reported. -/
theorem slidingWindowHHMasked_low_not_reported {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    {mask : Fin n → Bool} (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    {i : Fin n}
    (hlow : (((activeWindow W s).filter mask).count i : ℝ) ≤
      (η / 8) * ‖freqVec ((activeWindow W s).filter mask)‖) :
    i ∉ ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).1 := by
  have hinv := hhInvMasked_state_of_good (W := W) hη hν hgood hKa hKams hKt hKT hKH
  have hest := slidingWindowHHMasked_est_le_true (W := W) hη hν hgood hKa hKams hKt hKT hKH i
  have hams := slidingWindowAMS_correct_of_good_masked hgood.1 hKa hKams (u := s.length) le_rfl W
  rw [List.take_length] at hams
  intro hmem
  rw [mem_slidingWindowHHAlgMasked_run_fst_iff, hinv.ams_eq] at hmem
  have hF_eq : (slidingWindowAMSAlgMasked n r K_ams mask ω.1).output
      ((slidingWindowAMSAlgMasked n r K_ams mask ω.1).state s) W =
      (slidingWindowAMSAlgMasked n r K_ams mask ω.1).run s W := rfl
  rw [hF_eq] at hmem
  have hF_pos : 0 < (slidingWindowAMSAlgMasked n r K_ams mask ω.1).run s W := by
    by_contra hle0
    push Not at hle0
    have hF0 : (slidingWindowAMSAlgMasked n r K_ams mask ω.1).run s W = 0 :=
      le_antisymm hle0 (slidingWindowAMSAlgMasked_run_nonneg (K_max := K_ams) mask ω.1 s W)
    have hnorm0 : ‖freqVec ((activeWindow W s).filter mask)‖ = 0 :=
      le_antisymm (by linarith [hams.2]) (norm_nonneg _)
    rw [hnorm0, mul_zero] at hlow
    linarith [hmem.1, hest, hlow]
  nlinarith [hmem.2, hest, hlow, hams.2]

/-- **Lemma `lem:hh:low` (`main.tex:682-686`)**: on any good seed, if `f_i ≤ (η / 8) * ‖f‖₂` in
the active window `f = windowFreqVec W s`, then Algorithm 2 (`slidingWindowHHAlg`) does not report
`i`. -/
theorem slidingWindowHH_low_not_reported {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeed s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    {i : Fin n} (hlow : ((activeWindow W s).count i : ℝ) ≤ (η / 8) * ‖windowFreqVec W s‖) :
    i ∉ ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).1 := by
  have h := slidingWindowHHMasked_low_not_reported (W := W) (mask := fun _ ↦ true) hη hν
    ((isGoodHHSeedMasked_true_iff s ω).mpr hgood) hKa hKams hKt hKT hKH
    (by simpa [windowFreqVec_eq_freqVec] using hlow)
  simpa [slidingWindowHHAlg] using h

/-- Key bracket helper for masked `lem:hh:high`: at any prefix `s.take v` with
`(listSeg s wStart v).filter mask ≠ []`, there exists a surviving checkpoint `b` at time `v` with
either `b.1 ≤ wStart` or `(listSeg s wStart b.1).filter mask = []`, and
`‖freqVec ((listSeg s b.1 v).filter mask)‖ ≤ 2 * ‖freqVec ((s.drop wStart).filter mask)‖`. -/
private theorem exists_checkpoint_bracket_masked {n W : ℕ} {η ν : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    {mask : Fin n → Bool} (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    {v : ℕ} (hv_lo : s.length - W < v) (hv_hi : v ≤ s.length)
    (hne_seg : (listSeg s (s.length - W) v).filter mask ≠ []) :
    let qv := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state (s.take v)
    ∃ b ∈ qv.checkpoints,
      (b.1 ≤ s.length - W ∨ (listSeg s (s.length - W) b.1).filter mask = []) ∧
      ‖freqVec ((listSeg s b.1 v).filter mask)‖ ≤
        2 * ‖freqVec ((s.drop (s.length - W)).filter mask)‖ := by
  set t := s.take v
  have ht_len : t.length = v := List.length_take_of_le hv_hi
  have hgood_t : IsGoodHHSeedMasked mask t ω := isGoodHHSeedMasked_prefix hgood hv_hi
  have hKa_t : (t.length : ℝ) ^ 2 < amsDecayGamma ^ K_a := by
    have hle : (t.length : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast (ht_len ▸ hv_hi)
    have hsq : (t.length : ℝ) ^ 2 ≤ (s.length : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) t.length]
    exact hsq.trans_lt hKa
  have hKt_t : (t.length : ℝ) < hhDecayGamma ^ K_t := by
    have hle : (t.length : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast (ht_len ▸ hv_hi)
    exact hle.trans_lt hKt
  have hinv := hhInvMasked_state_of_good (W := W) hη hν hgood_t hKa_t hKams hKt_t hKT hKH
  set qv := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state t
  set wStart := s.length - W
  have ht_ne : t.filter mask ≠ [] := by
    intro hnil
    have hseg0 : (listSeg t 0 v).filter mask = [] := by
      rw [← ht_len, listSeg_self_length, List.drop_zero]; exact hnil
    have h1 : (listSeg t wStart v).filter mask = [] :=
      filter_listSeg_eq_nil_of_sub mask t (Nat.zero_le _) hv_lo.le le_rfl hseg0
    rw [listSeg_take_of_le s le_rfl] at h1
    exact hne_seg h1
  obtain ⟨b₀, hhead, hcond0⟩ := hinv.cp_head_le ht_ne
  obtain ⟨t₁, st_last, hlast, htail⟩ := hinv.cp_last_eq ht_ne
  have hnorm_sub_le : ∀ {a : ℕ}, wStart ≤ a → a ≤ v →
      ‖freqVec ((listSeg s a v).filter mask)‖ ≤ 2 * ‖freqVec ((s.drop wStart).filter mask)‖ := by
    intro a ha1 ha2
    have hsplit1 : listSeg s wStart v = listSeg s wStart a ++ listSeg s a v :=
      (listSeg_append_listSeg s ha1 ha2).symm
    have hsplit2 : s.drop wStart = listSeg s wStart v ++ s.drop v := by
      rw [← listSeg_self_length s wStart, ← listSeg_self_length s v]
      exact (listSeg_append_listSeg s hv_lo.le hv_hi).symm
    have h1 : ‖freqVec ((listSeg s a v).filter mask)‖ ≤
        ‖freqVec ((listSeg s wStart v).filter mask)‖ := by
      rw [hsplit1, List.filter_append]
      exact norm_freqVec_le_append_right _ _
    have h2 : ‖freqVec ((listSeg s wStart v).filter mask)‖ ≤
        ‖freqVec ((s.drop wStart).filter mask)‖ := by
      rw [hsplit2, List.filter_append]
      exact norm_freqVec_le_append_left _ _
    linarith [norm_nonneg (freqVec ((s.drop wStart).filter mask))]
  by_cases hb0_gt : wStart < b₀.1
  · have hpre : (listSeg t 0 b₀.1).filter mask = [] := by
      rcases hcond0 with hle0 | hpre
      · rw [ht_len] at hle0; omega
      · exact hpre
    have hb0_lt : b₀.1 < v := ht_len ▸ (hinv.cp_entries b₀ (List.mem_of_head? hhead)).1
    have hgap : (listSeg s wStart b₀.1).filter mask = [] := by
      have h1 := filter_listSeg_eq_nil_of_sub mask t (Nat.zero_le _) hb0_gt.le le_rfl hpre
      rwa [listSeg_take_of_le s hb0_lt.le] at h1
    exact ⟨b₀, List.mem_of_head? hhead, Or.inr hgap, hnorm_sub_le hb0_gt.le hb0_lt.le⟩
  · push Not at hb0_gt
    cases hfind : qv.checkpoints.find? (fun b ↦ decide (wStart < b.1)) with
    | none =>
      have hlast_mem : (t₁, st_last) ∈ qv.checkpoints := List.mem_of_getLast? hlast
      have hnot_gt : ¬(wStart < t₁) := by
        have hff := List.find?_eq_none.mp hfind _ hlast_mem
        simpa using hff
      have ht1_ge : wStart ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have htail_v : (listSeg t (t₁ + 1) v).filter mask = [] := ht_len ▸ htail
        have h1 : (listSeg t wStart v).filter mask = [] :=
          filter_listSeg_eq_nil_of_sub mask t (by omega) hv_lo.le le_rfl htail_v
        rw [listSeg_take_of_le s le_rfl] at h1
        exact hne_seg h1
      have heq_w : t₁ = wStart := by omega
      exact ⟨(t₁, st_last), hlast_mem, Or.inl (by omega), heq_w ▸ hnorm_sub_le le_rfl hv_lo.le⟩
    | some b_next =>
      have hfind' : qv.checkpoints.find? (fun b ↦ decide (wStart + 1 ≤ b.1)) = some b_next := by
        convert hfind using 2
      rcases find?_bracket_of_sorted Prod.fst hinv.cp_sorted hfind' with
        ⟨hhead_n, hle_n⟩ | ⟨idx, hidx, hget, hlt_p, hle_n⟩
      · rw [hhead] at hhead_n
        injection hhead_n with heq
        subst heq
        omega
      · set bp := qv.checkpoints[idx]
        have hbp_mem : bp ∈ qv.checkpoints := List.getElem_mem _
        have hbp_le : bp.1 ≤ wStart := by
          have hlt_p' : bp.1 < wStart + 1 := hlt_p
          omega
        by_cases heq_w : bp.1 = wStart
        · exact ⟨bp, hbp_mem, Or.inl hbp_le, heq_w ▸ hnorm_sub_le le_rfl hv_lo.le⟩
        · have hch := (List.isChain_iff_getElem.mp hinv.cp_chain) idx hidx
          rw [hget] at hch
          have hbn_lt : b_next.1 < v := by
            have := (hinv.cp_entries b_next (by rw [← hget]; exact List.getElem_mem _)).1
            omega
          rcases hch with hgap_all | ⟨c, hbc, hct, hsm_c⟩
          · have hbp_eq : qv.checkpoints[idx] = bp := rfl
            rw [hbp_eq] at hgap_all
            have hgap : (listSeg s wStart b_next.1).filter mask = [] := by
              have h1 := filter_listSeg_eq_nil_of_sub mask t (a := bp.1 + 1) (b := b_next.1)
                (c := wStart) (d := b_next.1) (by omega) (by omega) le_rfl hgap_all
              rwa [listSeg_take_of_le s hbn_lt.le] at h1
            exact ⟨b_next, by rw [← hget]; exact List.getElem_mem _, Or.inr hgap,
              hnorm_sub_le (by omega) hbn_lt.le⟩
          · refine ⟨bp, hbp_mem, Or.inl hbp_le, ?_⟩
            have hsm_t : ‖freqVec ((t.drop bp.1).filter mask)‖ ≤
                2 * ‖freqVec ((t.drop b_next.1).filter mask)‖ := by
              have hbp_lt_bn : bp.1 < b_next.1 := by omega
              have h1 : listSeg t bp.1 c = listSeg t bp.1 b_next.1 ++ listSeg t b_next.1 c :=
                (listSeg_append_listSeg t hbp_lt_bn.le hbc.le).symm
              have h2 : t.drop bp.1 =
                  listSeg t bp.1 b_next.1 ++ listSeg t b_next.1 c ++ listSeg t c t.length := by
                rw [h1.symm, listSeg_append_listSeg t (by omega) hct, listSeg_self_length]
              have h3 : t.drop b_next.1 = listSeg t b_next.1 c ++ listSeg t c t.length := by
                rw [listSeg_append_listSeg t hbc.le hct, listSeg_self_length]
              rw [h2, h3, List.filter_append, List.filter_append, List.filter_append]
              have hXa :
                  ‖freqVec ((listSeg t bp.1 b_next.1).filter mask ++
                    (listSeg t b_next.1 c).filter mask)‖ / (17 / 16 : ℝ) ≤
                  (17 / 16 : ℝ) * ‖freqVec ((listSeg t b_next.1 c).filter mask)‖ := by
                rw [← List.filter_append, ← h1, div_le_iff₀ (by norm_num)]
                linarith
              exact l2_smooth_of_approx ((listSeg t bp.1 b_next.1).filter mask)
                ((listSeg t b_next.1 c).filter mask) ((listSeg t c t.length).filter mask) hXa
                (by linarith [norm_nonneg (freqVec ((listSeg t b_next.1 c).filter mask))]) le_rfl
            have hseg_eq : listSeg s bp.1 v = t.drop bp.1 := listSeg_eq_drop_take s bp.1 v
            rw [hseg_eq]
            have hbn_le : ‖freqVec ((t.drop b_next.1).filter mask)‖ ≤
                ‖freqVec ((s.drop wStart).filter mask)‖ := by
              have hsplit1 : listSeg s wStart v =
                  listSeg s wStart b_next.1 ++ listSeg s b_next.1 v :=
                (listSeg_append_listSeg s (by omega) hbn_lt.le).symm
              have hsplit2 : s.drop wStart = listSeg s wStart v ++ s.drop v := by
                rw [← listSeg_self_length s wStart, ← listSeg_self_length s v]
                exact (listSeg_append_listSeg s hv_lo.le hv_hi).symm
              have hle1 : ‖freqVec ((t.drop b_next.1).filter mask)‖ ≤
                  ‖freqVec ((listSeg s wStart v).filter mask)‖ := by
                rw [← listSeg_eq_drop_take s b_next.1 v, hsplit1, List.filter_append]
                exact norm_freqVec_le_append_right _ _
              have hle2 : ‖freqVec ((listSeg s wStart v).filter mask)‖ ≤
                  ‖freqVec ((s.drop wStart).filter mask)‖ := by
                rw [hsplit2, List.filter_append]
                exact norm_freqVec_le_append_left _ _
              exact hle1.trans hle2
            linarith

/-- Key tracking lower bound (masked): on any good seed, if `mask i = true` and
`f_i ≥ (ν * η / 16) * ‖f‖₂` in the masked active window (with `‖f‖₂ > 0`), then `i` is tracked in
`counters` and its estimate satisfies `f_i - (ν * η / 16) * ‖f‖₂ ≤ (1 + ν / 4) * est i`. -/
private theorem slidingWindowHHMasked_est_ge_of_heavy {n W : ℕ} {η ν : ℝ}
    {r K_a K_ams K_t K_T K_H : ℕ} {mask : Fin n → Bool}
    (hη : 0 < η) (hν : 0 < ν) {ω : HHSeed n ν η r} {s : List (Fin n)}
    (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    {i : Fin n} (hmi : mask i = true)
    (hpos_f : 0 < ‖freqVec ((activeWindow W s).filter mask)‖)
    (hheavy : (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
      (((activeWindow W s).filter mask).count i : ℝ)) :
    (((activeWindow W s).filter mask).count i : ℝ) -
        (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
      (1 + ν / 4) * ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).2 i := by
  classical
  set wStart := s.length - W
  have hwin : activeWindow W s = s.drop wStart := activeWindow_eq_drop W s
  have hwStart_lt : wStart < s.length := by
    by_contra hge
    push Not at hge
    have hempty : activeWindow W s = [] := by rw [hwin, List.drop_of_length_le hge]
    have h0 : ‖freqVec ((activeWindow W s).filter mask)‖ = 0 := by
      rw [hempty, List.filter_nil, freqVec_nil, norm_zero]
    linarith
  have hmem_at : ∀ v, wStart < v → v ≤ s.length →
      (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((listSeg s wStart v).filter mask).count i : ℝ) →
      i ∈ checkpointsUnion ω.2
        ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state
          (s.take v)).checkpoints := by
    intro v hv_lo hv_hi hcnt
    have hne_seg : (listSeg s wStart v).filter mask ≠ [] := by
      intro hnil
      rw [hnil, List.count_nil, Nat.cast_zero] at hcnt
      have hpos : 0 < (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ := by positivity
      linarith
    obtain ⟨b, hb_mem, hb_cond, hbr⟩ :=
      exists_checkpoint_bracket_masked (W := W) hη hν hgood hKa hKams hKt hKT hKH hv_lo hv_hi
        hne_seg
    have hgood_v := isGoodHHSeedMasked_prefix hgood hv_hi
    have hKa_v : ((s.take v).length : ℝ) ^ 2 < amsDecayGamma ^ K_a := by
      have hle : ((s.take v).length : ℝ) ≤ (s.length : ℝ) := by
        exact_mod_cast (List.length_take_le v s).trans hv_hi
      nlinarith [Nat.cast_nonneg (α := ℝ) (s.take v).length]
    have hKt_v : ((s.take v).length : ℝ) < hhDecayGamma ^ K_t := by
      have hle : ((s.take v).length : ℝ) ≤ (s.length : ℝ) := by
        exact_mod_cast (List.length_take_le v s).trans hv_hi
      exact hle.trans_lt hKt
    have hinv_v := hhInvMasked_state_of_good (W := W) hη hν hgood_v hKa_v hKams hKt_v hKT hKH
    obtain ⟨hb_lt, hb_ne, hb_st⟩ := hinv_v.cp_entries b hb_mem
    have hb_lt_v : b.1 < v := by rwa [List.length_take_of_le hv_hi] at hb_lt
    have hb_ne_seg : (listSeg s b.1 v).filter mask ≠ [] := by
      rwa [listSeg_eq_drop_take]
    have hrun_b : (countSketchHHAlg n (ν * η / 32) r ω.2).output b.2 =
        (countSketchHHAlg n (ν * η / 32) r ω.2).run ((listSeg s b.1 v).filter mask) := by
      rw [hb_st, listSeg_eq_drop_take]; rfl
    rw [mem_checkpointsUnion_iff]
    refine ⟨b, hb_mem, ?_⟩
    rw [hrun_b]
    have hcs_good := hgood.2 b.1 v hb_lt_v hv_hi hb_ne_seg
    refine (isCountSketchHeavyHitters_iff.mp hcs_good).1 i ?_
    have hcnt_le : ((listSeg s wStart v).filter mask).count i ≤
        ((listSeg s b.1 v).filter mask).count i := by
      rcases hb_cond with hb_le | hgap
      · have hb_le' : b.1 ≤ wStart := hb_le
        rw [← listSeg_append_listSeg s hb_le' hv_lo.le, List.filter_append, List.count_append]
        omega
      · by_cases hle_wb : wStart ≤ b.1
        · rw [← listSeg_append_listSeg s hle_wb hb_lt_v.le, List.filter_append, hgap,
            List.nil_append]
        · push Not at hle_wb
          rw [← listSeg_append_listSeg s hle_wb.le hv_lo.le, List.filter_append, List.count_append]
          omega
    have hcnt_le' : (((listSeg s wStart v).filter mask).count i : ℝ) ≤
        (((listSeg s b.1 v).filter mask).count i : ℝ) := by exact_mod_cast hcnt_le
    rw [← hwin] at hbr
    have hνη : 0 < ν * η := mul_pos hν hη
    nlinarith [hνη, hbr, hcnt, hcnt_le']
  have hex_v : ∃ v : ℕ, wStart < v ∧ v ≤ s.length ∧
      (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((listSeg s wStart v).filter mask).count i : ℝ) := by
    refine ⟨s.length, hwStart_lt, le_rfl, ?_⟩
    rw [listSeg_self_length, ← hwin]
    exact hheavy
  set u₀ := Nat.find hex_v
  obtain ⟨hu0_lo, hu0_hi, hu0_cnt⟩ := Nat.find_spec hex_v
  have hu0_lo' : wStart < u₀ := hu0_lo
  have hinv := hhInvMasked_state_of_good (W := W) hη hν hgood hKa hKams hKt hKT hKH
  have hi_final : i ∈ checkpointsUnion ω.2
      ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).checkpoints := by
    have h1 := hmem_at s.length hwStart_lt le_rfl
      (by rw [listSeg_self_length, ← hwin]; exact hheavy)
    simpa [List.take_length] using h1
  obtain ⟨e, he_mem, he1⟩ := (hinv.cnt_items i).mp ⟨hi_final, hmi⟩
  obtain ⟨he_lt, _, he_st, he_not⟩ := hinv.cnt_entries e he_mem
  have he_lt_u0 : e.2.1 < u₀ := by
    by_contra hge
    push Not at hge
    have hpos_t0 : 0 < e.2.1 := by omega
    have hmem_t0 : i ∈ checkpointsUnion ω.2
        ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state
          (s.take e.2.1)).checkpoints := by
      refine hmem_at e.2.1 (by omega) he_lt.le ?_
      have hmono : ((listSeg s wStart u₀).filter mask).count i ≤
          ((listSeg s wStart e.2.1).filter mask).count i := by
        rw [← listSeg_append_listSeg s hu0_lo'.le hge, List.filter_append, List.count_append]
        omega
      exact hu0_cnt.trans (by exact_mod_cast hmono)
    exact he_not hpos_t0 (he1.symm ▸ hmem_t0)
  have hfind :
      ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).counters.find?
        (fun x ↦ decide (x.1 = i)) = some e := by
    rw [← he1]
    exact find?_eq_some_of_nodup hinv.cnt_nodup he_mem
  have hest_eq : ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s).2 i =
      ((slidingWindowCounterAlg n e.1 ν).output e.2.2
        (((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).amsState.1 -
          W - e.2.1) : ℝ) := by
    change (match ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).counters.find?
        (fun x ↦ decide (x.1 = i)) with
      | some x => ((slidingWindowCounterAlg n x.1 ν).output x.2.2 _ : ℝ)
      | none => 0) = _
    rw [hfind]
  rw [hest_eq]
  have htime : ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).amsState.1 =
      s.length := by
    rw [hinv.ams_eq]
    exact (slidingWindowAMSAlgMasked_state_bounds (K_max := K_ams) mask ω.1 s).1
  have hcor := (slidingWindowCounter_correct e.1 hν (s.drop e.2.1)
    (((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).amsState.1 -
      W - e.2.1)).2
  rw [Algorithm.run, ← he_st] at hcor
  have hdrop_eq : (s.drop e.2.1).drop
      (((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s).amsState.1 -
        W - e.2.1) =
      s.drop (max e.2.1 wStart) := by
    rw [List.drop_drop, htime]; congr 1; omega
  rw [hdrop_eq, he1] at hcor
  have hmiss : (((activeWindow W s).filter mask).count i : ℝ) -
      (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
      ((s.drop (max e.2.1 wStart)).count i : ℝ) := by
    by_cases hle : e.2.1 ≤ wStart
    · rw [max_eq_right hle, ← hwin, count_filter_eq_of_true hmi]
      have hnn : 0 ≤ (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ := by positivity
      linarith
    · push Not at hle
      rw [max_eq_left hle.le]
      have hsplit : activeWindow W s = listSeg s wStart e.2.1 ++ s.drop e.2.1 := by
        rw [hwin, ← listSeg_self_length s wStart, ← listSeg_self_length s e.2.1]
        exact (listSeg_append_listSeg s hle.le he_lt.le).symm
      have hcnt_split : (((activeWindow W s).filter mask).count i : ℝ) =
          (((listSeg s wStart e.2.1).filter mask).count i : ℝ) +
            ((s.drop e.2.1).count i : ℝ) := by
        simp only [hsplit, List.filter_append, List.count_append, count_filter_eq_of_true hmi,
          Nat.cast_add]
      have hlt_miss : (((listSeg s wStart e.2.1).filter mask).count i : ℝ) <
          (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ := by
        have hnot_min := Nat.find_min hex_v he_lt_u0
        push Not at hnot_min
        exact hnot_min hle he_lt.le
      linarith
  rw [he1]
  exact hmiss.trans hcor

/-- **Lemma `lem:hh:high` (Masked)**:
For `η ∈ (0, 1)` and `ν ∈ (0, 1 / 4)`, on any good seed for `(mask, s)` with nonempty masked active
window (`‖freqVec ((activeWindow W s).filter mask)‖ > 0`):
1. Every `i` with `mask i = true` and `f_i ≥ η * ‖f‖₂` is reported (`i ∈ H`).
2. Every reported item `i ∈ H` satisfies `mask i = true` and `f̂_i ≤ f_i ≤ (1 + ν) * f̂_i`. -/
theorem slidingWindowHHMasked_high_reported_and_accurate {n W : ℕ} {η ν : ℝ}
    {r K_a K_ams K_t K_T K_H : ℕ} {mask : Fin n → Bool}
    (hη : 0 < η) (hν : 0 < ν) (hν_lt : ν < 1 / 4)
    {ω : HHSeed n ν η r} {s : List (Fin n)} (hgood : IsGoodHHSeedMasked mask s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    (hpos_f : 0 < ‖freqVec ((activeWindow W s).filter mask)‖) :
    let out := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s
    (∀ i : Fin n, mask i = true →
      η * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((activeWindow W s).filter mask).count i : ℝ) → i ∈ out.1) ∧
      (∀ i ∈ out.1, mask i = true ∧
        out.2 i ≤ (((activeWindow W s).filter mask).count i : ℝ) ∧
        (((activeWindow W s).filter mask).count i : ℝ) ≤ (1 + ν) * out.2 i) := by
  have hinv := hhInvMasked_state_of_good (W := W) hη hν hgood hKa hKams hKt hKT hKH
  have hams := slidingWindowAMS_correct_of_good_masked hgood.1 hKa hKams (u := s.length) le_rfl W
  rw [List.take_length] at hams
  set out := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s
  set F := (slidingWindowAMSAlgMasked n r K_ams mask ω.1).run s W
  have hF_le : F ≤ ‖freqVec ((activeWindow W s).filter mask)‖ := hams.1
  have hnorm_le_F : ‖freqVec ((activeWindow W s).filter mask)‖ ≤ (211 / 200 : ℝ) * F := hams.2
  have hmem_iff : ∀ i : Fin n, i ∈ out.1 ↔ 0 < out.2 i ∧ (η / 2) * F ≤ out.2 i := by
    intro i
    rw [show out = (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).run s from rfl,
      mem_slidingWindowHHAlgMasked_run_fst_iff, hinv.ams_eq]
    rfl
  refine ⟨fun i hmi hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hheavy : (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((activeWindow W s).filter mask).count i : ℝ) := by nlinarith
    have hge := slidingWindowHHMasked_est_ge_of_heavy (W := W) hη hν hgood hKa hKams hKt hKT hKH
      hmi hpos_f hheavy
    have h1 : (1 - ν / 16) * (η * ‖freqVec ((activeWindow W s).filter mask)‖) ≤
        (1 + ν / 4) * out.2 i := by
      have : (1 - ν / 16) * (η * ‖freqVec ((activeWindow W s).filter mask)‖) =
          η * ‖freqVec ((activeWindow W s).filter mask)‖ -
            (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ := by ring
      linarith
    have h2 : (1 / 2 : ℝ) * (1 + ν / 4) ≤ 1 - ν / 16 := by linarith
    have h3 : (1 / 2 : ℝ) * (1 + ν / 4) * (η * ‖freqVec ((activeWindow W s).filter mask)‖) ≤
        (1 + ν / 4) * out.2 i := by
      have hmul := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ η * ‖freqVec ((activeWindow W s).filter mask)‖ by positivity)
      linarith
    have h4 : (η / 2) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤ out.2 i := by
      have hpos_d : (0 : ℝ) < 1 + ν / 4 := by positivity
      nlinarith
    rw [hmem_iff]
    exact ⟨by nlinarith [mul_pos hη hpos_f], by nlinarith⟩
  · have hest_le := slidingWindowHHMasked_est_le_true (W := W) hη hν hgood hKa hKams hKt hKT hKH i
    have hrep := (hmem_iff i).mp hi
    have hmi : mask i = true := by
      by_contra hnot
      have hmf : mask i = false := Bool.eq_false_iff.mpr hnot
      have hcnt0 : ((activeWindow W s).filter mask).count i = 0 :=
        count_filter_eq_zero_of_false hmf _
      rw [hcnt0, Nat.cast_zero] at hest_le
      linarith [hrep.1]
    refine ⟨hmi, hest_le, ?_⟩
    have hfi_lo : (100 / 211 : ℝ) * η * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((activeWindow W s).filter mask).count i : ℝ) := by
      nlinarith [hrep.2, hest_le, hnorm_le_F]
    have hheavy : (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (((activeWindow W s).filter mask).count i : ℝ) := by
      have hmul : ν * η / 16 ≤ (100 / 211 : ℝ) * η := by nlinarith
      have := mul_le_mul_of_nonneg_right hmul hpos_f.le
      linarith
    have hge := slidingWindowHHMasked_est_ge_of_heavy (W := W) hη hν hgood hKa hKams hKt hKT hKH
      hmi hpos_f hheavy
    have hmiss_le : (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
        (211 / 1600 : ℝ) * ν * (((activeWindow W s).filter mask).count i : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hfi_lo (show 0 ≤ (211 / 1600 : ℝ) * ν by positivity)
      have hcoef : (211 / 1600 : ℝ) * ν *
          ((100 / 211 : ℝ) * η * ‖freqVec ((activeWindow W s).filter mask)‖) =
          (ν * η / 16) * ‖freqVec ((activeWindow W s).filter mask)‖ := by ring
      linarith
    have h1 : (1 - (211 / 1600 : ℝ) * ν) * (((activeWindow W s).filter mask).count i : ℝ) ≤
        (1 + ν / 4) * out.2 i := by linarith
    have h2 : 1 + ν / 4 ≤ (1 + ν) * (1 - (211 / 1600 : ℝ) * ν) := by nlinarith
    have h3 : (1 + ν / 4) * (((activeWindow W s).filter mask).count i : ℝ) ≤
        (1 + ν) * ((1 - (211 / 1600 : ℝ) * ν) *
          (((activeWindow W s).filter mask).count i : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h2
        (Nat.cast_nonneg (α := ℝ) (((activeWindow W s).filter mask).count i))
      linarith
    have h4 : (1 + ν / 4) * (((activeWindow W s).filter mask).count i : ℝ) ≤
        (1 + ν) * ((1 + ν / 4) * out.2 i) := by nlinarith
    have hpos_d : (0 : ℝ) < 1 + ν / 4 := by positivity
    nlinarith

/-- **Lemma `lem:hh:high` (`main.tex:696-701`)**:
For `η ∈ (0, 1)` and `ν ∈ (0, 1 / 4)`, on any good seed and any stream `s` with nonempty active
window (`‖windowFreqVec W s‖ > 0`):
1. Every `i` with `f_i ≥ η * ‖f‖₂` is reported (`i ∈ H`).
2. Every reported item `i ∈ H` satisfies `f̂_i ≤ f_i ≤ (1 + ν) * f̂_i`. -/
theorem slidingWindowHH_high_reported_and_accurate {n W : ℕ} {η ν : ℝ}
    {r K_a K_ams K_t K_T K_H : ℕ}
    (hη : 0 < η) (hν : 0 < ν) (hν_lt : ν < 1 / 4)
    {ω : HHSeed n ν η r} {s : List (Fin n)} (hgood : IsGoodHHSeed s ω)
    (hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (s.length : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    (hpos_f : 0 < ‖windowFreqVec W s‖) :
    let out := (slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s
    (∀ i : Fin n, η * ‖windowFreqVec W s‖ ≤ ((activeWindow W s).count i : ℝ) → i ∈ out.1) ∧
      (∀ i ∈ out.1, out.2 i ≤ ((activeWindow W s).count i : ℝ) ∧
        ((activeWindow W s).count i : ℝ) ≤ (1 + ν) * out.2 i) := by
  have h := slidingWindowHHMasked_high_reported_and_accurate (W := W) (mask := fun _ ↦ true)
    hη hν hν_lt ((isGoodHHSeedMasked_true_iff s ω).mpr hgood) hKa hKams hKt hKT hKH
    (by simpa [windowFreqVec_eq_freqVec] using hpos_f)
  refine ⟨fun i hi ↦ h.1 i rfl (by simpa [windowFreqVec_eq_freqVec] using hi), fun i hi ↦ ?_⟩
  have h2 := h.2 i hi
  simpa [slidingWindowHHAlg] using h2.2

end Papers.arxiv_2109_01635
