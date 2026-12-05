module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniy Vodolazskiy, "Discrete Frechet
   distance for closed curves", arXiv:2106.02871, https://arxiv.org/abs/2106.02871. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Papers.arxiv_2106_02871.ChunkSort
public import Papers.arxiv_2106_02871.SimpleAlg

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal `O(mn log* mn)` Algorithm (Algorithm 3, Lemma 3, Theorem 3) and Witnesses

This module formalizes the main algorithm and asymptotic complexity theorems of Section 4
(`main.tex:688-834`) and the two-epoch variant of Section 5 (`main.tex:840-843`) of
Evgeniy Vodolazskiy, *Discrete Frechet distance for closed curves* (`arXiv:2106.02871`),
reusing `Nat.logStar` and `Nat.twoTower` from `CslibFrontier.Foundations.Data.Nat.LogStar`.

## Main definitions

* `logStar`: 1:1 alias for `Nat.logStar` (`main.tex:176-182`).
* `cappedTwoPow`: computes `min (2 ^ k) cap` without materializing huge powers of `2`.
* `ScanResult`, `deleteChunkUntilZero`, `scanChunks`, `logstarEpoch`: one epoch of
  Algorithm 3 (`main.tex:695-718`) in `TimeM ℕ`.
* `logstarLoop`, `logstarAlg`: Algorithm 3 (`main.tex:688-721`) with the repaired loop
  termination condition (continuing until `|B_s| = 1`, matching `main.tex:805`).
* `literalLogstarLoop`, `literalLogstarAlg`: literal `while (k < 2mn)` loop guard from
  `main.tex:694` used for Formalization Note 2.
* `twoEpochAlg`: the two-epoch `O(mn log log mn)` practical variant from Section 5
  (`main.tex:840-843`).

## Main results

* `logstarEpoch_spec`: epoch correctness and invariant preservation using Lemma 2 (`LRLemma`).
* `logstarEpoch_time_le` (**Lemma 3**, `mnEpochLemma`, `main.tex:810-823`): every epoch of
  Algorithm 3 takes at most `398 * m * n` steps (`O(mn)`).
* `logstarAlg_correct`: `(logstarAlg U V).ret = closedDiscreteFrechetDist U V`.
* `logstarAlg_time_le`, `logstarAlg_time_le_logStar_mn`, `logstarAlg_isBigO` (**Theorem 3**,
  `main.tex:825-833`): Algorithm 3 runs in at most `402 * (m * n) * Nat.logStar (2 * m * n)`
  steps (and `≤ 804 * (m * n) * Nat.logStar (m * n)` for `2 ≤ m * n`), i.e. `O(mn log* mn)`.
* `literalLogstarAlg_none_of_one_one`, `literalLogstarAlg_none_of_four_two`: Formalization
  Note 2 disproof showing that the literal `while (k < 2mn)` guard at `main.tex:694` exits
  without returning on `m = 1, n = 1` and on every pair of curves with `m = 4, n = 2`.
* `twoEpochAlg_correct`, `twoEpochAlg_time_le`: correctness and `O(mn log log mn)` bound
  for the Section 5 two-epoch variant.
* `witness_shifted_curves`, `witness_nontrivial_closed_dist`: concrete intended-domain
  witnesses separating open and closed discrete Fréchet distance and evaluating all three
  algorithms.
-/

public section

open Cslib Cslib.Algorithms.Lean Cslib.Query

namespace Papers.arxiv_2106_02871

/-! ### Iterated Logarithm (`main.tex:176-182`) and Capped Tower Arithmetic -/

/-- The iterated logarithm `log*` (`main.tex:176-182`), referencing upstream `Nat.logStar`
from `CslibFrontier.Foundations.Data.Nat.LogStar`. -/
abbrev logStar : ℕ → ℕ := Nat.logStar

/-- Doubling increases `Nat.logStar` by at most `1`: `log* (2x) ≤ log* x + 1`. -/
theorem logStar_two_mul_le (x : ℕ) : Nat.logStar (2 * x) ≤ Nat.logStar x + 1 := by
  rw [Nat.logStar_le_iff, Nat.twoTower_succ]
  have hx : x ≤ Nat.twoTower (Nat.logStar x) := Nat.le_twoTower_logStar x
  have hpow : ∀ a : ℕ, 1 ≤ a → 2 * a ≤ 2 ^ a := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      cases a with
      | zero => decide
      | succ a =>
        have h1 := ih (Nat.succ_pos a)
        rw [Nat.pow_succ]
        have hpos : 2 ≤ 2 ^ (a + 1) := by
          have := Nat.lt_two_pow_self (n := a + 1)
          omega
        omega
  exact (Nat.mul_le_mul_left 2 hx).trans (hpow _ (Nat.twoTower_pos _))

/-- For `2 ≤ x`, `Nat.logStar (2 * x) ≤ 2 * Nat.logStar x`. -/
theorem logStar_two_mul_le_two_mul {x : ℕ} (hx : 2 ≤ x) :
    Nat.logStar (2 * x) ≤ 2 * Nat.logStar x := by
  have h1 := logStar_two_mul_le x
  have hpos : 1 ≤ Nat.logStar x := by
    rw [Nat.logStar_of_two_le hx]
    omega
  omega

/-- Computes `min (2 ^ k) cap` in `O(1)` arithmetic without materializing `2 ^ k` when
`2 ^ k ≥ cap`. -/
def cappedTwoPow (k cap : ℕ) : ℕ :=
  if cap ≤ 1 then 1
  else if Nat.clog 2 cap ≤ k then cap
  else 2 ^ k

/-- For `1 ≤ cap`, `cappedTwoPow k cap = min (2 ^ k) cap`. -/
theorem cappedTwoPow_eq_min (k : ℕ) {cap : ℕ} (hcap : 1 ≤ cap) :
    cappedTwoPow k cap = min (2 ^ k) cap := by
  unfold cappedTwoPow
  split_ifs with h1 h2
  · have hcap1 : cap = 1 := by omega
    subst hcap1
    have := Nat.one_le_pow k 2 Nat.two_pos
    omega
  · have hle : cap ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp h2
    exact (Nat.min_eq_right hle).symm
  · have hlt : 2 ^ k < cap := by
      by_contra hge
      exact h2 ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_not_lt hge))
    exact (Nat.min_eq_left hlt.le).symm

/-- `cappedTwoPow k cap` is positive when `1 ≤ cap`. -/
theorem cappedTwoPow_pos (k : ℕ) {cap : ℕ} (hcap : 1 ≤ cap) : 0 < cappedTwoPow k cap := by
  rw [cappedTwoPow_eq_min k hcap]
  exact lt_min (Nat.pow_pos Nat.two_pos) hcap

/-- `Nat.clog 2 (cappedTwoPow k cap) ≤ k` whenever `1 ≤ cap`. -/
theorem clog_cappedTwoPow_le (k : ℕ) {cap : ℕ} (hcap : 1 ≤ cap) :
    Nat.clog 2 (cappedTwoPow k cap) ≤ k := by
  rw [cappedTwoPow_eq_min k hcap]
  exact Nat.clog_le_of_le_pow (Nat.min_le_left _ _)

/-- Iterating `k ↦ cappedTwoPow k cap` from `k = 2` produces `min (twoTower t) cap` for `t ≥ 1`. -/
theorem cappedTwoPow_twoTower_step (t : ℕ) {cap : ℕ} (hcap : 1 ≤ cap) :
    cappedTwoPow (min (Nat.twoTower t) cap) cap = min (Nat.twoTower (t + 1)) cap := by
  rw [cappedTwoPow_eq_min _ hcap, Nat.twoTower_succ]
  by_cases hle : Nat.twoTower t ≤ cap
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
    have h1 : cap ≤ 2 ^ cap := (Nat.lt_two_pow_self (n := cap)).le
    have h2 : cap ≤ 2 ^ Nat.twoTower t :=
      (Nat.le_of_not_le hle).trans (Nat.lt_two_pow_self (n := Nat.twoTower t)).le
    rw [Nat.min_eq_right h1, Nat.min_eq_right h2]

/-! ### Algorithm 3 (`logstarAlg`, `main.tex:688-721`) -/

/-- Outcome of scanning the chunks `B₁, ..., B_l` within one epoch of Algorithm 3. -/
inductive ScanResult (m n : ℕ) where
  /-- Terminated inside a singleton chunk `|B_s| = 1`, returning its distance `d`. -/
  | done (d : ℝ)
  /-- Diagram emptied inside chunk `crit = B_s` of size `> 1`, producing the updated partition
  `(newL, crit, newR)` for the next epoch. -/
  | split (newL crit newR : List (GridEntry m n))
  /-- All chunks were processed without emptying the diagram (unreachable under `EpochInv`). -/
  | exhausted

/-- Deletes entries of a single chunk `B_s` sequentially until `c = 0` or the chunk finishes
(`main.tex:702-715`). -/
def deleteChunkUntilZero {m n : ℕ} (st : GridState m n) :
    List (GridEntry m n) → TimeM ℕ (GridState m n × Option ℝ)
  | [] => pure (st, none)
  | e :: es => do
    TimeM.tick 1
    let st' ← delete st (entryPt e)
    if st'.count = 0 then
      pure (st', some (entryDist e))
    else
      deleteChunkUntilZero st' es

/-- Scans chunks `B₁, ..., B_l` in order, accumulating processed chunks in reverse order `accRev`
so each step is `O(1)` and flattening `accRev` / `rest` happens once upon hitting `c = 0`. -/
def scanChunks {m n : ℕ} (st : GridState m n) (accRev : List (List (GridEntry m n))) :
    List (List (GridEntry m n)) → TimeM ℕ (ScanResult m n)
  | [] => pure .exhausted
  | chunk :: rest => do
    TimeM.tick 1
    let (st', hit) ← deleteChunkUntilZero st chunk
    match hit with
    | some d =>
      if chunk.length = 1 then
        pure (.done d)
      else do
        let newL := accRev.reverse.flatten
        let newR := rest.flatten
        TimeM.tick (newL.length + newR.length)
        pure (.split newL chunk newR)
    | none =>
      scanChunks st' (chunk :: accRev) rest

/-- `k`-chunk-sort of `GridEntry` lists in descending order of `entryDist`: runs `kChunkSortTimeM`
on `OrderDual (GridEntry m n)` (reversing `GridEntry`'s dual order once so descending order on
`OrderDual (GridEntry m n)` matches descending distance order). -/
private noncomputable def kChunkSortEntries {m n : ℕ} (k : ℕ) (B : List (GridEntry m n)) :
    TimeM ℕ (List (List (GridEntry m n))) := do
  let raw ← kChunkSortTimeM k (B.map OrderDual.toDual)
  pure (raw.map (List.map OrderDual.ofDual))

private lemma flatten_map_map {α β : Type*} (f : α → β) (ls : List (List α)) :
    (ls.map (List.map f)).flatten = ls.flatten.map f := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

private lemma kChunkSortEntries_spec {m n : ℕ} (k : ℕ) (hk : 0 < k)
    (B : List (GridEntry m n)) :
    let chunks := (kChunkSortEntries k B).ret
    chunks.flatten.Perm B ∧
    (∀ i j (hi : i < chunks.length) (hj : j < chunks.length), i < j →
      ∀ a ∈ chunks[i], ∀ b ∈ chunks[j], entryDist b ≤ entryDist a) ∧
    (∀ c ∈ chunks, c.length ≤ B.length ⌈/⌉ k) ∧
    (B ≠ [] → ∀ c ∈ chunks, c ≠ []) := by
  have ⟨hks, hne⟩ := isKChunkSort_kChunkSortTimeM k hk (B.map OrderDual.toDual)
  set raw := (kChunkSortTimeM k (B.map OrderDual.toDual)).ret
  have hret : (kChunkSortEntries k B).ret = raw.map (List.map OrderDual.ofDual) := by
    simp [kChunkSortEntries, raw]
  dsimp only
  rw [hret]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flatten_map_map]
    have hperm := hks.perm.map OrderDual.ofDual
    have hid : (B.map OrderDual.toDual).map OrderDual.ofDual = B := by
      simp [List.map_map, Function.comp_def]
    rwa [hid] at hperm
  · intro i j hi hj hij a ha b hb
    rw [List.length_map] at hi hj
    rw [List.getElem_map] at ha hb
    rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    have hord : b' ≤ a' := hks.ordered i j hi hj hij a' ha' b' hb'
    exact entryDist_antitone (OrderDual.ofDual_le_ofDual.mpr hord)
  · intro c hc
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    simpa only [List.length_map] using hks.size_le c' hc'
  · intro hB c hc
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    have hB' : B.map OrderDual.toDual ≠ [] := by simpa using hB
    simpa using hne hB' c' hc'

private lemma kChunkSortEntries_time_le {m n : ℕ} (k : ℕ) {B : List (GridEntry m n)}
    (hB : B ≠ []) :
    (kChunkSortEntries k B).time ≤ 95 * B.length * Nat.clog 2 k + B.length := by
  have hB' : B.map OrderDual.toDual ≠ [] := by simpa using hB
  have h := kChunkSortTimeM_time_le k hB'
  simpa only [kChunkSortEntries, TimeM.time_bind, TimeM.time_pure, add_zero,
    List.length_map] using h

private lemma kChunkSortEntries_pow_two_chunk_lengths {m n : ℕ} (p : ℕ)
    {B : List (GridEntry m n)} {r : ℕ} (hr : 1 ≤ r) (hlen : B.length = 2 ^ p * r) :
    ∀ c ∈ (kChunkSortEntries (2 ^ p) B).ret, c.length = r := by
  intro c hc
  simp only [kChunkSortEntries, TimeM.ret_bind, TimeM.ret_pure, List.mem_map] at hc
  rcases hc with ⟨c', hc', rfl⟩
  rw [List.length_map]
  exact kChunkSortTimeM_pow_two_chunk_lengths p hr (by simpa using hlen) c' hc'

/-- One epoch of Algorithm 3 (`main.tex:695-718`): initializes `q = 1, c = 2mn`, runs
`k`-chunk-sort in descending distance order, deletes `L`, and scans the resulting chunks until
`c = 0`. -/
noncomputable def logstarEpoch {m n : ℕ} (k : ℕ) (L B : List (GridEntry m n)) :
    TimeM ℕ (ScanResult m n) := do
  TimeM.tick (2 * m * n)
  let chunks ← kChunkSortEntries k B
  let st₀ ← deleteList (initGrid m n) (L.map entryPt)
  scanChunks st₀ [L] chunks

/-- Epoch loop of Algorithm 3 with fuel `fuel` epochs and current chunk parameter `k`. -/
noncomputable def logstarLoop {m n : ℕ} :
    ℕ → ℕ → List (GridEntry m n) → List (GridEntry m n) → TimeM ℕ ℝ
  | 0, _, _, _ => pure 0
  | fuel + 1, k, L, B => do
    let res ← logstarEpoch k L B
    match res with
    | .done d => pure d
    | .split newL newB _ =>
      TimeM.tick 1
      logstarLoop fuel (cappedTwoPow k (2 * m * n)) newL newB
    | .exhausted => pure 0

/-- **Algorithm 3** (`logstarAlg`, `main.tex:688-721`, with the repaired loop condition
matching `main.tex:805`): computes `closedDiscreteFrechetDist U V` in at most
`Nat.logStar (2 * m * n)` epochs of `O(mn)` time each. -/
noncomputable def logstarAlg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : TimeM ℕ ℝ := do
  TimeM.tick (2 * m * n)
  let B := (allGridPts m n).map (mkGridEntry U V)
  logstarLoop (Nat.logStar (2 * m * n)) 2 [] B

/-! ### Epoch Invariant, Correctness, and Time Analysis (Lemma 3 & Theorem 3) -/

/-- Loop invariant at the beginning of each epoch of Algorithm 3 (`main.tex:724-733`):
`(L, B, R)` partitions `D` with `L ≥ B ≥ R` by distance, deleting `L` leaves `c > 0`, and
deleting `L ++ B` leaves `c = 0`. -/
structure EpochInv {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L B R : List (GridEntry m n)) : Prop where
  /-- `(L ++ B ++ R)` is a permutation of all `2mn` points of `D`. -/
  perm : ((L ++ B ++ R).map entryPt).Perm (allGridPts m n)
  /-- Every entry stores the true grid distance of its point. -/
  dist_eq : ∀ e ∈ L ++ B ++ R, entryDist e = gridDist U V (entryPt e)
  /-- Every element of `L` has distance `≥` every element of `B`. -/
  L_ge_B : ∀ x ∈ L, ∀ y ∈ B, entryDist y ≤ entryDist x
  /-- Every element of `B` has distance `≥` every element of `R`. -/
  B_ge_R : ∀ y ∈ B, ∀ z ∈ R, entryDist z ≤ entryDist y
  /-- Every element of `L` has distance `≥` every element of `R`. -/
  L_ge_R : ∀ x ∈ L, ∀ z ∈ R, entryDist z ≤ entryDist x
  /-- Deleting `L` alone leaves `c > 0`. -/
  L_pos : 0 < (deleteList (initGrid m n) (L.map entryPt)).ret.count
  /-- Deleting `L ++ B` empties the diagram (`c = 0`). -/
  LB_zero : (deleteList (initGrid m n) ((L ++ B).map entryPt)).ret.count = 0

private lemma EpochInv.B_ne_nil {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    {U : Fin m → M} {V : Fin n → M} {L B R : List (GridEntry m n)}
    (h : EpochInv U V L B R) : B ≠ [] := by
  intro hB
  have h1 := h.L_pos
  have h2 := h.LB_zero
  rw [hB, List.append_nil] at h2
  omega

private lemma EpochInv.length_add_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    {U : Fin m → M} {V : Fin n → M} {L B R : List (GridEntry m n)}
    (h : EpochInv U V L B R) : L.length + B.length ≤ 2 * m * n := by
  have hlen := h.perm.length_eq
  simp only [List.length_map, List.length_append, length_allGridPts] at hlen
  omega

private lemma EpochInv.B_length_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    {U : Fin m → M} {V : Fin n → M} {L B R : List (GridEntry m n)}
    (h : EpochInv U V L B R) : B.length ≤ 2 * m * n := by
  have := h.length_add_le
  omega

private lemma deleteList_count_pos_iff_of_perm {m n : ℕ} (hn : 0 < n)
    {ps qs : List (GridPt m n)} (hperm : ps.Perm qs) :
    (0 < (deleteList (initGrid m n) ps).ret.count) ↔
      (0 < (deleteList (initGrid m n) qs).ret.count) := by
  rw [count_pos_iff_exists_disjoint_path hn ps, count_pos_iff_exists_disjoint_path hn qs]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, fun p hp hq ↦ hP p hp (hperm.mem_iff.mpr hq)⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, fun p hp hq ↦ hP p hp (hperm.mem_iff.mp hq)⟩

private lemma deleteChunkUntilZero_spec {m n : ℕ} (st : GridState m n) (hv : st.Valid)
    (es : List (GridEntry m n)) :
    let r := deleteChunkUntilZero st es
    r.ret.1.Valid ∧
    (r.ret.2 = none → r.ret.1 = (deleteList st (es.map entryPt)).ret ∧
      (0 < st.count → 0 < r.ret.1.count)) ∧
    (∀ d, r.ret.2 = some d → r.ret.1.count = 0 ∧
      (∀ e, es = [e] → d = entryDist e) ∧
      (deleteList st (es.map entryPt)).ret.count = 0) ∧
    (∀ x, r.ret.1.allowed x = true → st.allowed x = true) ∧
    r.time ≤ es.length + 4 * (st.allowedCard - r.ret.1.allowedCard) := by
  induction es generalizing st with
  | nil =>
    refine ⟨by simpa [deleteChunkUntilZero] using hv,
      fun _ ↦ ⟨by simp [deleteChunkUntilZero, deleteList_nil],
        fun h ↦ by simpa [deleteChunkUntilZero] using h⟩,
      fun d h ↦ by simp [deleteChunkUntilZero] at h,
      fun x hx ↦ by simpa [deleteChunkUntilZero] using hx,
      by simp [deleteChunkUntilZero]⟩
  | cons e es ih =>
    have ⟨d1, _, d3, _, _, d6⟩ := delete_spec st (entryPt e)
    let st₁ := (delete st (entryPt e)).ret
    have hv₁ : st₁.Valid := d3 hv
    have hcard1 : st₁.allowedCard ≤ st.allowedCard := allowedCard_mono d1
    have hd6 : (delete st (entryPt e)).time = 4 * (st.allowedCard - st₁.allowedCard) := d6
    by_cases hc0 : st₁.count = 0
    · have hret : (deleteChunkUntilZero st (e :: es)).ret = (st₁, some (entryDist e)) := by
        simp only [deleteChunkUntilZero, TimeM.ret_bind, TimeM.ret_pure, st₁, hc0, ↓reduceIte]
      have htime : (deleteChunkUntilZero st (e :: es)).time = 1 + (delete st (entryPt e)).time := by
        simp only [deleteChunkUntilZero, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          st₁, hc0, ↓reduceIte]
        omega
      refine ⟨by rw [hret]; exact hv₁,
        fun hnone ↦ by rw [hret] at hnone; simp at hnone,
        fun d hsome ↦ ?_,
        fun x hx ↦ by rw [hret] at hx; exact d1 x hx,
        by rw [hret, htime, hd6, List.length_cons]; dsimp only [st₁]; omega⟩
      rw [hret] at hsome
      injection hsome with hd
      subst hd
      refine ⟨by rw [hret]; exact hc0, fun e' heq ↦ ?_, ?_⟩
      · injection heq with he1 _; rw [he1]
      · have ⟨dl1, _, dl3, _, _, _⟩ := deleteList_spec st₁ (es.map entryPt)
        have hret_dl : (deleteList st ((e :: es).map entryPt)).ret =
            (deleteList st₁ (es.map entryPt)).ret := by
          simp [deleteList_cons_ret, st₁]
        have hv₂ : (deleteList st₁ (es.map entryPt)).ret.Valid := dl3 hv₁
        rw [hret_dl, hv₂.count_eq]
        have hc1 : st₁.count = st₁.allowedCard := hv₁.count_eq
        have hle := allowedCard_mono dl1
        omega
    · have hret : (deleteChunkUntilZero st (e :: es)).ret = (deleteChunkUntilZero st₁ es).ret := by
        simp only [deleteChunkUntilZero, TimeM.ret_bind, st₁, hc0, ↓reduceIte]
      have htime : (deleteChunkUntilZero st (e :: es)).time =
          1 + (delete st (entryPt e)).time + (deleteChunkUntilZero st₁ es).time := by
        simp only [deleteChunkUntilZero, TimeM.time_bind, TimeM.time_tick, st₁, hc0, ↓reduceIte]
        omega
      have ⟨i1, i2, i3, i4, i5⟩ := ih st₁ hv₁
      have hcard2 : (deleteChunkUntilZero st₁ es).ret.1.allowedCard ≤ st₁.allowedCard :=
        allowedCard_mono i4
      have hret_dl : (deleteList st ((e :: es).map entryPt)).ret =
          (deleteList st₁ (es.map entryPt)).ret := by
        simp [deleteList_cons_ret, st₁]
      refine ⟨by rw [hret]; exact i1, fun hnone ↦ ?_, fun d hsome ↦ ?_,
        fun x hx ↦ d1 x (i4 x (by rwa [hret] at hx)),
        by rw [htime, hret, hd6, List.length_cons]; omega⟩
      · rw [hret] at hnone ⊢
        obtain ⟨heq, hpos⟩ := i2 hnone
        exact ⟨by rw [hret_dl]; exact heq, fun _ ↦ hpos (by omega)⟩
      · rw [hret] at hsome ⊢
        obtain ⟨hcz, _, hdlz⟩ := i3 d hsome
        refine ⟨hcz, fun e' heq ↦ ?_, by rw [hret_dl]; exact hdlz⟩
        injection heq with _ hes
        subst hes
        simp [deleteChunkUntilZero] at hsome

private lemma length_reverse_flatten {α : Type*} (ls : List (List α)) :
    ls.reverse.flatten.length = ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, ih]
    omega

private lemma scanChunks_time_le {m n : ℕ} (st : GridState m n) (hv : st.Valid)
    (accRev chunks : List (List (GridEntry m n))) :
    (scanChunks st accRev chunks).time ≤
      chunks.length + chunks.flatten.length + 4 * st.allowedCard +
        (accRev.flatten.length + chunks.flatten.length) := by
  induction chunks generalizing st accRev with
  | nil => simp [scanChunks]
  | cons chunk rest ih =>
    have ⟨dv, _, _, dmono, dtime⟩ := deleteChunkUntilZero_spec st hv chunk
    rcases hdc : (deleteChunkUntilZero st chunk).ret with ⟨st', hit⟩
    have hv' : st'.Valid := by rwa [hdc] at dv
    have hcard' : st'.allowedCard ≤ st.allowedCard :=
      allowedCard_mono (fun x hx ↦ dmono x (by rwa [hdc]))
    have hdtime : (deleteChunkUntilZero st chunk).time ≤
        chunk.length + 4 * (st.allowedCard - st'.allowedCard) := by
      simpa [hdc] using dtime
    simp only [scanChunks, TimeM.time_bind, TimeM.time_tick, hdc]
    cases hit with
    | some d =>
      split_ifs with hlen1
      · simp only [TimeM.time_pure, List.length_cons, List.flatten_cons, List.length_append]
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons,
          List.flatten_cons, List.length_append, length_reverse_flatten]
        omega
    | none =>
      have hih := ih st' hv' (chunk :: accRev)
      simp only [List.flatten_cons, List.length_append, List.length_cons] at hih ⊢
      omega

private lemma length_le_flatten_length_of_ne_nil {α : Type*} {chunks : List (List α)}
    (hne : ∀ c ∈ chunks, c ≠ []) : chunks.length ≤ chunks.flatten.length := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c.length := List.length_pos_iff.mpr (hne c List.mem_cons_self)
    have hcs := ih (fun x hx ↦ hne x (List.mem_cons_of_mem c hx))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private lemma scanChunks_spec {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M)
    (R : List (GridEntry m n)) :
    ∀ (chunks accRev : List (List (GridEntry m n))),
      let acc := accRev.reverse.flatten
      let st := (deleteList (initGrid m n) (acc.map entryPt)).ret
      0 < st.count →
      (deleteList (initGrid m n) ((acc ++ chunks.flatten).map entryPt)).ret.count = 0 →
      (∀ c ∈ chunks, c ≠ []) →
      ((acc ++ chunks.flatten ++ R).map entryPt).Perm (allGridPts m n) →
      (∀ e ∈ acc ++ chunks.flatten ++ R, entryDist e = gridDist U V (entryPt e)) →
      (∀ x ∈ acc, ∀ y ∈ chunks.flatten, entryDist y ≤ entryDist x) →
      (∀ y ∈ chunks.flatten, ∀ z ∈ R, entryDist z ≤ entryDist y) →
      (∀ x ∈ acc, ∀ z ∈ R, entryDist z ≤ entryDist x) →
      (∀ i j (hi : i < chunks.length) (hj : j < chunks.length), i < j →
        ∀ a ∈ chunks[i], ∀ b ∈ chunks[j], entryDist b ≤ entryDist a) →
      match (scanChunks st accRev chunks).ret with
      | .done d => d = closedDiscreteFrechetDist U V
      | .split newL crit newR =>
          crit ∈ chunks ∧ 2 ≤ crit.length ∧ EpochInv U V newL crit (newR ++ R)
      | .exhausted => False := by
  intro chunks
  induction chunks with
  | nil =>
    intro accRev acc st hpos hzero _ _ _ _ _ _ _
    simp only [List.flatten_nil, List.append_nil] at hzero
    dsimp only [st] at hpos
    omega
  | cons chunk rest ih =>
    intro accRev acc st hpos hzero hne hperm hdist hacc_ch hch_R hacc_R hord
    have hst_val : st.Valid := (deleteList_spec (initGrid m n) (acc.map entryPt)).2.2.1
      (initGrid_valid m n)
    have ⟨_, hnone_spec, hsome_spec, _, _⟩ := deleteChunkUntilZero_spec st hst_val chunk
    rcases hdc : (deleteChunkUntilZero st chunk).ret with ⟨st', hit⟩
    have hret_scan : (scanChunks st accRev (chunk :: rest)).ret =
        match hit with
        | some d =>
          if chunk.length = 1 then .done d else .split acc chunk rest.flatten
        | none => (scanChunks st' (chunk :: accRev) rest).ret := by
      simp only [scanChunks, TimeM.ret_bind, hdc]
      cases hit with
      | none => rfl
      | some d =>
        split_ifs <;> simp [acc]
    rw [hret_scan]
    have hchunk_ge_rest : ∀ a ∈ chunk, ∀ b ∈ rest.flatten, entryDist b ≤ entryDist a := by
      intro a ha b hb
      rcases List.mem_flatten.mp hb with ⟨c, hc_mem, hb_c⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_mem
      have h := hord 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (Nat.succ_pos _)
        a (by simpa using ha) b (by simpa using hb_c)
      exact h
    cases hit with
    | some d =>
      obtain ⟨_, hlen1_eq, hdl_zero⟩ := hsome_spec d (by rw [hdc])
      have hacc_chunk_zero :
          (deleteList (initGrid m n) ((acc ++ chunk).map entryPt)).ret.count = 0 := by
        rw [List.map_append, deleteList_append]
        simpa only [TimeM.ret_bind, st] using hdl_zero
      have hperm_split : ((acc ++ chunk ++ (rest.flatten ++ R)).map entryPt).Perm
          (allGridPts m n) := by
        simpa only [List.flatten_cons, List.append_assoc] using hperm
      have hdist_split : ∀ e ∈ acc ++ chunk ++ (rest.flatten ++ R),
          entryDist e = gridDist U V (entryPt e) := by
        intro e he
        apply hdist
        simpa only [List.flatten_cons, List.append_assoc] using he
      have hacc_ge_chunk : ∀ x ∈ acc, ∀ y ∈ chunk, entryDist y ≤ entryDist x :=
        fun x hx y hy ↦ hacc_ch x hx y (by simp [hy])
      have hchunk_ge_tail : ∀ y ∈ chunk, ∀ z ∈ rest.flatten ++ R, entryDist z ≤ entryDist y := by
        intro y hy z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hchunk_ge_rest y hy z hz1
        · exact hch_R y (by simp [hy]) z hz2
      have hacc_ge_tail : ∀ x ∈ acc, ∀ z ∈ rest.flatten ++ R, entryDist z ≤ entryDist x := by
        intro x hx z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hacc_ch x hx z (by simp [hz1])
        · exact hacc_R x hx z hz2
      split_ifs with hlen1
      · -- `|chunk| = 1`: apply Lemma 2 (`lrLemma_pos` and `lrLemma_zero`)!
        obtain ⟨e, hch_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hd_eq : d = entryDist e := hlen1_eq e hch_eq
        dsimp only
        rw [hd_eq]
        have hdist_e : ∀ x ∈ acc ++ [e] ++ (rest.flatten ++ R),
            entryDist x = gridDist U V (entryPt x) :=
          fun x hx ↦ hdist_split x (by rwa [hch_eq])
        have hperm1 : (acc.map entryPt ++ (([e] ++ rest.flatten ++ R).map entryPt)).Perm
            (allGridPts m n) := by
          rw [← List.map_append]
          simpa only [hch_eq, List.append_assoc] using hperm_split
        have hdom1 : ∀ x ∈ acc.map entryPt, ∀ y ∈ ([e] ++ rest.flatten ++ R).map entryPt,
            gridDist U V y ≤ gridDist U V x := by
          intro x hx y hy
          rcases List.mem_map.mp hx with ⟨ex, hex, rfl⟩
          rcases List.mem_map.mp hy with ⟨ey, hey, rfl⟩
          have hex_in : ex ∈ acc ++ [e] ++ (rest.flatten ++ R) :=
            List.mem_append_left _ (List.mem_append_left _ hex)
          rw [← hdist_e ex hex_in]
          simp only [List.mem_append, List.mem_singleton] at hey
          rcases hey with (rfl | hey_rest) | hey_R
          · rw [← hdist_e ey (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))]
            exact hacc_ge_chunk ex hex ey (by simp [hch_eq])
          · rw [← hdist_e ey (List.mem_append_right _ (List.mem_append_left _ hey_rest))]
            exact hacc_ge_tail ex hex ey (List.mem_append_left _ hey_rest)
          · rw [← hdist_e ey (List.mem_append_right _ (List.mem_append_right _ hey_R))]
            exact hacc_ge_tail ex hex ey (List.mem_append_right _ hey_R)
        obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := lrLemma_pos hm hn U V _ _ hperm1 hdom1 hpos
        have hperm2 : (((acc ++ [e]).map entryPt) ++ ((rest.flatten ++ R).map entryPt)).Perm
            (allGridPts m n) := by
          rw [← List.map_append]
          simpa only [hch_eq, List.append_assoc] using hperm_split
        have hdom2 : ∀ x ∈ (acc ++ [e]).map entryPt, ∀ y ∈ (rest.flatten ++ R).map entryPt,
            gridDist U V y ≤ gridDist U V x := by
          intro x hx y hy
          rcases List.mem_map.mp hx with ⟨ex, hex, rfl⟩
          rcases List.mem_map.mp hy with ⟨ey, hey, rfl⟩
          rw [← hdist_e ex (List.mem_append_left _ hex),
            ← hdist_e ey (List.mem_append_right _ hey)]
          rcases List.mem_append.mp hex with hex_acc | hex_e
          · exact hacc_ge_tail ex hex_acc ey hey
          · simp only [List.mem_singleton] at hex_e
            rw [hex_e]
            exact hchunk_ge_tail e (by simp [hch_eq]) ey hey
        obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ :=
          lrLemma_zero hm hn U V _ _ hperm2 hdom2 (by simpa [hch_eq] using hacc_chunk_zero)
        have hle1 : closedDiscreteFrechetDist U V ≤ entryDist e := by
          rw [← hp₁_eq]
          rcases List.mem_map.mp hp₁_mem with ⟨ey, hey, rfl⟩
          simp only [List.mem_append, List.mem_singleton] at hey
          rcases hey with (rfl | hey_rest) | hey_R
          · rw [← hdist_e ey (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))]
          · rw [← hdist_e ey (List.mem_append_right _ (List.mem_append_left _ hey_rest))]
            exact hchunk_ge_tail e (by simp [hch_eq]) ey (List.mem_append_left _ hey_rest)
          · rw [← hdist_e ey (List.mem_append_right _ (List.mem_append_right _ hey_R))]
            exact hchunk_ge_tail e (by simp [hch_eq]) ey (List.mem_append_right _ hey_R)
        have hle2 : entryDist e ≤ closedDiscreteFrechetDist U V := by
          rw [← hp₂_eq]
          rcases List.mem_map.mp hp₂_mem with ⟨ex, hex, rfl⟩
          rw [← hdist_e ex (List.mem_append_left _ hex)]
          rcases List.mem_append.mp hex with hex_acc | hex_e
          · exact hacc_ge_chunk ex hex_acc e (by simp [hch_eq])
          · simp only [List.mem_singleton] at hex_e
            subst hex_e
            exact le_rfl
        exact le_antisymm hle2 hle1
      · -- `|chunk| ≥ 2`: emit `.split` with updated `EpochInv`.
        have hchunk_pos : 1 ≤ chunk.length := List.length_pos_iff.mpr (hne chunk List.mem_cons_self)
        exact ⟨List.mem_cons_self, by omega,
          ⟨hperm_split, hdist_split, hacc_ge_chunk, hchunk_ge_tail, hacc_ge_tail,
            hpos, hacc_chunk_zero⟩⟩
    | none =>
      obtain ⟨hst'_eq, hst'_pos⟩ := hnone_spec (by rw [hdc])
      have hacc_next : (chunk :: accRev).reverse.flatten = acc ++ chunk := by
        simp [acc, List.reverse_cons, List.flatten_append]
      have hst'_dl : st' = (deleteList (initGrid m n)
          (((chunk :: accRev).reverse.flatten).map entryPt)).ret := by
        rw [hacc_next, List.map_append, deleteList_append]
        simpa only [TimeM.ret_bind, st, hdc] using hst'_eq
      have hst'_count_pos : 0 < st'.count := by
        simpa [hdc] using hst'_pos hpos
      have hres := ih (chunk :: accRev)
        (by rw [← hst'_dl]; exact hst'_count_pos)
        (by simpa only [hacc_next, List.flatten_cons, List.append_assoc] using hzero)
        (fun c hc ↦ hne c (List.mem_cons_of_mem chunk hc))
        (by simpa only [hacc_next, List.flatten_cons, List.append_assoc] using hperm)
        (fun e he ↦ hdist e
          (by simpa only [hacc_next, List.flatten_cons, List.append_assoc] using he))
        (fun x hx y hy ↦ by
          rw [hacc_next] at hx
          rcases List.mem_append.mp hx with hx_acc | hx_ch
          · exact hacc_ch x hx_acc y (by simp [hy])
          · exact hchunk_ge_rest x hx_ch y hy)
        (fun y hy z hz ↦ hch_R y (by simp [hy]) z hz)
        (fun x hx z hz ↦ by
          rw [hacc_next] at hx
          rcases List.mem_append.mp hx with hx_acc | hx_ch
          · exact hacc_R x hx_acc z hz
          · exact hch_R x (by simp [hx_ch]) z hz)
        (fun i j hi hj hij a ha b hb ↦
          hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (Nat.succ_lt_succ hij) a (by simpa using ha) b (by simpa using hb))
      rw [← hst'_dl] at hres
      cases hsc : (scanChunks st' (chunk :: accRev) rest).ret with
      | done d => simpa [hsc] using hres
      | split newL crit newR =>
        rw [hsc] at hres
        exact ⟨List.mem_cons_of_mem chunk hres.1, hres.2.1, hres.2.2⟩
      | exhausted => simp [hsc] at hres

/-- Epoch correctness and invariant preservation (`main.tex:756-805`): under `EpochInv U V L B R`
and `0 < k`, `logstarEpoch k L B` either returns `.done (closedDiscreteFrechetDist U V)` or
returns `.split newL newB newR` preserving `EpochInv U V newL newB (newR ++ R)` with
`2 ≤ newB.length ≤ B.length ⌈/⌉ k`. -/
theorem logstarEpoch_spec {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M)
    {k : ℕ} (hk : 0 < k) {L B R : List (GridEntry m n)} (hinv : EpochInv U V L B R) :
    match (logstarEpoch k L B).ret with
    | .done d => d = closedDiscreteFrechetDist U V
    | .split newL newB newR =>
        2 ≤ newB.length ∧ newB.length ≤ B.length ⌈/⌉ k ∧
        EpochInv U V newL newB (newR ++ R)
    | .exhausted => False := by
  have ⟨hperm_ch, hord_ch, hsize_ch, hne_ch⟩ := kChunkSortEntries_spec k hk B
  set chunks := (kChunkSortEntries k B).ret
  have hBne : B ≠ [] := hinv.B_ne_nil
  have hret : (logstarEpoch k L B).ret =
      (scanChunks (deleteList (initGrid m n) (L.map entryPt)).ret [L] chunks).ret := by
    simp [logstarEpoch, chunks]
  rw [hret]
  have hacc : ([L] : List (List (GridEntry m n))).reverse.flatten = L := by simp
  have hperm_flat : (L ++ chunks.flatten).Perm (L ++ B) := hperm_ch.append_left L
  have hperm_all : ((L ++ chunks.flatten ++ R).map entryPt).Perm (allGridPts m n) :=
    ((hperm_flat.append_right R).map entryPt).trans hinv.perm
  have hzero_flat :
      (deleteList (initGrid m n) ((L ++ chunks.flatten).map entryPt)).ret.count = 0 := by
    by_contra hne0
    have hpos := (deleteList_count_pos_iff_of_perm hn (hperm_flat.map entryPt)).mp (by omega)
    have := hinv.LB_zero
    omega
  have hres := scanChunks_spec hm hn U V R chunks [L]
    (by simpa [hacc] using hinv.L_pos)
    (by simpa [hacc] using hzero_flat)
    (hne_ch hBne)
    (by simpa [hacc] using hperm_all)
    (fun e he ↦ by
      rw [hacc] at he
      apply hinv.dist_eq
      exact (hperm_flat.append_right R).subset he)
    (fun x hx y hy ↦ by
      rw [hacc] at hx
      exact hinv.L_ge_B x hx y (hperm_ch.subset hy))
    (fun y hy z hz ↦ hinv.B_ge_R y (hperm_ch.subset hy) z hz)
    (fun x hx z hz ↦ by
      rw [hacc] at hx
      exact hinv.L_ge_R x hx z hz)
    hord_ch
  rw [hacc] at hres
  cases hsc : (scanChunks (deleteList (initGrid m n) (L.map entryPt)).ret [L] chunks).ret with
  | done d => simpa [hsc] using hres
  | split newL crit newR =>
    rw [hsc] at hres
    exact ⟨hres.2.1, hsize_ch crit hres.1, hres.2.2⟩
  | exhausted => simp [hsc] at hres

/-- **Lemma 3** (`mnEpochLemma`, `main.tex:810-823`): under `EpochInv U V L B R` and the epoch
budget `B.length * ⌈log₂ k⌉ ≤ 4 * m * n`, one epoch `logstarEpoch k L B` takes at most
`398 * m * n` elementary steps (`O(mn)`). -/
theorem logstarEpoch_time_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M)
    {k : ℕ} (hk : 0 < k) {L B R : List (GridEntry m n)} (hinv : EpochInv U V L B R)
    (hbudget : B.length * Nat.clog 2 k ≤ 4 * m * n) :
    (logstarEpoch k L B).time ≤ 398 * m * n := by
  have hBne : B ≠ [] := hinv.B_ne_nil
  have ⟨hperm_ch, _, _, hne_ch⟩ := kChunkSortEntries_spec k hk B
  let chunks := (kChunkSortEntries k B).ret
  have hcs_time := kChunkSortEntries_time_le k hBne
  have hdl_spec := deleteList_spec (initGrid m n) (L.map entryPt)
  let st₀ := (deleteList (initGrid m n) (L.map entryPt)).ret
  have hst₀_val : st₀.Valid := hdl_spec.2.2.1 (initGrid_valid m n)
  have hst₀_card : st₀.allowedCard ≤ 2 * m * n := allowedCard_le_total st₀
  have hsc_time := scanChunks_time_le st₀ hst₀_val [L] chunks
  have hflat_len : chunks.flatten.length = B.length := hperm_ch.length_eq
  have hch_len : chunks.length ≤ B.length :=
    (length_le_flatten_length_of_ne_nil (hne_ch hBne)).trans_eq hflat_len
  have hLB : L.length + B.length ≤ 2 * m * n := hinv.length_add_le
  have hBlen : B.length ≤ 2 * m * n := hinv.B_length_le
  have hmul95 : 95 * B.length * Nat.clog 2 k ≤ 380 * m * n := by
    calc 95 * B.length * Nat.clog 2 k
        = 95 * (B.length * Nat.clog 2 k) := Nat.mul_assoc 95 B.length (Nat.clog 2 k)
      _ ≤ 95 * (4 * m * n) := Nat.mul_le_mul_left 95 hbudget
      _ = 380 * m * n := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hdl_time : (deleteList (initGrid m n) (L.map entryPt)).time =
      L.length + 4 * (2 * m * n - st₀.allowedCard) := by
    have h := hdl_spec.2.2.2.2.2
    simpa only [List.length_map, initGrid_allowedCard, st₀] using h
  have hacc_len : ([L] : List (List (GridEntry m n))).flatten.length = L.length := by simp
  rw [hflat_len, hacc_len] at hsc_time
  have h398_eq : 398 * m * n = 380 * m * n + 9 * (2 * m * n) := by ring
  have htime_eq : (logstarEpoch k L B).time =
      2 * m * n + (kChunkSortEntries k B).time +
      (deleteList (initGrid m n) (L.map entryPt)).time +
      (scanChunks st₀ [L] chunks).time := by
    simp only [logstarEpoch, TimeM.time_bind, TimeM.time_tick, chunks, st₀]
    omega
  rw [htime_eq]
  omega

private lemma logstarLoop_spec {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    ∀ (fuel t : ℕ) (L B R : List (GridEntry m n)),
      1 ≤ t →
      1 ≤ fuel →
      Nat.logStar (2 * m * n) ≤ t - 1 + fuel →
      EpochInv U V L B R →
      B.length * Nat.clog 2 (min (Nat.twoTower t) (2 * m * n)) ≤ 4 * m * n →
      (logstarLoop fuel (min (Nat.twoTower t) (2 * m * n)) L B).ret =
        closedDiscreteFrechetDist U V ∧
      (logstarLoop fuel (min (Nat.twoTower t) (2 * m * n)) L B).time ≤
        400 * (m * n) * fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h1; omega
  | succ fuel ih =>
    intro t L B R ht _ hlog hinv hbudget
    have h2mn_pos : 1 ≤ 2 * m * n := by
      have := Nat.mul_pos hm hn
      rw [Nat.mul_assoc]
      omega
    set k := min (Nat.twoTower t) (2 * m * n)
    have hk_pos : 0 < k := lt_min (Nat.twoTower_pos t) h2mn_pos
    have hep_spec := logstarEpoch_spec hm hn U V hk_pos hinv
    have hep_time := logstarEpoch_time_le U V hk_pos hinv hbudget
    have hret_loop : (logstarLoop (fuel + 1) k L B).ret =
        match (logstarEpoch k L B).ret with
        | .done d => d
        | .split newL newB _ =>
          (logstarLoop fuel (cappedTwoPow k (2 * m * n)) newL newB).ret
        | .exhausted => 0 := by
      simp only [logstarLoop, TimeM.ret_bind]
      cases (logstarEpoch k L B).ret <;> simp
    have htime_loop : (logstarLoop (fuel + 1) k L B).time =
        (logstarEpoch k L B).time +
          match (logstarEpoch k L B).ret with
          | .done _ => 0
          | .split newL newB _ =>
            1 + (logstarLoop fuel (cappedTwoPow k (2 * m * n)) newL newB).time
          | .exhausted => 0 := by
      simp only [logstarLoop, TimeM.time_bind]
      cases (logstarEpoch k L B).ret <;> simp
    rw [hret_loop, htime_loop]
    cases hres : (logstarEpoch k L B).ret with
    | done d =>
      rw [hres] at hep_spec
      refine ⟨hep_spec, ?_⟩
      have h400 : 398 * m * n ≤ 400 * (m * n) * (fuel + 1) := by
        have h1 : 398 * m * n = 398 * (m * n) := Nat.mul_assoc 398 m n
        have h2 : 400 * (m * n) ≤ 400 * (m * n) * (fuel + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos fuel)
        omega
      exact Nat.le_trans (by simpa only [add_zero] using hep_time) h400
    | exhausted =>
      rw [hres] at hep_spec
      exact False.elim hep_spec
    | split newL newB newR =>
      rw [hres] at hep_spec
      rcases hep_spec with ⟨hnewB_ge2, hnewB_le, hinv'⟩
      have hfuel_pos : 1 ≤ fuel := by
        by_contra h0
        have hf0 : fuel = 0 := by omega
        have hlog_t : Nat.logStar (2 * m * n) ≤ t := by omega
        have htw : 2 * m * n ≤ Nat.twoTower t := Nat.logStar_le_iff.mp hlog_t
        have hk_eq : k = 2 * m * n := Nat.min_eq_right htw
        have hB_le_k : B.length ≤ k := by rw [hk_eq]; exact hinv.B_length_le
        have hceil_le1 : B.length ⌈/⌉ k ≤ 1 := (Nat.ceilDiv_le_iff hk_pos).mpr (by omega)
        omega
      have hk_lt_B : k < B.length := by
        by_contra hge
        have hceil_le1 : B.length ⌈/⌉ k ≤ 1 := (Nat.ceilDiv_le_iff hk_pos).mpr (by omega)
        omega
      have hk_next : cappedTwoPow k (2 * m * n) = min (Nat.twoTower (t + 1)) (2 * m * n) :=
        cappedTwoPow_twoTower_step t h2mn_pos
      have hclog_next : Nat.clog 2 (min (Nat.twoTower (t + 1)) (2 * m * n)) ≤ k := by
        rw [← hk_next]
        exact clog_cappedTwoPow_le k h2mn_pos
      have hbudget' : newB.length * Nat.clog 2 (min (Nat.twoTower (t + 1)) (2 * m * n)) ≤
          4 * m * n := by
        have h1 : newB.length * Nat.clog 2 (min (Nat.twoTower (t + 1)) (2 * m * n)) ≤
            (B.length ⌈/⌉ k) * k := Nat.mul_le_mul hnewB_le hclog_next
        have h2 : (B.length ⌈/⌉ k) * k < B.length + k := Nat.ceilDiv_mul_lt hk_pos
        have hBlen := hinv.B_length_le
        have h4eq : 4 * m * n = 2 * m * n + 2 * m * n := by ring
        omega
      rw [hk_next]
      obtain ⟨hret', htime'⟩ := ih (t + 1) newL newB (newR ++ R) (by omega) hfuel_pos
        (by omega) hinv' hbudget'
      refine ⟨hret', ?_⟩
      have hmn_pos : 1 ≤ m * n := Nat.mul_pos hm hn
      have h398 : 398 * m * n = 398 * (m * n) := Nat.mul_assoc 398 m n
      have hmul : 400 * (m * n) * (fuel + 1) = 400 * (m * n) + 400 * (m * n) * fuel := by
        rw [Nat.mul_succ, Nat.add_comm]
      have hstep : (logstarEpoch k L B).time +
          (1 + (logstarLoop fuel (min (Nat.twoTower (t + 1)) (2 * m * n)) newL newB).time) ≤
          398 * m * n + (1 + 400 * (m * n) * fuel) :=
        Nat.add_le_add hep_time (Nat.add_le_add_left htime' 1)
      exact hstep.trans (by omega)

private lemma init_epochInv {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    EpochInv U V [] ((allGridPts m n).map (mkGridEntry U V)) [] where
  perm := by simp [List.map_map, Function.comp_def]
  dist_eq := fun e he ↦ by
    simp only [List.nil_append, List.append_nil, List.mem_map] at he
    rcases he with ⟨p, _, rfl⟩
    simp
  L_ge_B := fun _ h ↦ absurd h List.not_mem_nil
  B_ge_R := fun _ _ _ h ↦ absurd h List.not_mem_nil
  L_ge_R := fun _ h ↦ absurd h List.not_mem_nil
  L_pos := by
    simp only [List.map_nil, deleteList_nil, TimeM.ret_pure, initGrid_count]
    exact Nat.mul_pos (Nat.mul_pos Nat.two_pos hm) hn
  LB_zero := by
    by_contra hne0
    have hpos : 0 < (deleteList (initGrid m n)
        (([] ++ (allGridPts m n).map (mkGridEntry U V)).map entryPt)).ret.count := by omega
    obtain ⟨P, hdisj⟩ := (count_pos_iff_exists_disjoint_path hn _).mp hpos
    have hmem : P.pts.head P.nonempty ∈
        ([] ++ (allGridPts m n).map (mkGridEntry U V)).map entryPt := by
      simp [List.map_map, Function.comp_def, mem_allGridPts]
    exact hdisj _ (List.head_mem P.nonempty) hmem

/-- **Correctness of Algorithm 3** (`logstarAlg`, `main.tex:688-721`): for any nonempty closed
curves `U` and `V`, `(logstarAlg U V).ret` equals `closedDiscreteFrechetDist U V`. -/
theorem logstarAlg_correct {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    (logstarAlg U V).ret = closedDiscreteFrechetDist U V := by
  have h2mn : 2 ≤ 2 * m * n := by have := Nat.mul_pos hm hn; rw [Nat.mul_assoc]; omega
  have hlog_pos : 1 ≤ Nat.logStar (2 * m * n) := by
    rw [Nat.logStar_of_two_le h2mn]; omega
  have hk2 : min (Nat.twoTower 1) (2 * m * n) = 2 := by
    have htw1 : Nat.twoTower 1 = 2 := rfl
    rw [htw1]
    exact Nat.min_eq_left h2mn
  have hbudget : ((allGridPts m n).map (mkGridEntry U V)).length *
      Nat.clog 2 (min (Nat.twoTower 1) (2 * m * n)) ≤ 4 * m * n := by
    rw [hk2, List.length_map, length_allGridPts]
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    have h4eq : 4 * m * n = 2 * (2 * m * n) := by ring
    rw [hclog2, Nat.mul_one, h4eq]
    omega
  have ⟨hret, _⟩ := logstarLoop_spec hm hn U V (Nat.logStar (2 * m * n)) 1
    [] ((allGridPts m n).map (mkGridEntry U V)) [] le_rfl hlog_pos (by omega)
    (init_epochInv hm hn U V) hbudget
  rw [hk2] at hret
  simpa only [logstarAlg, TimeM.ret_bind] using hret

/-- **Theorem 3 (exact bound in `log* (2mn)`)** (`main.tex:825-833`): Algorithm 3 runs in at most
`402 * (m * n) * Nat.logStar (2 * m * n)` elementary steps for all `0 < m, 0 < n`. -/
theorem logstarAlg_time_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    (logstarAlg U V).time ≤ 402 * (m * n) * Nat.logStar (2 * m * n) := by
  have h2mn : 2 ≤ 2 * m * n := by have := Nat.mul_pos hm hn; rw [Nat.mul_assoc]; omega
  have hlog_pos : 1 ≤ Nat.logStar (2 * m * n) := by
    rw [Nat.logStar_of_two_le h2mn]; omega
  have hk2 : min (Nat.twoTower 1) (2 * m * n) = 2 := by
    have htw1 : Nat.twoTower 1 = 2 := rfl
    rw [htw1]
    exact Nat.min_eq_left h2mn
  have hbudget : ((allGridPts m n).map (mkGridEntry U V)).length *
      Nat.clog 2 (min (Nat.twoTower 1) (2 * m * n)) ≤ 4 * m * n := by
    rw [hk2, List.length_map, length_allGridPts]
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    have h4eq : 4 * m * n = 2 * (2 * m * n) := by ring
    rw [hclog2, Nat.mul_one, h4eq]
    omega
  have ⟨_, htime⟩ := logstarLoop_spec hm hn U V (Nat.logStar (2 * m * n)) 1
    [] ((allGridPts m n).map (mkGridEntry U V)) [] le_rfl hlog_pos (by omega)
    (init_epochInv hm hn U V) hbudget
  rw [hk2] at htime
  simp only [logstarAlg, TimeM.time_bind, TimeM.time_tick]
  have h2 : 2 * m * n ≤ 2 * (m * n) * Nat.logStar (2 * m * n) := by
    have h2eq : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
    rw [h2eq]
    exact Nat.le_mul_of_pos_right _ (by rw [← h2eq]; exact hlog_pos)
  have h402 : 2 * (m * n) * Nat.logStar (2 * m * n) +
      400 * (m * n) * Nat.logStar (2 * m * n) =
      402 * (m * n) * Nat.logStar (2 * m * n) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Theorem 3 (`O(mn log* mn)` bound)** (`main.tex:825-827`): for all `0 < m, 0 < n` with
`2 ≤ m * n`, Algorithm 3 computes `closedDiscreteFrechetDist U V` in at most
`804 * (m * n) * Nat.logStar (m * n)` steps. -/
theorem logstarAlg_time_le_logStar_mn {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : 2 ≤ m * n) (U : Fin m → M) (V : Fin n → M) :
    (logstarAlg U V).time ≤ 804 * (m * n) * Nat.logStar (m * n) := by
  have h1 := logstarAlg_time_le hm hn U V
  have h2 : Nat.logStar (2 * (m * n)) ≤ 2 * Nat.logStar (m * n) :=
    logStar_two_mul_le_two_mul hmn
  rw [Nat.mul_assoc 2 m n] at h1
  calc (logstarAlg U V).time
      ≤ 402 * (m * n) * Nat.logStar (2 * (m * n)) := h1
    _ ≤ 402 * (m * n) * (2 * Nat.logStar (m * n)) := Nat.mul_le_mul_left _ h2
    _ = 804 * (m * n) * Nat.logStar (m * n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (402 * (m * n)) 2, ← Nat.mul_assoc]

/-- **Theorem 3 (unified `O(mn log* mn)` existence statement, `main.tex:825-827`)**: there is a
universal constant `C` such that Algorithm 3 computes `closedDiscreteFrechetDist U V` in at most
`C * (m * n) * Nat.logStar (m * n)` steps whenever `2 ≤ m * n`. -/
theorem logstarAlg_isBigO {M : Type*} [PseudoMetricSpace M] :
    ∃ C : ℕ, ∀ {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) (_hmn : 2 ≤ m * n)
      (U : Fin m → M) (V : Fin n → M),
      (logstarAlg U V).ret = closedDiscreteFrechetDist U V ∧
      (logstarAlg U V).time ≤ C * (m * n) * Nat.logStar (m * n) :=
  ⟨804, fun hm hn hmn U V ↦
    ⟨logstarAlg_correct hm hn U V, logstarAlg_time_le_logStar_mn hm hn hmn U V⟩⟩

/-! ### Formalization Note 2: Disproof of Literal `while (k < 2mn)` Loop Guard (`main.tex:694`) -/

/-- Literal epoch loop of Algorithm 3 using the printed guard `while (k < 2 * m * n)` from
`main.tex:694`, returning `none` if the loop exits without ever hitting `|B_s| = 1`. -/
noncomputable def literalLogstarLoop {m n : ℕ}
    (k : ℕ) (L B : List (GridEntry m n)) : Option ℝ :=
  if _hk : k < 2 * m * n then
    match (logstarEpoch k L B).ret with
    | .done d => some d
    | .split newL newB _ => literalLogstarLoop (2 ^ k) newL newB
    | .exhausted => none
  else
    none
termination_by 2 * m * n - k
decreasing_by
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- Literal Algorithm 3 starting from `k = 2` with the printed `while (k < 2mn)` guard
(`main.tex:690-694`). -/
noncomputable def literalLogstarAlg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : Option ℝ :=
  literalLogstarLoop 2 [] ((allGridPts m n).map (mkGridEntry U V))

/-- **Formalization Note 2 (edge case `m = 1, n = 1`)**: when `m = 1, n = 1`, `2mn = 2`, so the
literal guard `k < 2mn` (`2 < 2`) is false on entry and `literalLogstarAlg` returns `none`. -/
theorem literalLogstarAlg_none_of_one_one {M : Type*} [PseudoMetricSpace M]
    (U : Fin 1 → M) (V : Fin 1 → M) :
    literalLogstarAlg U V = none := by
  unfold literalLogstarAlg literalLogstarLoop
  rw [dite_eq_right (by omega)]

/-- **Formalization Note 2 Disproof (`main.tex:694`, `while (k < 2mn)`)**: for `m = 4, n = 2`
(`2mn = 16`), in ANY pseudo-metric space `M` and for ANY closed curves `U : Fin 4 → M` and
`V : Fin 2 → M`, Algorithm 3 with the literal `while (k < 2mn)` loop guard executes Epoch 1
(`k = 2`, reducing `|B|` from `16` to `8`), Epoch 2 (`k = 4`, reducing `|B|` from `8` to `2`),
updates `k ← 2 ^ 4 = 16`, and exits the loop without returning a value (`none`). -/
theorem literalLogstarAlg_none_of_four_two {M : Type*} [PseudoMetricSpace M]
    (U : Fin 4 → M) (V : Fin 2 → M) :
    literalLogstarAlg U V = none := by
  let B₀ := (allGridPts 4 2).map (mkGridEntry U V)
  have hB₀_len : B₀.length = 2 ^ 1 * 8 := by simp [B₀]
  have hinv₀ : EpochInv U V [] B₀ [] := init_epochInv (by omega) (by omega) U V
  have hep1_spec := logstarEpoch_spec (by omega) (by omega) U V (k := 2) (by omega) hinv₀
  -- Every chunk of `kChunkSortEntries 2 B₀` has exact length `8`, so Epoch 1 must `.split`
  -- with `|B₁| = 8`.
  have hch1_len : ∀ c ∈ (kChunkSortEntries 2 B₀).ret, c.length = 8 :=
    kChunkSortEntries_pow_two_chunk_lengths 1 (by omega) hB₀_len
  have hret1 : (logstarEpoch 2 [] B₀).ret =
      (scanChunks (deleteList (initGrid 4 2) ([].map entryPt)).ret [[]]
        (kChunkSortEntries 2 B₀).ret).ret := by
    simp [logstarEpoch]
  have hsplit1 : ∃ L₁ B₁ R₁, (logstarEpoch 2 [] B₀).ret = .split L₁ B₁ R₁ ∧
      B₁.length = 8 ∧ EpochInv U V L₁ B₁ R₁ := by
    have hscan_not_done : ∀ (st : GridState 4 2) (accRev chunks : List (List (GridEntry 4 2))),
        (∀ c ∈ chunks, c.length = 8) →
        match (scanChunks st accRev chunks).ret with
        | .done _ => False
        | .split _ crit _ => crit.length = 8
        | .exhausted => True := by
      intro st accRev chunks hlen
      induction chunks generalizing st accRev with
      | nil => simp [scanChunks]
      | cons c cs ih =>
        have hc8 : c.length = 8 := hlen c List.mem_cons_self
        simp only [scanChunks, TimeM.ret_bind]
        rcases (deleteChunkUntilZero st c).ret with ⟨st', hit⟩
        cases hit with
        | none => exact ih st' (c :: accRev) (fun x hx ↦ hlen x (List.mem_cons_of_mem c hx))
        | some d => simp [hc8]
    have hnd := hscan_not_done (deleteList (initGrid 4 2) ([].map entryPt)).ret [[]]
      (kChunkSortEntries 2 B₀).ret hch1_len
    rw [← hret1] at hnd
    cases hres : (logstarEpoch 2 [] B₀).ret with
    | done d => rw [hres] at hnd; exact False.elim hnd
    | exhausted => rw [hres] at hep1_spec; exact False.elim hep1_spec
    | split L₁ B₁ R₁ =>
      rw [hres] at hnd hep1_spec
      exact ⟨L₁, B₁, R₁, rfl, hnd, by simpa using hep1_spec.2.2⟩
  rcases hsplit1 with ⟨L₁, B₁, R₁, hres1, hB₁_len, hinv₁⟩
  -- Epoch 2 (`k = 4 < 16`): every chunk of `kChunkSortEntries 4 B₁` has exact length `2`.
  have hep2_spec := logstarEpoch_spec (by omega) (by omega) U V (k := 4) (by omega) hinv₁
  have hch2_len : ∀ c ∈ (kChunkSortEntries 4 B₁).ret, c.length = 2 :=
    kChunkSortEntries_pow_two_chunk_lengths 2 (by omega) (by omega : B₁.length = 2 ^ 2 * 2)
  have hret2 : (logstarEpoch 4 L₁ B₁).ret =
      (scanChunks (deleteList (initGrid 4 2) (L₁.map entryPt)).ret [L₁]
        (kChunkSortEntries 4 B₁).ret).ret := by
    simp [logstarEpoch]
  have hsplit2 : ∃ L₂ B₂ R₂, (logstarEpoch 4 L₁ B₁).ret = .split L₂ B₂ R₂ := by
    have hscan_not_done : ∀ (st : GridState 4 2) (accRev chunks : List (List (GridEntry 4 2))),
        (∀ c ∈ chunks, c.length = 2) →
        match (scanChunks st accRev chunks).ret with
        | .done _ => False
        | .split _ _ _ => True
        | .exhausted => True := by
      intro st accRev chunks hlen
      induction chunks generalizing st accRev with
      | nil => simp [scanChunks]
      | cons c cs ih =>
        have hc2 : c.length = 2 := hlen c List.mem_cons_self
        simp only [scanChunks, TimeM.ret_bind]
        rcases (deleteChunkUntilZero st c).ret with ⟨st', hit⟩
        cases hit with
        | none => exact ih st' (c :: accRev) (fun x hx ↦ hlen x (List.mem_cons_of_mem c hx))
        | some d => simp [hc2]
    have hnd := hscan_not_done (deleteList (initGrid 4 2) (L₁.map entryPt)).ret [L₁]
      (kChunkSortEntries 4 B₁).ret hch2_len
    rw [← hret2] at hnd
    cases hres : (logstarEpoch 4 L₁ B₁).ret with
    | done d => rw [hres] at hnd; exact False.elim hnd
    | exhausted => rw [hres] at hep2_spec; exact False.elim hep2_spec
    | split L₂ B₂ R₂ => exact ⟨L₂, B₂, R₂, rfl⟩
  rcases hsplit2 with ⟨L₂, B₂, R₂, hres2⟩
  unfold literalLogstarAlg
  change literalLogstarLoop 2 [] B₀ = none
  unfold literalLogstarLoop
  rw [dite_eq_left (by omega : 2 < 2 * 4 * 2), hres1]
  dsimp only
  have hpow1 : (2 : ℕ) ^ 2 = 4 := rfl
  rw [hpow1]
  unfold literalLogstarLoop
  rw [dite_eq_left (by omega : 4 < 2 * 4 * 2), hres2]
  dsimp only
  have hpow2 : (2 : ℕ) ^ 4 = 16 := rfl
  rw [hpow2]
  unfold literalLogstarLoop
  rw [dite_eq_right (by omega : ¬ 16 < 2 * 4 * 2)]

/-! ### Section 5 Practical Two-Epoch `O(mn log log mn)` Variant (`main.tex:840-843`) -/

/-- Two-epoch variant noted in Section 5 (`main.tex:840-843`): Epoch 1 performs a
`k₁ = ⌈log₂(2mn)⌉`-chunk-sort and Epoch 2 performs a `k₂ = ⌈2mn / k₁⌉`-chunk-sort,
achieving `O(mn log log mn)` time in at most two epochs. -/
noncomputable def twoEpochAlg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : TimeM ℕ ℝ := do
  TimeM.tick (2 * m * n)
  let B := (allGridPts m n).map (mkGridEntry U V)
  let k₁ := max 1 (Nat.clog 2 (2 * m * n))
  let res₁ ← logstarEpoch k₁ [] B
  match res₁ with
  | .done d => pure d
  | .split newL newB _ =>
    let k₂ := max 1 ((2 * m * n) ⌈/⌉ k₁)
    let res₂ ← logstarEpoch k₂ newL newB
    match res₂ with
    | .done d => pure d
    | .split _ _ _ => pure 0
    | .exhausted => pure 0
  | .exhausted => pure 0

/-- Correctness of the Section 5 two-epoch variant: `(twoEpochAlg U V).ret` equals
`closedDiscreteFrechetDist U V`. -/
theorem twoEpochAlg_correct {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    (twoEpochAlg U V).ret = closedDiscreteFrechetDist U V := by
  let B := (allGridPts m n).map (mkGridEntry U V)
  let k₁ := max 1 (Nat.clog 2 (2 * m * n))
  have hk₁ : 0 < k₁ := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hinv₀ : EpochInv U V [] B [] := init_epochInv hm hn U V
  have hspec₁ := logstarEpoch_spec hm hn U V hk₁ hinv₀
  simp only [twoEpochAlg, TimeM.ret_bind]
  change (match (logstarEpoch k₁ [] B).ret with
    | .done d => pure d
    | .split newL newB _ => do
      let res₂ ← logstarEpoch (max 1 ((2 * m * n) ⌈/⌉ k₁)) newL newB
      match res₂ with
      | .done d => pure d
      | .split _ _ _ => pure 0
      | .exhausted => pure 0
    | .exhausted => pure 0).ret = closedDiscreteFrechetDist U V
  cases hres₁ : (logstarEpoch k₁ [] B).ret with
  | done d =>
    simp only [TimeM.ret_pure]
    simpa [hres₁] using hspec₁
  | exhausted => rw [hres₁] at hspec₁; exact False.elim hspec₁
  | split newL newB newR =>
    rw [hres₁] at hspec₁
    rcases hspec₁ with ⟨_, hnewB_le, hinv₁⟩
    let k₂ := max 1 ((2 * m * n) ⌈/⌉ k₁)
    have hk₂ : 0 < k₂ := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hspec₂ := logstarEpoch_spec hm hn U V hk₂ hinv₁
    have hBlen : B.length = 2 * m * n := by simp [B]
    have hnewB_le_k₂ : newB.length ≤ k₂ := by
      rw [hBlen] at hnewB_le
      exact hnewB_le.trans (le_max_right _ _)
    have hceil₂ : newB.length ⌈/⌉ k₂ ≤ 1 := (Nat.ceilDiv_le_iff hk₂).mpr (by omega)
    simp only [TimeM.ret_bind]
    change (match (logstarEpoch k₂ newL newB).ret with
      | .done d => (pure d : TimeM ℕ ℝ)
      | .split _ _ _ => pure 0
      | .exhausted => pure 0).ret = closedDiscreteFrechetDist U V
    cases hres₂ : (logstarEpoch k₂ newL newB).ret with
    | done d =>
      simp only [TimeM.ret_pure]
      simpa [hres₂] using hspec₂
    | exhausted => rw [hres₂] at hspec₂; exact False.elim hspec₂
    | split _ newB₂ _ =>
      rw [hres₂] at hspec₂
      omega

/-- Running-time bound for the Section 5 two-epoch variant (`main.tex:843`):
`O(mn log log mn)` elementary steps for all `0 < m, 0 < n`. -/
theorem twoEpochAlg_time_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    (twoEpochAlg U V).time ≤
      190 * (m * n) * Nat.clog 2 (Nat.clog 2 (2 * m * n)) + 418 * (m * n) := by
  let B := (allGridPts m n).map (mkGridEntry U V)
  have hBlen : B.length = 2 * m * n := by simp [B]
  have h2mn : 2 ≤ 2 * m * n := by have := Nat.mul_pos hm hn; rw [Nat.mul_assoc]; omega
  have hclog_pos : 1 ≤ Nat.clog 2 (2 * m * n) := by
    rw [Nat.clog_of_two_le (by omega) h2mn]; omega
  let k₁ := max 1 (Nat.clog 2 (2 * m * n))
  have hk₁_eq : k₁ = Nat.clog 2 (2 * m * n) := Nat.max_eq_right hclog_pos
  have hk₁ : 0 < k₁ := by omega
  have hinv₀ : EpochInv U V [] B [] := init_epochInv hm hn U V
  have hspec₁ := logstarEpoch_spec hm hn U V hk₁ hinv₀
  -- Time of Epoch 1: `≤ 190 * (m * n) * clog 2 (clog 2 (2mn)) + 18 * (m * n)`.
  have htime₁ : (logstarEpoch k₁ [] B).time ≤
      190 * (m * n) * Nat.clog 2 (Nat.clog 2 (2 * m * n)) + 18 * (m * n) := by
    have hBne : B ≠ [] := hinv₀.B_ne_nil
    have ⟨hperm_ch, _, _, hne_ch⟩ := kChunkSortEntries_spec k₁ hk₁ B
    have hcs := kChunkSortEntries_time_le k₁ hBne
    have hdl := deleteList_spec (initGrid m n) ([].map entryPt)
    have hst₀_val : (deleteList (initGrid m n) ([].map entryPt)).ret.Valid :=
      hdl.2.2.1 (initGrid_valid m n)
    have hsc := scanChunks_time_le _ hst₀_val [[]] (kChunkSortEntries k₁ B).ret
    have hflat : (kChunkSortEntries k₁ B).ret.flatten.length = 2 * m * n :=
      hperm_ch.length_eq.trans hBlen
    have hch : (kChunkSortEntries k₁ B).ret.length ≤ 2 * m * n :=
      (length_le_flatten_length_of_ne_nil (hne_ch hBne)).trans_eq hflat
    have h95 : 95 * (2 * m * n) * Nat.clog 2 k₁ =
        190 * (m * n) * Nat.clog 2 (Nat.clog 2 (2 * m * n)) := by
      rw [hk₁_eq, Nat.mul_assoc 2 m n, ← Nat.mul_assoc 95 2 (m * n)]
    have h18 : 18 * (m * n) = 9 * (2 * m * n) := by ring
    simp only [logstarEpoch, TimeM.time_bind, TimeM.time_tick, List.map_nil, deleteList_nil,
      TimeM.ret_pure, TimeM.time_pure, initGrid_allowedCard] at hsc ⊢
    rw [hBlen] at hcs
    rw [hflat] at hsc
    have hacc : ([[]] : List (List (GridEntry m n))).flatten.length = 0 := by simp
    rw [hacc] at hsc
    omega
  simp only [twoEpochAlg, TimeM.time_bind, TimeM.time_tick]
  change 2 * m * n + ((logstarEpoch k₁ [] B).time +
      (match (logstarEpoch k₁ [] B).ret with
       | .done d => pure d
       | .split newL newB _ => do
         let res₂ ← logstarEpoch (max 1 ((2 * m * n) ⌈/⌉ k₁)) newL newB
         match res₂ with
         | .done d => pure d
         | .split _ _ _ => pure 0
         | .exhausted => pure 0
       | .exhausted => pure 0).time) ≤
      190 * (m * n) * Nat.clog 2 (Nat.clog 2 (2 * m * n)) + 418 * (m * n)
  have h2eq : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
  cases hres₁ : (logstarEpoch k₁ [] B).ret with
  | done _ =>
    simp only [TimeM.time_pure]
    omega
  | exhausted =>
    simp only [TimeM.time_pure]
    omega
  | split newL newB newR =>
    rw [hres₁] at hspec₁
    rcases hspec₁ with ⟨_, hnewB_le, hinv₁⟩
    let k₂ := max 1 ((2 * m * n) ⌈/⌉ k₁)
    have hk₂ : 0 < k₂ := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hbudget₂ : newB.length * Nat.clog 2 k₂ ≤ 4 * m * n := by
      have hk₂_le : k₂ ≤ 2 * m * n := by
        apply max_le (by omega)
        exact (Nat.ceilDiv_le_iff hk₁).mpr (Nat.le_mul_of_pos_right _ hk₁)
      have hclog_k₂ : Nat.clog 2 k₂ ≤ k₁ := by
        rw [hk₁_eq]
        exact Nat.clog_mono_right 2 hk₂_le
      have h1 : newB.length * Nat.clog 2 k₂ ≤ ((2 * m * n) ⌈/⌉ k₁) * k₁ := by
        rw [hBlen] at hnewB_le
        exact Nat.mul_le_mul hnewB_le hclog_k₂
      have h2 : ((2 * m * n) ⌈/⌉ k₁) * k₁ < 2 * m * n + k₁ := Nat.ceilDiv_mul_lt hk₁
      have hk₁_le : k₁ ≤ 2 * m * n := by
        rw [hk₁_eq]
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := 2 * m * n)).le
      have h4eq : 4 * m * n = 2 * m * n + 2 * m * n := by ring
      omega
    have htime₂ := logstarEpoch_time_le U V hk₂ hinv₁ hbudget₂
    have h398eq : 398 * m * n = 398 * (m * n) := Nat.mul_assoc 398 m n
    simp only [TimeM.time_bind]
    have hmatch₂ : (match (logstarEpoch k₂ newL newB).ret with
        | .done d => (pure d : TimeM ℕ ℝ)
        | .split _ _ _ => pure 0
        | .exhausted => pure 0).time = 0 := by
      cases (logstarEpoch k₂ newL newB).ret <;> simp
    change 2 * m * n + ((logstarEpoch k₁ [] B).time +
        ((logstarEpoch k₂ newL newB).time +
          (match (logstarEpoch k₂ newL newB).ret with
           | .done d => (pure d : TimeM ℕ ℝ)
           | .split _ _ _ => pure 0
           | .exhausted => pure 0).time)) ≤
        190 * (m * n) * Nat.clog 2 (Nat.clog 2 (2 * m * n)) + 418 * (m * n)
    rw [hmatch₂]
    omega

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Concrete closed-curve witness 1: `U = (0, 10, 20)` and `V = (10, 20, 0)` in `ℝ` are cyclic
shifts of each other, so `δ_{dcF}(U, V) = 0 < 10 ≤ δ_{dF}(U, V)`, and all three algorithms
(`mnlogmnAlg`, `logstarAlg`, `twoEpochAlg`) return `0`. -/
theorem witness_shifted_curves :
    let U : Fin 3 → ℝ := ![0, 10, 20]
    let V : Fin 3 → ℝ := ![10, 20, 0]
    closedDiscreteFrechetDist U V = 0 ∧
    10 ≤ discreteFrechetDist U V ∧
    (mnlogmnAlg U V).ret = 0 ∧
    (logstarAlg U V).ret = 0 ∧
    (twoEpochAlg U V).ret = 0 := by
  intro U V
  have hshift : V = cyclicShift U 1 := by
    funext i
    fin_cases i <;> simp [U, V, cyclicShift_apply]
  have hclosed : closedDiscreteFrechetDist U V = 0 := by
    rw [hshift, closedDiscreteFrechetDist_cyclicShift_right (by omega) (by omega),
      closedDiscreteFrechetDist_self (by omega)]
  have hopen : 10 ≤ discreteFrechetDist U V := by
    obtain ⟨L, hL⟩ := (isLeast_discreteFrechetDist (by omega) (by omega) U V).1
    rw [← hL]
    have hhead : L.pairs.head L.nonempty = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
      Prod.ext (Fin.ext L.head_fst) (Fin.ext L.head_snd)
    have hdist : dist (U ⟨0, by omega⟩) (V ⟨0, by omega⟩) ≤ couplingCost U V L := by
      have hmem := List.head_mem L.nonempty
      rw [hhead] at hmem
      exact dist_le_couplingCost U V L hmem
    have hval : dist (U ⟨0, by omega⟩) (V ⟨0, by omega⟩) = 10 := by
      simp only [U, V, Real.dist_eq]
      norm_num
    linarith
  refine ⟨hclosed, hopen, ?_, ?_, ?_⟩
  · rw [mnlogmnAlg_correct (by omega) (by omega), hclosed]
  · rw [logstarAlg_correct (by omega) (by omega), hclosed]
  · rw [twoEpochAlg_correct (by omega) (by omega), hclosed]

/-- Concrete closed-curve witness 2: `U = (0, 1)` and `V = (0, -1)` in `ℝ` have nonzero closed
discrete Fréchet distance `δ_{dcF}(U, V) = 1` strictly below `δ_{dF}(U, V) = 2`, and all three
algorithms return `1`. -/
theorem witness_nontrivial_closed_dist :
    let U : Fin 2 → ℝ := ![0, 1]
    let V : Fin 2 → ℝ := ![0, -1]
    closedDiscreteFrechetDist U V = 1 ∧
    discreteFrechetDist U V = 2 ∧
    (mnlogmnAlg U V).ret = 1 ∧
    (logstarAlg U V).ret = 1 ∧
    (twoEpochAlg U V).ret = 1 := by
  intro U V
  -- Upper bound `δ_{dcF}(U, V) ≤ 1` via shift `sU = 0, sV = 1` (`V' = (-1, 0)`) and coupling
  -- `[(0, 0), (0, 1), (1, 1)]`.
  let L_closed : Coupling 2 2 :=
    { pairs := [(0, 0), (0, 1), (1, 1)]
      nonempty := List.cons_ne_nil _ _
      head_fst := rfl
      head_snd := rfl
      last_fst := rfl
      last_snd := rfl
      isChain := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨?_, ?_, List.isChain_singleton _⟩
        · rw [couplingStep_iff]; exact ⟨Or.inl rfl, Or.inr rfl, by decide⟩
        · rw [couplingStep_iff]; exact ⟨Or.inr rfl, Or.inl rfl, by decide⟩ }
  have hclosed_le : closedDiscreteFrechetDist U V ≤ 1 := by
    rw [closedDiscreteFrechetDist_le_iff (by omega) (by omega)]
    refine ⟨0, 1, L_closed, (couplingCost_le_iff _ _ L_closed 1).mpr fun p hp ↦ ?_⟩
    simp only [L_closed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      · simp only [U, V, cyclicShift_apply, Real.dist_eq]
        norm_num
  have hclosed_ge : 1 ≤ closedDiscreteFrechetDist U V := by
    obtain ⟨sU, sV, L, hL⟩ :=
      (closedDiscreteFrechetDist_le_iff (by omega) (by omega) U V _).mp le_rfl
    -- Every coupling of `S(U, sU)` and `S(V, sV)` contains the point `1 = U 1` (index `0` or `1`).
    have hhit : ∃ p ∈ L.pairs, cyclicShift U sU.val p.1 = 1 := by
      have h0 : L.pairs.head L.nonempty ∈ L.pairs := List.head_mem L.nonempty
      have h1 : L.pairs.getLast L.nonempty ∈ L.pairs := List.getLast_mem L.nonempty
      fin_cases sU
      · refine ⟨L.pairs.getLast L.nonempty, h1, ?_⟩
        rw [cyclicShift_apply]
        have hl : (L.pairs.getLast L.nonempty).1.val = 1 := by have := L.last_fst; omega
        simp [U, hl]
      · refine ⟨L.pairs.head L.nonempty, h0, ?_⟩
        rw [cyclicShift_apply]
        have hh : (L.pairs.head L.nonempty).1.val = 0 := L.head_fst
        simp [U, hh]
    rcases hhit with ⟨p, hp, hUp⟩
    have hd := (couplingCost_le_iff _ _ L _).mp hL p hp
    rw [hUp, cyclicShift_apply, Real.dist_eq] at hd
    have hV_all : ∀ idx : Fin 2, (1 : ℝ) ≤ |1 - V idx| := by
      intro idx
      fin_cases idx
      · simp [V]
      · simp [V]; norm_num
    have hV_le := hV_all ⟨(p.2.val + sV.val) % 2, Nat.mod_lt _ (by omega)⟩
    linarith
  have hclosed : closedDiscreteFrechetDist U V = 1 := le_antisymm hclosed_le hclosed_ge
  have hopen_le : discreteFrechetDist U V ≤ 2 := by
    let L_open : Coupling 2 2 :=
      { pairs := [(0, 0), (1, 1)]
        nonempty := List.cons_ne_nil _ _
        head_fst := rfl
        head_snd := rfl
        last_fst := rfl
        last_snd := rfl
        isChain := by
          rw [List.isChain_cons_cons]
          exact ⟨(couplingStep_iff _ _).mpr ⟨Or.inr rfl, Or.inr rfl, by decide⟩,
            List.isChain_singleton _⟩ }
    refine (discreteFrechetDist_le_couplingCost U V L_open).trans ?_
    rw [couplingCost_le_iff]
    intro p hp
    simp only [L_open, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [U, V, Real.dist_eq]; norm_num)
  have hopen_ge : 2 ≤ discreteFrechetDist U V := by
    obtain ⟨L, hL⟩ := (isLeast_discreteFrechetDist (by omega) (by omega) U V).1
    rw [← hL]
    have hlast : L.pairs.getLast L.nonempty = (⟨1, by omega⟩, ⟨1, by omega⟩) :=
      Prod.ext (Fin.ext (by have := L.last_fst; dsimp only; omega))
        (Fin.ext (by have := L.last_snd; dsimp only; omega))
    have hmem := List.getLast_mem L.nonempty
    rw [hlast] at hmem
    have hd := dist_le_couplingCost U V L hmem
    have hval : dist (U ⟨1, by omega⟩) (V ⟨1, by omega⟩) = 2 := by
      simp only [U, V, Real.dist_eq]
      norm_num
    linarith
  have hopen : discreteFrechetDist U V = 2 := le_antisymm hopen_le hopen_ge
  refine ⟨hclosed, hopen, ?_, ?_, ?_⟩
  · rw [mnlogmnAlg_correct (by omega) (by omega), hclosed]
  · rw [logstarAlg_correct (by omega) (by omega), hclosed]
  · rw [twoEpochAlg_correct (by omega) (by omega), hclosed]

end Papers.arxiv_2106_02871
