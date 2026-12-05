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

public import Papers.arxiv_2106_12270.ParallelPack

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chunked Shared-Memory Packing (Algorithm 2) and PSA+ Greedy Pre-Packing

This module formalizes Algorithm 2 (`alg:chunkedPack`) from Section 4.2 and the PSA+ semi-greedy
pre-packing optimization from Sections 2.2 and 4.3 of Lehmann, Hübschle-Schneider, and Sanders,
*Weighted Random Sampling on GPUs* (`arXiv:2106.12270`, `main.tex:124, 179–210, 215–216`).

## Main definitions

- `Papers.arxiv_2106_12270.ChunkCursor`, `Papers.arxiv_2106_12270.copyChunks`,
  `Papers.arxiv_2106_12270.packUntilChunkEnd`, and `Papers.arxiv_2106_12270.chunkedPack`:
  Algorithm 2 (`main.tex:182–210`), maintaining bounded shared-memory chunks of `l` and `h` with
  the `2/3` refill rule and checkpointing `(i, j, w)` across chunk reloads.
- `Papers.arxiv_2106_12270.GreedyPackResult`, `Papers.arxiv_2106_12270.greedyPackLocal`, and
  `Papers.arxiv_2106_12270.psaPlusMerge`: PSA+ greedy local pre-packing followed by residual
  alias-table construction (`main.tex:124, 215–216`).

## Main results

- `Papers.arxiv_2106_12270.chunkedPack_eq_psaPackFrom` and
  `Papers.arxiv_2106_12270.parallelChunkedPack_valid`: for any chunk capacities `1 ≤ capL` and
  `2 ≤ capH`, Algorithm 2 terminates and produces the exact same `PackState` and valid alias table
  as unchunked PSA packing.
- `Papers.arxiv_2106_12270.greedyPackLocal_preserves_average`: every greedily packed bucket
  removes `1` item and exact weight `avg`, preserving the exact global average weight `W / N`.
- `Papers.arxiv_2106_12270.psaPlusMerge_valid`: combining greedily packed rows with any valid
  alias table on the residual items yields a valid alias table for the full distribution `w`.
-/

public section

namespace Papers.arxiv_2106_12270

/-! ### Algorithm 2: Chunked Pack Method (`alg:chunkedPack`, `main.tex:179–210`) -/

/-- Shared-memory chunk buffer cursor for a single worker thread in Algorithm 2
(`main.tex:182–210`), tracking the PSA state `(i, j, w)` and loaded chunk ranges. -/
@[ext]
structure ChunkCursor where
  /-- Active PSA state `(i, j, w)`. -/
  st : PackState
  /-- Starting index in global `l` of the chunk currently loaded in shared memory. -/
  lightBase : ℕ
  /-- Number of light items currently loaded in shared memory. -/
  lightLen : ℕ
  /-- Starting index in global `h` of the chunk currently loaded in shared memory. -/
  heavyBase : ℕ
  /-- Number of heavy items currently loaded in shared memory. -/
  heavyLen : ℕ

/-- Whether the thread's current shared-memory chunks contain the next light and heavy entries
needed by `psaStepWrite` (`main.tex:200`). -/
def hasLoadedChunk {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) (c : ChunkCursor) : Bool :=
  decide (c.lightBase ≤ c.st.lightIdx ∧
    c.heavyBase ≤ c.st.heavyIdx ∧
    (c.st.lightIdx < P.numLight → c.st.lightIdx < c.lightBase + c.lightLen) ∧
    (c.st.heavyIdx < P.numHeavy → c.st.heavyIdx < c.heavyBase + c.heavyLen) ∧
    (c.st.heavyIdx + 1 < P.numHeavy → c.st.heavyIdx + 1 < c.heavyBase + c.heavyLen))

/-- `copyChunks()` in Algorithm 2 (`main.tex:189–194`): refills a thread's shared-memory light or
heavy chunk from global memory whenever it has already handled more than `2/3` of its loaded chunk
(or whenever the loaded chunk no longer covers the next required entries). -/
def copyChunks {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) (capL capH : ℕ)
    (c : ChunkCursor) : ChunkCursor :=
  let needLight : Bool :=
    decide (3 * (c.st.lightIdx - c.lightBase) > 2 * c.lightLen ∨
      c.st.lightIdx < c.lightBase ∨
      (c.st.lightIdx < P.numLight ∧ c.lightBase + c.lightLen ≤ c.st.lightIdx))
  let needHeavy : Bool :=
    decide (3 * (c.st.heavyIdx - c.heavyBase) > 2 * c.heavyLen ∨
      c.st.heavyIdx < c.heavyBase ∨
      (c.st.heavyIdx < P.numHeavy ∧ c.heavyBase + c.heavyLen ≤ c.st.heavyIdx) ∨
      (c.st.heavyIdx + 1 < P.numHeavy ∧ c.heavyBase + c.heavyLen ≤ c.st.heavyIdx + 1))
  let lb := if needLight then c.st.lightIdx else c.lightBase
  let ll := if needLight then min capL (P.numLight - c.st.lightIdx) else c.lightLen
  let hb := if needHeavy then c.st.heavyIdx else c.heavyBase
  let hl := if needHeavy then min capH (P.numHeavy - c.st.heavyIdx) else c.heavyLen
  ⟨c.st, lb, ll, hb, hl⟩

/-- After `copyChunks` with `1 ≤ capL` and `2 ≤ capH`, the shared-memory chunks always cover the
next required light and heavy entries (`hasLoadedChunk = true`). -/
theorem hasLoadedChunk_copyChunks {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {capL capH : ℕ} (hL : 1 ≤ capL) (hH : 2 ≤ capH) (c : ChunkCursor) :
    hasLoadedChunk P (copyChunks P capL capH c) = true := by
  unfold hasLoadedChunk copyChunks
  simp only [decide_eq_true_eq]
  set pL := 3 * (c.st.lightIdx - c.lightBase) > 2 * c.lightLen ∨
    c.st.lightIdx < c.lightBase ∨
    (c.st.lightIdx < P.numLight ∧ c.lightBase + c.lightLen ≤ c.st.lightIdx)
  set pH := 3 * (c.st.heavyIdx - c.heavyBase) > 2 * c.heavyLen ∨
    c.st.heavyIdx < c.heavyBase ∨
    (c.st.heavyIdx < P.numHeavy ∧ c.heavyBase + c.heavyLen ≤ c.st.heavyIdx) ∨
    (c.st.heavyIdx + 1 < P.numHeavy ∧ c.heavyBase + c.heavyLen ≤ c.st.heavyIdx + 1)
  have hlight :
      (if pL then c.st.lightIdx else c.lightBase) ≤ c.st.lightIdx ∧
      (c.st.lightIdx < P.numLight →
        c.st.lightIdx < (if pL then c.st.lightIdx else c.lightBase) +
          (if pL then min capL (P.numLight - c.st.lightIdx) else c.lightLen)) := by
    by_cases h : pL
    · simp only [h, ↓reduceIte]
      refine ⟨le_rfl, fun hlt ↦ ?_⟩
      have hm : 1 ≤ min capL (P.numLight - c.st.lightIdx) := Nat.le_min.mpr ⟨hL, by omega⟩
      omega
    · simp only [h, ↓reduceIte]
      have h' : ¬ pL := h
      dsimp only [pL] at h'
      push Not at h'
      exact ⟨h'.2.1, fun hlt ↦ h'.2.2 hlt⟩
  have hheavy :
      (if pH then c.st.heavyIdx else c.heavyBase) ≤ c.st.heavyIdx ∧
      (c.st.heavyIdx < P.numHeavy →
        c.st.heavyIdx < (if pH then c.st.heavyIdx else c.heavyBase) +
          (if pH then min capH (P.numHeavy - c.st.heavyIdx) else c.heavyLen)) ∧
      (c.st.heavyIdx + 1 < P.numHeavy →
        c.st.heavyIdx + 1 < (if pH then c.st.heavyIdx else c.heavyBase) +
          (if pH then min capH (P.numHeavy - c.st.heavyIdx) else c.heavyLen)) := by
    by_cases h : pH
    · simp only [h, ↓reduceIte]
      refine ⟨le_rfl, fun hlt ↦ ?_, fun hlt1 ↦ ?_⟩
      · have hm : 1 ≤ min capH (P.numHeavy - c.st.heavyIdx) :=
          Nat.le_min.mpr ⟨by omega, by omega⟩
        omega
      · have hm : 2 ≤ min capH (P.numHeavy - c.st.heavyIdx) :=
          Nat.le_min.mpr ⟨hH, by omega⟩
        omega
    · simp only [h, ↓reduceIte]
      have h' : ¬ pH := h
      dsimp only [pH] at h'
      push Not at h'
      exact ⟨h'.2.1, fun hlt ↦ h'.2.2.1 hlt, fun hlt1 ↦ h'.2.2.2 hlt1⟩
  exact ⟨hlight.1, hheavy.1, hlight.2, hheavy.2.1, hheavy.2.2⟩

/-- `packUntilChunkEnd()` in Algorithm 2 (`main.tex:196–209`): restores `(i, j, w)` and executes
PSA packing steps while `stepsLeft > 0` and the loaded shared-memory chunks still contain the
required items, saving the updated cursor and remaining step count upon pausing. -/
noncomputable def packUntilChunkEnd {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (c : ChunkCursor) (stepsLeft : ℕ) (T : AliasTable N) :
    ChunkCursor × ℕ × AliasTable N :=
  match stepsLeft with
  | 0 => (c, 0, T)
  | n + 1 =>
    if hasLoadedChunk P c then
      let r := psaStepWrite P c.st
      let c' : ChunkCursor := { c with st := r.1 }
      packUntilChunkEnd P c' n (applyOptWrite T r.2)
    else
      (c, n + 1, T)

/-- `packUntilChunkEnd` strictly reduces `stepsLeft` whenever `stepsLeft > 0` and
`hasLoadedChunk P c = true`. -/
theorem packUntilChunkEnd_steps_lt {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (c : ChunkCursor) {stepsLeft : ℕ} (hpos : 0 < stepsLeft)
    (hloaded : hasLoadedChunk P c = true) (T : AliasTable N) :
    (packUntilChunkEnd P c stepsLeft T).2.1 < stepsLeft := by
  cases stepsLeft with
  | zero => omega
  | succ n =>
    rw [packUntilChunkEnd]
    simp only [hloaded, ↓reduceIte]
    have hle : ∀ (c' : ChunkCursor) (m : ℕ) (T' : AliasTable N),
        (packUntilChunkEnd P c' m T').2.1 ≤ m := by
      intro c' m
      induction m generalizing c' with
      | zero => intro _; simp [packUntilChunkEnd]
      | succ m ih =>
        intro T'
        rw [packUntilChunkEnd]
        split_ifs
        · exact le_trans (ih _ _) (Nat.le_succ m)
        · exact le_rfl
    exact Nat.lt_succ_of_le (hle _ n _)

/-- Exact step equivalence: `packUntilChunkEnd` advances `(st, T)` by `stepsLeft - rem` iterations
of unchunked `psaPackFrom`. -/
theorem packUntilChunkEnd_eq_psaPackFrom {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (c : ChunkCursor) (stepsLeft : ℕ) (T : AliasTable N) :
    let res := packUntilChunkEnd P c stepsLeft T
    res.2.1 ≤ stepsLeft ∧
      (res.1.st, res.2.2) = psaPackFrom P c.st (stepsLeft - res.2.1) T := by
  induction stepsLeft generalizing c T with
  | zero =>
    simp [packUntilChunkEnd, psaPackFrom_zero]
  | succ n ih =>
    dsimp only
    rw [packUntilChunkEnd]
    split_ifs with hloaded
    · obtain ⟨hle, heq⟩ := ih { c with st := (psaStepWrite P c.st).1 }
        (applyOptWrite T (psaStepWrite P c.st).2)
      refine ⟨Nat.le_succ_of_le hle, ?_⟩
      have hsub : n + 1 - (packUntilChunkEnd P { c with st := (psaStepWrite P c.st).1 } n
          (applyOptWrite T (psaStepWrite P c.st).2)).2.1 =
          1 + (n - (packUntilChunkEnd P { c with st := (psaStepWrite P c.st).1 } n
            (applyOptWrite T (psaStepWrite P c.st).2)).2.1) := by omega
      rw [hsub, psaPackFrom_add, psaPackFrom_one]
      exact heq
    · simp [psaPackFrom_zero]

/-- `chunkedPack()` in Algorithm 2 (`main.tex:182–188`): alternates `copyChunks` and
`packUntilChunkEnd` until all `stepsLeft` items of the section are packed. -/
noncomputable def chunkedPack {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (capL capH : ℕ) (hL : 1 ≤ capL) (hH : 2 ≤ capH)
    (c : ChunkCursor) (stepsLeft : ℕ) (T : AliasTable N) : PackState × AliasTable N :=
  if _hpos : 0 < stepsLeft then
    let c₁ := copyChunks P capL capH c
    let res := packUntilChunkEnd P c₁ stepsLeft T
    chunkedPack P capL capH hL hH res.1 res.2.1 res.2.2
  else
    (c.st, T)
termination_by stepsLeft
decreasing_by
  exact packUntilChunkEnd_steps_lt P (copyChunks P capL capH c) _hpos
    (hasLoadedChunk_copyChunks P hL hH c) T

/-- Main equivalence theorem for Algorithm 2 (`main.tex:182–210`): for any shared-memory chunk
capacities `1 ≤ capL` and `2 ≤ capH`, `chunkedPack` terminates and produces the exact same final
`PackState` and `AliasTable` as unchunked `psaPackFrom`. -/
theorem chunkedPack_eq_psaPackFrom {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (capL capH : ℕ) (hL : 1 ≤ capL) (hH : 2 ≤ capH)
    (c : ChunkCursor) (stepsLeft : ℕ) (T : AliasTable N) :
    chunkedPack P capL capH hL hH c stepsLeft T = psaPackFrom P c.st stepsLeft T := by
  rw [chunkedPack]
  split_ifs with hpos
  · let c₁ := copyChunks P capL capH c
    let res := packUntilChunkEnd P c₁ stepsLeft T
    have hlt : res.2.1 < stepsLeft :=
      packUntilChunkEnd_steps_lt P c₁ hpos (hasLoadedChunk_copyChunks P hL hH c) T
    have ih := chunkedPack_eq_psaPackFrom P capL capH hL hH res.1 res.2.1 res.2.2
    obtain ⟨_, heq⟩ := packUntilChunkEnd_eq_psaPackFrom P c₁ stepsLeft T
    have hc₁_st : c₁.st = c.st := rfl
    rw [ih]
    have hadd : stepsLeft = (stepsLeft - res.2.1) + res.2.1 := by omega
    conv_rhs => rw [hadd, psaPackFrom_add]
    dsimp only
    rw [← hc₁_st, ← heq]
  · have h0 : stepsLeft = 0 := by omega
    subst h0
    simp [psaPackFrom_zero]
termination_by stepsLeft
decreasing_by
  exact packUntilChunkEnd_steps_lt P (copyChunks P capL capH c) hpos
    (hasLoadedChunk_copyChunks P hL hH c) T

/-- Running Algorithm 2 (`chunkedPack`) across the full table yields a valid alias table for `w`. -/
theorem parallelChunkedPack_valid {N : ℕ} [NeZero N] {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (capL capH : ℕ) (hL : 1 ≤ capL) (hH : 2 ≤ capH) (T₀ : AliasTable N) :
    (chunkedPack P capL capH hL hH ⟨psaInitState P, 0, 0, 0, 0⟩ N T₀).2.IsValidFor w := by
  rw [chunkedPack_eq_psaPackFrom]
  exact psaPackFrom_full_valid P T₀

/-! ### PSA+ greedy local pre-packing (§2.2, §4.3, `main.tex:124, 215–216`) -/

/-- Result of greedily packing a local block of light and heavy items with global target bucket
weight `avg` until either the local light list or local heavy list is exhausted (`main.tex:124,
216`). -/
structure GreedyPackResult (N : ℕ) where
  /-- Remaining unpacked light items from the block. -/
  remLight : List (Fin N × ℝ)
  /-- Remaining unpacked heavy items from the block. -/
  remHeavy : List (Fin N × ℝ)
  /-- Row writes `(rowIdx, weight, aliasIdx)` emitted during greedy packing. -/
  writes : List (Fin N × ℝ × Fin N)

/-- Greedy local packing loop for PSA+ (`main.tex:124, 216`): repeatedly pairs a local heavy item
with a local light item, emitting a bucket write of weight `avg`, until either list becomes empty.
-/
noncomputable def greedyPackLocal {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ)) :
    GreedyPackResult N :=
  match heavy with
  | [] => ⟨light, [], []⟩
  | (j, wj) :: htail =>
    match light with
    | [] => ⟨[], (j, wj) :: htail, []⟩
    | (i, wi) :: ltail =>
      let wj' := wj - (avg - wi)
      let res :=
        if wj' ≤ avg then
          greedyPackLocal avg ((j, wj') :: ltail) htail
        else
          greedyPackLocal avg ltail ((j, wj') :: htail)
      { res with writes := (i, wi, j) :: res.writes }
termination_by light.length + heavy.length

/-- Conservation of total weight and item count under `greedyPackLocal` (`main.tex:124, 216`):
each greedily packed bucket removes `1` item and exact weight `avg`, preserving the global average
weight `W / N` of all remaining items. -/
theorem greedyPackLocal_preserves_average {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ)) :
    let res := greedyPackLocal avg light heavy
    res.remLight.length + res.remHeavy.length + res.writes.length =
      light.length + heavy.length ∧
    ((res.remLight ++ res.remHeavy).map Prod.snd).sum + (res.writes.length : ℝ) * avg =
      ((light ++ heavy).map Prod.snd).sum := by
  cases heavy with
  | nil =>
    rw [greedyPackLocal]
    simp
  | cons q htail =>
    rcases q with ⟨j, wj⟩
    cases light with
    | nil =>
      rw [greedyPackLocal]
      simp
    | cons p ltail =>
      rcases p with ⟨i, wi⟩
      rw [greedyPackLocal]
      dsimp only
      split_ifs with hle
      · obtain ⟨hlen, hsum⟩ := greedyPackLocal_preserves_average avg
          ((j, wj - (avg - wi)) :: ltail) htail
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons] at hlen ⊢; omega
        · simp only [List.length_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons] at hsum ⊢
          push_cast at hsum ⊢
          linarith
      · obtain ⟨hlen, hsum⟩ := greedyPackLocal_preserves_average avg
          ltail ((j, wj - (avg - wi)) :: htail)
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons] at hlen ⊢; omega
        · simp only [List.length_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons] at hsum ⊢
          push_cast at hsum ⊢
          linarith
termination_by light.length + heavy.length

/-- Local greedy pre-packing (`main.tex:124`) runs until the section runs out of either light
items or heavy items. -/
theorem greedyPackLocal_exhausts {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ)) :
    (greedyPackLocal avg light heavy).remLight = [] ∨
    (greedyPackLocal avg light heavy).remHeavy = [] := by
  unfold greedyPackLocal
  cases heavy with
  | nil => exact Or.inr rfl
  | cons h htail =>
    cases light with
    | nil => exact Or.inl rfl
    | cons l ltail =>
      dsimp only
      split_ifs
      · exact greedyPackLocal_exhausts avg ((h.1, h.2 - (avg - l.2)) :: ltail) htail
      · exact greedyPackLocal_exhausts avg ltail ((h.1, h.2 - (avg - l.2)) :: htail)
termination_by light.length + heavy.length

/-- PSA+ two-stage merge (`main.tex:124, 215–216`): embeds a residual alias table `T_rem` (on `M`
unpacked items enumerated by `f : Fin M ↪ Fin N`) into the unfilled rows of a greedily pre-packed
table `T_greedy`. -/
noncomputable def psaPlusMerge {N M : ℕ} (T_greedy : AliasTable N) (f : Fin M ↪ Fin N)
    (T_rem : AliasTable M) : AliasTable N := by
  classical
  exact
    { weight := fun x ↦
        if h : ∃ r : Fin M, f r = x then T_rem.weight (Classical.choose h) else T_greedy.weight x
      aliasIdx := fun x ↦
        if h : ∃ r : Fin M, f r = x then f (T_rem.aliasIdx (Classical.choose h))
        else T_greedy.aliasIdx x }

/-- Correctness of PSA+ two-stage construction (`main.tex:124, 215–216`): combining greedily packed
rows on `filled` with ANY valid alias table `T_rem` for the residual weights `wRem` (such as from
`voseConstruct`, `parallelPack`, or `chunkedPack`) yields a valid alias table for `w`. -/
theorem psaPlusMerge_valid {N M : ℕ} {w : Fin N → ℝ} {wRem : Fin M → ℝ}
    {T_greedy : AliasTable N} {filled : Finset (Fin N)} {f : Fin M ↪ Fin N} {T_rem : AliasTable M}
    (havg_eq : 0 < M → avgWeight wRem = avgWeight w)
    (hdisj : ∀ r : Fin M, f r ∉ filled)
    (hcover : ∀ x : Fin N, x ∈ filled ∨ ∃ r : Fin M, f r = x)
    (hgreedy_bounds : ∀ i ∈ filled, 0 ≤ T_greedy.weight i ∧ T_greedy.weight i ≤ avgWeight w)
    (hgreedy_cons : ∀ x : Fin N,
      (if x ∈ filled then T_greedy.weight x else 0) +
      (∑ k ∈ filled.filter (fun k ↦ T_greedy.aliasIdx k = x), (avgWeight w - T_greedy.weight k)) +
      (if h : ∃ r : Fin M, f r = x then wRem (Classical.choose h) else 0) = w x)
    (hrem : T_rem.IsValidFor wRem) :
    (psaPlusMerge T_greedy f T_rem).IsValidFor w := by
  classical
  let T := psaPlusMerge T_greedy f T_rem
  have hT_on_rem : ∀ r : Fin M,
      T.weight (f r) = T_rem.weight r ∧ T.aliasIdx (f r) = f (T_rem.aliasIdx r) := by
    intro r
    have h : ∃ r' : Fin M, f r' = f r := ⟨r, rfl⟩
    have heq : Classical.choose h = r := f.injective (Classical.choose_spec h)
    constructor <;> (dsimp only [T, psaPlusMerge]; rw [dite_eq_left h, heq])
  have hT_on_filled : ∀ i ∈ filled,
      T.weight i = T_greedy.weight i ∧ T.aliasIdx i = T_greedy.aliasIdx i := by
    intro i hi
    have hnot : ¬ ∃ r : Fin M, f r = i := by rintro ⟨r, rfl⟩; exact hdisj r hi
    constructor <;> (dsimp only [T, psaPlusMerge]; rw [dite_eq_right hnot])
  refine AliasTable.isValidFor_mk (fun i ↦ ?_) (fun j ↦ ?_)
  · rcases hcover i with hi | ⟨r, rfl⟩
    · rw [(hT_on_filled i hi).1]; exact hgreedy_bounds i hi
    · have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      rw [(hT_on_rem r).1, ← havg_eq hM]; exact hrem.weight_bounds r
  · have huniv : (Finset.univ : Finset (Fin N)) = filled ∪ Finset.univ.image f := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      exact hcover x
    have hdisj_sets : Disjoint filled (Finset.univ.image f) := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
      exact hdisj r hx
    have hsum_split :
        ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) =
        (∑ k ∈ filled.filter (fun k ↦ T_greedy.aliasIdx k = j),
          (avgWeight w - T_greedy.weight k)) +
        (∑ k ∈ (Finset.univ.image f).filter (fun k ↦ T.aliasIdx k = j),
          (avgWeight w - T.weight k)) := by
      rw [huniv, Finset.filter_union, Finset.sum_union
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_sets)]
      congr 1
      refine Finset.sum_congr ?_ fun k hk ↦ ?_
      · ext k
        simp only [Finset.mem_filter]
        refine and_congr_right fun hkf ↦ by rw [(hT_on_filled k hkf).2]
      · rw [(hT_on_filled k (Finset.mem_filter.mp hk).1).1]
    rw [hsum_split]
    have hc := hgreedy_cons j
    rcases hcover j with hj | ⟨r, rfl⟩
    · have hnot : ¬ ∃ r : Fin M, f r = j := by rintro ⟨r, rfl⟩; exact hdisj r hj
      have hrem_sum_zero :
          ∑ k ∈ (Finset.univ.image f).filter (fun k ↦ T.aliasIdx k = j),
            (avgWeight w - T.weight k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases Finset.mem_filter.mp hk with ⟨hmem, hal⟩
        rcases Finset.mem_image.mp hmem with ⟨r', _, rfl⟩
        rw [(hT_on_rem r').2] at hal
        exact absurd ⟨T_rem.aliasIdx r', hal⟩ hnot
      rw [(hT_on_filled j hj).1, hrem_sum_zero, add_zero]
      simp only [hj, ↓reduceIte, dite_eq_right hnot, add_zero] at hc
      exact hc
    · have hnot_f : f r ∉ filled := hdisj r
      have hex : ∃ r' : Fin M, f r' = f r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := f.injective (Classical.choose_spec hex)
      simp only [hnot_f, ↓reduceIte, zero_add, dite_eq_left hex, hch] at hc
      have hrem_sum :
          ∑ k ∈ (Finset.univ.image f).filter (fun k ↦ T.aliasIdx k = f r),
            (avgWeight w - T.weight k) =
          ∑ r' ∈ Finset.univ.filter (fun r' : Fin M ↦ T_rem.aliasIdx r' = r),
            (avgWeight wRem - T_rem.weight r') := by
        rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h ↦ f.injective h), Finset.sum_filter]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        simp only [(hT_on_rem r').2, (hT_on_rem r').1, f.injective.eq_iff, havg_eq hM]
      rw [(hT_on_rem r).1, hrem_sum]
      have hrem_r := hrem.mass_eq r
      linarith

/-! ### Non-degenerate joint-hypothesis witness for PSA+ and Algorithm 2 -/

/-- Non-degenerate 4-item witness `[1, 2, 4, 5]` (average `3`) demonstrating Algorithm 2
chunked packing with small shared-memory capacities `(capL = 1, capH = 2)` and PSA+ two-stage
greedy pre-packing of row `0` (`weight 1`, `alias 2`) leaving 3 residual items `[2, 2, 5]` with
preserved average `3`. -/
theorem chunkedPack_and_psaPlus_nonvacuity_witness :
    let w : Fin 4 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5
    let wRem : Fin 3 → ℝ := fun r ↦ match r with | 0 => 2 | 1 => 2 | 2 => 5
    ∃ (P : LightHeavyPartition w) (T_greedy : AliasTable 4) (f : Fin 3 ↪ Fin 4),
      (chunkedPack P 1 2 (by omega) (by omega) ⟨psaInitState P, 0, 0, 0, 0⟩ 4
        ⟨fun _ ↦ 0, id⟩).2.IsValidFor w ∧
      avgWeight wRem = avgWeight w ∧
      (psaPlusMerge T_greedy f (voseConstruct wRem)).IsValidFor w := by
  intro w wRem
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hwRem : ∀ r, 0 ≤ wRem r := by intro r; fin_cases r <;> norm_num [wRem]
  have hW : totalWeight w = 12 := by
    rw [totalWeight_eq_sum]; simp only [Fin.sum_univ_four, w]; norm_num
  have havg : avgWeight w = 3 := by rw [avgWeight_eq_div, hW]; norm_num
  have hWRem : totalWeight wRem = 9 := by
    rw [totalWeight_eq_sum]; simp only [Fin.sum_univ_three, wRem]; norm_num
  have havgRem : avgWeight wRem = 3 := by rw [avgWeight_eq_div, hWRem]; norm_num
  let P := LightHeavyPartition.ofWeights hw
  let T_greedy : AliasTable 4 := ⟨fun _ ↦ 1, fun _ ↦ 2⟩
  let f : Fin 3 ↪ Fin 4 := ⟨Fin.succ, Fin.succ_injective 3⟩
  have havg_eq : avgWeight wRem = avgWeight w := by rw [havgRem, havg]
  refine ⟨P, T_greedy, f,
    parallelChunkedPack_valid P 1 2 (by omega) (by omega) ⟨fun _ ↦ 0, id⟩, havg_eq, ?_⟩
  refine psaPlusMerge_valid (filled := {0}) (fun _ ↦ havg_eq) ?_ ?_ ?_ ?_
    (voseConstruct_valid hwRem)
  · intro r; simp [f]
  · intro x
    fin_cases x
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    rw [havg]
    norm_num [T_greedy]
  · intro x
    fin_cases x
    · dsimp only
      split_ifs with h1 h2 h3
      · exfalso; rcases h2 with ⟨r, hr⟩; exact Fin.succ_ne_zero r hr
      · rw [havg]; simp [T_greedy, w]
      · exfalso; exact h1 (by simp)
      · exfalso; exact h1 (by simp)
    · dsimp only
      split_ifs with h1 h2 h3
      · exfalso; simp at h1
      · exfalso; simp at h1
      · have hch : Classical.choose h3 = 0 := f.injective (Classical.choose_spec h3)
        rw [hch, havg]; simp [T_greedy, w, wRem]
      · exfalso; exact h3 ⟨0, rfl⟩
    · dsimp only
      split_ifs with h1 h2 h3
      · exfalso; simp at h1
      · exfalso; simp at h1
      · have hch : Classical.choose h3 = 1 := f.injective (Classical.choose_spec h3)
        rw [hch, havg]; simp [T_greedy, w, wRem]; norm_num
      · exfalso; exact h3 ⟨1, rfl⟩
    · dsimp only
      split_ifs with h1 h2 h3
      · exfalso; simp at h1
      · exfalso; simp at h1
      · have hch : Classical.choose h3 = 2 := f.injective (Classical.choose_spec h3)
        rw [hch, havg]; simp [T_greedy, w, wRem]
      · exfalso; exact h3 ⟨2, rfl⟩

end Papers.arxiv_2106_12270
