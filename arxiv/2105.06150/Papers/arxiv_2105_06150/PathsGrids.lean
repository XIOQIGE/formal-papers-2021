module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2105_06150.Algorithm
import Mathlib.Tactic.FinCases

/-!
# Exact Clearing Formulas on Paths and Grids (Sections 4.1 & 4.3)

This module proves the exact analytical clearing formulas for path graphs `P_N` (Section 4.1,
``, `main.tex:966–977`) and `M × N` grid graphs `P_M □ P_N` (Section 4.3, Table 4,
`main.tex:1034–1091`), under both sequential and concurrent searcher/target dynamics
(footnote `main.tex:882–887`).

## Main definitions

- `Papers.arxiv_2105_06150.pathSweepSchedule`: the optimal left-to-right sweeping schedule on
  `pathGraph N` with visibility range `L`.
- `Papers.arxiv_2105_06150.gridGraph`: the `M × N` grid graph `pathGraph M □ pathGraph N`.

## Main results

- `Papers.arxiv_2105_06150.pathGraph_edist`: exact graph distance `edist x y = |x - y|` on
  `SimpleGraph.pathGraph N`.
- `Papers.arxiv_2105_06150.pathGraph_minClearingMoves`: for all `N ≥ 1` and `L : ℕ`,
  `minClearingMoves (pathGraph N) (distanceVisibility (pathGraph N) L) 1 = N - (2 * L + 1)`
  (matching `T_min = max(N - (2L + 1), 0)` in `main.tex:975`).
- `Papers.arxiv_2105_06150.pathGraph_minConcurrentClearingMoves`: the same exact formula holds
  under concurrent moves for all `N ≥ 1` and `L ≥ 1`.
- `Papers.arxiv_2105_06150.pathGraph_lvgsAlgorithm_cost`: the LVGS algorithm returns an optimal
  schedule of movement length `N - (2 * L + 1)` on every `P_N` (`N ≥ 1`).
- `Papers.arxiv_2105_06150.gridGraph_edist`: exact Manhattan distance on `gridGraph M N`.
- `Papers.arxiv_2105_06150.gridGraph_minClearingMoves_zero`: `0`-move clearing whenever
  `M / 2 + N / 2 ≤ L` (covering all `0` entries in Table 4).
- `Papers.arxiv_2105_06150.gridGraph_two_two_L1_sequential` and
  `gridGraph_two_two_L1_concurrent_not_clearable`: on the `2 × 2` grid with `L = 1`, sequential
  dynamics clear in `1` move, whereas concurrent dynamics are unclearable (`∞`, matching Table 4,
  `main.tex:1049`).
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph

/-! ### Section 4.1: Exact Graph Distance and Clearing Formula on Paths (``) -/

private theorem natDist_triangle (a b c : ℕ) :
    Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  simp only [Nat.dist]
  omega

private theorem pathGraph_walk_length_ge_dist {N : ℕ} {x y : Fin N}
    (p : (pathGraph N).Walk x y) : Nat.dist x.val y.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [pathGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    have hab : Nat.dist a.val b.val ≤ 1 := by
      rcases hadj with h | h <;> simp [Nat.dist] <;> omega
    have htri := natDist_triangle a.val b.val c.val
    omega

private theorem pathGraph_exists_walk_of_le {N : ℕ} :
    ∀ (d : ℕ) (x y : Fin N), x.val + d = y.val →
      ∃ p : (pathGraph N).Walk x y, p.length = d
  | 0, x, y, h => by
    have hxy : x = y := Fin.ext (by omega)
    subst hxy
    exact ⟨.nil, rfl⟩
  | d + 1, x, y, h => by
    let x' : Fin N := ⟨x.val + 1, by omega⟩
    have hadj : (pathGraph N).Adj x x' := by
      rw [pathGraph_adj]
      left
      rfl
    obtain ⟨q, hq⟩ := pathGraph_exists_walk_of_le d x' y (by dsimp [x']; omega)
    exact ⟨.cons hadj q, by simp [hq]⟩

/-- Exact graph distance on `SimpleGraph.pathGraph N`: `edist x y = Nat.dist x y`. -/
theorem pathGraph_edist {N : ℕ} (x y : Fin N) :
    (pathGraph N).edist x y = (Nat.dist x.val y.val : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_cases hxy : x.val ≤ y.val
    · obtain ⟨p, hp⟩ := pathGraph_exists_walk_of_le (y.val - x.val) x y (by omega)
      have hdist : Nat.dist x.val y.val = y.val - x.val := by simp [Nat.dist]; omega
      rw [hdist, ← hp]
      exact (pathGraph N).edist_le p
    · obtain ⟨p, hp⟩ := pathGraph_exists_walk_of_le (x.val - y.val) y x (by omega)
      have hdist : Nat.dist x.val y.val = x.val - y.val := by simp [Nat.dist]; omega
      rw [hdist, ← hp, SimpleGraph.edist_comm]
      exact (pathGraph N).edist_le p
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.2 (pathGraph_walk_length_ge_dist p)

theorem pathGraph_distanceVisibility_eq_true_iff {N L : ℕ} (x y : Fin N) :
    distanceVisibility (pathGraph N) L x y = true ↔ Nat.dist x.val y.val ≤ L := by
  rw [distanceVisibility_apply_eq_true_iff, pathGraph_edist]
  exact Nat.cast_le

private theorem pathGraph_step_dist_le_one {N : ℕ} {x y : Fin N}
    (h : y = x ∨ (pathGraph N).Adj x y) : Nat.dist x.val y.val ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · rw [pathGraph_adj] at hadj
    rcases hadj with h1 | h2 <;> simp [Nat.dist] <;> omega

private theorem pathGraph_legalSchedule_dist_le_index {N : ℕ} {u : List (ControlVec (Fin N) 1)}
    (hleg : IsLegalSchedule (pathGraph N) u) :
    ∀ {i j : ℕ} (hi : i < u.length) (hj : j < u.length),
      Nat.dist (u[i] 0).val (u[j] 0).val ≤ Nat.dist i j := by
  have hle : ∀ {i j : ℕ} (hi : i < u.length) (hj : j < u.length), i ≤ j →
      Nat.dist (u[i] 0).val (u[j] 0).val ≤ j - i := by
    intro i j hi hj hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hid : i + d < u.length := by omega
      have hih := ih hid (by omega)
      have hchain := (isLegalSchedule_iff (pathGraph N) u).1 hleg
      have hrel := List.isChain_iff_getElem.1 hchain (i + d) (by omega)
      have hstep := pathGraph_step_dist_le_one (hrel 0)
      have htri := natDist_triangle (u[i] 0).val (u[i + d] 0).val (u[i + d + 1] 0).val
      have hget : u[i + (d + 1)] = u[i + d + 1] := rfl
      rw [hget]
      omega
  intro i j hi hj
  by_cases hij : i ≤ j
  · have h := hle hi hj hij
    have hd : Nat.dist i j = j - i := by simp [Nat.dist]; omega
    omega
  · have h := hle hj hi (by omega)
    have hd : Nat.dist i j = i - j := by simp [Nat.dist]; omega
    rw [Nat.dist_comm] at h
    omega

private theorem pathGraph_length_lb {N L : ℕ} (hN : 1 ≤ N) {u : List (ControlVec (Fin N) 1)}
    (hleg : IsLegalSchedule (pathGraph N) u)
    (hvis0 : ∃ w ∈ u, (⟨0, hN⟩ : Fin N) ∈ visibleSet (distanceVisibility (pathGraph N) L) w)
    (hvisLast : ∃ w ∈ u, (⟨N - 1, by omega⟩ : Fin N) ∈
      visibleSet (distanceVisibility (pathGraph N) L) w) :
    N - (2 * L + 1) + 1 ≤ u.length := by
  obtain ⟨w₀, hw₀_mem, hw₀_vis⟩ := hvis0
  obtain ⟨w₁, hw₁_mem, hw₁_vis⟩ := hvisLast
  rw [mem_visibleSet_iff] at hw₀_vis hw₁_vis
  obtain ⟨k₀, hw₀_vis⟩ := hw₀_vis
  obtain ⟨k₁, hw₁_vis⟩ := hw₁_vis
  have hk₀ : k₀ = 0 := Subsingleton.elim k₀ 0
  have hk₁ : k₁ = 0 := Subsingleton.elim k₁ 0
  subst hk₀; subst hk₁
  rw [pathGraph_distanceVisibility_eq_true_iff] at hw₀_vis hw₁_vis
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw₀_mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw₁_mem
  have hdist := pathGraph_legalSchedule_dist_le_index hleg hi hj
  have h1 : (u[i] 0).val ≤ L := by
    simpa [Nat.dist] using hw₀_vis
  have h2 : N - 1 - (u[j] 0).val ≤ L := by
    simp only [Nat.dist] at hw₁_vis
    omega
  have hij : Nat.dist i j + 1 ≤ u.length := by
    simp [Nat.dist]
    omega
  have hpos : (u[j] 0).val - (u[i] 0).val ≤ Nat.dist (u[i] 0).val (u[j] 0).val := by
    simp [Nat.dist]
  omega

/-- Left-to-right sweeping schedule on `P_N` with visibility range `L` when `2 * L + 1 < N`:
places the searcher at vertex `L` and sweeps step-by-step to `N - 1 - L`. -/
def pathSweepSchedule (N L : ℕ) (h : 2 * L + 1 < N) : List (ControlVec (Fin N) 1) :=
  (List.range (N - (2 * L + 1) + 1)).map fun k ↦
    fun _ ↦ ⟨min (L + k) (N - 1), by omega⟩

private theorem pathGraph_walk_intermediate {N : ℕ} {S : Set (Fin N)}
    {a b : ↥S} (p : ((pathGraph N).induce S).Walk a b) (m : Fin N)
    (hlo : a.1.val ≤ m.val) (hhi : m.val ≤ b.1.val) : m ∈ S := by
  induction p with
  | @nil v =>
    have hmeq : m = v.1 := Fin.ext (by omega)
    exact hmeq ▸ v.2
  | @cons x y z hadj q ih =>
    have hadj' : (pathGraph N).Adj x.1 y.1 := hadj
    rw [pathGraph_adj] at hadj'
    by_cases hm : m.val = x.1.val
    · have hmeq : m = x.1 := Fin.ext hm
      exact hmeq ▸ x.2
    · apply ih
      · rcases hadj' with h1 | h2 <;> omega
      · exact hhi

private theorem pathSweep_step_invariant {N L : ℕ} (h : 2 * L + 1 < N)
    (k : ℕ) (hk : k ≤ N - (2 * L + 1)) (d : ContaminationVec (Fin N))
    (hd : ∀ y : Fin N, d y = true → 2 * L + k ≤ y.val) :
    let u : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + k, by omega⟩
    ∀ y : Fin N, evolveDirtyInf (pathGraph N) (distanceVisibility (pathGraph N) L) d u y = true →
      2 * L + k + 1 ≤ y.val := by
  intro u y hy
  rw [evolveDirtyInf_eq_true_iff] at hy
  obtain ⟨hyc, x, hxc, hdx, hreach⟩ := hy
  have hxv : 2 * L + k ≤ x.val := hd x hdx
  have hy_notvis : L < Nat.dist (L + k) y.val := by
    rw [mem_compl_visibleSet_iff] at hyc
    have hfalse := hyc 0
    rw [distanceVisibility_apply_eq_false_iff, pathGraph_edist] at hfalse
    exact Nat.cast_lt.1 hfalse
  by_contra hlt
  push Not at hlt
  have hylt : y.val < k := by
    simp [Nat.dist] at hy_notvis
    omega
  obtain ⟨p⟩ := hreach.symm
  have hmid : (⟨L + k, by omega⟩ : Fin N) ∈
      (visibleSet (distanceVisibility (pathGraph N) L) u)ᶜ :=
    pathGraph_walk_intermediate p ⟨L + k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  rw [mem_compl_visibleSet_iff] at hmid
  have hself := hmid 0
  have htrue : distanceVisibility (pathGraph N) L (u 0) (u 0) = true :=
    distanceVisibility_self _ _ _
  simp [u, htrue] at hself

private theorem pathSweep_concurrent_step_invariant {N L : ℕ} (hL : 1 ≤ L) (h : 2 * L + 1 < N)
    (k : ℕ) (hk : k + 1 ≤ N - (2 * L + 1)) (d : ContaminationVec (Fin N))
    (hd : ∀ y : Fin N, d y = true → 2 * L + k + 1 ≤ y.val) :
    let x : PositionVec (Fin N) 1 := fun _ ↦ ⟨L + k, by omega⟩
    let u : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + (k + 1), by omega⟩
    ∀ y : Fin N, evolveDirtyConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L)
        (some x) d u y = true →
      2 * L + (k + 1) + 1 ≤ y.val := by
  intro x u y hy
  rw [evolveDirtyConcurrent_some_eq_true_iff] at hy
  obtain ⟨hyc, hyic, w, hwic, hdw, hreach⟩ := hy
  have hwv : 2 * L + k + 1 ≤ w.val := hd w hdw
  have hy_notvis : L < Nat.dist (L + (k + 1)) y.val := by
    rw [mem_compl_visibleSet_iff] at hyc
    have hfalse := hyc 0
    rw [distanceVisibility_apply_eq_false_iff, pathGraph_edist] at hfalse
    exact Nat.cast_lt.1 hfalse
  by_contra hlt
  push Not at hlt
  have hylt : y.val < k + 1 := by
    simp [Nat.dist] at hy_notvis
    omega
  obtain ⟨p⟩ := hreach.symm
  have hmid : (⟨L + k, by omega⟩ : Fin N) ∈
      (visibleSet (distanceVisibility (pathGraph N) L) x ∩
        visibleSet (distanceVisibility (pathGraph N) L) u)ᶜ :=
    pathGraph_walk_intermediate p ⟨L + k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  apply hmid
  constructor
  · rw [mem_visibleSet_iff]
    exact ⟨0, distanceVisibility_self _ _ _⟩
  · rw [mem_visibleSet_iff]
    refine ⟨0, (pathGraph_distanceVisibility_eq_true_iff _ _).2 ?_⟩
    dsimp [u]
    simp [Nat.dist]
    omega

private theorem pathSweep_prefix_legal {N L : ℕ} (h : 2 * L + 1 < N)
    (m : ℕ) (hm : m ≤ N - (2 * L + 1)) :
    IsLegalSchedule (pathGraph N)
      ((List.range (m + 1)).map fun k ↦
        (fun _ : Fin 1 ↦ (⟨min (L + k) (N - 1), by omega⟩ : Fin N))) := by
  rw [isLegalSchedule_iff, List.isChain_iff_getElem]
  intro i hi k
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  right
  rw [pathGraph_adj]
  left
  dsimp only
  omega

private theorem pathSweep_prefix_run_seq {N L : ℕ} (h : 2 * L + 1 < N) :
    ∀ (m : ℕ) (hm : m ≤ N - (2 * L + 1)),
      let pref : List (ControlVec (Fin N) 1) :=
        (List.range (m + 1)).map fun k ↦ fun _ ↦ ⟨min (L + k) (N - 1), by omega⟩
      ∃ d, runScheduleInf (pathGraph N) (distanceVisibility (pathGraph N) L) .init pref =
          .placed (fun _ ↦ ⟨L + m, by omega⟩) d ∧
        ∀ y : Fin N, d y = true → 2 * L + m + 1 ≤ y.val := by
  intro m hm
  induction m with
  | zero =>
    dsimp only
    let u₀ : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + 0, by omega⟩
    refine ⟨evolveDirtyInf (pathGraph N) (distanceVisibility (pathGraph N) L)
        (allDirty (Fin N)) u₀, ?_, ?_⟩
    · have hu₀ : (fun _ : Fin 1 ↦ (⟨min (L + 0) (N - 1), by omega⟩ : Fin N)) = u₀ := by
        funext _; exact Fin.ext (by dsimp [u₀]; omega)
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq, SearchState.dirtyVec_init, hu₀]
      rfl
    · intro y hy
      rw [evolveDirtyInf_eq_true_iff] at hy
      obtain ⟨hyc, _, _, _, _⟩ := hy
      rw [mem_compl_visibleSet_iff] at hyc
      have hfalse := hyc 0
      rw [distanceVisibility_apply_eq_false_iff, pathGraph_edist] at hfalse
      have hlt : L < Nat.dist (L + 0) y.val := Nat.cast_lt.1 hfalse
      simp [Nat.dist] at hlt
      omega
  | succ m ih =>
    obtain ⟨d, hrun, hinv⟩ := ih (by omega)
    let u : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + (m + 1), by omega⟩
    have hu_eq : (fun _ : Fin 1 ↦ (⟨min (L + (m + 1)) (N - 1), by omega⟩ : Fin N)) = u := by
      funext _; exact Fin.ext (by dsimp [u]; omega)
    refine ⟨evolveDirtyInf (pathGraph N) (distanceVisibility (pathGraph N) L) d u, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.map_singleton, runScheduleInf_append, hrun,
        runScheduleInf_cons, runScheduleInf_nil, hu_eq, evolveStateInf_eq,
        SearchState.dirtyVec_placed]
    · exact pathSweep_step_invariant h (m + 1) hm d hinv

private theorem pathSweep_prefix_run_conc {N L : ℕ} (hL : 1 ≤ L) (h : 2 * L + 1 < N) :
    ∀ (m : ℕ) (hm : m ≤ N - (2 * L + 1)),
      let pref : List (ControlVec (Fin N) 1) :=
        (List.range (m + 1)).map fun k ↦ fun _ ↦ ⟨min (L + k) (N - 1), by omega⟩
      ∃ d, runScheduleConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L) .init pref =
          .placed (fun _ ↦ ⟨L + m, by omega⟩) d ∧
        ∀ y : Fin N, d y = true → 2 * L + m + 1 ≤ y.val := by
  intro m hm
  induction m with
  | zero =>
    dsimp only
    let u₀ : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + 0, by omega⟩
    refine ⟨evolveDirtyInf (pathGraph N) (distanceVisibility (pathGraph N) L)
        (allDirty (Fin N)) u₀, ?_, ?_⟩
    · have hu₀ : (fun _ : Fin 1 ↦ (⟨min (L + 0) (N - 1), by omega⟩ : Fin N)) = u₀ := by
        funext _; exact Fin.ext (by dsimp [u₀]; omega)
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        runScheduleConcurrent_cons, runScheduleConcurrent_nil, evolveStateConcurrent_eq,
        SearchState.extPos_init, SearchState.dirtyVec_init, evolveDirtyConcurrent_none, hu₀]
      rfl
    · intro y hy
      rw [evolveDirtyInf_eq_true_iff] at hy
      obtain ⟨hyc, _, _, _, _⟩ := hy
      rw [mem_compl_visibleSet_iff] at hyc
      have hfalse := hyc 0
      rw [distanceVisibility_apply_eq_false_iff, pathGraph_edist] at hfalse
      have hlt : L < Nat.dist (L + 0) y.val := Nat.cast_lt.1 hfalse
      simp [Nat.dist] at hlt
      omega
  | succ m ih =>
    obtain ⟨d, hrun, hinv⟩ := ih (by omega)
    let x : PositionVec (Fin N) 1 := fun _ ↦ ⟨L + m, by omega⟩
    let u : ControlVec (Fin N) 1 := fun _ ↦ ⟨L + (m + 1), by omega⟩
    have hu_eq : (fun _ : Fin 1 ↦ (⟨min (L + (m + 1)) (N - 1), by omega⟩ : Fin N)) = u := by
      funext _; exact Fin.ext (by dsimp [u]; omega)
    have hconc_append : ∀ (z : SearchState (Fin N) 1) (u₁ u₂ : List (ControlVec (Fin N) 1)),
        runScheduleConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L) z (u₁ ++ u₂) =
          runScheduleConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L)
            (runScheduleConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L) z u₁) u₂ := by
      intro z u₁ u₂
      induction u₁ generalizing z with
      | nil => simp
      | cons a as iha => simp [iha]
    refine ⟨evolveDirtyConcurrent (pathGraph N) (distanceVisibility (pathGraph N) L)
        (some x) d u, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.map_singleton, hconc_append, hrun,
        runScheduleConcurrent_cons, runScheduleConcurrent_nil, hu_eq, evolveStateConcurrent_eq,
        SearchState.extPos_placed, SearchState.dirtyVec_placed]
    · exact pathSweep_concurrent_step_invariant hL h m hm d hinv

/-- **Section 4.1 Path Formula (``, `main.tex:966–977`)**:
For every path graph `P_N` (`N ≥ 1`) and distance visibility range `L : ℕ`, a single searcher can
clear `P_N`, and the minimum number of movement steps is `T_min = max(N - (2L + 1), 0)`
(represented in `ℕ` as `N - (2 * L + 1)`). -/
theorem pathGraph_minClearingMoves {N L : ℕ} (hN : 1 ≤ N) :
    minClearingMoves (pathGraph N) (distanceVisibility (pathGraph N) L) 1 =
      ((N - (2 * L + 1) : ℕ) : ℕ∞) := by
  rw [minClearingMoves_eq_coe_iff]
  refine ⟨?_, fun u hu ↦ pathGraph_length_lb hN ((isClearingSchedule_iff _ _ u).1 hu).1
      (exists_visible_of_isClearingSchedule hu ⟨0, hN⟩)
      (exists_visible_of_isClearingSchedule hu ⟨N - 1, by omega⟩)⟩
  by_cases h : 2 * L + 1 < N
  · refine ⟨pathSweepSchedule N L h, ?_, by simp [pathSweepSchedule]⟩
    rw [isClearingSchedule_iff]
    refine ⟨pathSweep_prefix_legal h (N - (2 * L + 1)) le_rfl, ?_⟩
    obtain ⟨d, hrun, hinv⟩ := pathSweep_prefix_run_seq h (N - (2 * L + 1)) le_rfl
    rw [pathSweepSchedule, hrun, SearchState.isClear_placed_iff]
    intro y
    cases hy : d y with
    | false => rfl
    | true =>
      have hge := hinv y hy
      omega
  · let u₀ : ControlVec (Fin N) 1 := fun _ ↦ ⟨min L (N - 1), by omega⟩
    have hzero : N - (2 * L + 1) = 0 := by omega
    refine ⟨[u₀], ?_, by simp [hzero]⟩
    rw [isClearingSchedule_iff]
    refine ⟨isLegalSchedule_singleton (pathGraph N) u₀, ?_⟩
    rw [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq, SearchState.isClear_placed_iff]
    intro y
    apply evolveDirtyInf_eq_false_of_mem_visibleSet
    rw [mem_visibleSet_iff]
    refine ⟨0, (pathGraph_distanceVisibility_eq_true_iff _ _).2 ?_⟩
    dsimp [u₀]
    simp [Nat.dist]
    omega

/-- **Section 4.1 Path Formula under Concurrent Moves (`L ≥ 1`)**:
When `L ≥ 1`, concurrent searcher/target dynamics yield the same exact minimum clearing move count
`T_min = max(N - (2L + 1), 0)` on `P_N` (`N ≥ 1`). -/
theorem pathGraph_minConcurrentClearingMoves {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    minConcurrentClearingMoves (pathGraph N) (distanceVisibility (pathGraph N) L) 1 =
      ((N - (2 * L + 1) : ℕ) : ℕ∞) := by
  rw [minConcurrentClearingMoves_eq_coe_iff]
  refine ⟨?_, fun u hu ↦ pathGraph_length_lb hN ((isConcurrentClearingSchedule_iff _ _ u).1 hu).1
      (exists_visible_of_isConcurrentClearingSchedule hu ⟨0, hN⟩)
      (exists_visible_of_isConcurrentClearingSchedule hu ⟨N - 1, by omega⟩)⟩
  by_cases h : 2 * L + 1 < N
  · refine ⟨pathSweepSchedule N L h, ?_, by simp [pathSweepSchedule]⟩
    rw [isConcurrentClearingSchedule_iff]
    refine ⟨pathSweep_prefix_legal h (N - (2 * L + 1)) le_rfl, ?_⟩
    obtain ⟨d, hrun, hinv⟩ := pathSweep_prefix_run_conc hL h (N - (2 * L + 1)) le_rfl
    rw [pathSweepSchedule, hrun, SearchState.isClear_placed_iff]
    intro y
    cases hy : d y with
    | false => rfl
    | true =>
      have hge := hinv y hy
      omega
  · let u₀ : ControlVec (Fin N) 1 := fun _ ↦ ⟨min L (N - 1), by omega⟩
    have hzero : N - (2 * L + 1) = 0 := by omega
    refine ⟨[u₀], ?_, by simp [hzero]⟩
    rw [isConcurrentClearingSchedule_iff]
    refine ⟨isLegalSchedule_singleton (pathGraph N) u₀, ?_⟩
    rw [runScheduleConcurrent_cons, runScheduleConcurrent_nil, evolveStateConcurrent_eq,
      SearchState.extPos_init, evolveDirtyConcurrent_none, SearchState.isClear_placed_iff]
    intro y
    apply evolveDirtyInf_eq_false_of_mem_visibleSet
    rw [mem_visibleSet_iff]
    refine ⟨0, (pathGraph_distanceVisibility_eq_true_iff _ _).2 ?_⟩
    dsimp [u₀]
    simp [Nat.dist]
    omega

/-- The LVGS Algorithm returns an optimal clearing schedule of movement length `N - (2 * L + 1)`
(and total length `N - (2 * L + 1) + 1`) on every path `P_N` (`N ≥ 1`). -/
theorem pathGraph_lvgsAlgorithm_cost {N L : ℕ} (hN : 1 ≤ N) :
    ∃ sched : List (ControlVec (Fin N) 1),
      lvgsAlgorithm (pathGraph N) (distanceVisibility (pathGraph N) L) 1 =
        some (N - (2 * L + 1) + 1, sched) ∧
      IsClearingSchedule (pathGraph N) (distanceVisibility (pathGraph N) L) sched := by
  have hcl : IsClearable (pathGraph N) (distanceVisibility (pathGraph N) L) 1 := by
    rw [← minClearingMoves_ne_top_iff, pathGraph_minClearingMoves hN]
    exact ENat.natCast_ne_top _
  have hsome := (lvgsAlgorithm_isSome_iff (pathGraph N)
    (distanceVisibility (pathGraph N) L) 1).2 hcl
  obtain ⟨⟨cost, sched⟩, halg⟩ := Option.isSome_iff_exists.1 hsome
  have hsound := lvgsAlgorithm_sound _ _ _ halg
  have hopt := lvgsAlgorithm_optimal _ _ _ halg
  have hmoves := hopt.2.1
  rw [pathGraph_minClearingMoves hN] at hmoves
  have hpos := hsound.2.2 ▸ length_pos_of_isClearingSchedule hsound.1
  have hce : cost - 1 = N - (2 * L + 1) := Nat.cast_injective hmoves.symm
  have hcost : cost = N - (2 * L + 1) + 1 := by omega
  subst hcost
  exact ⟨sched, halg, hsound.1⟩

/-! ### Section 4.3: `M × N` Grids (`P_M □ P_N`) and Table 4 (`main.tex:1034–1091`) -/

/-- The `M × N` grid graph `P_M □ P_N`, built from Mathlib's `SimpleGraph.boxProd`. -/
abbrev gridGraph (M N : ℕ) : SimpleGraph (Fin M × Fin N) :=
  pathGraph M □ pathGraph N

private theorem gridGraph_walk_length_ge_manhattan {M N : ℕ} {a b : Fin M × Fin N}
    (p : (gridGraph M N).Walk a b) :
    Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have hstep : Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val ≤ 1 := by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, Nat.dist_self, add_zero]
        exact pathGraph_step_dist_le_one (Or.inr h1)
      · rw [h2, Nat.dist_self, zero_add]
        exact pathGraph_step_dist_le_one (Or.inr h1)
    have htri1 := natDist_triangle u.1.val v.1.val w.1.val
    have htri2 := natDist_triangle u.2.val v.2.val w.2.val
    omega

/-- Exact Manhattan distance on the `M × N` grid graph `gridGraph M N`. -/
theorem gridGraph_edist {M N : ℕ} (a b : Fin M × Fin N) :
    (gridGraph M N).edist a b =
      ((Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hr1 : (pathGraph M).Reachable a.1 b.1 :=
      (pathGraph M).reachable_of_edist_ne_top (by rw [pathGraph_edist]; exact ENat.natCast_ne_top _)
    have hr2 : (pathGraph N).Reachable a.2 b.2 :=
      (pathGraph N).reachable_of_edist_ne_top (by rw [pathGraph_edist]; exact ENat.natCast_ne_top _)
    obtain ⟨p₁, hp₁⟩ := hr1.exists_walk_length_eq_edist
    obtain ⟨p₂, hp₂⟩ := hr2.exists_walk_length_eq_edist
    rw [pathGraph_edist] at hp₁ hp₂
    have hlen₁ : p₁.length = Nat.dist a.1.val b.1.val := Nat.cast_injective hp₁
    have hlen₂ : p₂.length = Nat.dist a.2.val b.2.val := Nat.cast_injective hp₂
    let f₁ : pathGraph M →g gridGraph M N := ⟨fun x ↦ (x, a.2), fun h ↦ Or.inl ⟨h, rfl⟩⟩
    let f₂ : pathGraph N →g gridGraph M N := ⟨fun y ↦ (b.1, y), fun h ↦ Or.inr ⟨h, rfl⟩⟩
    let w₁ : (gridGraph M N).Walk (a.1, a.2) (b.1, a.2) := p₁.map f₁
    let w₂ : (gridGraph M N).Walk (b.1, a.2) (b.1, b.2) := p₂.map f₂
    have hle := (gridGraph M N).edist_le (w₁.append w₂)
    simpa [w₁, w₂, hlen₁, hlen₂] using hle
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.2 (gridGraph_walk_length_ge_manhattan p)

/-- **Table 4 Zero-Move Clearing Theorem (`main.tex:1049–1064`)**:
Whenever `M ≥ 1`, `N ≥ 1`, and `M / 2 + N / 2 ≤ L`, placing a single searcher at the center vertex
`(M / 2, N / 2)` clears `gridGraph M N` immediately in `0` moves (under both sequential and
concurrent dynamics). -/
theorem gridGraph_minClearingMoves_zero {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hL : M / 2 + N / 2 ≤ L) :
    minClearingMoves (gridGraph M N) (distanceVisibility (gridGraph M N) L) 1 = 0 ∧
      minConcurrentClearingMoves (gridGraph M N) (distanceVisibility (gridGraph M N) L) 1 = 0 := by
  let center : Fin M × Fin N := (⟨M / 2, by omega⟩, ⟨N / 2, by omega⟩)
  let u₀ : ControlVec (Fin M × Fin N) 1 := fun _ ↦ center
  have hvis_all : ∀ y : Fin M × Fin N,
      y ∈ visibleSet (distanceVisibility (gridGraph M N) L) u₀ := by
    intro y
    rw [mem_visibleSet_iff]
    refine ⟨0, (distanceVisibility_apply_eq_true_iff _ _ _ _).2 ?_⟩
    rw [gridGraph_edist]
    refine Nat.cast_le.2 ?_
    dsimp [u₀, center]
    simp [Nat.dist]
    omega
  have hclear_inf : (runScheduleInf (gridGraph M N)
      (distanceVisibility (gridGraph M N) L) .init [u₀]).IsClear := by
    rw [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq, SearchState.isClear_placed_iff]
    intro y
    exact evolveDirtyInf_eq_false_of_mem_visibleSet _ _ _ _ (hvis_all y)
  have hclear_conc : (runScheduleConcurrent (gridGraph M N)
      (distanceVisibility (gridGraph M N) L) .init [u₀]).IsClear := by
    rw [runScheduleConcurrent_cons, runScheduleConcurrent_nil, evolveStateConcurrent_eq,
      SearchState.extPos_init, evolveDirtyConcurrent_none, SearchState.isClear_placed_iff]
    intro y
    exact evolveDirtyInf_eq_false_of_mem_visibleSet _ _ _ _ (hvis_all y)
  constructor
  · change minClearingMoves (gridGraph M N)
      (distanceVisibility (gridGraph M N) L) 1 = ((0 : ℕ) : ℕ∞)
    rw [minClearingMoves_eq_coe_iff]
    exact ⟨⟨[u₀], (isClearingSchedule_iff _ _ _).2 ⟨isLegalSchedule_singleton _ u₀, hclear_inf⟩,
      rfl⟩, fun u hu ↦ length_pos_of_isClearingSchedule hu⟩
  · change minConcurrentClearingMoves (gridGraph M N)
      (distanceVisibility (gridGraph M N) L) 1 = ((0 : ℕ) : ℕ∞)
    rw [minConcurrentClearingMoves_eq_coe_iff]
    exact ⟨⟨[u₀], (isConcurrentClearingSchedule_iff _ _ _).2
      ⟨isLegalSchedule_singleton _ u₀, hclear_conc⟩, rfl⟩,
      fun u hu ↦ length_pos_of_isConcurrentClearingSchedule hu⟩

private def oppCorner (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (⟨1 - p.1.val, by omega⟩, ⟨1 - p.2.val, by omega⟩)

private theorem grid22_dist_oppCorner (p : Fin 2 × Fin 2) :
    (gridGraph 2 2).edist p (oppCorner p) = 2 := by
  rw [gridGraph_edist]
  rcases p with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

private theorem grid22_adj_oppCorner {p q : Fin 2 × Fin 2} (h : (gridGraph 2 2).Adj p q) :
    (gridGraph 2 2).Adj (oppCorner p) (oppCorner q) := by
  rcases p with ⟨r₁, c₁⟩
  rcases q with ⟨r₂, c₂⟩
  fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
    simp_all [gridGraph, oppCorner, pathGraph_adj]

/-- **Sequential Clearing of the `2 × 2` Grid with `L = 1` (`main.tex:882–884`)**:
Under sequential moves (first searcher moves, then target moves), `gridGraph 2 2` with `L = 1`
is cleared in `1` move (`(0, 0) → (1, 0)`), and no `0`-move clearing schedule exists. -/
theorem gridGraph_two_two_L1_sequential :
    minClearingMoves (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1) 1 = 1 := by
  change minClearingMoves (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1) 1 = ((1 : ℕ) : ℕ∞)
  rw [minClearingMoves_eq_coe_iff]
  let u₀ : ControlVec (Fin 2 × Fin 2) 1 := fun _ ↦ (0, 0)
  let u₁ : ControlVec (Fin 2 × Fin 2) 1 := fun _ ↦ (1, 0)
  constructor
  · refine ⟨[u₀, u₁], ?_, rfl⟩
    rw [isClearingSchedule_iff]
    constructor
    · rw [isLegalSchedule_cons_cons_iff]
      refine ⟨fun _ ↦ Or.inr (Or.inl ⟨by rw [pathGraph_adj]; left; rfl, rfl⟩),
        isLegalSchedule_singleton _ _⟩
    · rw [runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_nil,
        evolveStateInf_eq, evolveStateInf_eq, SearchState.dirtyVec_init,
        SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
      intro y
      cases h : evolveDirtyInf (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1)
          (evolveDirtyInf (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1)
            (allDirty (Fin 2 × Fin 2)) u₀) u₁ y with
      | false => rfl
      | true =>
        exfalso
        rw [evolveDirtyInf_eq_true_iff] at h
        obtain ⟨_, x, hxc, hdx, _⟩ := h
        rw [evolveDirtyInf_eq_true_iff] at hdx
        obtain ⟨hxc0, _, _, _, _⟩ := hdx
        rw [mem_compl_visibleSet_iff] at hxc hxc0
        have h0 := hxc0 0
        have h1 := hxc 0
        rw [distanceVisibility_apply_eq_false_iff, gridGraph_edist] at h0 h1
        rcases x with ⟨r, c⟩
        fin_cases r <;> fin_cases c <;>
          simp [u₀, u₁, Nat.dist] at h0 h1
  · intro u hu
    have hpos := length_pos_of_isClearingSchedule hu
    by_contra hlt
    have hlen : u.length = 1 := by omega
    cases u with
    | nil => simp at hlen
    | cons a l =>
      cases l with
      | cons _ _ => simp at hlen
      | nil =>
        have hvis := exists_visible_of_isClearingSchedule hu (oppCorner (a 0))
        obtain ⟨w, hw, hwk⟩ := hvis
        simp only [List.mem_singleton] at hw
        subst hw
        rw [mem_visibleSet_iff] at hwk
        obtain ⟨k, hwk⟩ := hwk
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [distanceVisibility_apply_eq_true_iff, grid22_dist_oppCorner] at hwk
        exact absurd (Nat.cast_le.1 hwk) (by decide)

/-- **Concurrent Unclearability of the `2 × 2` Grid with `L = 1`
(Table 4, `main.tex:885–887, 1049`)**:
Under concurrent searcher/target moves, the opposite corner `oppCorner (x 0)` remains permanently
dirty along every legal schedule, so `gridGraph 2 2` with `L = 1` cannot be cleared (`∞`). -/
theorem gridGraph_two_two_L1_concurrent_not_clearable :
    ¬ IsConcurrentClearable (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1) 1 ∧
      minConcurrentClearingMoves (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1) 1 = ⊤ := by
  have hinv : ∀ (u : List (ControlVec (Fin 2 × Fin 2) 1)),
      IsLegalSchedule (gridGraph 2 2) u →
      ∀ (z : SearchState (Fin 2 × Fin 2) 1),
        (match z with
          | .init => True
          | .placed x d =>
            (match u with | [] => True | a :: _ => a 0 = x 0 ∨ (gridGraph 2 2).Adj (x 0) (a 0)) ∧
              d (oppCorner (x 0)) = true) →
        ¬ (runScheduleConcurrent (gridGraph 2 2)
            (distanceVisibility (gridGraph 2 2) 1) z u).IsClear := by
    intro u
    induction u with
    | nil =>
      intro _ z hz
      cases z with
      | init =>
        rw [runScheduleConcurrent_nil]
        exact SearchState.isClear_init
      | placed x d =>
        rw [runScheduleConcurrent_nil, SearchState.isClear_placed_iff]
        intro hcl
        have hf := hcl (oppCorner (x 0))
        rw [hz.2] at hf
        exact Bool.noConfusion hf
    | cons a us ih =>
      intro hleg z hz
      rw [runScheduleConcurrent_cons]
      have hleg_us : IsLegalSchedule (gridGraph 2 2) us := by
        cases us with
        | nil => exact isLegalSchedule_nil _
        | cons b bs => exact ((isLegalSchedule_cons_cons_iff _ _ _ _).1 hleg).2
      have hhead_fn : ∀ (v : List (ControlVec (Fin 2 × Fin 2) 1)),
          IsLegalSchedule (gridGraph 2 2) (a :: v) →
          match v with
          | [] => True
          | b :: _ => b 0 = a 0 ∨ (gridGraph 2 2).Adj (a 0) (b 0) := by
        intro v hv
        cases v with
        | nil => trivial
        | cons b bs => exact ((isLegalSchedule_cons_cons_iff _ _ _ _).1 hv).1 0
      apply ih hleg_us (evolveStateConcurrent (gridGraph 2 2)
        (distanceVisibility (gridGraph 2 2) 1) z a)
      rw [evolveStateConcurrent_eq]
      refine ⟨hhead_fn us hleg, ?_⟩
      have hopp_notin_a : oppCorner (a 0) ∈
          (visibleSet (distanceVisibility (gridGraph 2 2) 1) a)ᶜ := by
        rw [mem_compl_visibleSet_iff]
        intro k
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [distanceVisibility_apply_eq_false_iff, grid22_dist_oppCorner]
        exact Nat.cast_lt.2 (by decide)
      cases z with
      | init =>
        rw [SearchState.extPos_init, SearchState.dirtyVec_init, evolveDirtyConcurrent_none,
          evolveDirtyInf_eq_true_iff]
        exact ⟨hopp_notin_a, oppCorner (a 0), hopp_notin_a, allDirty_apply _, .refl _⟩
      | placed x d =>
        rw [SearchState.extPos_placed, SearchState.dirtyVec_placed,
          evolveDirtyConcurrent_some_eq_true_iff]
        have hopp_notin_x : oppCorner (x 0) ∈
            (visibleSet (distanceVisibility (gridGraph 2 2) 1) x)ᶜ := by
          rw [mem_compl_visibleSet_iff]
          intro k
          have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          rw [distanceVisibility_apply_eq_false_iff, grid22_dist_oppCorner]
          exact Nat.cast_lt.2 (by decide)
        have ha_c : oppCorner (a 0) ∈
            (visibleSet (distanceVisibility (gridGraph 2 2) 1) x ∩
              visibleSet (distanceVisibility (gridGraph 2 2) 1) a)ᶜ :=
          fun hm ↦ hopp_notin_a hm.2
        have hx_c : oppCorner (x 0) ∈
            (visibleSet (distanceVisibility (gridGraph 2 2) 1) x ∩
              visibleSet (distanceVisibility (gridGraph 2 2) 1) a)ᶜ :=
          fun hm ↦ hopp_notin_x hm.1
        refine ⟨hopp_notin_a, ha_c, oppCorner (x 0), hx_c, hz.2, ?_⟩
        rcases hz.1 with heq | hadj
        · have heq' : oppCorner (x 0) = oppCorner (a 0) := congrArg oppCorner heq.symm
          have hsub : (⟨oppCorner (x 0), hx_c⟩ :
              ↥((visibleSet (distanceVisibility (gridGraph 2 2) 1) x ∩
                visibleSet (distanceVisibility (gridGraph 2 2) 1) a)ᶜ)) =
              ⟨oppCorner (a 0), ha_c⟩ := Subtype.ext heq'
          rw [hsub]
        · exact SimpleGraph.Adj.reachable (grid22_adj_oppCorner hadj)
  have hnc : ¬ IsConcurrentClearable (gridGraph 2 2) (distanceVisibility (gridGraph 2 2) 1) 1 := by
    rw [isConcurrentClearable_iff]
    rintro ⟨u, hu⟩
    rw [isConcurrentClearingSchedule_iff] at hu
    exact hinv u hu.1 .init trivial hu.2
  refine ⟨hnc, ?_⟩
  rw [eq_top_iff, le_minConcurrentClearingMoves_iff]
  intro u hu
  exact absurd ((isConcurrentClearable_iff _ _ _).2 ⟨u, hu⟩) hnc

end Papers.arxiv_2105_06150
