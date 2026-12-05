module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.ReductionLoss

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Reduction from $L_p$-TSP to Segmented-TSP (`main.tex:401-404, 598-630`)

This module proves `Theorem \ref{thm:reduction}` of Farhadi–Toriello–Tetali (`arXiv:2107.10454`),
building on `Lemma \ref{lem:loss}` and the strongly polynomial active scale set in
`Papers.«arxiv-2107.10454».ReductionLoss`:

* `reductionNumSegments`, `reductionDeadlineRatio`, `reductionStageQuery`: sub-tour-relative
  segmented-TSP queries with strictly positive deadlines and constant ratio `≤ C(p, ε)`.
* `reductionDPTable`, `reductionQueries`, `theorem_reduction_query_count`: strongly polynomial
  number of queries, independent of metric aspect ratio.
* `theorem_reduction_approx`: constructive $(1 + \varepsilon) \cdot \alpha$-approximation for
  $L_p$-TSP for every $1 \le p \le \infty$ from any $\alpha$-approximate segmented-TSP solver.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Dynamic Programming Reduction (`thm:reduction`, `main.tex:401-404, 598-630`) -/

section ReductionDP

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Scaled internal precision `ε' = min (ε / 3) 1`, satisfying `(1 + ε')^2 ≤ 1 + ε`. -/
noncomputable def reductionEps (ε : ℝ) : ℝ := min (ε / 3) 1

theorem reductionEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < reductionEps ε :=
  lt_min (by linarith) zero_lt_one

theorem one_add_reductionEps_sq_le {ε : ℝ} (hε : 0 < ε) :
    (1 + reductionEps ε) ^ 2 ≤ 1 + ε := by
  have h1 : reductionEps ε ≤ ε / 3 := min_le_left _ _
  have h2 : reductionEps ε ≤ 1 := min_le_right _ _
  have h0 : 0 < reductionEps ε := reductionEps_pos hε
  nlinarith

/-- Number of segmented-TSP deadlines used by `Theorem \ref{thm:reduction}`:
`1` when `p = ∞`, and `lossK p.toReal (reductionEps ε) + 1 = O_p(1 + ε⁻²)` when `1 ≤ p < ∞`. -/
noncomputable def reductionNumSegments (p : ℝ≥0∞) (ε : ℝ) : ℕ :=
  if p = ⊤ then 1 else lossK p.toReal (reductionEps ε) + 1

theorem reductionNumSegments_top (ε : ℝ) : reductionNumSegments ⊤ ε = 1 := by
  unfold reductionNumSegments; simp

theorem reductionNumSegments_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (ε : ℝ) :
    reductionNumSegments p ε = lossK p.toReal (reductionEps ε) + 1 := by
  unfold reductionNumSegments; simp [hp]

/-- Constant deadline ratio `t_max / t_min` of every segmented-TSP query issued by the reduction
(independent of `|V|` and of the metric!). -/
noncomputable def reductionDeadlineRatio (p : ℝ≥0∞) (ε : ℝ) : ℝ :=
  if p = ⊤ then 1 else (1 + reductionEps ε) ^ lossK p.toReal (reductionEps ε)

/-- The segmented-TSP query issued at stage `i` for shift `j` and monotone `(k+1)`-tuple of target
counts `c : Fin (k + 1) → Fin (n + 1)` (`main.tex:615-625`, with sub-tour-relative deadlines
`λ(j, i) * (1 + ε')^(r - k)`). -/
noncomputable def reductionStageQuery (s : V) (b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (k : ℕ) (j : Fin k) (i : ℤ)
    (c : Fin (k + 1) → Fin (Fintype.card V + 1)) (hc : Monotone c) :
    SegmentedTSPInstance V s (k + 1) where
  counts r := (c r).val
  deadlines r := b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + (r.val : ℤ))
  counts_mono r₁ r₂ hr := hc hr
  counts_le r := Nat.le_of_lt_succ (c r).isLt
  deadlines_mono r₁ r₂ hr := by
    refine mul_le_mul_of_nonneg_left ?_ hb₀.le
    exact zpow_le_zpow_right₀ (by linarith) (by omega)
  deadlines_nonneg r := (mul_pos hb₀ (zpow_pos (by linarith) _)).le

omit [PseudoMetricSpace V] in
/-- Every deadline in `reductionStageQuery` is strictly positive, and the deadline ratio
`t_last / t_0` equals `(1 + ε') ^ k` (a constant depending only on `p, ε`). -/
theorem reductionStageQuery_deadlines_spec (s : V) (b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (k : ℕ) (j : Fin k) (i : ℤ)
    (c : Fin (k + 1) → Fin (Fintype.card V + 1)) (hc : Monotone c) :
    let inst := reductionStageQuery s b₀ ε' hε' hb₀ k j i c hc
    (∀ r : Fin (k + 1), 0 < inst.deadlines r) ∧
    inst.deadlines 0 = stageThreshold b₀ ε' k j (i - 1) ∧
    inst.deadlines (Fin.last k) = stageThreshold b₀ ε' k j i ∧
    inst.deadlines (Fin.last k) = (1 + ε') ^ k * inst.deadlines 0 := by
  refine ⟨fun r ↦ mul_pos hb₀ (zpow_pos (by linarith) _), ?_, ?_, ?_⟩
  · dsimp only [reductionStageQuery]
    rw [stageThreshold_eq]
    congr 2; simp; ring
  · dsimp only [reductionStageQuery]
    rw [stageThreshold_eq]
    congr 2; simp
  · dsimp only [reductionStageQuery]
    have hexp : (k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((Fin.last k).val : ℤ) =
        (k : ℤ) + ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((0 : Fin (k + 1)).val : ℤ)) := by
      simp
    rw [hexp, zpow_add₀ (by linarith : (1 + ε') ≠ 0), zpow_natCast]
    ring

/-- Incremental DP objective cost for stage `i`, shift `j`, and monotone count tuple `c`
(`main.tex:623`). -/
@[expose] noncomputable def reductionIncCost (pReal b₀ ε' : ℝ) (k : ℕ) (j : Fin k) (i : ℤ)
    (c : Fin (k + 1) → Fin (Fintype.card V + 1)) : ℝ :=
  ∑ r : Fin k,
    (((c r.succ).val - (c r.castSucc).val : ℕ) : ℝ) *
      (3 * stageThreshold b₀ ε' k j (i - 1) +
        b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ))) ^ pReal

omit [PseudoMetricSpace V] in
/-- Explicit sum formula for `reductionIncCost`. -/
theorem reductionIncCost_eq (pReal b₀ ε' : ℝ) (k : ℕ) (j : Fin k) (i : ℤ)
    (c : Fin (k + 1) → Fin (Fintype.card V + 1)) :
    reductionIncCost pReal b₀ ε' k j i c =
      ∑ r : Fin k,
        (((c r.succ).val - (c r.castSucc).val : ℕ) : ℝ) *
          (3 * stageThreshold b₀ ε' k j (i - 1) +
            b₀ * (1 + ε') ^
              ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ))) ^ pReal :=
  rfl

/-- Monotone `(k + 1)`-tuples of counts in `{0, ..., n}` (`Fin (n + 1)`). -/
abbrev MonoCountTuple (n k : ℕ) :=
  { c : Fin (k + 1) → Fin (n + 1) // Monotone c }

end ReductionDP

/-- DP table entry: `none` if unreachable, or `some (cost, closedWalks)` storing the DP upper
bound and parent-reconstructed list of closed subtours. -/
abbrev ReductionDPTable (V : Type*) [Fintype V] :=
  Fin (Fintype.card V + 1) → Option (ℝ × List (List V))

section ReductionDPBody

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

private noncomputable def reductionDPCands {s : V} {k : ℕ} {α : ℝ}
    (solver : SegmentedTSPSolver V s (k + 1) α)
    (b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) (i : ℤ)
    (prev : ReductionDPTable V) (d : Fin (Fintype.card V + 1)) :
    Finset (MonoCountTuple (Fintype.card V) k) := by
  classical
  exact Finset.univ.filter fun c ↦
    c.1 (Fin.last k) = d ∧
    (prev (c.1 0)).isSome ∧
    (solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i c.1 c.2)).isSome

private noncomputable def reductionDPVal (pReal b₀ ε' : ℝ) {k : ℕ} (j : Fin k) (i : ℤ)
    (prev : ReductionDPTable V) (c : MonoCountTuple (Fintype.card V) k) : ℝ :=
  match prev (c.1 0) with
  | some (cost, _) => cost + reductionIncCost pReal b₀ ε' k j i c.1
  | none => 0

private def stageHeadLe (x : ℤ) : List ℤ → Prop
  | [] => False
  | iLast :: _ => x ≤ iLast

private def stepTimeInStage {s : V} (σ : Route V s) (b₀ ε' : ℝ) (k : ℕ) (j : Fin k)
    (a : Fin (Fintype.card V)) : List ℤ → Prop
  | [] => stepTime σ a = 0
  | iLast :: _ => stepTime σ a ≤ stageThreshold b₀ ε' k j iLast

/-- One DP transition step processing active stage `i`, querying `solver` at most
`(n + 1) ^ (k + 1)` times. -/
noncomputable def reductionDPStep {s : V} {k : ℕ} {α : ℝ}
    (solver : SegmentedTSPSolver V s (k + 1) α)
    (pReal b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) (i : ℤ)
    (prev : ReductionDPTable V) : ReductionDPTable V := fun d ↦
  let cands := reductionDPCands solver b₀ ε' hε' hb₀ j i prev d
  if hne : cands.Nonempty then
    let cBest :=
      (Finset.exists_min_image cands (reductionDPVal pReal b₀ ε' j i prev) hne).choose
    match prev (cBest.1 0),
        solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
    | some (cost, ws), some σ_i =>
      some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
        ws ++ [routePrefixClosedWalk σ_i d.val (Nat.le_of_lt_succ d.isLt)])
    | _, _ => none
  else none

/-- Full DP table across the sorted active stage list `stages` for shift `j`. -/
noncomputable def reductionDPTable {s : V} {k : ℕ} {α : ℝ}
    (solver : SegmentedTSPSolver V s (k + 1) α)
    (pReal b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) :
    List ℤ → ReductionDPTable V
  | [] => fun d ↦
      if d.val ≤ (Finset.univ.filter fun v : V ↦ dist s v = 0).card then
        some (0, [zeroClusterWalk s])
      else none
  | i :: rest =>
      reductionDPStep solver pReal b₀ ε' hε' hb₀ j i
        (reductionDPTable solver pReal b₀ ε' hε' hb₀ j rest)

/-- Soundness invariant of `reductionDPTable`: every reachable entry `(cost, ws)` at coverage `d`
after stages `stRev` (stored in reverse chronological order, i.e., newest stage at head, strictly
decreasing) produces closed subtours with total length `≤ 3 * α * λ(j, lastStage)` and prefix
witnesses whose `p`-th power sum is `≤ α ^ p * cost`. -/
private theorem reductionDPTable_sound [DecidableEq V] {s : V} {k : ℕ} {α : ℝ} (hα : 0 < α)
    (solver : SegmentedTSPSolver V s (k + 1) α)
    {pReal b₀ ε' : ℝ} (hp1 : 1 ≤ pReal) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (hc3 : 3 ≤ (1 + ε') ^ k) (j : Fin k) :
    ∀ (stRev : List ℤ), stRev.Pairwise (· > ·) →
      ∀ (d : Fin (Fintype.card V + 1)) (cost : ℝ) (ws : List (List V)),
        reductionDPTable solver pReal b₀ ε' hε' hb₀ j stRev d = some (cost, ws) →
        (∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s) ∧
        (match stRev with
          | [] => (ws.map walkLen).sum = 0
          | iLast :: _ => (ws.map walkLen).sum ≤ 3 * α * stageThreshold b₀ ε' k j iLast) ∧
        (∃ B : Fin d.val → ℝ,
          (∀ a, 0 ≤ B a) ∧
          (∑ a : Fin d.val, (B a) ^ pReal ≤ α ^ pReal * cost) ∧
          (∀ a : Fin d.val, ∃ pre suf : List V,
            joinClosedWalks s ws = pre ++ suf ∧
            a.val + 1 ≤ pre.toFinset.card ∧
            walkLen pre ≤ B a)) := by
  classical
  have hp0 : 0 < pReal := lt_of_lt_of_le zero_lt_one hp1
  intro stRev
  induction stRev with
  | nil =>
    intro _ d cost ws heq
    unfold reductionDPTable at heq
    split_ifs at heq with hd0
    injection heq with hpair
    have hcost : cost = 0 := (Prod.mk.inj hpair).1.symm
    have hws : ws = [zeroClusterWalk s] := (Prod.mk.inj hpair).2.symm
    subst hcost; subst hws
    refine ⟨fun u hu ↦ by
        simp only [List.mem_singleton] at hu; subst hu
        exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩,
      by simp [(zeroClusterWalk_spec s).2.2.2], ?_⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [Real.zero_rpow hp0.ne'], fun a ↦ ?_⟩
    refine ⟨joinClosedWalks s [zeroClusterWalk s], [], by simp, ?_, ?_⟩
    · have hsub : (Finset.univ.filter fun v : V ↦ dist s v = 0) ⊆
          (joinClosedWalks s [zeroClusterWalk s]).toFinset := fun v hv ↦
        List.mem_toFinset.mpr (mem_joinClosedWalks_of_mem s [zeroClusterWalk s]
          (fun u hu ↦ by
            simp only [List.mem_singleton] at hu; subst hu
            exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩)
          List.mem_cons_self ((zeroClusterWalk_spec s).2.2.1 v (Finset.mem_filter.mp hv).2))
      have hc := Finset.card_le_card hsub
      omega
    · obtain ⟨_, _, hlen⟩ := walkLen_joinClosedWalks_take_prefix s [zeroClusterWalk s] []
        (fun u hu ↦ by
          simp only [List.mem_singleton] at hu; subst hu
          exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩) (by simp)
      rw [hlen]
      simp [(zeroClusterWalk_spec s).2.2.2]
  | cons i rest ih =>
    intro hpw d cost ws heq
    have hpw_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    unfold reductionDPTable reductionDPStep at heq
    dsimp only at heq
    split_ifs at heq with hne
    · let prev := reductionDPTable solver pReal b₀ ε' hε' hb₀ j rest
      let cands := reductionDPCands solver b₀ ε' hε' hb₀ j i prev d
      let val := reductionDPVal pReal b₀ ε' j i prev
      let cBest := (Finset.exists_min_image cands val hne).choose
      have hcBest_mem : cBest ∈ cands := (Finset.exists_min_image cands val hne).choose_spec.1
      have hcBest_prop : cBest.1 (Fin.last k) = d ∧ (prev (cBest.1 0)).isSome ∧
          (solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2)).isSome := by
        unfold cands reductionDPCands at hcBest_mem
        exact (Finset.mem_filter.mp hcBest_mem).2
      cases hprev : prev (cBest.1 0) with
      | none => simp [hprev] at hcBest_prop
      | some pentry =>
        rcases pentry with ⟨prevCost, prevWs⟩
        cases hsol : solver.solve
            (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
        | none => simp [hsol] at hcBest_prop
        | some σ_i =>
          change (match prev (cBest.1 0),
              solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
            | some (cost, ws), some σ_i =>
              some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
                ws ++ [routePrefixClosedWalk σ_i d.val (Nat.le_of_lt_succ d.isLt)])
            | _, _ => none) = some (cost, ws) at heq
          rw [hprev, hsol] at heq
          injection heq with hpair
          have hcost_eq : cost = prevCost + reductionIncCost pReal b₀ ε' k j i cBest.1 :=
            (Prod.mk.inj hpair).1.symm
          have hws_eq : ws =
              prevWs ++ [routePrefixClosedWalk σ_i d.val (Nat.le_of_lt_succ d.isLt)] :=
            (Prod.mk.inj hpair).2.symm
          subst hcost_eq; subst hws_eq
          obtain ⟨hprev_all, hprev_len, Bprev, hBp_nn, hBp_sum, hBp_pre⟩ :=
            ih hpw_rest (cBest.1 0) prevCost prevWs hprev
          have hsat : SatisfiesDeadlines σ_i
              (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) α :=
            solver.sound _ σ_i hsol
          have hwI_spec := routePrefixClosedWalk_spec σ_i d.val (Nat.le_of_lt_succ d.isLt)
          set wI := routePrefixClosedWalk σ_i d.val (Nat.le_of_lt_succ d.isLt)
          have hall_new : ∀ u ∈ prevWs ++ [wI], u.head? = some s ∧ u.getLast? = some s := by
            intro u hu
            rcases List.mem_append.mp hu with h1 | h2
            · exact hprev_all u h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hwI_spec.1, hwI_spec.2.1⟩
          -- Previous length is `≤ 3 * α * λ(j, i - 1)`.
          have hprev_sum_le : (prevWs.map walkLen).sum ≤
              3 * α * stageThreshold b₀ ε' k j (i - 1) := by
            cases rest with
            | nil =>
              rw [hprev_len]; positivity [stageThreshold_pos hb₀ hε' j (i - 1)]
            | cons iPrev rest' =>
              have hlt : iPrev < i := (List.pairwise_cons.mp hpw).1 iPrev List.mem_cons_self
              have hle : iPrev ≤ i - 1 := by omega
              exact hprev_len.trans (mul_le_mul_of_nonneg_left
                (stageThreshold_mono hb₀ hε' j hle) (by positivity))
          -- New subtour `wI` has `walkLen wI ≤ 2 * α * λ(j, i)`.
          have hwI_len_le : walkLen wI ≤ 2 * α * stageThreshold b₀ ε' k j i := by
            by_cases hd0 : d.val = 0
            · rw [hwI_spec.2.2.2 hd0]; positivity [stageThreshold_pos hb₀ hε' j i]
            · have hdpos : 0 < d.val := Nat.pos_of_ne_zero hd0
              have hlast_cnt : (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2).counts
                  (Fin.last k) = d.val := by
                simp [reductionStageQuery, hcBest_prop.1]
              have hsat_last := hsat (Fin.last k) (by rw [hlast_cnt]; exact hdpos)
              have hd_spec := reductionStageQuery_deadlines_spec s b₀ ε' hε' hb₀ k j i
                cBest.1 cBest.2
              simp only [hlast_cnt] at hsat_last
              rw [hd_spec.2.2.1] at hsat_last
              linarith [hwI_spec.2.2.1 hdpos]
          -- Total length `≤ 3 * α * λ(j, i)` since `c = (1 + ε')^k ≥ 3`.
          have hnew_sum_le : ((prevWs ++ [wI]).map walkLen).sum ≤
              3 * α * stageThreshold b₀ ε' k j i := by
            rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            have hstep_c : 3 * stageThreshold b₀ ε' k j (i - 1) ≤ stageThreshold b₀ ε' k j i := by
              have hs := stageThreshold_succ (b₀ := b₀) hε' j (i - 1)
              have hi1 : i - 1 + 1 = i := by ring
              rw [hi1] at hs
              rw [hs]
              exact mul_le_mul_of_nonneg_right hc3 (stageThreshold_pos hb₀ hε' j (i - 1)).le
            nlinarith
          refine ⟨hall_new, hnew_sum_le, ?_⟩
          -- Build `B : Fin d.val → ℝ`: `Bprev` for `a < cBest 0`, bucket deadline otherwise.
          let d' := (cBest.1 0).val
          have hd'_le : d' ≤ d.val := by
            have := cBest.2 (Fin.zero_le (Fin.last k))
            rw [hcBest_prop.1] at this; exact this
          have hbucket_ex : ∀ a : Fin d.val, d' ≤ a.val →
              ∃ r : Fin k, (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val := by
            intro a ha
            have hex : ∃ m : ℕ, ∃ hm : m < k, a.val < (cBest.1 ⟨m + 1, by omega⟩).val := by
              have hkp : 0 < k := j.pos
              refine ⟨k - 1, by omega, ?_⟩
              have hfin : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
                Fin.ext (by dsimp [Fin.last]; omega)
              rw [hfin, hcBest_prop.1]; exact a.isLt
            set rVal := Nat.find hex
            obtain ⟨hr_lt, hr_gt⟩ := Nat.find_spec hex
            refine ⟨⟨rVal, hr_lt⟩, ?_, hr_gt⟩
            by_cases hr0 : rVal = 0
            · have h0 : (⟨rVal, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hr0
              change (cBest.1 ⟨rVal, by omega⟩).val ≤ a.val
              rw [h0]; exact ha
            · have hmin := Nat.find_min hex (show rVal - 1 < rVal by omega)
              push Not at hmin
              have hle := hmin (by omega)
              have hidx : (⟨rVal - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨rVal, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hle
              exact hle
          let B : Fin d.val → ℝ := fun a ↦
            if hlt : a.val < d' then Bprev ⟨a.val, hlt⟩
            else
              let r := (hbucket_ex a (not_lt.mp hlt)).choose
              α * (3 * stageThreshold b₀ ε' k j (i - 1) +
                (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2).deadlines r.succ)
          refine ⟨B, ?_, ?_, ?_⟩
          · intro a; dsimp only [B]; split_ifs with hlt
            · exact hBp_nn _
            · have hd_spec := reductionStageQuery_deadlines_spec s b₀ ε' hε' hb₀ k j i
                cBest.1 cBest.2
              have h1 := (stageThreshold_pos hb₀ hε' j (i - 1)).le
              have h2 := (hd_spec.1 ((hbucket_ex a (not_lt.mp hlt)).choose.succ)).le
              positivity
          · -- Sum of `(B a) ^ pReal ≤ α ^ pReal * (prevCost + incCost)`.
            have hpart_lt : ∑ a ∈ Finset.univ.filter (fun a : Fin d.val ↦ a.val < d'),
                (B a) ^ pReal = ∑ a : Fin d', (Bprev a) ^ pReal := by
              refine Finset.sum_bij
                (fun a ha ↦ (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin d'))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hd'_le⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
                (fun a ha ↦ by simp [B, (Finset.mem_filter.mp ha).2])
            have hpart_ge : ∑ a ∈ Finset.univ.filter (fun a : Fin d.val ↦ ¬ a.val < d'),
                (B a) ^ pReal ≤
                α ^ pReal * reductionIncCost pReal b₀ ε' k j i cBest.1 := by
              -- Partition `{a | d' ≤ a}` by the chosen bucket `r : Fin k`.
              have hfib := (Finset.sum_fiberwise_of_maps_to
                (s := Finset.univ.filter (fun a : Fin d.val ↦ ¬ a.val < d'))
                (t := (Finset.univ : Finset (Fin k)))
                (g := fun a : Fin d.val ↦
                  if h : d' ≤ a.val then (hbucket_ex a h).choose else ⟨0, j.pos⟩)
                (f := fun a ↦ (B a) ^ pReal)
                (fun _ _ ↦ Finset.mem_univ _)).symm
              rw [hfib, reductionIncCost, Finset.mul_sum]
              refine Finset.sum_le_sum fun r _ ↦ ?_
              set Sr := (Finset.univ.filter (fun a : Fin d.val ↦ ¬ a.val < d')).filter
                fun a ↦ (if h : d' ≤ a.val then (hbucket_ex a h).choose else ⟨0, j.pos⟩) = r
              have hSr_card : Sr.card ≤ (cBest.1 r.succ).val - (cBest.1 r.castSucc).val := by
                have hsub : Sr.image Fin.val ⊆
                    Finset.Ico (cBest.1 r.castSucc).val (cBest.1 r.succ).val := by
                  intro x hx
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                  have ha1 := Finset.mem_filter.mp ha
                  have hge : d' ≤ a.val := not_lt.mp (Finset.mem_filter.mp ha1.1).2
                  have hreq : (hbucket_ex a hge).choose = r := by
                    simpa [hge] using ha1.2
                  have hspec := (hbucket_ex a hge).choose_spec
                  rw [hreq] at hspec
                  exact Finset.mem_Ico.mpr hspec
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
                exact h1
              have hterm_eq : ∀ a ∈ Sr, (B a) ^ pReal =
                  α ^ pReal * (3 * stageThreshold b₀ ε' k j (i - 1) +
                    b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) +
                      ((r.succ).val : ℤ))) ^ pReal := fun a ha ↦ by
                have ha1 := Finset.mem_filter.mp ha
                have hnotlt : ¬ a.val < d' := (Finset.mem_filter.mp ha1.1).2
                have hge : d' ≤ a.val := not_lt.mp hnotlt
                have hreq : (hbucket_ex a hge).choose = r := by simpa [hge] using ha1.2
                dsimp only [B]
                simp only [hnotlt, ↓reduceDIte, hreq]
                rw [Real.mul_rpow hα.le (by
                  have hd_spec := reductionStageQuery_deadlines_spec s b₀ ε' hε' hb₀ k j i
                    cBest.1 cBest.2
                  linarith [stageThreshold_pos hb₀ hε' j (i - 1), hd_spec.1 r.succ])]
                rfl
              rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
              have hterm_nn : 0 ≤ (3 * stageThreshold b₀ ε' k j (i - 1) +
                  b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) +
                    ((r.succ).val : ℤ))) ^ pReal :=
                Real.rpow_nonneg (by
                  linarith [stageThreshold_pos hb₀ hε' j (i - 1),
                    mul_pos hb₀ (zpow_pos (by linarith : 0 < 1 + ε')
                      ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ)))]) _
              have hcard_r : (Sr.card : ℝ) ≤
                  (((cBest.1 r.succ).val - (cBest.1 r.castSucc).val : ℕ) : ℝ) := by
                exact_mod_cast hSr_card
              have := mul_le_mul_of_nonneg_right hcard_r
                (mul_nonneg (Real.rpow_nonneg hα.le pReal) hterm_nn)
              linarith
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin d.val ↦ a.val < d'),
              hpart_lt, mul_add]
            linarith
          · -- Prefix witnesses for every `a : Fin d.val`.
            intro a
            dsimp only [B]
            split_ifs with hlt
            · obtain ⟨pre, suf, hsp, hcard, hlen⟩ := hBp_pre ⟨a.val, hlt⟩
              obtain ⟨sufOuter, houter, _⟩ := walkLen_joinClosedWalks_take_prefix s prevWs [wI]
                hprev_all (fun u hu ↦ by
                  simp only [List.mem_singleton] at hu; subst hu; exact ⟨hwI_spec.1, hwI_spec.2.1⟩)
              refine ⟨pre, suf ++ sufOuter, ?_, hcard, hlen⟩
              rw [houter, hsp, List.append_assoc]
            · set r := (hbucket_ex a (not_lt.mp hlt)).choose
              have hr_spec := (hbucket_ex a (not_lt.mp hlt)).choose_spec
              set m := (cBest.1 r.succ).val
              have hm_pos : 0 < m := by omega
              have hm_le_d : m ≤ d.val := by
                have := cBest.2 (Fin.le_last r.succ)
                rw [hcBest_prop.1] at this; exact this
              have hm_le_n : m ≤ Fintype.card V := hm_le_d.trans (Nat.le_of_lt_succ d.isLt)
              have hd_ne : d.val ≠ 0 := by omega
              have hwI_split : ∃ sufI, wI = routePrefixOpenWalk σ_i m hm_le_n ++ sufI :=
                routePrefixClosedWalk_prefix_open σ_i hm_pos hm_le_d (Nat.le_of_lt_succ d.isLt)
              obtain ⟨sufI, hwI_eq⟩ := hwI_split
              obtain ⟨tailI, hjoin_eq, hlen_eq⟩ := exists_prefix_joinClosedWalks_append prevWs wI
                (routePrefixOpenWalk σ_i m hm_le_n) sufI hprev_all ⟨hwI_spec.1, hwI_spec.2.1⟩
                (routePrefixOpenWalk_head σ_i hm_pos hm_le_n) hwI_eq
              refine ⟨(joinClosedWalks s prevWs).dropLast ++ routePrefixOpenWalk σ_i m hm_le_n,
                tailI, hjoin_eq, ?_, ?_⟩
              · have hcard_open := routePrefixOpenWalk_card σ_i hm_le_n
                have hle_sub : (routePrefixOpenWalk σ_i m hm_le_n).toFinset.card ≤
                    ((joinClosedWalks s prevWs).dropLast ++
                      routePrefixOpenWalk σ_i m hm_le_n).toFinset.card :=
                  Finset.card_le_card fun v hv ↦
                    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hv))
                omega
              · rw [hlen_eq, routePrefixOpenWalk_walkLen σ_i hm_pos hm_le_n]
                have hsat_r := hsat r.succ hm_pos
                dsimp only [reductionStageQuery, m] at hsat_r ⊢
                linarith

/-- Completeness invariant of `reductionDPTable`: for any route `σ*` and any shift `j`, after
processing all stages in `activeStageSet` (in chronological order, so reversed in `stRev`),
the DP table reaches `d = n` with cost `≤ (1 + ε')^p * ∑ v, (modifiedVisitTime σ* j v)^p`. -/
private theorem reductionDPTable_complete {s : V} {k : ℕ} {α : ℝ}
    (solver : SegmentedTSPSolver V s (k + 1) α)
    {pReal b₀ ε' : ℝ} (hp1 : 1 ≤ pReal) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (j : Fin k) (σopt : Route V s)
    (iOf : Fin (Fintype.card V) → ℤ)
    (hi_spec : ∀ a : Fin (Fintype.card V), 0 < stepTime σopt a →
      iOf a ∈ activeStageSet s b₀ ε' k j ∧
      stageThreshold b₀ ε' k j (iOf a - 1) < stepTime σopt a ∧
      stepTime σopt a ≤ stageThreshold b₀ ε' k j (iOf a)) :
    ∀ (stRev : List ℤ),
      stRev.Pairwise (· > ·) →
      (∀ x ∈ stRev, x ∈ activeStageSet s b₀ ε' k j) →
      (∀ x ∈ activeStageSet s b₀ ε' k j, stageHeadLe x stRev → x ∈ stRev) →
      let dAt : Fin (Fintype.card V + 1) :=
        ⟨(@Finset.filter _ (fun a : Fin (Fintype.card V) ↦
            stepTimeInStage σopt b₀ ε' k j a stRev) (Classical.decPred _) Finset.univ).card,
          Nat.lt_succ_of_le (by
            classical
            exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩
      ∃ (cost : ℝ) (ws : List (List V)),
        reductionDPTable solver pReal b₀ ε' hε' hb₀ j stRev dAt = some (cost, ws) ∧
        cost ≤ (1 + ε') ^ pReal *
          ∑ a ∈ @Finset.filter _ (fun a : Fin (Fintype.card V) ↦
              stepTimeInStage σopt b₀ ε' k j a stRev) (Classical.decPred _) Finset.univ,
            @ite _ (stepTime σopt a = 0) (Classical.propDecidable _) 0
              ((stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal) := by
  classical
  have hp0 : 0 < pReal := lt_of_lt_of_le zero_lt_one hp1
  intro stRev
  induction stRev with
  | nil =>
    intro _ _ _
    have hcard_le : (Finset.univ.filter fun a : Fin (Fintype.card V) ↦
        stepTimeInStage σopt b₀ ε' k j a []).card ≤
        (Finset.univ.filter fun v : V ↦ dist s v = 0).card := by
      have hsub : (Finset.univ.filter fun a : Fin (Fintype.card V) ↦
          stepTimeInStage σopt b₀ ε' k j a []).image σopt.order ⊆
          Finset.univ.filter fun v : V ↦ dist s v = 0 := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        have hst0 : stepTime σopt a = 0 := (Finset.mem_filter.mp ha).2
        have h1 := dist_start_le_stepTime σopt a
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_antisymm (by linarith) dist_nonneg⟩
      calc _ = ((Finset.univ.filter fun a : Fin (Fintype.card V) ↦
                stepTimeInStage σopt b₀ ε' k j a []).image σopt.order).card :=
            (Finset.card_image_of_injective _ σopt.order.injective).symm
        _ ≤ _ := Finset.card_le_card hsub
    refine ⟨0, [zeroClusterWalk s], ?_, ?_⟩
    · unfold reductionDPTable
      dsimp only
      simp only [hcard_le, ↓reduceIte]
    · have hsum0 : ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card V) ↦
          stepTimeInStage σopt b₀ ε' k j a []),
          (if stepTime σopt a = 0 then (0 : ℝ)
            else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          have h0 : stepTime σopt a = 0 := (Finset.mem_filter.mp ha).2
          simp [h0]
      rw [hsum0, mul_zero]
  | cons i rest ih =>
    intro hpw hall_in hdown
    have hpw_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hall_rest : ∀ x ∈ rest, x ∈ activeStageSet s b₀ ε' k j :=
      fun x hx ↦ hall_in x (List.mem_cons_of_mem _ hx)
    have hdown_rest : ∀ x ∈ activeStageSet s b₀ ε' k j, stageHeadLe x rest → x ∈ rest := by
      intro x hx hle
      cases rest with
      | nil => exact False.elim hle
      | cons iPrev rest' =>
        dsimp [stageHeadLe] at hle
        have hlt_i : iPrev < i := (List.pairwise_cons.mp hpw).1 iPrev List.mem_cons_self
        have hmem := hdown x hx (by dsimp [stageHeadLe]; omega)
        rcases List.mem_cons.mp hmem with rfl | hmr
        · omega
        · exact hmr
    -- Identify the filter for `rest` with `{a | stepTime σopt a ≤ λ(j, i - 1)}`.
    set Sprev : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun a : Fin (Fintype.card V) ↦
        stepTimeInStage σopt b₀ ε' k j a rest
    set Scur : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun a : Fin (Fintype.card V) ↦
        stepTime σopt a ≤ stageThreshold b₀ ε' k j i
    have hSprev_eq : Sprev =
        Finset.univ.filter fun a : Fin (Fintype.card V) ↦
          stepTime σopt a ≤ stageThreshold b₀ ε' k j (i - 1) := by
      ext a
      simp only [Sprev, Finset.mem_filter, Finset.mem_univ, true_and]
      cases rest with
      | nil =>
        dsimp only [stepTimeInStage]
        constructor
        · intro h0; rw [h0]; exact (stageThreshold_pos hb₀ hε' j (i - 1)).le
        · intro hle
          rcases (stepTime_nonneg σopt a).eq_or_lt with h0 | hpos
          · exact h0.symm
          · obtain ⟨hi_mem, hi_gt, _⟩ := hi_spec a hpos
            have hlt : iOf a - 1 < i - 1 := by
              by_contra hge; push Not at hge
              have := stageThreshold_mono hb₀ hε' j hge
              linarith
            have hmem_i := hdown (iOf a) hi_mem (by dsimp [stageHeadLe]; omega)
            simp only [List.mem_singleton] at hmem_i
            omega
      | cons iPrev rest' =>
        dsimp only [stepTimeInStage]
        have hlt_i : iPrev < i := (List.pairwise_cons.mp hpw).1 iPrev List.mem_cons_self
        constructor
        · intro hle
          exact hle.trans (stageThreshold_mono hb₀ hε' j (by omega))
        · intro hle
          rcases (stepTime_nonneg σopt a).eq_or_lt with h0 | hpos
          · rw [← h0]; exact (stageThreshold_pos hb₀ hε' j iPrev).le
          · obtain ⟨hi_mem, hi_gt, hi_le⟩ := hi_spec a hpos
            have hlt : iOf a - 1 < i - 1 := by
              by_contra hge; push Not at hge
              have := stageThreshold_mono hb₀ hε' j hge
              linarith
            have hmem_all := hdown (iOf a) hi_mem (by dsimp [stageHeadLe]; omega)
            rcases List.mem_cons.mp hmem_all with heq | hmr
            · omega
            · rcases List.mem_cons.mp hmr with rfl | hmr'
              · exact hi_le
              · have hlt_p : iOf a < iPrev := (List.pairwise_cons.mp hpw_rest).1 (iOf a) hmr'
                exact hi_le.trans (stageThreshold_mono hb₀ hε' j hlt_p.le)
    obtain ⟨prevCost, prevWs, hprev_eq, hprev_le⟩ := ih hpw_rest hall_rest hdown_rest
    dsimp only at hprev_eq hprev_le ⊢
    -- Construct the monotone count tuple `cOpt` realized by `σopt` at stage `i`.
    let dl (r : Fin (k + 1)) : ℝ :=
      b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + (r.val : ℤ))
    have hdl_mono : Monotone dl := fun r₁ r₂ hr ↦
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by omega)) hb₀.le
    let cFun : Fin (k + 1) → Fin (Fintype.card V + 1) := fun r ↦
      ⟨(Finset.univ.filter fun a : Fin (Fintype.card V) ↦ stepTime σopt a ≤ dl r).card,
        Nat.lt_succ_of_le
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩
    have hcMono : Monotone cFun := fun r₁ r₂ hr ↦
      Fin.mk_le_mk.mpr (Finset.card_le_card fun a ha ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp ha).2.trans (hdl_mono hr)⟩)
    let cOpt : MonoCountTuple (Fintype.card V) k := ⟨cFun, hcMono⟩
    have hdl0 : dl 0 = stageThreshold b₀ ε' k j (i - 1) := by
      dsimp only [dl]; rw [stageThreshold_eq]; congr 2; simp; ring
    have hdlLast : dl (Fin.last k) = stageThreshold b₀ ε' k j i := by
      dsimp only [dl]; rw [stageThreshold_eq]; congr 2; simp
    have hc0_eq : cOpt.1 0 = ⟨Sprev.card, Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩ := by
      apply Fin.ext; dsimp only [cOpt, cFun]; rw [hdl0, ← hSprev_eq]
    have hcLast_eq : cOpt.1 (Fin.last k) = ⟨Scur.card, Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩ := by
      apply Fin.ext; dsimp only [cOpt, cFun]; rw [hdlLast]
    -- `σopt` witnesses feasibility of `reductionStageQuery ... cOpt`.
    have hfeas : (reductionStageQuery s b₀ ε' hε' hb₀ k j i cOpt.1 cOpt.2).IsFeasible := by
      refine ⟨σopt, (satisfiesDeadlines_iff_card_le σopt _ 1).mpr fun r ↦ ?_⟩
      simp only [one_mul, reductionStageQuery, cOpt, cFun]
      have hbi : (Finset.univ.filter fun a : Fin (Fintype.card V) ↦ stepTime σopt a ≤ dl r).card =
          (Finset.univ.filter fun v : V ↦ visitTime σopt v ≤ dl r).card := by
        refine Finset.card_nbij σopt.order ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [visitTime_order]; exact (Finset.mem_filter.mp ha).2⟩
        · intro a₁ _ a₂ _ h; exact σopt.order.injective h
        · intro v hv
          exact ⟨σopt.order.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← visitTime_eq_stepTime_symm]; exact (Finset.mem_filter.mp hv).2⟩, by simp⟩
      exact hbi.le
    have hsol_some : (solver.solve
        (reductionStageQuery s b₀ ε' hε' hb₀ k j i cOpt.1 cOpt.2)).isSome :=
      solver.complete _ hfeas
    -- Show `cOpt ∈ cands` in `reductionDPStep`.
    let prev := reductionDPTable solver pReal b₀ ε' hε' hb₀ j rest
    let dCur : Fin (Fintype.card V + 1) :=
      ⟨Scur.card, Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩
    let cands := reductionDPCands solver b₀ ε' hε' hb₀ j i prev dCur
    have hcOpt_mem : cOpt ∈ cands := by
      unfold cands reductionDPCands
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcLast_eq, ?_, hsol_some⟩
      rw [hc0_eq]
      dsimp only [prev, Sprev]
      rw [hprev_eq]; rfl
    have hne : cands.Nonempty := ⟨cOpt, hcOpt_mem⟩
    let val := reductionDPVal pReal b₀ ε' j i prev
    let cBest := (Finset.exists_min_image cands val hne).choose
    have hcBest_mem : cBest ∈ cands := (Finset.exists_min_image cands val hne).choose_spec.1
    have hcBest_min : val cBest ≤ val cOpt :=
      (Finset.exists_min_image cands val hne).choose_spec.2 cOpt hcOpt_mem
    have hcBest_prop : cBest.1 (Fin.last k) = dCur ∧ (prev (cBest.1 0)).isSome ∧
        (solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2)).isSome := by
      unfold cands reductionDPCands at hcBest_mem
      exact (Finset.mem_filter.mp hcBest_mem).2
    cases hbp : prev (cBest.1 0) with
    | none => simp [hbp] at hcBest_prop
    | some pentry =>
      rcases pentry with ⟨bCost, bWs⟩
      cases hbs : solver.solve
          (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
      | none => simp [hbs] at hcBest_prop
      | some σ_i =>
        refine ⟨bCost + reductionIncCost pReal b₀ ε' k j i cBest.1,
          bWs ++ [routePrefixClosedWalk σ_i dCur.val (Nat.le_of_lt_succ dCur.isLt)], ?_, ?_⟩
        · change reductionDPStep solver pReal b₀ ε' hε' hb₀ j i prev dCur = _
          unfold reductionDPStep
          dsimp only
          split_ifs with hne'
          · change (match prev (cBest.1 0),
                solver.solve (reductionStageQuery s b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
              | some (cost, ws), some σ_i =>
                some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
                  ws ++ [routePrefixClosedWalk σ_i dCur.val (Nat.le_of_lt_succ dCur.isLt)])
              | _, _ => none) = _
            rw [hbp, hbs]
          · exact absurd hne hne'
        · have hle_opt : bCost + reductionIncCost pReal b₀ ε' k j i cBest.1 ≤
              prevCost + reductionIncCost pReal b₀ ε' k j i cOpt.1 := by
            have h1 : val cBest = bCost + reductionIncCost pReal b₀ ε' k j i cBest.1 := by
              unfold val reductionDPVal; rw [hbp]
            have h2 : val cOpt = prevCost + reductionIncCost pReal b₀ ε' k j i cOpt.1 := by
              unfold val reductionDPVal; rw [hc0_eq]; dsimp only [prev, Sprev]; rw [hprev_eq]
            linarith
          -- Bound `reductionIncCost ... cOpt.1` by `(1 + ε')^p * ∑ a ∈ Scur \ Sprev, ...`.
          have hSsub : Sprev ⊆ Scur := by
            intro a ha
            rw [hSprev_eq] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ha).2.trans (stageThreshold_mono hb₀ hε' j (by omega))⟩
          have hinc_le : reductionIncCost pReal b₀ ε' k j i cOpt.1 ≤
              (1 + ε') ^ pReal *
                ∑ a ∈ Scur \ Sprev,
                  if stepTime σopt a = 0 then 0
                  else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal := by
            unfold reductionIncCost
            let B (r : Fin k) : Finset (Fin (Fintype.card V)) :=
              Finset.univ.filter fun a ↦
                dl r.castSucc < stepTime σopt a ∧ stepTime σopt a ≤ dl r.succ
            have hB_card : ∀ r : Fin k,
                (B r).card = (cOpt.1 r.succ).val - (cOpt.1 r.castSucc).val := fun r ↦ by
              set A1 := Finset.univ.filter fun a : Fin (Fintype.card V) ↦
                stepTime σopt a ≤ dl r.castSucc
              set A2 := Finset.univ.filter fun a : Fin (Fintype.card V) ↦
                stepTime σopt a ≤ dl r.succ
              have hsub12 : A1 ⊆ A2 := fun a ha ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans
                  (hdl_mono (Fin.castSucc_le_succ r))⟩
              have hBeq : B r = A2 \ A1 := by
                ext a; simp only [B, A1, A2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_le, and_comm]
              rw [hBeq, Finset.card_sdiff_of_subset hsub12]
            have hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) B := by
              intro r₁ _ r₂ _ hne
              change Disjoint (B r₁) (B r₂)
              rw [Finset.disjoint_left]
              intro a ha₁ ha₂
              have h1 := (Finset.mem_filter.mp ha₁).2
              have h2 := (Finset.mem_filter.mp ha₂).2
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have hle : dl r₁.succ ≤ dl r₂.castSucc :=
                  hdl_mono (Fin.le_def.mpr (by simp; omega))
                linarith
              · have hle : dl r₂.succ ≤ dl r₁.castSucc :=
                  hdl_mono (Fin.le_def.mpr (by simp; omega))
                linarith
            have hB_union : Finset.univ.biUnion B = Scur \ Sprev := by
              ext a
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, B, Scur,
                hSprev_eq, Finset.mem_filter, not_le]
              constructor
              · rintro ⟨r, hgt, hle⟩
                exact ⟨hle.trans (hdlLast ▸ hdl_mono (Fin.le_last r.succ)),
                  lt_of_le_of_lt (hdl0 ▸ hdl_mono (Fin.zero_le r.castSucc)) hgt⟩
              · rintro ⟨hle, hgt⟩
                have hex : ∃ m : ℕ, ∃ hm : m < k, stepTime σopt a ≤ dl ⟨m + 1, by omega⟩ := by
                  have hkp : 0 < k := j.pos
                  refine ⟨k - 1, by omega, ?_⟩
                  have hlast : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
                    Fin.ext (by dsimp [Fin.last]; omega)
                  rw [hlast, hdlLast]; exact hle
                set m := Nat.find hex
                obtain ⟨hm_lt, hm_le⟩ := Nat.find_spec hex
                refine ⟨⟨m, hm_lt⟩, ?_, hm_le⟩
                by_cases hm0 : m = 0
                · have h0 : (⟨m, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hm0
                  change dl ⟨m, by omega⟩ < stepTime σopt a
                  rw [h0, hdl0]; exact hgt
                · have hmin := Nat.find_min hex (show m - 1 < m by omega)
                  push Not at hmin
                  have hgt' := hmin (by omega)
                  have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨m, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hgt'
                  exact hgt'
            rw [← hB_union,
              Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ hB_disj (by simp) (by simp) hne),
              Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [← hB_card r, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
            refine Finset.sum_le_sum fun a ha ↦ ?_
            obtain ⟨hgt_r, hle_r⟩ := (Finset.mem_filter.mp ha).2
            have hdl_pos : 0 < dl r.castSucc := mul_pos hb₀ (zpow_pos (by linarith) _)
            have hst_pos : 0 < stepTime σopt a := lt_trans hdl_pos hgt_r
            have hst_ne : stepTime σopt a ≠ 0 := hst_pos.ne'
            simp only [hst_ne, ↓reduceIte]
            -- Prove `iOf a = i`.
            obtain ⟨_, hi_gt, hi_le⟩ := hi_spec a hst_pos
            have hi_eq : iOf a = i := by
              have h1 : stageThreshold b₀ ε' k j (i - 1) < stepTime σopt a :=
                lt_of_le_of_lt (hdl0 ▸ hdl_mono (Fin.zero_le r.castSucc)) hgt_r
              have h2 : stepTime σopt a ≤ stageThreshold b₀ ε' k j i :=
                hle_r.trans (hdlLast ▸ hdl_mono (Fin.le_last r.succ))
              have hge : i ≤ iOf a := by
                by_contra hlt; push Not at hlt
                have := stageThreshold_mono hb₀ hε' j (show iOf a ≤ i - 1 by omega)
                linarith
              have hle' : iOf a ≤ i := by
                by_contra hgt'; push Not at hgt'
                have := stageThreshold_mono hb₀ hε' j (show i ≤ iOf a - 1 by omega)
                linarith
              omega
            rw [hi_eq]
            have hdl_step : dl r.succ = (1 + ε') * dl r.castSucc := by
              dsimp only [dl]
              have hexp : (k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ) =
                  ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.castSucc).val : ℤ)) + 1 := by
                simp; ring
              rw [hexp, zpow_add_one₀ (by linarith : (1 + ε') ≠ 0)]
              ring
            have hbase : 3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ ≤
                (1 + ε') * (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (i - 1)) := by
              have hlam_nn := (stageThreshold_pos hb₀ hε' j (i - 1)).le
              nlinarith
            have hnn : 0 ≤ 3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ := by
              linarith [stageThreshold_pos hb₀ hε' j (i - 1),
                mul_pos hb₀ (zpow_pos (by linarith : 0 < 1 + ε')
                  ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ)))]
            calc (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ) ^ pReal
                ≤ ((1 + ε') * (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (i - 1))) ^ pReal :=
                  Real.rpow_le_rpow hnn hbase hp0.le
              _ = (1 + ε') ^ pReal *
                    (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (i - 1)) ^ pReal :=
                  Real.mul_rpow (by linarith) (by linarith [stageThreshold_pos hb₀ hε' j (i - 1)])
          have hsplit_sum :
              ∑ a ∈ Scur, (if stepTime σopt a = 0 then (0 : ℝ)
                else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal) =
              (∑ a ∈ Sprev, if stepTime σopt a = 0 then (0 : ℝ)
                else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal) +
              ∑ a ∈ Scur \ Sprev, if stepTime σopt a = 0 then (0 : ℝ)
                else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal := by
            rw [← Finset.sum_sdiff hSsub, add_comm]
          change bCost + reductionIncCost pReal b₀ ε' k j i cBest.1 ≤
              (1 + ε') ^ pReal * ∑ a ∈ Scur,
                if stepTime σopt a = 0 then 0
                else (stepTime σopt a + 3 * stageThreshold b₀ ε' k j (iOf a - 1)) ^ pReal
          rw [hsplit_sum, mul_add]
          linarith

/-- Active scale set for `p = ∞` (1-segment path-TSP search). -/
noncomputable def activeInfStageSet (s : V) (ε : ℝ) : Finset ℤ := by
  classical
  let span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 4
  exact (Finset.univ.filter fun v : V ↦ 0 < dist s v).biUnion fun v ↦
    let i0 : ℤ := ⌊Real.log (dist s v) / Real.log (1 + ε)⌋
    Finset.Icc i0 (i0 + (span : ℤ))

/-- Strongly polynomial size bound on `activeInfStageSet`. -/
theorem card_activeInfStageSet_le (s : V) (ε : ℝ) :
    (activeInfStageSet s ε).card ≤
      Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 5) := by
  classical
  unfold activeInfStageSet
  set span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 4
  calc ((Finset.univ.filter fun v : V ↦ 0 < dist s v).biUnion _).card
      ≤ ∑ _v ∈ Finset.univ.filter (fun v : V ↦ 0 < dist s v), (span + 1) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
        rw [Int.card_Icc]; omega
    _ = (Finset.univ.filter fun v : V ↦ 0 < dist s v).card * (span + 1) := by simp
    _ ≤ Fintype.card V * (span + 1) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- Explicit list of all segmented-TSP queries made by the `Theorem \ref{thm:reduction}` algorithm,
together with strongly polynomial cardinality and constant deadline ratio bounds. -/
noncomputable def reductionQueries (s : V) (p : ℝ≥0∞) (ε : ℝ) (hε : 0 < ε) :
    Finset (SegmentedTSPInstance V s (reductionNumSegments p ε)) := by
  classical
  by_cases htop : p = ⊤
  · subst htop
    have hnum : reductionNumSegments ⊤ ε = 1 := by simp [reductionNumSegments]
    exact (activeInfStageSet s ε).image fun i ↦
      { counts := fun _ ↦ Fintype.card V
        deadlines := fun _ ↦ (1 + ε) ^ i
        counts_mono := fun _ _ _ ↦ le_rfl
        counts_le := fun _ ↦ le_rfl
        deadlines_mono := fun _ _ _ ↦ le_rfl
        deadlines_nonneg := fun _ ↦ (zpow_pos (by linarith) _).le }
  · set ε' := reductionEps ε
    have hε' : 0 < ε' := reductionEps_pos hε
    set k := lossK p.toReal ε'
    have hnum : reductionNumSegments p ε = k + 1 := by simp [reductionNumSegments, htop, k, ε']
    exact hnum ▸ Finset.univ.biUnion fun j : Fin k ↦
      (activeStageSet s 1 ε' k j).biUnion fun i ↦
        Finset.univ.image fun c : MonoCountTuple (Fintype.card V) k ↦
          reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2

/-- **Strongly polynomial query count and constant deadline ratio (`Theorem \ref{thm:reduction}`,
`main.tex:401-404`)**: Every segmented-TSP query issued by the reduction has strictly positive
deadlines with ratio `t_max / t_min ≤ reductionDeadlineRatio p ε`, and the total number of queries
is strongly polynomial in `|V|` (zero dependence on metric distances). -/
theorem theorem_reduction_query_count (s : V) (p : ℝ≥0∞) (ε : ℝ) (hε : 0 < ε) :
    (∀ inst ∈ reductionQueries s p ε hε,
      (∀ r, 0 < inst.deadlines r) ∧
      (∀ r₁ r₂, inst.deadlines r₁ ≤ reductionDeadlineRatio p ε * inst.deadlines r₂)) ∧
    (p = ⊤ → (reductionQueries s p ε hε).card ≤
      Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 5)) ∧
    (p ≠ ⊤ →
      let k := lossK p.toReal (reductionEps ε)
      (reductionQueries s p ε hε).card ≤
        k * (Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
          (Fintype.card V + 1) ^ (k + 1)) := by
  classical
  by_cases htop : p = ⊤
  · subst htop
    refine ⟨?_, ?_, fun h ↦ absurd rfl h⟩
    · intro inst hinst
      unfold reductionQueries at hinst
      simp only [↓reduceDIte, Finset.mem_image] at hinst
      obtain ⟨i, _, rfl⟩ := hinst
      refine ⟨fun _ ↦ zpow_pos (by linarith) _, fun _ _ ↦ ?_⟩
      simp [reductionDeadlineRatio]
    · intro _
      unfold reductionQueries
      simp only [↓reduceDIte]
      refine Finset.card_image_le.trans ?_
      unfold activeInfStageSet
      set span : ℕ := ⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 4
      calc ((Finset.univ.filter fun v : V ↦ 0 < dist s v).biUnion _).card
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : V ↦ 0 < dist s v), (span + 1) := by
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ ?_)
            rw [Int.card_Icc]; omega
        _ = (Finset.univ.filter fun v : V ↦ 0 < dist s v).card * (span + 1) := by simp
        _ ≤ Fintype.card V * (span + 1) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  · set ε' := reductionEps ε
    have hε' : 0 < ε' := reductionEps_pos hε
    set k := lossK p.toReal ε'
    have hnum : reductionNumSegments p ε = k + 1 := by simp [reductionNumSegments, htop, k, ε']
    have hrat : reductionDeadlineRatio p ε = (1 + ε') ^ k := by
      simp [reductionDeadlineRatio, htop, k, ε']
    refine ⟨?_, fun h ↦ absurd h htop, fun _ ↦ ?_⟩
    · have hmem_tr : ∀ {m n : ℕ} (h : m = n) (S : Finset (SegmentedTSPInstance V s m))
          (inst : SegmentedTSPInstance V s n),
          inst ∈ (h ▸ S : Finset (SegmentedTSPInstance V s n)) →
          (∀ x ∈ S, (∀ r : Fin m, 0 < x.deadlines r) ∧
            ∀ r₁ r₂ : Fin m, x.deadlines r₁ ≤ reductionDeadlineRatio p ε * x.deadlines r₂) →
          (∀ r : Fin n, 0 < inst.deadlines r) ∧
            ∀ r₁ r₂ : Fin n,
              inst.deadlines r₁ ≤ reductionDeadlineRatio p ε * inst.deadlines r₂ := by
        intro m n h; subst h; exact fun S inst hi hall ↦ hall inst hi
      intro inst hinst
      unfold reductionQueries at hinst
      simp only [htop, ↓reduceDIte] at hinst
      refine hmem_tr hnum.symm _ inst hinst fun x hx ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hx
      obtain ⟨j, i, _, c, rfl⟩ := hx
      have hsp := reductionStageQuery_deadlines_spec s 1 ε' hε' zero_lt_one k j i c.1 c.2
      refine ⟨hsp.1, fun r₁ r₂ ↦ ?_⟩
      rw [hrat]
      have h1 : (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines r₁ ≤
          (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines (Fin.last k) :=
        (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines_mono (Fin.le_last r₁)
      have h2 : (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines 0 ≤
          (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines r₂ :=
        (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines_mono (Fin.zero_le r₂)
      have hpow_nn : (0 : ℝ) ≤ (1 + ε') ^ k := by positivity
      calc _ ≤ _ := h1
        _ = (1 + ε') ^ k * (reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).deadlines 0 :=
            hsp.2.2.2
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hpow_nn
    · unfold reductionQueries
      simp only [htop, ↓reduceDIte]
      have hcard_tr : ∀ {m n : ℕ} (h : m = n) (S : Finset (SegmentedTSPInstance V s m)),
          (h ▸ S : Finset (SegmentedTSPInstance V s n)).card = S.card := by
        intro m n h; subst h; intro S; rfl
      rw [hcard_tr hnum.symm]
      have hmono_card : (Finset.univ : Finset (MonoCountTuple (Fintype.card V) k)).card ≤
          (Fintype.card V + 1) ^ (k + 1) := by
        have h1 : Fintype.card (MonoCountTuple (Fintype.card V) k) ≤
            Fintype.card (Fin (k + 1) → Fin (Fintype.card V + 1)) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        simpa [Fintype.card_pi] using h1
      calc _ ≤ ∑ j : Fin k, ((activeStageSet s 1 ε' k j).biUnion fun i ↦
              Finset.univ.image fun c : MonoCountTuple (Fintype.card V) k ↦
                reductionStageQuery s 1 ε' hε' zero_lt_one k j i c.1 c.2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j : Fin k, ∑ _i ∈ activeStageSet s 1 ε' k j, (Fintype.card V + 1) ^ (k + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hmono_card)
        _ ≤ ∑ _j : Fin k,
              (Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
                (Fintype.card V + 1) ^ (k + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_activeStageSet_le s 1 ε' k j)
        _ = k * (Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
              (Fintype.card V + 1) ^ (k + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **Theorem `thm:reduction` (`main.tex:401-404, 598-630`)**: For every `1 ≤ p ≤ ∞`, `ε > 0`,
`α > 0`, and any `α`-approximate solver for `reductionNumSegments p ε`-segmented TSP on `(V, s)`
(called only on instances in `reductionQueries s p ε hε`), there exists a constructively
reconstructed route `σ : Route V s` achieving `lpCost p σ ≤ (1 + ε) * α * optLp p s`. -/
theorem theorem_reduction_approx {s : V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α)
    (solver : SegmentedTSPSolver V s (reductionNumSegments p ε) α) :
    ∃ σ : Route V s, lpCost p σ ≤ (1 + ε) * α * optLp p s := by
  classical
  obtain ⟨σopt, hopt_eq, _⟩ := exists_optLp p s
  by_cases hpos : ∃ v : V, 0 < dist s v
  · by_cases htop : p = ⊤
    · -- `p = ∞`: 1-segment search over `activeInfStageSet s ε`.
      subst htop
      have hnum : reductionNumSegments ⊤ ε = 1 := by simp [reductionNumSegments]
      let solver1 : SegmentedTSPSolver V s 1 α := hnum ▸ solver
      have hopt_pos : 0 < optLp ⊤ s := by
        obtain ⟨v, hv⟩ := hpos
        rw [← hopt_eq, lpCost_top_eq_ciSup]
        have hle := le_ciSup (Set.Finite.bddAbove (Set.finite_range (visitTime σopt))) v
        have hd := dist_start_le_stepTime σopt (σopt.order.symm v)
        rw [← visitTime_eq_stepTime_symm, Equiv.apply_symm_apply] at hd
        linarith
      have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
      set last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
      have hlast_eq : stepTime σopt last = optLp ⊤ s := by
        rw [← hopt_eq, ← pathTspCost_eq_lpCost]
        exact (pathTspCost_eq_last_stepTime σopt).symm
      obtain ⟨v, hv_pos, hlo, hhi⟩ := exists_dist_sandwich_stepTime σopt last (hlast_eq ▸ hopt_pos)
      rw [hlast_eq] at hlo hhi
      have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      set i : ℤ := ⌈Real.log (optLp ⊤ s) / Real.log (1 + ε)⌉
      have hi_le : optLp ⊤ s ≤ (1 + ε) ^ i := by
        have h1 := Int.le_ceil (Real.log (optLp ⊤ s) / Real.log (1 + ε))
        have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog1ε).mp h1)
        rw [Real.exp_log hopt_pos, mul_comm (i : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
        exact hexp
      have hi_lt : (1 + ε) ^ i < (1 + ε) * optLp ⊤ s := by
        have h1 := Int.ceil_lt_add_one (Real.log (optLp ⊤ s) / Real.log (1 + ε))
        have hmul : (i : ℝ) * Real.log (1 + ε) < Real.log (optLp ⊤ s) + Real.log (1 + ε) := by
          have := (lt_div_iff₀ hlog1ε).mp (show (i : ℝ) - 1 < _ by linarith)
          linarith
        have hexp := Real.exp_lt_exp.mpr hmul
        rw [Real.exp_add, Real.exp_log hopt_pos, Real.exp_log (by linarith), mul_comm (i : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
        linarith
      let inst : SegmentedTSPInstance V s 1 :=
        { counts := fun _ ↦ Fintype.card V
          deadlines := fun _ ↦ (1 + ε) ^ i
          counts_mono := fun _ _ _ ↦ le_rfl
          counts_le := fun _ ↦ le_rfl
          deadlines_mono := fun _ _ _ ↦ le_rfl
          deadlines_nonneg := fun _ ↦ (zpow_pos (by linarith) _).le }
      have hfeas : inst.IsFeasible := by
        refine ⟨σopt, fun _ _ ↦ ?_⟩
        simp only [inst, one_mul]
        exact hlast_eq.le.trans hi_le
      have hsome := solver1.complete inst hfeas
      cases hsol : solver1.solve inst with
      | none => simp [hsol] at hsome
      | some σ =>
        refine ⟨σ, ?_⟩
        have hsat := solver1.sound inst σ hsol ⟨0, Nat.zero_lt_one⟩ hn_pos
        change stepTime σ last ≤ α * (1 + ε) ^ i at hsat
        rw [← pathTspCost_eq_lpCost, pathTspCost_eq_last_stepTime]
        nlinarith [hi_lt]
    · -- Finite `1 ≤ p < ∞`: full Section 2 DP over shifts `j : Fin k`.
      have hp1 : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono htop Fact.out
      have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      set ε' := reductionEps ε
      have hε' : 0 < ε' := reductionEps_pos hε
      set k := lossK p.toReal ε'
      have hk_pos : 0 < k := lossK_pos p.toReal ε'
      have hc3 : 3 ≤ (1 + ε') ^ k := three_le_one_add_pow_lossK hε'
      have hnum : reductionNumSegments p ε = k + 1 := by simp [reductionNumSegments, htop, k, ε']
      let solverK : SegmentedTSPSolver V s (k + 1) α := hnum ▸ solver
      -- For each `j : Fin k` and rank `a` with `stepTime σopt a > 0`, pick stage `iOf j a`.
      have hex_stage : ∀ (j : Fin k) (a : Fin (Fintype.card V)), 0 < stepTime σopt a →
          ∃ i ∈ activeStageSet s 1 ε' k j,
            stageThreshold 1 ε' k j (i - 1) < stepTime σopt a ∧
            stepTime σopt a ≤ stageThreshold 1 ε' k j i := fun j a hst ↦ by
        obtain ⟨v, hv, hlo, hhi⟩ := exists_dist_sandwich_stepTime σopt a hst
        exact exists_stage_mem_activeStageSet zero_lt_one hε' hc3 j hv hlo hhi
      let iOf (j : Fin k) (a : Fin (Fintype.card V)) : ℤ :=
        if h : 0 < stepTime σopt a then (hex_stage j a h).choose else 0
      have hi_spec : ∀ j a, 0 < stepTime σopt a →
          iOf j a ∈ activeStageSet s 1 ε' k j ∧
          stageThreshold 1 ε' k j (iOf j a - 1) < stepTime σopt a ∧
          stepTime σopt a ≤ stageThreshold 1 ε' k j (iOf j a) := fun j a hst ↦ by
        simp only [iOf, hst, ↓reduceDIte]
        exact (hex_stage j a hst).choose_spec
      -- Averaging over `j : Fin k` picks a shift `jBest` with modified cost `≤ (1 + ε') * opt^p`.
      have havg_sum :
          (∑ j : Fin k, ∑ a : Fin (Fintype.card V),
            if stepTime σopt a = 0 then (0 : ℝ)
            else (stepTime σopt a + 3 * stageThreshold 1 ε' k j (iOf j a - 1)) ^ p.toReal) /
            (k : ℝ) ≤ (1 + ε') * (optLp p s) ^ p.toReal := by
        rw [Finset.sum_comm, Finset.sum_div, ← hopt_eq, lpCost_rpow_eq_sum hp0,
          sum_visitTime_eq_sum_stepTime σopt (fun x ↦ x ^ p.toReal), Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rcases (stepTime_nonneg σopt a).eq_or_lt with h0 | hst
        · simp [← h0, Real.zero_rpow hp0.ne']
        · have hne : stepTime σopt a ≠ 0 := hst.ne'
          simp only [hne, ↓reduceIte]
          exact randomShift_perValue_bound zero_lt_one hε' hp1 hst (fun j ↦ iOf j a)
            (fun j ↦ (hi_spec j a hst).2.1)
      have hex_j : ∃ j : Fin k,
          (∑ a : Fin (Fintype.card V),
            if stepTime σopt a = 0 then (0 : ℝ)
            else (stepTime σopt a + 3 * stageThreshold 1 ε' k j (iOf j a - 1)) ^ p.toReal) ≤
          (1 + ε') * (optLp p s) ^ p.toReal := by
        by_contra hall
        push Not at hall
        have hlt : (k : ℝ) * ((1 + ε') * (optLp p s) ^ p.toReal) <
            ∑ j : Fin k, ∑ a : Fin (Fintype.card V),
              if stepTime σopt a = 0 then (0 : ℝ)
              else (stepTime σopt a + 3 * stageThreshold 1 ε' k j (iOf j a - 1)) ^ p.toReal := by
          have hs := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) (fun j _ ↦ hall j)
          simpa [Finset.sum_const, nsmul_eq_mul] using hs
        have hdiv := (div_le_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk_pos)).mp havg_sum
        linarith
      obtain ⟨j, hj_le⟩ := hex_j
      -- Run `reductionDPTable` on `stRev := ((activeStageSet s 1 ε' k j).sort (· ≤ ·)).reverse`.
      let stRev := ((activeStageSet s 1 ε' k j).sort (· ≤ ·)).reverse
      have hpw_st : stRev.Pairwise (· > ·) := by
        dsimp only [stRev]
        rw [List.pairwise_reverse]
        exact ((Finset.pairwise_sort (activeStageSet s 1 ε' k j) (· ≤ ·)).and
          (Finset.sort_nodup (activeStageSet s 1 ε' k j) (· ≤ ·))).imp fun h ↦
            lt_of_le_of_ne h.1 h.2
      have hall_in : ∀ x ∈ stRev, x ∈ activeStageSet s 1 ε' k j := fun x hx ↦
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hx)
      have hdown : ∀ x ∈ activeStageSet s 1 ε' k j, stageHeadLe x stRev → x ∈ stRev := by
        intro x hx _
        exact List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
      -- Every vertex of `σopt` is covered by the final stage of `stRev`.
      have hfilter_univ : (Finset.univ.filter fun a : Fin (Fintype.card V) ↦
          stepTimeInStage σopt 1 ε' k j a stRev) = Finset.univ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        generalize hst : stRev = l
        cases l with
        | nil =>
          dsimp only [stepTimeInStage]
          rcases (stepTime_nonneg σopt a).eq_or_lt with h0 | hpos_a
          · exact h0.symm
          · have hmem := (hi_spec j a hpos_a).1
            have hmem_rev : iOf j a ∈ stRev :=
              List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hmem)
            rw [hst] at hmem_rev; cases hmem_rev
        | cons iLast rest' =>
          dsimp only [stepTimeInStage]
          rcases (stepTime_nonneg σopt a).eq_or_lt with h0 | hpos_a
          · rw [← h0]; exact (stageThreshold_pos zero_lt_one hε' j iLast).le
          · obtain ⟨hi_mem, _, hi_le⟩ := hi_spec j a hpos_a
            have hmem_rev : iOf j a ∈ iLast :: rest' :=
              hst ▸ List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hi_mem)
            rcases List.mem_cons.mp hmem_rev with rfl | hmr
            · exact hi_le
            · have hpw' : (iLast :: rest').Pairwise (· > ·) := hst ▸ hpw_st
              have hlt : iOf j a < iLast := (List.pairwise_cons.mp hpw').1 (iOf j a) hmr
              exact hi_le.trans (stageThreshold_mono zero_lt_one hε' j hlt.le)
      -- Combine completeness and soundness!
      obtain ⟨cost, ws, hdp_eq, hcost_le⟩ := reductionDPTable_complete solverK hp1 hε' zero_lt_one
        j σopt (iOf j) (hi_spec j) stRev hpw_st hall_in hdown
      rw [hfilter_univ] at hcost_le
      have hdAt_eq : (⟨(Finset.univ.filter fun a : Fin (Fintype.card V) ↦
          stepTimeInStage σopt 1 ε' k j a stRev).card,
          Nat.lt_succ_of_le
            ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩ :
          Fin (Fintype.card V + 1)) = Fin.last (Fintype.card V) := by
        apply Fin.ext; simp [hfilter_univ]
      rw [hdAt_eq] at hdp_eq
      obtain ⟨hws_all, _, B, hB_nn, hB_sum, hB_pre⟩ :=
        reductionDPTable_sound hα solverK hp1 hε' zero_lt_one hc3 j stRev hpw_st
          (Fin.last (Fintype.card V)) cost ws hdp_eq
      set σOut := shortcutWalk (joinClosedWalks s ws)
        (joinClosedWalks_head s ws fun u hu ↦ (hws_all u hu).1)
      refine ⟨σOut, ?_⟩
      -- Bound `(lpCost p σOut)^p ≤ α^p * cost ≤ (α * (1 + ε')^2 * opt)^p`.
      have hpow_le : (lpCost p σOut) ^ p.toReal ≤
          ((1 + ε) * α * optLp p s) ^ p.toReal := by
        have hstep_B : ∀ a : Fin (Fintype.card V), stepTime σOut a ≤ B a := fun a ↦ by
          obtain ⟨pre, suf, hsp, hcard, hlen⟩ := hB_pre a
          exact (stepTime_shortcutWalk_le_of_prefix_card
            (joinClosedWalks_head s ws fun u hu ↦ (hws_all u hu).1)
            hsp hcard a (Nat.lt_succ_self a.val)).trans hlen
        have hsum_out : (lpCost p σOut) ^ p.toReal ≤ α ^ p.toReal * cost := by
          rw [lpCost_rpow_eq_sum hp0, sum_visitTime_eq_sum_stepTime σOut (fun x ↦ x ^ p.toReal)]
          exact (Finset.sum_le_sum fun a _ ↦
            Real.rpow_le_rpow (stepTime_nonneg _ _) (hstep_B a) hp0.le).trans hB_sum
        have h1ε'_le : 1 + ε' ≤ (1 + ε') ^ p.toReal := by
          conv_lhs => rw [← Real.rpow_one (1 + ε')]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
        have hcost_opt : cost ≤ ((1 + ε') ^ 2) ^ p.toReal * (optLp p s) ^ p.toReal := by
          have h1 : cost ≤ (1 + ε') ^ p.toReal * ((1 + ε') * (optLp p s) ^ p.toReal) :=
            hcost_le.trans (mul_le_mul_of_nonneg_left hj_le (Real.rpow_nonneg (by linarith) _))
          have h2 : (1 + ε') ^ p.toReal * ((1 + ε') * (optLp p s) ^ p.toReal) ≤
              (1 + ε') ^ p.toReal * ((1 + ε') ^ p.toReal * (optLp p s) ^ p.toReal) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1ε'_le (Real.rpow_nonneg (optLp_nonneg p s) _))
              (Real.rpow_nonneg (by linarith) _)
          have h3 : (1 + ε') ^ p.toReal * (1 + ε') ^ p.toReal = ((1 + ε') ^ 2) ^ p.toReal := by
            rw [sq, Real.mul_rpow (by linarith) (by linarith)]
          conv_rhs at h2 => rw [← mul_assoc, h3]
          exact h1.trans h2
        have hsq_le : ((1 + ε') ^ 2) ^ p.toReal ≤ (1 + ε) ^ p.toReal :=
          Real.rpow_le_rpow (by positivity) (one_add_reductionEps_sq_le hε) hp0.le
        calc (lpCost p σOut) ^ p.toReal
            ≤ α ^ p.toReal * cost := hsum_out
          _ ≤ α ^ p.toReal * (((1 + ε') ^ 2) ^ p.toReal * (optLp p s) ^ p.toReal) :=
              mul_le_mul_of_nonneg_left hcost_opt (Real.rpow_nonneg hα.le _)
          _ ≤ α ^ p.toReal * ((1 + ε) ^ p.toReal * (optLp p s) ^ p.toReal) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg (optLp_nonneg p s) _))
                (Real.rpow_nonneg hα.le _)
          _ = ((1 + ε) * α * optLp p s) ^ p.toReal := by
              rw [Real.mul_rpow (by positivity) (optLp_nonneg p s),
                Real.mul_rpow (by linarith) hα.le]
              ring
      have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (lpCost_nonneg p σOut) _) hpow_le
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (lpCost_nonneg p σOut), ← Real.rpow_mul (by
        have := optLp_nonneg p s; positivity),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hinv
      exact hinv
  · -- Degenerate case: all distances from `s` are `0`.
    refine ⟨σopt, ?_⟩
    have hzero : ∀ v : V, dist s v = 0 := fun v ↦ by
      by_contra hne; exact hpos ⟨v, lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩
    have hvt0 : ∀ v : V, visitTime σopt v = 0 := fun v ↦ by
      rw [visitTime_eq_stepTime_symm, stepTime_eq_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have htri := dist_triangle (σopt.order ⟨j.val, by omega⟩) s
        (σopt.order ⟨j.val + 1, by omega⟩)
      rw [dist_comm _ s, hzero, hzero, add_zero] at htri
      exact le_antisymm htri dist_nonneg
    have hcost0 : lpCost p σopt = 0 := by
      rw [lpCost_eq_lpSeminorm]
      have hfn : visitTime σopt = 0 := funext hvt0
      rw [hfn, map_zero]
    rw [hcost0]
    have := optLp_nonneg p s
    positivity

end ReductionDPBody

end Papers.arxiv_2107_10454

