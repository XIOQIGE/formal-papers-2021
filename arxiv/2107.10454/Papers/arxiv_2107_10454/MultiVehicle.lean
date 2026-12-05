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

public import Papers.arxiv_2107_10454.MultiVehicleLoss

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Vehicle DP Reduction from $L_p$-TSP to Segmented-TSP (`main.tex:787-791`)

This module proves the multi-vehicle DP reduction and strongly polynomial query-count bound of
Section 5 (`arXiv:2107.10454`), building on `Papers.«arxiv-2107.10454».MultiVehicleLoss`:

* `mvReductionStageQuery`, `mvReductionDPStep`, `mvReductionDPTable`.
* `mvReductionQueries`, `multiVehicle_reduction_query_count`: strongly polynomial query count in
  `m` and `|V|`, independent of metric aspect ratio.
* `multiVehicle_reduction_approx`: constructive `(1 + ε) * α`-approximation for multi-vehicle
  $L_p$-TSP for all `1 ≤ p ≤ ∞` and arbitrary start depots `starts : Fin m → V`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Multi-Vehicle DP Reduction & Strongly Polynomial Query Count (`main.tex:787-791`) -/

section MultiVehicleReduction

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Stage query for multi-vehicle segmented-TSP at stage `i`, shift `j`, and monotone count tuple
`c : Fin (k + 1) → Fin (|V| + 1)`. -/
noncomputable def mvReductionStageQuery {m : ℕ} (starts : Fin m → V)
    (b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (k : ℕ) (j : Fin k) (i : ℤ)
    (c : Fin (k + 1) → Fin (Fintype.card V + 1)) (hc : Monotone c) :
    MultiVehicleSegmentedTSPInstance V starts (k + 1) where
  counts r := (c r).val
  deadlines r := b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + (r.val : ℤ))
  counts_mono r₁ r₂ hr := hc hr
  counts_le r := Nat.le_of_lt_succ (c r).isLt
  deadlines_mono r₁ r₂ hr :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by omega)) hb₀.le
  deadlines_nonneg r := (mul_pos hb₀ (zpow_pos (by linarith) _)).le

end MultiVehicleReduction

/-- Multi-vehicle DP table entry: `none` if unreachable, or `some (cost, perVehicleClosedWalks)`. -/
abbrev MVReductionDPTable (V : Type*) [Fintype V] (m : ℕ) :=
  Fin (Fintype.card V + 1) → Option (ℝ × (Fin m → List (List V)))

section MultiVehicleReductionBody

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

private noncomputable def mvReductionDPCands {m k : ℕ} {starts : Fin m → V} {α : ℝ}
    (solver : MultiVehicleSegmentedTSPSolver V starts (k + 1) α)
    (b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) (i : ℤ)
    (prev : MVReductionDPTable V m) (d : Fin (Fintype.card V + 1)) :
    Finset (MonoCountTuple (Fintype.card V) k) := by
  classical
  exact Finset.univ.filter fun c ↦
    c.1 (Fin.last k) = d ∧
    (prev (c.1 0)).isSome ∧
    (solver.solve (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i c.1 c.2)).isSome

private noncomputable def mvReductionDPVal {m k : ℕ} (pReal b₀ ε' : ℝ) (j : Fin k) (i : ℤ)
    (prev : MVReductionDPTable V m) (c : MonoCountTuple (Fintype.card V) k) : ℝ :=
  match prev (c.1 0) with
  | some (cost, _) => cost + reductionIncCost pReal b₀ ε' k j i c.1
  | none => 0

private def mvStageHeadLe (x : ℤ) : List ℤ → Prop
  | [] => False
  | iLast :: _ => x ≤ iLast

private def mvVisitTimeInStage {m : ℕ} {starts : Fin m → V} (R : MultiVehicleRoute V starts)
    (b₀ ε' : ℝ) (k : ℕ) (j : Fin k) (v : V) : List ℤ → Prop
  | [] => mvVisitTime R v = 0
  | iLast :: _ => mvVisitTime R v ≤ stageThreshold b₀ ε' k j iLast

/-- One multi-vehicle DP transition step processing active stage `i`. -/
noncomputable def mvReductionDPStep {m k : ℕ} {starts : Fin m → V} {α : ℝ}
    (solver : MultiVehicleSegmentedTSPSolver V starts (k + 1) α)
    (pReal b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) (i : ℤ)
    (prev : MVReductionDPTable V m) : MVReductionDPTable V m := fun d ↦
  let cands := mvReductionDPCands solver b₀ ε' hε' hb₀ j i prev d
  if hne : cands.Nonempty then
    let cBest :=
      (Finset.exists_min_image cands (mvReductionDPVal pReal b₀ ε' j i prev) hne).choose
    match prev (cBest.1 0),
        solver.solve (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
    | some (cost, ws), some R_i =>
      some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
        fun q ↦ ws q ++ [walkPrefixClosed (R_i.walks q) (starts q)
          (α * stageThreshold b₀ ε' k j i)])
    | _, _ => none
  else none

/-- Full multi-vehicle DP table across the stage list `stRev` (newest stage at head). -/
noncomputable def mvReductionDPTable {m k : ℕ} {starts : Fin m → V} {α : ℝ}
    (solver : MultiVehicleSegmentedTSPSolver V starts (k + 1) α)
    (pReal b₀ ε' : ℝ) (hε' : 0 < ε') (hb₀ : 0 < b₀) (j : Fin k) :
    List ℤ → MVReductionDPTable V m
  | [] => fun d ↦
      if d.val ≤ (Finset.univ.filter fun v : V ↦ ∃ q : Fin m, dist (starts q) v = 0).card then
        some (0, fun q ↦ [zeroClusterWalk (starts q)])
      else none
  | i :: rest =>
      mvReductionDPStep solver pReal b₀ ε' hε' hb₀ j i
        (mvReductionDPTable solver pReal b₀ ε' hε' hb₀ j rest)

/-- Finite set of all multi-vehicle segmented-TSP queries (`main.tex:791`). -/
noncomputable def mvReductionQueries {m : ℕ} (starts : Fin m → V)
    (p : ℝ≥0∞) (ε : ℝ) (hε : 0 < ε) :
    Finset (MultiVehicleSegmentedTSPInstance V starts (reductionNumSegments p ε)) := by
  classical
  exact if htop : p = ⊤ then
    have hnum : 1 = reductionNumSegments p ε := by rw [htop, reductionNumSegments_top]
    hnum ▸ (Finset.univ.biUnion fun q : Fin m ↦ activeInfStageSet (starts q) ε).image fun i ↦
      { counts := fun _ ↦ Fintype.card V
        deadlines := fun _ ↦ (1 + ε) ^ i
        counts_mono := fun _ _ _ ↦ le_rfl
        counts_le := fun _ ↦ le_rfl
        deadlines_mono := fun _ _ _ ↦ le_rfl
        deadlines_nonneg := fun _ ↦ (zpow_pos (by linarith) _).le }
  else
    let ε' := reductionEps ε
    have hε' : 0 < ε' := reductionEps_pos hε
    let k := lossK p.toReal ε'
    have hnum : k + 1 = reductionNumSegments p ε := (reductionNumSegments_of_ne_top htop ε).symm
    hnum ▸ Finset.univ.biUnion fun j : Fin k ↦
      (mvActiveStageSet starts 1 ε' k j).biUnion fun i ↦
        Finset.univ.image fun c : MonoCountTuple (Fintype.card V) k ↦
          mvReductionStageQuery starts 1 ε' hε' zero_lt_one k j i c.1 c.2

/-- **Strongly polynomial query-count bound for multi-vehicle reduction (`main.tex:787-791`)**:
the number of multi-vehicle segmented-TSP queries is polynomial in `m` and `n = |V|` (for fixed
`p, ε`), independent of the metric aspect ratio. -/
theorem multiVehicle_reduction_query_count {m : ℕ} (starts : Fin m → V)
    (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    (p = ⊤ → (mvReductionQueries starts p ε hε).card ≤
      m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 5)) ∧
    (p ≠ ⊤ →
      let k := lossK p.toReal (reductionEps ε)
      (mvReductionQueries starts p ε hε).card ≤
        k * (m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
          (Fintype.card V + 1) ^ (k + 1)) := by
  classical
  have hcard_tr : ∀ {a b : ℕ} (h : a = b)
      (S : Finset (MultiVehicleSegmentedTSPInstance V starts a)),
      (h ▸ S : Finset (MultiVehicleSegmentedTSPInstance V starts b)).card = S.card := by
    intro a b h; subst h; intro S; rfl
  constructor
  · intro htop
    subst htop
    unfold mvReductionQueries
    simp only [↓reduceDIte]
    rw [hcard_tr _]
    calc _ ≤ (Finset.univ.biUnion fun q : Fin m ↦ activeInfStageSet (starts q) ε).card :=
          Finset.card_image_le
      _ ≤ ∑ q : Fin m, (activeInfStageSet (starts q) ε).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Fin m,
            Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 5) :=
          Finset.sum_le_sum fun q _ ↦ card_activeInfStageSet_le (starts q) ε
      _ = m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log (1 + ε)⌉₊ + 5) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  · intro htop
    dsimp only
    let ε' := reductionEps ε
    have hε' : 0 < ε' := reductionEps_pos hε
    let k := lossK p.toReal ε'
    unfold mvReductionQueries
    simp only [htop, ↓reduceDIte]
    have hnum : k + 1 = reductionNumSegments p ε := (reductionNumSegments_of_ne_top htop ε).symm
    rw [hcard_tr hnum]
    have hmono_card : (Finset.univ : Finset (MonoCountTuple (Fintype.card V) k)).card ≤
        (Fintype.card V + 1) ^ (k + 1) := by
      have h1 : Fintype.card (MonoCountTuple (Fintype.card V) k) ≤
          Fintype.card (Fin (k + 1) → Fin (Fintype.card V + 1)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      simpa [Fintype.card_pi] using h1
    calc _ ≤ ∑ j : Fin k, ((mvActiveStageSet starts 1 ε' k j).biUnion fun i ↦
            Finset.univ.image fun c : MonoCountTuple (Fintype.card V) k ↦
              mvReductionStageQuery starts 1 ε' hε' zero_lt_one k j i c.1 c.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin k, ∑ _i ∈ mvActiveStageSet starts 1 ε' k j, (Fintype.card V + 1) ^ (k + 1) :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hmono_card)
      _ ≤ ∑ _j : Fin k,
            (m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
              (Fintype.card V + 1) ^ (k + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_mvActiveStageSet_le starts 1 ε' k j)
      _ = k * (m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5)) *
            (Fintype.card V + 1) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Soundness invariant for `mvReductionDPTable`: every reachable entry `(cost, ws)` at coverage `d`
after `stRev` builds per-vehicle closed walks `ws q` whose combined visit times (sorted by rank)
are bounded by a vector `B : Fin d.val → ℝ` with `∑ a, (B a)^p ≤ α^p * cost`. -/
private theorem mvReductionDPTable_sound [DecidableEq V] {m k : ℕ} {starts : Fin m → V} {α : ℝ}
    (hα : 0 < α) (solver : MultiVehicleSegmentedTSPSolver V starts (k + 1) α)
    {pReal b₀ ε' : ℝ} (hp1 : 1 ≤ pReal) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (hc3 : 3 ≤ (1 + ε') ^ k) (j : Fin k) :
    ∀ (stRev : List ℤ), stRev.Pairwise (· > ·) →
      ∀ (d : Fin (Fintype.card V + 1)) (cost : ℝ) (ws : Fin m → List (List V)),
        mvReductionDPTable solver pReal b₀ ε' hε' hb₀ j stRev d = some (cost, ws) →
        (∀ q, ∀ u ∈ ws q, u.head? = some (starts q) ∧ u.getLast? = some (starts q)) ∧
        (∀ q, match stRev with
          | [] => ((ws q).map walkLen).sum = 0
          | iLast :: _ => ((ws q).map walkLen).sum ≤ 3 * α * stageThreshold b₀ ε' k j iLast) ∧
        (∃ B : Fin d.val → ℝ,
          (∀ a, 0 ≤ B a) ∧
          (∑ a : Fin d.val, (B a) ^ pReal ≤ α ^ pReal * cost) ∧
          (∀ a : Fin d.val, a.val + 1 ≤
            (Finset.univ.filter fun v : V ↦ ∃ q : Fin m,
              v ∈ joinClosedWalks (starts q) (ws q) ∧
              mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) v ≤ B a).card)) := by
  classical
  have hp0 : 0 < pReal := lt_of_lt_of_le zero_lt_one hp1
  intro stRev
  induction stRev with
  | nil =>
    intro _ d cost ws heq
    unfold mvReductionDPTable at heq
    split_ifs at heq with hd0
    injection heq with hpair
    have hcost : cost = 0 := (Prod.mk.inj hpair).1.symm
    have hws : ws = fun q ↦ [zeroClusterWalk (starts q)] := (Prod.mk.inj hpair).2.symm
    subst hcost; subst hws
    refine ⟨fun q u hu ↦ by
        simp only [List.mem_singleton] at hu; subst hu
        exact ⟨(zeroClusterWalk_spec (starts q)).1, (zeroClusterWalk_spec (starts q)).2.1⟩,
      fun q ↦ by simp [(zeroClusterWalk_spec (starts q)).2.2.2], ?_⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [Real.zero_rpow hp0.ne'], fun a ↦ ?_⟩
    have hsub : (Finset.univ.filter fun v : V ↦ ∃ q : Fin m, dist (starts q) v = 0) ⊆
        Finset.univ.filter fun v : V ↦ ∃ q : Fin m,
          v ∈ joinClosedWalks (starts q) [zeroClusterWalk (starts q)] ∧
          mvWalkFirstTime (joinClosedWalks (starts q) [zeroClusterWalk (starts q)]) v ≤ 0 := by
      intro v hv
      obtain ⟨q, hq0⟩ := (Finset.mem_filter.mp hv).2
      have hq_all : ∀ u ∈ [zeroClusterWalk (starts q)],
          u.head? = some (starts q) ∧ u.getLast? = some (starts q) := by
        intro u hu; simp only [List.mem_singleton] at hu; subst hu
        exact ⟨(zeroClusterWalk_spec (starts q)).1, (zeroClusterWalk_spec (starts q)).2.1⟩
      have hv_in : v ∈ joinClosedWalks (starts q) [zeroClusterWalk (starts q)] :=
        mem_joinClosedWalks_of_mem (starts q) [zeroClusterWalk (starts q)] hq_all List.mem_cons_self
          ((zeroClusterWalk_spec (starts q)).2.2.1 v hq0)
      obtain ⟨_, _, hlen⟩ := walkLen_joinClosedWalks_take_prefix (starts q)
        [zeroClusterWalk (starts q)] [] hq_all (by simp)
      have hft0 : mvWalkFirstTime (joinClosedWalks (starts q) [zeroClusterWalk (starts q)]) v ≤ 0 :=
        (mvWalkFirstTime_le_walkLen hv_in).trans (by
          rw [hlen]; simp [(zeroClusterWalk_spec (starts q)).2.2.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hv_in, hft0⟩
    have hc := Finset.card_le_card hsub
    dsimp only
    omega
  | cons i rest ih =>
    intro hpw d cost ws heq
    have hpw_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    unfold mvReductionDPTable mvReductionDPStep at heq
    dsimp only at heq
    split_ifs at heq with hne
    · let prev := mvReductionDPTable solver pReal b₀ ε' hε' hb₀ j rest
      let cands := mvReductionDPCands solver b₀ ε' hε' hb₀ j i prev d
      let val := mvReductionDPVal pReal b₀ ε' j i prev
      let cBest := (Finset.exists_min_image cands val hne).choose
      have hcBest_mem : cBest ∈ cands := (Finset.exists_min_image cands val hne).choose_spec.1
      have hcBest_prop : cBest.1 (Fin.last k) = d ∧ (prev (cBest.1 0)).isSome ∧
          (solver.solve
            (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2)).isSome := by
        unfold cands mvReductionDPCands at hcBest_mem
        exact (Finset.mem_filter.mp hcBest_mem).2
      cases hprev : prev (cBest.1 0) with
      | none => simp [hprev] at hcBest_prop
      | some pentry =>
        rcases pentry with ⟨prevCost, prevWs⟩
        cases hsol : solver.solve
            (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
        | none => simp [hsol] at hcBest_prop
        | some R_i =>
          change (match prev (cBest.1 0),
              solver.solve (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
            | some (cost, ws), some R_i =>
              some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
                fun q ↦ ws q ++ [walkPrefixClosed (R_i.walks q) (starts q)
                  (α * stageThreshold b₀ ε' k j i)])
            | _, _ => none) = some (cost, ws) at heq
          rw [hprev, hsol] at heq
          injection heq with hpair
          have hcost_eq : cost = prevCost + reductionIncCost pReal b₀ ε' k j i cBest.1 :=
            (Prod.mk.inj hpair).1.symm
          have hws_eq : ws = fun q ↦ prevWs q ++ [walkPrefixClosed (R_i.walks q) (starts q)
              (α * stageThreshold b₀ ε' k j i)] := (Prod.mk.inj hpair).2.symm
          obtain ⟨hprev_all, hprev_sum, Bprev, hBprev_nn, hBprev_sum, hBprev_card⟩ :=
            ih hpw_rest (cBest.1 0) prevCost prevWs hprev
          have hsat := solver.sound _ R_i hsol
          have hlam_i_pos : 0 < stageThreshold b₀ ε' k j i := stageThreshold_pos hb₀ hε' j i
          have hlam_im1_pos : 0 < stageThreshold b₀ ε' k j (i - 1) :=
            stageThreshold_pos hb₀ hε' j (i - 1)
          have hprev_sum_le : ∀ q : Fin m,
              ((prevWs q).map walkLen).sum ≤ 3 * α * stageThreshold b₀ ε' k j (i - 1) := by
            intro q
            cases hrest : rest with
            | nil =>
              have h0 := hprev_sum q; rw [hrest] at h0; rw [h0]; positivity
            | cons iPrev tail' =>
              have hle := hprev_sum q; rw [hrest] at hle
              have hgt : i > iPrev :=
                (List.pairwise_cons.mp (hrest ▸ hpw)).1 iPrev List.mem_cons_self
              have hmono : stageThreshold b₀ ε' k j iPrev ≤ stageThreshold b₀ ε' k j (i - 1) :=
                stageThreshold_mono hb₀ hε' j (by omega)
              nlinarith
          have hwI_spec : ∀ q : Fin m,
              let wI := walkPrefixClosed (R_i.walks q) (starts q) (α * stageThreshold b₀ ε' k j i)
              wI.head? = some (starts q) ∧ wI.getLast? = some (starts q) ∧
              walkLen wI ≤ 2 * (α * stageThreshold b₀ ε' k j i) := fun q ↦ by
            have hs := walkPrefixClosed_spec (R_i.head_eq q) (mul_pos hα hlam_i_pos).le
            exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
          have hws_all : ∀ q, ∀ u ∈ ws q,
              u.head? = some (starts q) ∧ u.getLast? = some (starts q) := by
            intro q u hu
            rw [hws_eq] at hu
            rcases List.mem_append.mp hu with h1 | h2
            · exact hprev_all q u h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨(hwI_spec q).1, (hwI_spec q).2.1⟩
          have hws_sum : ∀ q : Fin m,
              ((ws q).map walkLen).sum ≤ 3 * α * stageThreshold b₀ ε' k j i := by
            intro q
            rw [hws_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            have hscale : 3 * stageThreshold b₀ ε' k j (i - 1) ≤ stageThreshold b₀ ε' k j i := by
              rw [stageThreshold_eq, stageThreshold_eq]
              have hexp : (k : ℤ) * i - (j.val : ℤ) =
                  ((k : ℤ) * (i - 1) - (j.val : ℤ)) + (k : ℤ) := by ring
              rw [hexp, zpow_add₀ (by linarith : (1 + ε') ≠ 0), zpow_natCast]
              have hp_pos : 0 < b₀ * (1 + ε') ^ ((k : ℤ) * (i - 1) - (j.val : ℤ)) :=
                mul_pos hb₀ (zpow_pos (by linarith) _)
              nlinarith
            have h1 := hprev_sum_le q
            have h2 := (hwI_spec q).2.2
            nlinarith
          refine ⟨hws_all, hws_sum, ?_⟩
          have hc0_le_d : (cBest.1 0).val ≤ d.val := by
            have := cBest.2 (Fin.zero_le (Fin.last k))
            rw [hcBest_prop.1] at this; exact this
          let bucketOf (a : Fin d.val) (ha : (cBest.1 0).val ≤ a.val) : Fin k :=
            let S : Finset (Fin k) := Finset.univ.filter fun r ↦ a.val < (cBest.1 r.succ).val
            have hneS : S.Nonempty := by
              have hkpos : 0 < k := by
                by_contra hk0; push Not at hk0
                have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
                subst hk0'
                have h0last : (0 : Fin 1) = Fin.last 0 := rfl
                have : (cBest.1 0).val = d.val := by
                  rw [h0last, hcBest_prop.1]
                omega
              refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hls : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
                apply Fin.ext; simp; omega
              rw [hls, hcBest_prop.1]; exact a.isLt
            S.min' hneS
          have hbucket_spec : ∀ (a : Fin d.val) (ha : (cBest.1 0).val ≤ a.val),
              (cBest.1 (bucketOf a ha).castSucc).val ≤ a.val ∧
              a.val < (cBest.1 (bucketOf a ha).succ).val := by
            intro a ha
            dsimp only [bucketOf]
            set S : Finset (Fin k) := Finset.univ.filter fun r ↦ a.val < (cBest.1 r.succ).val
            have hneS : S.Nonempty := by
              have hkpos : 0 < k := by
                by_contra hk0; push Not at hk0
                have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
                subst hk0'
                have : (cBest.1 0).val = d.val := by
                  rw [show (0 : Fin 1) = Fin.last 0 from rfl, hcBest_prop.1]
                omega
              refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hls : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
                apply Fin.ext; simp; omega
              rw [hls, hcBest_prop.1]; exact a.isLt
            set r := S.min' hneS
            have hr_lt : a.val < (cBest.1 r.succ).val :=
              (Finset.mem_filter.mp (Finset.min'_mem S hneS)).2
            refine ⟨?_, hr_lt⟩
            rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
            · have hr0' : r.castSucc = 0 := Fin.ext (by simp [hr0])
              rw [hr0']; exact ha
            · let rPrev : Fin k := ⟨r.val - 1, by omega⟩
              have hnot : rPrev ∉ S := fun hm ↦ by
                have hle := Finset.min'_le S rPrev hm
                have hlt : rPrev.val < r.val := by dsimp [rPrev]; omega
                exact not_lt.mpr hle hlt
              have hge : (cBest.1 rPrev.succ).val ≤ a.val := by
                by_contra hlt'; push Not at hlt'
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
              have heq_idx : rPrev.succ = r.castSucc := Fin.ext (by dsimp [rPrev]; omega)
              rwa [heq_idx] at hge
          let dl (r : Fin (k + 1)) : ℝ :=
            b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + (r.val : ℤ))
          let B : Fin d.val → ℝ := fun a ↦
            if h : a.val < (cBest.1 0).val then Bprev ⟨a.val, h⟩
            else α * (3 * stageThreshold b₀ ε' k j (i - 1) + dl (bucketOf a (by omega)).succ)
          refine ⟨B, ?_, ?_, ?_⟩
          · intro a
            dsimp only [B]
            split_ifs with ha
            · exact hBprev_nn ⟨a.val, ha⟩
            · have hdl_pos : 0 < dl (bucketOf a (by omega)).succ :=
                mul_pos hb₀ (zpow_pos (by linarith) _)
              positivity
          · -- `∑ a, (B a)^pReal ≤ α^pReal * cost`.
            rw [hcost_eq, mul_add]
            let S1 : Finset (Fin d.val) := Finset.univ.filter fun a ↦ a.val < (cBest.1 0).val
            let S2 : Finset (Fin d.val) := Finset.univ.filter fun a ↦ (cBest.1 0).val ≤ a.val
            have hpart : ∑ a : Fin d.val, (B a) ^ pReal =
                (∑ a ∈ S1, (B a) ^ pReal) + ∑ a ∈ S2, (B a) ^ pReal := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin d.val ↦
                a.val < (cBest.1 0).val)]
              congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext a; simp [S2]
            rw [hpart]
            refine add_le_add ?_ ?_
            · have h1 : ∑ a ∈ S1, (B a) ^ pReal =
                  ∑ a : Fin (cBest.1 0).val, (Bprev a) ^ pReal := by
                refine Finset.sum_bij
                  (fun a ha ↦ (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin (cBest.1 0).val))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                  (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hc0_le_d⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
                  (fun a ha ↦ by simp [B, (Finset.mem_filter.mp ha).2])
              rw [h1]; exact hBprev_sum
            · -- Group `S2` by bucket `r : Fin k`.
              have hS2_eq : ∑ a ∈ S2, (B a) ^ pReal =
                  ∑ r : Fin k, ∑ a ∈ S2.filter (fun a ↦
                      (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val),
                    (α * (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ)) ^ pReal := by
                have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
                    (fun r : Fin k ↦ S2.filter fun a ↦
                      (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val) := by
                  intro r₁ _ r₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro a ha₁ ha₂
                  have h1 := (Finset.mem_filter.mp ha₁).2
                  have h2 := (Finset.mem_filter.mp ha₂).2
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                  · have hmono : (cBest.1 r₁.succ).val ≤ (cBest.1 r₂.castSucc).val :=
                      cBest.2 (Fin.le_def.mpr (by simp; omega))
                    omega
                  · have hmono : (cBest.1 r₂.succ).val ≤ (cBest.1 r₁.castSucc).val :=
                      cBest.2 (Fin.le_def.mpr (by simp; omega))
                    omega
                have hunion : Finset.univ.biUnion (fun r : Fin k ↦ S2.filter fun a ↦
                    (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val) = S2 := by
                  ext a
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                  constructor
                  · rintro ⟨_, ha, _⟩; exact ha
                  · intro ha
                    have hge := (Finset.mem_filter.mp ha).2
                    exact ⟨bucketOf a hge, ha, hbucket_spec a hge⟩
                conv_lhs => rw [← hunion]
                rw [Finset.sum_biUnion hdisj]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
                have haS2 := (Finset.mem_filter.mp ha).1
                have hge := (Finset.mem_filter.mp haS2).2
                have hnotlt : ¬a.val < (cBest.1 0).val := not_lt.mpr hge
                have hrb := (Finset.mem_filter.mp ha).2
                have hbk_eq : bucketOf a hge = r := by
                  have hsp := hbucket_spec a hge
                  by_contra hne_r
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hgt
                  · have hm := cBest.2 (Fin.le_def.mpr (show (bucketOf a hge).succ.val ≤
                        r.castSucc.val by simp; omega))
                    omega
                  · have hm := cBest.2 (Fin.le_def.mpr (show r.succ.val ≤
                        (bucketOf a hge).castSucc.val by simp; omega))
                    omega
                simp [B, hnotlt, hbk_eq]
              rw [hS2_eq, reductionIncCost_eq]
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard_le : (S2.filter fun a ↦
                  (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val).card ≤
                  (cBest.1 r.succ).val - (cBest.1 r.castSucc).val := by
                have hsub : (S2.filter fun a ↦
                    (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val).image
                    Fin.val ⊆ Finset.Ico (cBest.1 r.castSucc).val (cBest.1 r.succ).val := by
                  intro x hx
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                  have h1 := (Finset.mem_filter.mp ha).2
                  exact Finset.mem_Ico.mpr h1
                calc _ = ((S2.filter _).image Fin.val).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                  _ ≤ (Finset.Ico (cBest.1 r.castSucc).val (cBest.1 r.succ).val).card :=
                      Finset.card_le_card hsub
                  _ = (cBest.1 r.succ).val - (cBest.1 r.castSucc).val := Nat.card_Ico _ _
              have hdl_nn : 0 ≤ 3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ := by
                have : 0 < dl r.succ := mul_pos hb₀ (zpow_pos (by linarith) _)
                linarith
              rw [Real.mul_rpow hα.le hdl_nn]
              have hcard_real : ((S2.filter fun a ↦
                  (cBest.1 r.castSucc).val ≤ a.val ∧ a.val < (cBest.1 r.succ).val).card : ℝ) ≤
                  (((cBest.1 r.succ).val - (cBest.1 r.castSucc).val : ℕ) : ℝ) := by
                exact_mod_cast hcard_le
              have hpow_nn : 0 ≤ α ^ pReal *
                  (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ) ^ pReal := by positivity
              have h1 := mul_le_mul_of_nonneg_right hcard_real hpow_nn
              calc _ ≤ _ := h1
                _ = α ^ pReal * ((((cBest.1 r.succ).val - (cBest.1 r.castSucc).val : ℕ) : ℝ) *
                      (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ) ^ pReal) := by ring
          · -- Vertex-count witness for every `a : Fin d.val`.
            intro a
            dsimp only [B]
            split_ifs with ha
            · -- `a < cBest 0`: inherit directly from `prevWs`.
              refine (hBprev_card ⟨a.val, ha⟩).trans (Finset.card_le_card fun v hv ↦ ?_)
              obtain ⟨q, hv_in, hv_ft⟩ := (Finset.mem_filter.mp hv).2
              set wI := walkPrefixClosed (R_i.walks q) (starts q) (α * stageThreshold b₀ ε' k j i)
              obtain ⟨suf, hsuf, _⟩ := walkLen_joinClosedWalks_take_prefix (starts q) (prevWs q)
                [wI] (hprev_all q) (fun u hu ↦ by
                  simp only [List.mem_singleton] at hu; subst hu
                  exact ⟨(hwI_spec q).1, (hwI_spec q).2.1⟩)
              have hws_q : ws q = prevWs q ++ [wI] := congrFun hws_eq q
              rw [← hws_q] at hsuf
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q,
                hsuf ▸ List.mem_append_left suf hv_in, ?_⟩
              have hle_ft : mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) v ≤
                  mvWalkFirstTime (joinClosedWalks (starts q) (prevWs q)) v := by
                rw [hsuf]
                exact mvWalkFirstTime_append_left hv_in
              exact hle_ft.trans hv_ft
            · -- `a ≥ cBest 0`: at least `(cBest r.succ).val ≥ a + 1` vertices are visited in `R_i`
              -- within `α * dl r.succ`, hence inside `ws` within `3 α λ(j, i-1) + α dl r.succ`!
              set r := bucketOf a (by omega)
              have ha_lt : a.val < (cBest.1 r.succ).val := (hbucket_spec a (by omega)).2
              have hsat_r : (cBest.1 r.succ).val ≤
                  (Finset.univ.filter fun v : V ↦
                    mvVisitTime R_i v ≤ α * dl r.succ).card := hsat r.succ
              have hdl_le_i : dl r.succ ≤ stageThreshold b₀ ε' k j i := by
                rw [stageThreshold_eq]
                refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) ?_) hb₀.le
                have := r.succ.isLt; omega
              have hsub : (Finset.univ.filter fun v : V ↦ mvVisitTime R_i v ≤ α * dl r.succ) ⊆
                  Finset.univ.filter fun v : V ↦ ∃ q : Fin m,
                    v ∈ joinClosedWalks (starts q) (ws q) ∧
                    mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) v ≤
                      α * (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ) := by
                intro v hv
                have hv_le : mvVisitTime R_i v ≤ α * dl r.succ := (Finset.mem_filter.mp hv).2
                obtain ⟨q, hq_mem, hq_eq⟩ := exists_vehicle_mvVisitTime R_i v
                have hft_le_i : mvWalkFirstTime (R_i.walks q) v ≤ α * stageThreshold b₀ ε' k j i :=
                  by rw [← hq_eq]; exact hv_le.trans (mul_le_mul_of_nonneg_left hdl_le_i hα.le)
                have hpreI := walkPrefixLe_spec (R_i.head_eq q) (mul_pos hα hlam_i_pos).le
                obtain ⟨hv_preI, hft_preI⟩ := hpreI.2.2.2 v hq_mem hft_le_i
                set preI := walkPrefixLe (R_i.walks q) (starts q) (α * stageThreshold b₀ ε' k j i)
                set wI := walkPrefixClosed (R_i.walks q) (starts q) (α * stageThreshold b₀ ε' k j i)
                obtain ⟨pv0, qv0, hpvq0, hvp0⟩ := mv_exists_first_split preI hv_preI
                have hwI_split : wI = (pv0 ++ [v]) ++ (qv0 ++ [starts q]) := by
                  dsimp only [wI]
                  rw [walkPrefixClosed_eq]
                  change preI ++ [starts q] = _
                  rw [hpvq0]; simp [List.append_assoc]
                have hpv0_hd : (pv0 ++ [v]).head? = some (starts q) := by
                  have hhd_preI : preI.head? = some (starts q) := hpreI.1
                  cases hp0 : pv0 with
                  | nil =>
                    rw [hp0] at hpvq0; simp only [List.nil_append] at hpvq0 ⊢
                    rw [hpvq0] at hhd_preI; simpa using hhd_preI
                  | cons x pt =>
                    rw [hp0] at hpvq0; simp only [List.cons_append] at hpvq0 ⊢
                    rw [hpvq0] at hhd_preI; simpa using hhd_preI
                obtain ⟨tailI, hjoin_eq, hlen_eq⟩ := exists_prefix_joinClosedWalks_append
                  (prevWs q) wI (pv0 ++ [v]) (qv0 ++ [starts q]) (hprev_all q)
                  ⟨(hwI_spec q).1, (hwI_spec q).2.1⟩ hpv0_hd hwI_split
                have hws_q : ws q = prevWs q ++ [wI] := congrFun hws_eq q
                rw [← hws_q] at hjoin_eq
                have hv_in_pre : v ∈ (joinClosedWalks (starts q) (prevWs q)).dropLast ++
                    (pv0 ++ [v]) := List.mem_append_right _ (by simp)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q,
                  hjoin_eq ▸ List.mem_append_left tailI hv_in_pre, ?_⟩
                have hle_ft := mvWalkFirstTime_le_of_prefix hjoin_eq hv_in_pre
                have hft_eq0 : walkLen (pv0 ++ [v]) = mvWalkFirstTime preI v :=
                  (mvWalkFirstTime_eq_of_first_split hpvq0 hvp0).symm
                rw [hlen_eq, hft_eq0] at hle_ft
                have hps := hprev_sum_le q
                linarith [hq_eq, hft_preI, hv_le]
              have hc := hsat_r.trans (Finset.card_le_card hsub)
              omega

/-- Completeness invariant of `mvReductionDPTable`. -/
private theorem mvReductionDPTable_complete {m k : ℕ} {starts : Fin m → V} {α : ℝ}
    (solver : MultiVehicleSegmentedTSPSolver V starts (k + 1) α)
    {pReal b₀ ε' : ℝ} (hp1 : 1 ≤ pReal) (hε' : 0 < ε') (hb₀ : 0 < b₀)
    (j : Fin k) (Ropt : MultiVehicleRoute V starts)
    (iOf : V → ℤ)
    (hi_spec : ∀ v : V, 0 < mvVisitTime Ropt v →
      iOf v ∈ mvActiveStageSet starts b₀ ε' k j ∧
      stageThreshold b₀ ε' k j (iOf v - 1) < mvVisitTime Ropt v ∧
      mvVisitTime Ropt v ≤ stageThreshold b₀ ε' k j (iOf v)) :
    ∀ (stRev : List ℤ),
      stRev.Pairwise (· > ·) →
      (∀ x ∈ stRev, x ∈ mvActiveStageSet starts b₀ ε' k j) →
      (∀ x ∈ mvActiveStageSet starts b₀ ε' k j, mvStageHeadLe x stRev → x ∈ stRev) →
      let dAt : Fin (Fintype.card V + 1) :=
        ⟨(@Finset.filter _ (fun v : V ↦
            mvVisitTimeInStage Ropt b₀ ε' k j v stRev) (Classical.decPred _) Finset.univ).card,
          Nat.lt_succ_of_le (by
            classical
            exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩
      ∃ (cost : ℝ) (ws : Fin m → List (List V)),
        mvReductionDPTable solver pReal b₀ ε' hε' hb₀ j stRev dAt = some (cost, ws) ∧
        cost ≤ (1 + ε') ^ pReal *
          ∑ v ∈ @Finset.filter _ (fun v : V ↦
              mvVisitTimeInStage Ropt b₀ ε' k j v stRev) (Classical.decPred _) Finset.univ,
            @ite _ (mvVisitTime Ropt v = 0) (Classical.propDecidable _) 0
              ((mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (iOf v - 1)) ^ pReal) := by
  classical
  have hp0 : 0 < pReal := lt_of_lt_of_le zero_lt_one hp1
  intro stRev
  induction stRev with
  | nil =>
    intro _ _ _
    dsimp only [mvVisitTimeInStage]
    have hcard_le : (Finset.univ.filter fun v : V ↦ mvVisitTime Ropt v = 0).card ≤
        (Finset.univ.filter fun v : V ↦ ∃ q : Fin m, dist (starts q) v = 0).card := by
      refine Finset.card_le_card fun v hv ↦ ?_
      have hv0 := (Finset.mem_filter.mp hv).2
      obtain ⟨q, hq_mem, hq_eq⟩ := exists_vehicle_mvVisitTime Ropt v
      have hd0 : dist (starts q) v = 0 := by
        have h1 := dist_head_le_mvWalkFirstTime (Ropt.head_eq q) hq_mem
        linarith [dist_nonneg (x := starts q) (y := v)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hd0⟩
    refine ⟨0, fun q ↦ [zeroClusterWalk (starts q)], ?_, ?_⟩
    · unfold mvReductionDPTable; dsimp only
      split_ifs with h
      · rfl
      · exact absurd hcard_le h
    · have hsum_nn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ mvVisitTime Ropt v = 0),
          (if mvVisitTime Ropt v = 0 then (0 : ℝ)
          else (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (iOf v - 1)) ^ pReal) := by
        refine Finset.sum_nonneg fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) hsum_nn
  | cons i rest ih =>
    intro hpw hall_in hdown
    have hpw_rest : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hall_rest : ∀ x ∈ rest, x ∈ mvActiveStageSet starts b₀ ε' k j :=
      fun x hx ↦ hall_in x (List.mem_cons_of_mem i hx)
    have hdown_rest : ∀ x ∈ mvActiveStageSet starts b₀ ε' k j,
        mvStageHeadLe x rest → x ∈ rest := by
      intro x hx hle
      cases hrest : rest with
      | nil => rw [hrest] at hle; exact False.elim hle
      | cons iPrev tail' =>
        rw [hrest] at hle
        have hi_gt : i > iPrev := (List.pairwise_cons.mp (hrest ▸ hpw)).1 iPrev List.mem_cons_self
        have hmem := hdown x hx (by dsimp [mvStageHeadLe] at hle ⊢; omega)
        rcases List.mem_cons.mp hmem with rfl | hmr
        · dsimp [mvStageHeadLe] at hle; omega
        · rw [hrest] at hmr; exact hmr
    obtain ⟨prevCost, prevWs, hprev_eq, hprev_cost_le⟩ := ih hpw_rest hall_rest hdown_rest
    dsimp only at hprev_eq hprev_cost_le ⊢
    set Sprev : Finset V := Finset.univ.filter fun v : V ↦
      mvVisitTimeInStage Ropt b₀ ε' k j v rest
    set Scur : Finset V := Finset.univ.filter fun v : V ↦
      mvVisitTime Ropt v ≤ stageThreshold b₀ ε' k j i
    have hSprev_eq : Sprev = Finset.univ.filter fun v : V ↦
        mvVisitTime Ropt v ≤ stageThreshold b₀ ε' k j (i - 1) := by
      ext v
      simp only [Sprev, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hrest : rest with
      | nil =>
        dsimp only [mvVisitTimeInStage]
        constructor
        · intro h0; rw [h0]; exact (stageThreshold_pos hb₀ hε' j (i - 1)).le
        · intro hle
          rcases (mvVisitTime_nonneg Ropt v).eq_or_lt with h0 | hpos
          · exact h0.symm
          · obtain ⟨hi_m, hi_g, _⟩ := hi_spec v hpos
            have hi_lt : iOf v < i := by
              by_contra hge; push Not at hge
              have hmono := stageThreshold_mono hb₀ hε' j (show i - 1 ≤ iOf v - 1 by omega)
              linarith
            have hmem := hdown (iOf v) hi_m (by dsimp [mvStageHeadLe]; omega)
            rcases List.mem_cons.mp hmem with heq | hmr
            · omega
            · rw [hrest] at hmr; cases hmr
      | cons iPrev tail' =>
        dsimp only [mvVisitTimeInStage]
        have hi_gt : i > iPrev := (List.pairwise_cons.mp (hrest ▸ hpw)).1 iPrev List.mem_cons_self
        constructor
        · intro hle
          exact hle.trans (stageThreshold_mono hb₀ hε' j (by omega))
        · intro hle
          rcases (mvVisitTime_nonneg Ropt v).eq_or_lt with h0 | hpos
          · rw [← h0]; exact (stageThreshold_pos hb₀ hε' j iPrev).le
          · obtain ⟨hi_m, hi_g, hi_l⟩ := hi_spec v hpos
            have hi_lt : iOf v < i := by
              by_contra hge; push Not at hge
              have hmono := stageThreshold_mono hb₀ hε' j (show i - 1 ≤ iOf v - 1 by omega)
              linarith
            have hmem := hdown (iOf v) hi_m (by dsimp [mvStageHeadLe]; omega)
            rcases List.mem_cons.mp hmem with heq | hmr
            · omega
            · rw [hrest] at hmr
              rcases List.mem_cons.mp hmr with rfl | htail
              · exact hi_l
              · have hgt2 : iPrev > iOf v :=
                  (List.pairwise_cons.mp (hrest ▸ hpw_rest)).1 (iOf v) htail
                exact hi_l.trans (stageThreshold_mono hb₀ hε' j hgt2.le)
    let dl (r : Fin (k + 1)) : ℝ :=
      b₀ * (1 + ε') ^ ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + (r.val : ℤ))
    have hdl_mono : Monotone dl := fun r₁ r₂ hr ↦
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by linarith) (by omega)) hb₀.le
    let cFun : Fin (k + 1) → Fin (Fintype.card V + 1) := fun r ↦
      ⟨(Finset.univ.filter fun v : V ↦ mvVisitTime Ropt v ≤ dl r).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩
    have hcMono : Monotone cFun := fun r₁ r₂ hr ↦
      Fin.mk_le_mk.mpr (Finset.card_le_card fun v hv ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.trans (hdl_mono hr)⟩)
    let cOpt : MonoCountTuple (Fintype.card V) k := ⟨cFun, hcMono⟩
    have hdl0 : dl 0 = stageThreshold b₀ ε' k j (i - 1) := by
      dsimp only [dl]; rw [stageThreshold_eq]; congr 2; simp; ring
    have hdlLast : dl (Fin.last k) = stageThreshold b₀ ε' k j i := by
      dsimp only [dl]; rw [stageThreshold_eq]; congr 2; simp
    have hc0_eq : cOpt.1 0 = ⟨Sprev.card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩ := by
      apply Fin.ext; dsimp only [cOpt, cFun]; rw [hdl0, ← hSprev_eq]
    have hcLast_eq : cOpt.1 (Fin.last k) = ⟨Scur.card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩ := by
      apply Fin.ext; dsimp only [cOpt, cFun]; rw [hdlLast]
    have hfeas : (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cOpt.1 cOpt.2).IsFeasible :=
      ⟨Ropt, fun r ↦ by simp [mvReductionStageQuery, cOpt, cFun, dl]⟩
    have hsol_some := solver.complete _ hfeas
    let prev := mvReductionDPTable solver pReal b₀ ε' hε' hb₀ j rest
    let dCur : Fin (Fintype.card V + 1) :=
      ⟨Scur.card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩
    let cands := mvReductionDPCands solver b₀ ε' hε' hb₀ j i prev dCur
    have hcOpt_mem : cOpt ∈ cands := by
      unfold cands mvReductionDPCands
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcLast_eq, ?_, hsol_some⟩
      rw [hc0_eq]
      exact Option.isSome_iff_exists.mpr ⟨(prevCost, prevWs), hprev_eq⟩
    have hne : cands.Nonempty := ⟨cOpt, hcOpt_mem⟩
    let val := mvReductionDPVal pReal b₀ ε' j i prev
    let cBest := (Finset.exists_min_image cands val hne).choose
    have hcBest_mem : cBest ∈ cands := (Finset.exists_min_image cands val hne).choose_spec.1
    have hcBest_min : val cBest ≤ val cOpt :=
      (Finset.exists_min_image cands val hne).choose_spec.2 cOpt hcOpt_mem
    have hcBest_prop : cBest.1 (Fin.last k) = dCur ∧ (prev (cBest.1 0)).isSome ∧
        (solver.solve
          (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2)).isSome := by
      unfold cands mvReductionDPCands at hcBest_mem
      exact (Finset.mem_filter.mp hcBest_mem).2
    cases hprevB : prev (cBest.1 0) with
    | none => simp [hprevB] at hcBest_prop
    | some pentryB =>
      rcases pentryB with ⟨prevCostB, prevWsB⟩
      cases hsolB : solver.solve
          (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
      | none => simp [hsolB] at hcBest_prop
      | some R_iB =>
        refine ⟨prevCostB + reductionIncCost pReal b₀ ε' k j i cBest.1,
          fun q ↦ prevWsB q ++ [walkPrefixClosed (R_iB.walks q) (starts q)
            (α * stageThreshold b₀ ε' k j i)], ?_, ?_⟩
        · change mvReductionDPStep solver pReal b₀ ε' hε' hb₀ j i prev dCur = _
          unfold mvReductionDPStep
          dsimp only
          split_ifs with hne'
          · change (match prev (cBest.1 0),
                solver.solve
                  (mvReductionStageQuery starts b₀ ε' hε' hb₀ k j i cBest.1 cBest.2) with
              | some (cost, ws), some R_i =>
                some (cost + reductionIncCost pReal b₀ ε' k j i cBest.1,
                  fun q ↦ ws q ++ [walkPrefixClosed (R_i.walks q) (starts q)
                    (α * stageThreshold b₀ ε' k j i)])
              | _, _ => none) = _
            rw [hprevB, hsolB]
          · exact absurd hne hne'
        · have hvalB : val cBest = prevCostB + reductionIncCost pReal b₀ ε' k j i cBest.1 := by
            unfold val mvReductionDPVal; rw [hprevB]
          have hvalOpt : val cOpt = prevCost + reductionIncCost pReal b₀ ε' k j i cOpt.1 := by
            have hprev' : prev ⟨Sprev.card,
                Nat.lt_succ_of_le
                  ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩ =
                some (prevCost, prevWs) := hprev_eq
            unfold val mvReductionDPVal; rw [hc0_eq, hprev']
          rw [← hvalB]
          refine hcBest_min.trans ?_
          rw [hvalOpt]
          -- Bound `reductionIncCost cOpt.1` by `(1 + ε')^pReal * ∑ v ∈ Scur \ Sprev, ...`.
          have hSprev_sub : Sprev ⊆ Scur := by
            rw [hSprev_eq]
            intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hv).2.trans (stageThreshold_mono hb₀ hε' j (by omega))⟩
          have hsplit_sum :
              ∑ v ∈ Scur, (if mvVisitTime Ropt v = 0 then (0 : ℝ)
                else (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (iOf v - 1)) ^ pReal) =
              (∑ v ∈ Sprev, if mvVisitTime Ropt v = 0 then (0 : ℝ)
                else (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (iOf v - 1)) ^ pReal) +
              ∑ v ∈ Scur \ Sprev, if mvVisitTime Ropt v = 0 then (0 : ℝ)
                else (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (iOf v - 1)) ^ pReal := by
            rw [← Finset.sum_sdiff hSprev_sub, add_comm]
          change _ ≤ (1 + ε') ^ pReal * ∑ v ∈ Scur, _
          rw [hsplit_sum, mul_add]
          refine add_le_add hprev_cost_le ?_
          let Br (r : Fin k) : Finset V :=
            Finset.univ.filter fun v : V ↦ dl r.castSucc < mvVisitTime Ropt v ∧
              mvVisitTime Ropt v ≤ dl r.succ
          have hBr_card : ∀ r : Fin k,
              (cOpt.1 r.succ).val - (cOpt.1 r.castSucc).val = (Br r).card := by
            intro r
            dsimp only [cOpt, cFun]
            set A := Finset.univ.filter fun v : V ↦ mvVisitTime Ropt v ≤ dl r.castSucc
            set Bset := Finset.univ.filter fun v : V ↦ mvVisitTime Ropt v ≤ dl r.succ
            have hAB : A ⊆ Bset := fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hv).2.trans (hdl_mono (Fin.castSucc_le_succ r))⟩
            have hdiff : Bset \ A = Br r := by
              ext v
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
                A, Bset, Br, not_le, and_comm]
            rw [← hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
          have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Br := by
            intro r₁ _ r₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hm := hdl_mono (show r₁.succ ≤ r₂.castSucc from Fin.le_def.mpr (by simp; omega))
              linarith
            · have hm := hdl_mono (show r₂.succ ≤ r₁.castSucc from Fin.le_def.mpr (by simp; omega))
              linarith
          have hB_union : Finset.univ.biUnion Br = Scur \ Sprev := by
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
              hSprev_eq, Scur, Finset.mem_filter, not_le, Br]
            constructor
            · rintro ⟨r, hgt, hle⟩
              refine ⟨hle.trans (hdl_mono (Fin.le_last r.succ) |>.trans_eq hdlLast), ?_⟩
              exact lt_of_le_of_lt (hdl0.symm ▸ hdl_mono (Fin.zero_le r.castSucc)) hgt
            · rintro ⟨hle_i, hgt_im1⟩
              let Rset : Finset (Fin k) := Finset.univ.filter fun r ↦ mvVisitTime Ropt v ≤ dl r.succ
              have hneR : Rset.Nonempty := by
                have hk_pos : 0 < k := by
                  by_contra hk0; push Not at hk0
                  have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
                  subst hk0'; simp [stageThreshold_eq] at hle_i hgt_im1; linarith
                refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                have hls : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
                  apply Fin.ext; simp; omega
                rw [hls, hdlLast]; exact hle_i
              set r := Rset.min' hneR
              have hr_le := (Finset.mem_filter.mp (Finset.min'_mem Rset hneR)).2
              refine ⟨r, ?_, hr_le⟩
              rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
              · have : r.castSucc = 0 := Fin.ext (by simp [hr0])
                rw [this, hdl0]; exact hgt_im1
              · let rPrev : Fin k := ⟨r.val - 1, by omega⟩
                have hnot : rPrev ∉ Rset := fun hm ↦
                  not_lt.mpr (Fin.le_def.mp (Finset.min'_le Rset rPrev hm))
                    (show rPrev.val < r.val by dsimp [rPrev]; omega)
                have hgt' : dl rPrev.succ < mvVisitTime Ropt v := by
                  by_contra hle'; push Not at hle'
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩)
                have heq_idx : rPrev.succ = r.castSucc :=
                  Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, rPrev]; omega)
                rwa [heq_idx] at hgt'
          rw [← hB_union, Finset.sum_biUnion hB_disj, Finset.mul_sum, reductionIncCost_eq]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [hBr_card r, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨hgt_r, hle_r⟩ := (Finset.mem_filter.mp hv).2
          have hv_pos : 0 < mvVisitTime Ropt v :=
            lt_of_lt_of_le (mul_pos hb₀ (zpow_pos (by linarith) _)) hgt_r.le
          have hv_ne : mvVisitTime Ropt v ≠ 0 := hv_pos.ne'
          simp only [hv_ne, ↓reduceIte]
          have hiOf_eq : iOf v = i := by
            obtain ⟨_, hi_g, hi_l⟩ := hi_spec v hv_pos
            have hv_gt_im1 : stageThreshold b₀ ε' k j (i - 1) < mvVisitTime Ropt v :=
              lt_of_le_of_lt (hdl0.symm ▸ hdl_mono (Fin.zero_le r.castSucc)) hgt_r
            have hv_le_i : mvVisitTime Ropt v ≤ stageThreshold b₀ ε' k j i :=
              hle_r.trans ((hdl_mono (Fin.le_last r.succ)).trans_eq hdlLast)
            by_contra hne_i
            rcases lt_or_gt_of_ne hne_i with hlt | hgt
            · have hm := stageThreshold_mono hb₀ hε' j (show iOf v ≤ i - 1 by omega)
              linarith
            · have hm := stageThreshold_mono hb₀ hε' j (show i ≤ iOf v - 1 by omega)
              linarith
          rw [hiOf_eq]
          have hdl_step : dl r.succ = (1 + ε') * dl r.castSucc := by
            dsimp only [dl]
            have hexp : (k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.succ).val : ℤ) =
                ((k : ℤ) * i - (j.val : ℤ) - (k : ℤ) + ((r.castSucc).val : ℤ)) + 1 := by
              simp; ring
            rw [hexp, zpow_add₀ (by linarith : (1 + ε') ≠ 0), zpow_one]; ring
          have hbase_le : 3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ ≤
              (1 + ε') * (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (i - 1)) := by
            have hlam_pos := stageThreshold_pos hb₀ hε' j (i - 1)
            rw [hdl_step]; nlinarith
          have hnn_lhs : 0 ≤ 3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ := by
            have := stageThreshold_pos hb₀ hε' j (i - 1)
            have : 0 < dl r.succ := mul_pos hb₀ (zpow_pos (by linarith) _)
            linarith
          have hnn_rhs : 0 ≤ mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (i - 1) := by
            linarith [stageThreshold_pos hb₀ hε' j (i - 1)]
          calc (3 * stageThreshold b₀ ε' k j (i - 1) + dl r.succ) ^ pReal
              ≤ ((1 + ε') * (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (i - 1))) ^ pReal :=
                Real.rpow_le_rpow hnn_lhs hbase_le hp0.le
            _ = (1 + ε') ^ pReal *
                  (mvVisitTime Ropt v + 3 * stageThreshold b₀ ε' k j (i - 1)) ^ pReal :=
                Real.mul_rpow (by linarith) hnn_rhs

/-- **Multi-vehicle reduction theorem (`main.tex:787-791`)**: For `m ≥ 1` vehicles with arbitrary
start depots `starts : Fin m → V`, any `1 ≤ p ≤ ∞`, `ε > 0`, `α > 0`, and any `α`-approximate
solver for `reductionNumSegments p ε`-segment multi-vehicle segmented TSP, there exists a
multi-vehicle route `R : MultiVehicleRoute V starts` achieving
`mvLpCost p R ≤ (1 + ε) * α * mvOptLp p starts`. -/
theorem multiVehicle_reduction_approx {m : ℕ} (hm : 0 < m)
    {starts : Fin m → V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (solver : MultiVehicleSegmentedTSPSolver V starts (reductionNumSegments p ε) α) :
    ∃ R : MultiVehicleRoute V starts, mvLpCost p R ≤ (1 + ε) * α * mvOptLp p starts := by
  classical
  obtain ⟨Ropt, hRopt_nd, hopt_eq, _⟩ := exists_mvOptLp p hm starts
  by_cases hpos : ∃ v : V, 0 < mvVisitTime Ropt v
  · by_cases htop : p = ⊤
    · -- `p = ∞`: 1-segment search.
      subst htop
      have hnum : reductionNumSegments ⊤ ε = 1 := reductionNumSegments_top ε
      let solver1 : MultiVehicleSegmentedTSPSolver V starts 1 α := hnum ▸ solver
      have hopt_pos : 0 < mvOptLp ⊤ starts := by
        obtain ⟨v, hv⟩ := hpos
        rw [← hopt_eq, mvLpCost_top_eq_ciSup]
        have hle := le_ciSup
          (Set.Finite.bddAbove (Set.finite_range (fun u ↦ mvVisitTime Ropt u))) v
        linarith
      have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      set i : ℤ := ⌈Real.log (mvOptLp ⊤ starts) / Real.log (1 + ε)⌉
      have hi_le : mvOptLp ⊤ starts ≤ (1 + ε) ^ i := by
        have h1 := Int.le_ceil (Real.log (mvOptLp ⊤ starts) / Real.log (1 + ε))
        have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog1ε).mp h1)
        rw [Real.exp_log hopt_pos, mul_comm (i : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
        exact hexp
      have hi_lt : (1 + ε) ^ i < (1 + ε) * mvOptLp ⊤ starts := by
        have h1 := Int.ceil_lt_add_one (Real.log (mvOptLp ⊤ starts) / Real.log (1 + ε))
        have hmul : (i : ℝ) * Real.log (1 + ε) <
            Real.log (mvOptLp ⊤ starts) + Real.log (1 + ε) := by
          have := (lt_div_iff₀ hlog1ε).mp (show (i : ℝ) - 1 < _ by linarith)
          linarith
        have hexp := Real.exp_lt_exp.mpr hmul
        rw [Real.exp_add, Real.exp_log hopt_pos, Real.exp_log (by linarith), mul_comm (i : ℝ),
          ← Real.rpow_def_of_pos (by linarith : 0 < 1 + ε), Real.rpow_intCast] at hexp
        linarith
      let inst : MultiVehicleSegmentedTSPInstance V starts 1 :=
        { counts := fun _ ↦ Fintype.card V
          deadlines := fun _ ↦ (1 + ε) ^ i
          counts_mono := fun _ _ _ ↦ le_rfl
          counts_le := fun _ ↦ le_rfl
          deadlines_mono := fun _ _ _ ↦ le_rfl
          deadlines_nonneg := fun _ ↦ (zpow_pos (by linarith) _).le }
      have hfeas : inst.IsFeasible := by
        refine ⟨Ropt, fun _ ↦ ?_⟩
        have hall : (Finset.univ.filter fun v : V ↦ mvVisitTime Ropt v ≤ (1 + ε) ^ i) =
            Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hle : mvVisitTime Ropt v ≤ mvOptLp ⊤ starts := by
            rw [← hopt_eq, mvLpCost_top_eq_ciSup]
            exact le_ciSup
              (Set.Finite.bddAbove (Set.finite_range (fun u ↦ mvVisitTime Ropt u))) v
          exact hle.trans hi_le
        simp [inst, hall]
      have hsome := solver1.complete inst hfeas
      cases hsol : solver1.solve inst with
      | none => simp [hsol] at hsome
      | some R =>
        refine ⟨R, ?_⟩
        have hsat := solver1.sound inst R hsol ⟨0, Nat.zero_lt_one⟩
        dsimp only [inst] at hsat
        have hcard_eq : (Finset.univ.filter fun v : V ↦
            mvVisitTime R v ≤ α * (1 + ε) ^ i) = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm
            ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])) hsat)
        rw [mvLpCost_top_eq_ciSup]
        have hVne : Nonempty V := ⟨starts ⟨0, hm⟩⟩
        refine ciSup_le fun v ↦ ?_
        have hv_mem : v ∈ Finset.univ.filter fun u : V ↦ mvVisitTime R u ≤ α * (1 + ε) ^ i := by
          rw [hcard_eq]; exact Finset.mem_univ v
        have hv_le := (Finset.mem_filter.mp hv_mem).2
        nlinarith [hi_lt]
    · -- Finite `1 ≤ p < ∞`: full multi-vehicle DP across `mvActiveStageSet`.
      have hp1 : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono htop Fact.out
      have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      let ε' := reductionEps ε
      have hε' : 0 < ε' := reductionEps_pos hε
      let k := lossK p.toReal ε'
      have hk_pos : 0 < k := lossK_pos p.toReal ε'
      have hc3 : 3 ≤ (1 + ε') ^ k := three_le_one_add_pow_lossK hε'
      have hnum : reductionNumSegments p ε = k + 1 := reductionNumSegments_of_ne_top htop ε
      let solverK : MultiVehicleSegmentedTSPSolver V starts (k + 1) α := hnum ▸ solver
      have hex_stage : ∀ (j : Fin k) (v : V), 0 < mvVisitTime Ropt v →
          ∃ i ∈ mvActiveStageSet starts 1 ε' k j,
            stageThreshold 1 ε' k j (i - 1) < mvVisitTime Ropt v ∧
            mvVisitTime Ropt v ≤ stageThreshold 1 ε' k j i := fun j v hvt ↦ by
        obtain ⟨q, hq_mem, hq_eq⟩ := exists_vehicle_mvVisitTime Ropt v
        obtain ⟨u, hu_pos, hlo, hhi⟩ := exists_dist_sandwich_nodupWalk (Ropt.head_eq q) (hRopt_nd q)
          hq_mem (hq_eq ▸ hvt)
        rw [← hq_eq] at hlo hhi
        obtain ⟨i, hi_mem, hi_gt, hi_le⟩ :=
          exists_stage_mem_activeStageSet (s := starts q) zero_lt_one hε' hc3 j hu_pos hlo hhi
        exact ⟨i, mem_mvActiveStageSet.mpr ⟨q, hi_mem⟩, hi_gt, hi_le⟩
      let iOf (j : Fin k) (v : V) : ℤ :=
        if h : 0 < mvVisitTime Ropt v then (hex_stage j v h).choose else 0
      have hi_spec : ∀ j v, 0 < mvVisitTime Ropt v →
          iOf j v ∈ mvActiveStageSet starts 1 ε' k j ∧
          stageThreshold 1 ε' k j (iOf j v - 1) < mvVisitTime Ropt v ∧
          mvVisitTime Ropt v ≤ stageThreshold 1 ε' k j (iOf j v) := fun j v hvt ↦ by
        simp only [iOf, hvt, ↓reduceDIte]
        exact (hex_stage j v hvt).choose_spec
      have havg_sum :
          (∑ j : Fin k, ∑ v : V,
            if mvVisitTime Ropt v = 0 then (0 : ℝ)
            else (mvVisitTime Ropt v + 3 * stageThreshold 1 ε' k j (iOf j v - 1)) ^ p.toReal) /
            (k : ℝ) ≤ (1 + ε') * (mvOptLp p starts) ^ p.toReal := by
        rw [Finset.sum_comm, Finset.sum_div, ← hopt_eq, mvLpCost_rpow_eq_sum hp0, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rcases (mvVisitTime_nonneg Ropt v).eq_or_lt with h0 | hvt
        · simp [← h0, Real.zero_rpow hp0.ne']
        · have hne : mvVisitTime Ropt v ≠ 0 := hvt.ne'
          simp only [hne, ↓reduceIte]
          exact randomShift_perValue_bound zero_lt_one hε' hp1 hvt (fun j ↦ iOf j v)
            (fun j ↦ (hi_spec j v hvt).2.1)
      have hex_j : ∃ j : Fin k,
          (∑ v : V,
            if mvVisitTime Ropt v = 0 then (0 : ℝ)
            else (mvVisitTime Ropt v + 3 * stageThreshold 1 ε' k j (iOf j v - 1)) ^ p.toReal) ≤
          (1 + ε') * (mvOptLp p starts) ^ p.toReal := by
        by_contra hall
        push Not at hall
        have hlt : (k : ℝ) * ((1 + ε') * (mvOptLp p starts) ^ p.toReal) <
            ∑ j : Fin k, ∑ v : V,
              if mvVisitTime Ropt v = 0 then (0 : ℝ)
              else (mvVisitTime Ropt v + 3 * stageThreshold 1 ε' k j (iOf j v - 1)) ^ p.toReal := by
          have hs := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) (fun j _ ↦ hall j)
          simpa [Finset.sum_const, nsmul_eq_mul] using hs
        have hdiv := (div_le_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk_pos)).mp havg_sum
        linarith
      obtain ⟨j, hj_le⟩ := hex_j
      let stRev := ((mvActiveStageSet starts 1 ε' k j).sort (· ≤ ·)).reverse
      have hpw_st : stRev.Pairwise (· > ·) := by
        dsimp only [stRev]
        rw [List.pairwise_reverse]
        exact ((Finset.pairwise_sort (mvActiveStageSet starts 1 ε' k j) (· ≤ ·)).and
          (Finset.sort_nodup (mvActiveStageSet starts 1 ε' k j) (· ≤ ·))).imp fun h ↦
            lt_of_le_of_ne h.1 h.2
      have hall_in : ∀ x ∈ stRev, x ∈ mvActiveStageSet starts 1 ε' k j := fun x hx ↦
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hx)
      have hdown : ∀ x ∈ mvActiveStageSet starts 1 ε' k j,
          mvStageHeadLe x stRev → x ∈ stRev := by
        intro x hx _
        exact List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
      have hfilter_univ : (Finset.univ.filter fun v : V ↦
          mvVisitTimeInStage Ropt 1 ε' k j v stRev) = Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        generalize hst : stRev = l
        cases l with
        | nil =>
          dsimp only [mvVisitTimeInStage]
          rcases (mvVisitTime_nonneg Ropt v).eq_or_lt with h0 | hpos_v
          · exact h0.symm
          · have hmem := (hi_spec j v hpos_v).1
            have hmem_rev : iOf j v ∈ stRev :=
              List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hmem)
            rw [hst] at hmem_rev; cases hmem_rev
        | cons iLast rest' =>
          dsimp only [mvVisitTimeInStage]
          rcases (mvVisitTime_nonneg Ropt v).eq_or_lt with h0 | hpos_v
          · rw [← h0]; exact (stageThreshold_pos zero_lt_one hε' j iLast).le
          · obtain ⟨hi_mem, _, hi_le⟩ := hi_spec j v hpos_v
            have hmem_rev : iOf j v ∈ iLast :: rest' :=
              hst ▸ List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hi_mem)
            rcases List.mem_cons.mp hmem_rev with rfl | hmr
            · exact hi_le
            · have hpw' : (iLast :: rest').Pairwise (· > ·) := hst ▸ hpw_st
              have hlt : iOf j v < iLast := (List.pairwise_cons.mp hpw').1 (iOf j v) hmr
              exact hi_le.trans (stageThreshold_mono zero_lt_one hε' j hlt.le)
      obtain ⟨cost, ws, hdp_eq, hcost_le⟩ := mvReductionDPTable_complete solverK hp1 hε' zero_lt_one
        j Ropt (iOf j) (hi_spec j) stRev hpw_st hall_in hdown
      rw [hfilter_univ] at hcost_le
      have hdAt_eq : (⟨(Finset.univ.filter fun v : V ↦
          mvVisitTimeInStage Ropt 1 ε' k j v stRev).card,
          Nat.lt_succ_of_le
            ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))⟩ :
          Fin (Fintype.card V + 1)) = Fin.last (Fintype.card V) := by
        apply Fin.ext; simp [hfilter_univ]
      rw [hdAt_eq] at hdp_eq
      obtain ⟨hws_all, _, B, hB_nn, hB_sum, hB_card⟩ :=
        mvReductionDPTable_sound hα solverK hp1 hε' zero_lt_one hc3 j stRev hpw_st
          (Fin.last (Fintype.card V)) cost ws hdp_eq
      -- `ws` covers all `n` vertices!
      have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨starts ⟨0, hm⟩⟩
      have hws_covers : ∀ v : V, ∃ q : Fin m, v ∈ joinClosedWalks (starts q) (ws q) := by
        have hlast_card := hB_card ⟨Fintype.card V - 1, by simp; omega⟩
        dsimp only at hlast_card
        have hfull : (Finset.univ.filter fun v : V ↦ ∃ q : Fin m,
            v ∈ joinClosedWalks (starts q) (ws q) ∧
            mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) v ≤
              B ⟨Fintype.card V - 1, by simp; omega⟩) = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm
            ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])) (by omega))
        intro v
        have hv : v ∈ Finset.univ.filter fun u : V ↦ ∃ q : Fin m,
            u ∈ joinClosedWalks (starts q) (ws q) ∧
            mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) u ≤
              B ⟨Fintype.card V - 1, by simp; omega⟩ := by rw [hfull]; exact Finset.mem_univ v
        obtain ⟨q, hq_in, _⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨q, hq_in⟩
      let ROut : MultiVehicleRoute V starts :=
        { walks := fun q ↦ joinClosedWalks (starts q) (ws q)
          head_eq := fun q ↦ joinClosedWalks_head (starts q) (ws q) fun u hu ↦ (hws_all q u hu).1
          covers := hws_covers }
      refine ⟨ROut, ?_⟩
      -- Sort `mvVisitTime ROut` to compare against `B` via `hB_card`!
      let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let perm : Equiv.Perm (Fin (Fintype.card V)) :=
        Tuple.sort fun a : Fin (Fintype.card V) ↦ mvVisitTime ROut (eV.symm a)
      let π : Fin (Fintype.card V) ≃ V := perm.trans eV.symm
      have hπ_mono : Monotone fun a : Fin (Fintype.card V) ↦ mvVisitTime ROut (π a) := fun a b hab ↦
        Tuple.monotone_sort (fun x : Fin (Fintype.card V) ↦ mvVisitTime ROut (eV.symm x)) hab
      have hvt_le_B : ∀ a : Fin (Fintype.card V),
          mvVisitTime ROut (π a) ≤ B ⟨a.val, by simp⟩ := by
        intro a
        by_contra hgt; push Not at hgt
        have hsub : (Finset.univ.filter fun v : V ↦ ∃ q : Fin m,
            v ∈ joinClosedWalks (starts q) (ws q) ∧
            mvWalkFirstTime (joinClosedWalks (starts q) (ws q)) v ≤ B ⟨a.val, by simp⟩) ⊆
            Finset.univ.image (fun t : Fin a.val ↦ π ⟨t.val, by omega⟩) := by
          intro v hv
          obtain ⟨q, hq_in, hq_ft⟩ := (Finset.mem_filter.mp hv).2
          have hvt_v : mvVisitTime ROut v ≤ B ⟨a.val, by simp⟩ :=
            (mvVisitTime_le_of_mem ROut hq_in).trans hq_ft
          have hidx : (π.symm v).val < a.val := by
            by_contra hge; push Not at hge
            have hm_le := hπ_mono (Fin.le_def.mpr hge)
            simp only [Equiv.apply_symm_apply] at hm_le
            linarith
          exact Finset.mem_image.mpr ⟨⟨(π.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
        have hc1 := (hB_card ⟨a.val, by simp⟩).trans (Finset.card_le_card hsub)
        dsimp only at hc1
        have hc2 : (Finset.univ.image fun t : Fin a.val ↦ π ⟨t.val, by omega⟩).card ≤ a.val :=
          Finset.card_image_le.trans (by simp)
        omega
      have hsum_out : (mvLpCost p ROut) ^ p.toReal ≤ α ^ p.toReal * cost := by
        rw [mvLpCost_rpow_eq_sum hp0, ← Equiv.sum_comp π (fun v ↦ (mvVisitTime ROut v) ^ p.toReal)]
        have h1 : ∑ a : Fin (Fintype.card V), (mvVisitTime ROut (π a)) ^ p.toReal ≤
            ∑ a : Fin (Fintype.card V), (B ⟨a.val, by simp⟩) ^ p.toReal :=
          Finset.sum_le_sum fun a _ ↦
            Real.rpow_le_rpow (mvVisitTime_nonneg ROut _) (hvt_le_B a) hp0.le
        have h2 : ∑ a : Fin (Fintype.card V), (B ⟨a.val, by simp⟩) ^ p.toReal =
            ∑ a : Fin (Fin.last (Fintype.card V)).val, (B a) ^ p.toReal := by
          refine Finset.sum_nbij (fun a ↦ ⟨a.val, by simp⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg Fin.val h)
          · intro b _; exact ⟨⟨b.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        exact (h1.trans_eq h2).trans hB_sum
      have hopt_nn : 0 ≤ mvOptLp p starts := mvOptLp_nonneg p hm starts
      have hpow_le : (mvLpCost p ROut) ^ p.toReal ≤
          ((1 + ε) * α * mvOptLp p starts) ^ p.toReal := by
        have h1 : cost ≤ (1 + ε') ^ p.toReal * ((1 + ε') * (mvOptLp p starts) ^ p.toReal) :=
          hcost_le.trans (mul_le_mul_of_nonneg_left hj_le (Real.rpow_nonneg (by linarith) _))
        have h2 : (1 + ε') ≤ (1 + ε') ^ p.toReal := by
          conv_lhs => rw [← Real.rpow_one (1 + ε')]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
        have h3 : (1 + ε') ^ p.toReal * (1 + ε') ≤ ((1 + ε') ^ 2) ^ p.toReal := by
          have hrw : ((1 + ε') ^ 2) ^ p.toReal = (1 + ε') ^ p.toReal * (1 + ε') ^ p.toReal := by
            rw [sq, Real.mul_rpow (by linarith) (by linarith)]
          rw [hrw]
          exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith) _)
        have h4 : ((1 + ε') ^ 2) ^ p.toReal ≤ (1 + ε) ^ p.toReal :=
          Real.rpow_le_rpow (by positivity) (one_add_reductionEps_sq_le hε) hp0.le
        have hopt_pow_nn : 0 ≤ (mvOptLp p starts) ^ p.toReal := Real.rpow_nonneg hopt_nn _
        calc (mvLpCost p ROut) ^ p.toReal
            ≤ α ^ p.toReal * cost := hsum_out
          _ ≤ α ^ p.toReal * ((1 + ε') ^ p.toReal * (1 + ε') * (mvOptLp p starts) ^ p.toReal) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα.le _)
              linarith
          _ ≤ α ^ p.toReal * ((1 + ε) ^ p.toReal * (mvOptLp p starts) ^ p.toReal) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (h3.trans h4) hopt_pow_nn) (Real.rpow_nonneg hα.le _)
          _ = ((1 + ε) * α * mvOptLp p starts) ^ p.toReal := by
              rw [Real.mul_rpow (by positivity) hopt_nn, Real.mul_rpow (by linarith) hα.le]; ring
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (mvLpCost_nonneg p ROut) _) hpow_le
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (mvLpCost_nonneg p ROut), mul_one_div_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity : 0 ≤ (1 + ε) * α * mvOptLp p starts),
        mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
      exact hr
  · -- Degenerate case: all visit times in `Ropt` are `0`.
    refine ⟨Ropt, ?_⟩
    have hzero : ∀ v : V, mvVisitTime Ropt v = 0 := fun v ↦ by
      by_contra hne
      exact hpos ⟨v, lt_of_le_of_ne (mvVisitTime_nonneg Ropt v) (Ne.symm hne)⟩
    have hcost0 : mvLpCost p Ropt = 0 := mvLpCost_zero_of_eq_zero p hzero
    rw [hcost0]
    have hopt_nn : 0 ≤ mvOptLp p starts := mvOptLp_nonneg p hm starts
    positivity

end MultiVehicleReductionBody

end Papers.arxiv_2107_10454

end
