module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Agent Movement and Shortest-Path Reductions

Formalization of the discrete agent-movement mixed-integer linear programming formulation,
absorbing-walk characterization, shortest-path variable reductions, minimum-time optimality
structure, excess-agent elimination, and exit-strategy distance bounds from Section 2 of
J. E. Beasley, *A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, June 2021, rev. September 2021).

The underlying physical graph is modeled by a `SimpleGraph V` on a finite vertex type `V`,
augmented with an artificial absorbing vertex `none : Option V` (representing vertex `0`) alongside
real vertices `some v : Option V` (`v : V`). Over discrete time steps `t : Fin (T + 1)`, binary
movement variables `x a t v ∈ {0, 1}` track the location of each agent `a : α`.

## Main declarations

- **Binary movement constraints**: `Papers.arxiv_2106_08826.IsBinaryMovementVars`,
  `Papers.arxiv_2106_08826.SatisfiesPosSum`, `Papers.arxiv_2106_08826.SatisfiesStepIn`,
  `Papers.arxiv_2106_08826.SatisfiesStepOut`, `Papers.arxiv_2106_08826.SatisfiesInitPos`,
  `Papers.arxiv_2106_08826.SatisfiesAbsorb`, `Papers.arxiv_2106_08826.IsMovementFeasible`,
  `Papers.arxiv_2106_08826.SatisfiesFixedTarget`,
  `Papers.arxiv_2106_08826.SatisfiesHorizonTarget`,
  `Papers.arxiv_2106_08826.SatisfiesTargetExit`, `Papers.arxiv_2106_08826.minTimeObj`,
  `Papers.arxiv_2106_08826.SatisfiesExcessAgents`,
  `Papers.arxiv_2106_08826.IsSingleUsedAgent`, `Papers.arxiv_2106_08826.SatisfiesExitVisit`.
- **Absorbing-walk equivalence**: `Papers.arxiv_2106_08826.IsAbsorbingStep`,
  `Papers.arxiv_2106_08826.IsAbsorbingWalk`, `Papers.arxiv_2106_08826.indicatorOfWalk`,
  `Papers.arxiv_2106_08826.isMovementFeasible_indicatorOfWalk_iff`,
  `Papers.arxiv_2106_08826.isMovementFeasible_iff_exists_absorbingWalk`,
  `Papers.arxiv_2106_08826.isMovementFeasible_iff_existsUnique_absorbingWalk`.
- **Shortest-path reductions**: `Papers.arxiv_2106_08826.eq_zero_of_lt_edist`,
  `Papers.arxiv_2106_08826.IsMovementFeasible.le_and_add_edist_le_of_targetExit`,
  `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt`,
  `Papers.arxiv_2106_08826.eq_zero_of_add_edist_gt_of_subsingleton`.
- **Minimum-time optimality**:
  `Papers.arxiv_2106_08826.IsMovementFeasible.target_hit_unique_of_targetExit`,
  `Papers.arxiv_2106_08826.IsMovementFeasible.existsUnique_target_hit_of_minTimeObj_min`.
- **Exit strategy**: `Papers.arxiv_2106_08826.IsAbsorbingWalk.edist_exit_bounds_of_le`,
  `Papers.arxiv_2106_08826.IsAbsorbingWalk.edist_exit_bounds_of_targetExit`,
  `Papers.arxiv_2106_08826.eq_zero_of_exit_strategy`.
- **Concrete witnesses**: `Papers.arxiv_2106_08826.pathGraph_three_movement_witness`,
  `Papers.arxiv_2106_08826.pathGraph_three_fixedTarget_witness`,
  `Papers.arxiv_2106_08826.reduction2_sharpness_witnesses`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2106.08826`:
- Section 2.1–2.2: movement
  predicates, `minTimeObj`, absorbing-walk equivalence, and single nonzero term in optimal
  solutions of `\label{eq5}`.
- Section 2.3: `eq_zero_of_lt_edist` and
  `eq_zero_of_add_edist_gt`.
- Section 2.4 (`\label{eqexcess0}`, single-agent constraint, and exit strategy):
  `SatisfiesExcessAgents`, `IsSingleUsedAgent`, `SatisfiesExitVisit`, and exit-strategy distance
  bounds.

## Formalization Notes

None in the Section 2 movement-only model (see `MultiAgentReduction.lean` and
`README.md#formalization-notes` Item 2
for `\label{reduction2}` under multi-agent knockout `\label{eqexcess1}` and confusion
`\label{eqexcess2}`).
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Helper lemmas for sums of binary scalars -/

section BinarySumHelpers

private lemma sum_binary_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg fun i hi ↦ (hf i hi).nonneg

private lemma single_le_sum_binary {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum (fun j hj ↦ (hf j hj).nonneg) hi

private lemma sum_binary_eq_card_filter {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) :
    ∑ i ∈ s, f i = ((@Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s).card : ℝ) := by
  classical
  have hrew : ∑ i ∈ s, f i = ∑ i ∈ s, (if f i = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases hf i hi with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_binary_eq_one_iff {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) :
    ∑ i ∈ s, f i = 1 ↔ ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  rw [sum_binary_eq_card_filter s hf]
  have hnat : ((@Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s).card : ℝ) = 1 ↔
      (@Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s).card = 1 := by
    exact_mod_cast Iff.rfl
  rw [hnat, Finset.card_eq_one]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi, hi1, hother⟩ ↦ ⟨i, Finset.ext fun j ↦ ?_⟩⟩
  · have hiMem : i ∈ @Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s :=
      hi ▸ Finset.mem_singleton_self i
    rw [Finset.mem_filter] at hiMem
    refine ⟨i, hiMem.1, hiMem.2, fun j hj hji ↦ (hf j hj).eq_zero_of_ne_one fun hj1 ↦ ?_⟩
    have hjMem : j ∈ @Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s :=
      Finset.mem_filter.mpr ⟨hj, hj1⟩
    rw [hi, Finset.mem_singleton] at hjMem
    exact hji hjMem
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hj1⟩ ↦ by_contra fun hji ↦ by linarith [hother j hj hji],
      fun hEq ↦ hEq ▸ ⟨hi, hi1⟩⟩

private lemma existsUnique_of_sum_binary_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, Optimization.IsBinary (f i)) (hsum : ∑ i : ι, f i = 1) :
    ∃! i : ι, f i = 1 := by
  obtain ⟨i, _, hi1, hi0⟩ := (sum_binary_eq_one_iff Finset.univ (fun i _ ↦ hf i)).mp hsum
  exact ⟨i, hi1, fun j hj ↦ by_contra fun hne ↦ by linarith [hi0 j (Finset.mem_univ j) hne]⟩

private lemma exists_eq_one_of_one_le_sum_binary {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) (hle : 1 ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, f i = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero fun i hi ↦
    (hf i hi).eq_zero_of_ne_one (hnone i hi)
  linarith

private lemma sum_filter_classical_eq {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p]
    (g : V → ℝ) :
    ∑ k ∈ @Finset.filter V p (Classical.decPred _) Finset.univ, g k =
      ∑ k ∈ Finset.univ.filter p, g k := by
  congr 1
  ext k
  simp

end BinarySumHelpers

/-! ### Movement constraint predicates and objective -/

section MovementDefinitions

variable {V α : Type*} {T : ℕ}

/-- Binary integrality of agent movement variables `x a t v ∈ {0, 1}`. -/
def IsBinaryMovementVars (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a t v, Optimization.IsBinary (x a t v)

lemma isBinaryMovementVars_def (x : α → Fin (T + 1) → Option V → ℝ) :
    IsBinaryMovementVars x = (∀ a t v, Optimization.IsBinary (x a t v)) := rfl
@[simp, grind =]
lemma isBinaryMovementVars_iff {x : α → Fin (T + 1) → Option V → ℝ} :
    IsBinaryMovementVars x ↔ ∀ a t v, Optimization.IsBinary (x a t v) := Iff.rfl

/-- At each positive time step `t ≥ 1`, every agent `a` occupies a unique position in
`Option V` (either a graph vertex `some v` or the absorbing vertex `none`). -/
def SatisfiesPosSum [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)), 0 < t.val → ∑ v : Option V, x a t v = 1

lemma satisfiesPosSum_def [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesPosSum x = (∀ a (t : Fin (T + 1)), 0 < t.val → ∑ v : Option V, x a t v = 1) := rfl
@[simp, grind =]
lemma satisfiesPosSum_iff [Fintype V] {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesPosSum x ↔ ∀ a (t : Fin (T + 1)), 0 < t.val → ∑ v : Option V, x a t v = 1 :=
  Iff.rfl

/-- Backward step admissibility: an agent at real vertex `v` at time `t + 1` must at time `t`
have been either at `v` or at a neighbor `k` adjacent to `v` in `G`. -/
def SatisfiesStepIn [Fintype V] (G : SimpleGraph V)
    (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a (v : V) (t : Fin T),
    x a t.succ (some v) ≤
      x a t.castSucc (some v) +
        ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj k v) (Classical.decPred _) Finset.univ,
          x a t.castSucc (some k)

lemma satisfiesStepIn_def [Fintype V] (G : SimpleGraph V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesStepIn G x =
      (∀ a (v : V) (t : Fin T),
        x a t.succ (some v) ≤
          x a t.castSucc (some v) +
            ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj k v) (Classical.decPred _) Finset.univ,
              x a t.castSucc (some k)) := rfl

@[simp, grind =]
lemma satisfiesStepIn_iff [Fintype V] {G : SimpleGraph V}
    {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesStepIn G x ↔
      ∀ a (v : V) (t : Fin T),
        x a t.succ (some v) ≤
          x a t.castSucc (some v) +
            ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj k v) (Classical.decPred _) Finset.univ,
              x a t.castSucc (some k) := Iff.rfl

/-- Characterization of `SatisfiesStepIn` using an explicit `[DecidableRel G.Adj]` instance. -/
lemma satisfiesStepIn_iff_filter [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesStepIn G x ↔
      ∀ a (v : V) (t : Fin T),
        x a t.succ (some v) ≤
          x a t.castSucc (some v) +
            ∑ k ∈ Finset.univ.filter (G.Adj · v), x a t.castSucc (some k) := by
  rw [satisfiesStepIn_iff]
  simp_rw [sum_filter_classical_eq]

/-- Forward step admissibility: an agent at real vertex `v` at time `t` must at time `t + 1`
either remain at `v`, move to the absorbing vertex `none`, or move to a neighbor `k` of `v`. -/
def SatisfiesStepOut [Fintype V] (G : SimpleGraph V)
    (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a (v : V) (t : Fin T),
    x a t.castSucc (some v) ≤
      x a t.succ (some v) + x a t.succ none +
        ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj v k) (Classical.decPred _) Finset.univ,
          x a t.succ (some k)

lemma satisfiesStepOut_def [Fintype V] (G : SimpleGraph V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesStepOut G x =
      (∀ a (v : V) (t : Fin T),
        x a t.castSucc (some v) ≤
          x a t.succ (some v) + x a t.succ none +
            ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj v k) (Classical.decPred _) Finset.univ,
              x a t.succ (some k)) := rfl

@[simp, grind =]
lemma satisfiesStepOut_iff [Fintype V] {G : SimpleGraph V}
    {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesStepOut G x ↔
      ∀ a (v : V) (t : Fin T),
        x a t.castSucc (some v) ≤
          x a t.succ (some v) + x a t.succ none +
            ∑ k ∈ @Finset.filter V (fun k ↦ G.Adj v k) (Classical.decPred _) Finset.univ,
              x a t.succ (some k) := Iff.rfl

/-- Characterization of `SatisfiesStepOut` using an explicit `[DecidableRel G.Adj]` instance. -/
lemma satisfiesStepOut_iff_filter [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesStepOut G x ↔
      ∀ a (v : V) (t : Fin T),
        x a t.castSucc (some v) ≤
          x a t.succ (some v) + x a t.succ none +
            ∑ k ∈ Finset.univ.filter (G.Adj v ·), x a t.succ (some k) := by
  rw [satisfiesStepOut_iff]
  simp_rw [sum_filter_classical_eq]

/-- Initial conditions at `t = 0`: each agent `a` starts at `some (γ a)` and nowhere else. -/
def SatisfiesInitPos (γ : α → V) (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  (∀ a, x a 0 (some (γ a)) = 1) ∧ (∀ a v, v ≠ some (γ a) → x a 0 v = 0)

lemma satisfiesInitPos_def (γ : α → V) (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesInitPos γ x =
      ((∀ a, x a 0 (some (γ a)) = 1) ∧ (∀ a v, v ≠ some (γ a) → x a 0 v = 0)) := rfl
@[simp, grind =]
lemma satisfiesInitPos_iff {γ : α → V} {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesInitPos γ x ↔
      (∀ a, x a 0 (some (γ a)) = 1) ∧ (∀ a v, v ≠ some (γ a) → x a 0 v = 0) := Iff.rfl

/-- Absorbing monotonicity at vertex `none`: once an agent enters `none` at time `t ≥ 1`, it
remains there at time `t + 1`. -/
def SatisfiesAbsorb (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a (t : Fin T), 0 < t.val → x a t.castSucc none ≤ x a t.succ none

lemma satisfiesAbsorb_def (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesAbsorb x = (∀ a (t : Fin T), 0 < t.val → x a t.castSucc none ≤ x a t.succ none) := rfl
@[simp, grind =]
lemma satisfiesAbsorb_iff {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesAbsorb x ↔ ∀ a (t : Fin T), 0 < t.val → x a t.castSucc none ≤ x a t.succ none :=
  Iff.rfl

/-- Combined movement feasibility bundle for agents moving on `G` from initial positions `γ`
over horizon `T`. -/
def IsMovementFeasible [Fintype V] (G : SimpleGraph V) (γ : α → V) (T : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  IsBinaryMovementVars x ∧ SatisfiesPosSum x ∧ SatisfiesStepIn G x ∧
    SatisfiesStepOut G x ∧ SatisfiesInitPos γ x ∧ SatisfiesAbsorb x

lemma isMovementFeasible_def [Fintype V] (G : SimpleGraph V) (γ : α → V) (T : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    IsMovementFeasible G γ T x =
      (IsBinaryMovementVars x ∧ SatisfiesPosSum x ∧ SatisfiesStepIn G x ∧
        SatisfiesStepOut G x ∧ SatisfiesInitPos γ x ∧ SatisfiesAbsorb x) := rfl
@[simp, grind =]
lemma isMovementFeasible_iff [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} :
    IsMovementFeasible G γ T x ↔
      IsBinaryMovementVars x ∧ SatisfiesPosSum x ∧ SatisfiesStepIn G x ∧
        SatisfiesStepOut G x ∧ SatisfiesInitPos γ x ∧ SatisfiesAbsorb x := Iff.rfl

lemma IsMovementFeasible.binary [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    IsBinaryMovementVars x := h.1
lemma IsMovementFeasible.posSum [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    SatisfiesPosSum x := h.2.1
lemma IsMovementFeasible.stepIn [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    SatisfiesStepIn G x := h.2.2.1
lemma IsMovementFeasible.stepOut [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    SatisfiesStepOut G x := h.2.2.2.1
lemma IsMovementFeasible.initPos [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    SatisfiesInitPos γ x := h.2.2.2.2.1
lemma IsMovementFeasible.absorb [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} (h : IsMovementFeasible G γ T x) :
    SatisfiesAbsorb x := h.2.2.2.2.2

/-- Fixed-horizon target arrival: at least one agent occupies `target` at time `T`. -/
def SatisfiesFixedTarget [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ)
    (target : V) : Prop :=
  1 ≤ ∑ a : α, x a (Fin.last T) (some target)

lemma satisfiesFixedTarget_def [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    SatisfiesFixedTarget x target = (1 ≤ ∑ a : α, x a (Fin.last T) (some target)) := rfl
@[simp, grind =]
lemma satisfiesFixedTarget_iff [Fintype α] {x : α → Fin (T + 1) → Option V → ℝ} {target : V} :
    SatisfiesFixedTarget x target ↔ 1 ≤ ∑ a : α, x a (Fin.last T) (some target) := Iff.rfl

/-- Time-horizon target arrival: at least one agent visits `target` at some time `t ≥ 1`. -/
def SatisfiesHorizonTarget [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ)
    (target : V) : Prop :=
  1 ≤ ∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)

lemma satisfiesHorizonTarget_def [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    SatisfiesHorizonTarget x target =
      (1 ≤ ∑ a : α,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) := rfl
@[simp, grind =]
lemma satisfiesHorizonTarget_iff [Fintype α] {x : α → Fin (T + 1) → Option V → ℝ} {target : V} :
    SatisfiesHorizonTarget x target ↔
      1 ≤ ∑ a : α,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target) :=
  Iff.rfl

/-- Target exit forcing: any agent reaching `target` at time `t ≥ 1` transitions to the
absorbing vertex `none` at time `t + 1`. -/
def SatisfiesTargetExit (x : α → Fin (T + 1) → Option V → ℝ) (target : V) : Prop :=
  ∀ a (t : Fin T), 0 < t.val → x a t.castSucc (some target) ≤ x a t.succ none

lemma satisfiesTargetExit_def (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    SatisfiesTargetExit x target =
      (∀ a (t : Fin T), 0 < t.val → x a t.castSucc (some target) ≤ x a t.succ none) := rfl
@[simp, grind =]
lemma satisfiesTargetExit_iff {x : α → Fin (T + 1) → Option V → ℝ} {target : V} :
    SatisfiesTargetExit x target ↔
      ∀ a (t : Fin T), 0 < t.val → x a t.castSucc (some target) ≤ x a t.succ none := Iff.rfl

/-- Minimum-time objective `∑ a, ∑ t, t * x a t (some target)`. Note that `t = 0` contributes
zero, matching the sum over `t = 1, ..., T`. -/
def minTimeObj [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) : ℝ :=
  ∑ a : α, ∑ t : Fin (T + 1), (t.val : ℝ) * x a t (some target)

lemma minTimeObj_def [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    minTimeObj x target = ∑ a : α, ∑ t : Fin (T + 1), (t.val : ℝ) * x a t (some target) := rfl
@[simp, grind =]
lemma minTimeObj_apply [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    minTimeObj x target = ∑ a : α, ∑ t : Fin (T + 1), (t.val : ℝ) * x a t (some target) := rfl

/-- Rewriting `minTimeObj` as a sum restricted to positive time steps `0 < t.val`. -/
lemma minTimeObj_eq_sum_pos [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    minTimeObj x target =
      ∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (t.val : ℝ) * x a t (some target) := by
  rw [minTimeObj_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 0 < t.val
  · simp [ht]
  · have ht0 : t.val = 0 := Nat.eq_zero_of_not_pos ht
    simp [ht0]

/-- Nonnegativity of `minTimeObj` on binary movement variables. -/
lemma minTimeObj_nonneg [Fintype α] {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (target : V) : 0 ≤ minTimeObj x target := by
  rw [minTimeObj_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hbin a t (some target)).nonneg

/-- Excess-agent elimination: any agent `a` that never visits `target` at times `t ≥ 1` is
forced to move to the absorbing vertex `none` at time `t = 1`. -/
def SatisfiesExcessAgents (x : α → Fin (T + 1) → Option V → ℝ) (target : V) : Prop :=
  ∀ a (hT : 0 < T),
    1 - ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target) ≤
      x a ⟨1, Nat.succ_lt_succ hT⟩ none

lemma satisfiesExcessAgents_def (x : α → Fin (T + 1) → Option V → ℝ) (target : V) :
    SatisfiesExcessAgents x target =
      (∀ a (hT : 0 < T),
        1 - ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target) ≤
          x a ⟨1, Nat.succ_lt_succ hT⟩ none) := rfl
@[simp, grind =]
lemma satisfiesExcessAgents_iff {x : α → Fin (T + 1) → Option V → ℝ} {target : V} :
    SatisfiesExcessAgents x target ↔
      ∀ a (hT : 0 < T),
        1 - ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target) ≤
          x a ⟨1, Nat.succ_lt_succ hT⟩ none := Iff.rfl

/-- Single-used-agent constraint for selecting one starting position among `α`: all but one agent
move directly to the absorbing vertex `none` at `t = 1`. -/
def IsSingleUsedAgent [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ (hT : 0 < T),
    ∑ a : α, x a ⟨1, Nat.succ_lt_succ hT⟩ none = (Fintype.card α : ℝ) - 1

lemma isSingleUsedAgent_def [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) :
    IsSingleUsedAgent x =
      (∀ (hT : 0 < T),
        ∑ a : α, x a ⟨1, Nat.succ_lt_succ hT⟩ none = (Fintype.card α : ℝ) - 1) := rfl
@[simp, grind =]
lemma isSingleUsedAgent_iff [Fintype α] {x : α → Fin (T + 1) → Option V → ℝ} :
    IsSingleUsedAgent x ↔
      ∀ (hT : 0 < T),
        ∑ a : α, x a ⟨1, Nat.succ_lt_succ hT⟩ none = (Fintype.card α : ℝ) - 1 := Iff.rfl

/-- Exit-strategy intermediate target visit: at least one agent visits intermediate vertex `ξ`
at some positive time step `t ≥ 1`. -/
def SatisfiesExitVisit [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (ξ : V) : Prop :=
  1 ≤ ∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some ξ)

lemma satisfiesExitVisit_def [Fintype α] (x : α → Fin (T + 1) → Option V → ℝ) (ξ : V) :
    SatisfiesExitVisit x ξ =
      (1 ≤ ∑ a : α,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some ξ)) := rfl
@[simp, grind =]
lemma satisfiesExitVisit_iff [Fintype α] {x : α → Fin (T + 1) → Option V → ℝ} {ξ : V} :
    SatisfiesExitVisit x ξ ↔
      1 ≤ ∑ a : α,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some ξ) := Iff.rfl

/-- `SatisfiesExitVisit x ξ` coincides with `SatisfiesHorizonTarget x ξ`. -/
lemma satisfiesExitVisit_iff_satisfiesHorizonTarget [Fintype α]
    {x : α → Fin (T + 1) → Option V → ℝ} {ξ : V} :
    SatisfiesExitVisit x ξ ↔ SatisfiesHorizonTarget x ξ := Iff.rfl

end MovementDefinitions

/-! ### Position-sum preservation and movement-feasibility constructor -/

section PositionSumHelpers

variable {V α : Type*} [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}

/-- The initial conditions `SatisfiesInitPos γ x` imply `∑ v : Option V, x a 0 v = 1`. -/
theorem SatisfiesInitPos.sum_zero_eq_one {x : α → Fin (T + 1) → Option V → ℝ}
    (hinit : SatisfiesInitPos γ x) (a : α) : ∑ v : Option V, x a 0 v = 1 := by
  classical
  rw [Finset.sum_eq_single (some (γ a))
    (fun v _ hv ↦ hinit.2 a v hv)
    (fun hnot ↦ absurd (Finset.mem_univ (some (γ a))) hnot)]
  exact hinit.1 a

/-- Combining `SatisfiesPosSum` and `SatisfiesInitPos` ensures `∑ v : Option V, x a t v = 1`
at every time step `t : Fin (T + 1)`, including `t = 0`. -/
theorem SatisfiesPosSum.sum_eq_one_all {x : α → Fin (T + 1) → Option V → ℝ}
    (hsum : SatisfiesPosSum x) (hinit : SatisfiesInitPos γ x) (a : α) (t : Fin (T + 1)) :
    ∑ v : Option V, x a t v = 1 := by
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · have ht : t = 0 := Fin.ext ht0
    simpa [ht] using hinit.sum_zero_eq_one a
  · exact hsum a t htpos

private lemma eq_zero_of_sum_eq_one_of_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hbin : ∀ i, Optimization.IsBinary (f i)) (hsum : ∑ i : ι, f i = 1)
    {i₀ : ι} (hi₀ : f i₀ = 1) {j : ι} (hj : j ≠ i₀) : f j = 0 := by
  obtain ⟨k, _, hkuniq⟩ := existsUnique_of_sum_binary_eq_one hbin hsum
  have hk0 : i₀ = k := hkuniq i₀ hi₀
  subst hk0
  exact (hbin j).eq_zero_of_ne_one fun hj1 ↦ hj (hkuniq j hj1)

private lemma absorb_all_of_movement {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (hsum : SatisfiesPosSum x) (hin : SatisfiesStepIn G x)
    (hinit : SatisfiesInitPos γ x) (a : α) (t : Fin T) :
    x a t.castSucc none ≤ x a t.succ none := by
  classical
  rcases hbin a t.castSucc none with h0 | h1
  · rw [h0]
    exact (hbin a t.succ none).nonneg
  · have hsum_prev := hsum.sum_eq_one_all hinit a t.castSucc
    have hzero_real : ∀ k : V, x a t.castSucc (some k) = 0 := fun k ↦
      eq_zero_of_sum_eq_one_of_eq_one (hbin a t.castSucc) hsum_prev h1 (Option.some_ne_none k)
    have hzero_next : ∀ v : V, x a t.succ (some v) = 0 := by
      intro v
      have hle := (satisfiesStepIn_iff_filter.mp hin) a v t
      have hsum_adj : ∑ k ∈ Finset.univ.filter (G.Adj · v), x a t.castSucc (some k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hzero_real k
      rw [hzero_real v, hsum_adj, add_zero] at hle
      exact le_antisymm hle (hbin a t.succ (some v)).nonneg
    have hsum_succ : ∑ w : Option V, x a t.succ w = 1 :=
      hsum a t.succ (by simp [Fin.val_succ])
    rw [Fintype.sum_option, Finset.sum_eq_zero (fun v _ ↦ hzero_next v), add_zero] at hsum_succ
    linarith

private lemma satisfiesAbsorb_of_movement {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (hsum : SatisfiesPosSum x) (hin : SatisfiesStepIn G x)
    (hinit : SatisfiesInitPos γ x) : SatisfiesAbsorb x :=
  fun a t _ ↦ absorb_all_of_movement hbin hsum hin hinit a t

private lemma satisfiesStepOut_of_movement {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (hsum : SatisfiesPosSum x) (hin : SatisfiesStepIn G x)
    (hinit : SatisfiesInitPos γ x) : SatisfiesStepOut G x := by
  classical
  rw [satisfiesStepOut_iff_filter]
  intro a v t
  rcases hbin a t.castSucc (some v) with h0 | h1
  · rw [h0]
    have hnone : 0 ≤ x a t.succ none := (hbin a t.succ none).nonneg
    have hself : 0 ≤ x a t.succ (some v) := (hbin a t.succ (some v)).nonneg
    have hadj : 0 ≤ ∑ k ∈ Finset.univ.filter (G.Adj v ·), x a t.succ (some k) :=
      Finset.sum_nonneg fun k _ ↦ (hbin a t.succ (some k)).nonneg
    linarith
  · rw [h1]
    have hsum_prev := hsum.sum_eq_one_all hinit a t.castSucc
    have hsum_succ := hsum a t.succ (by simp [Fin.val_succ])
    obtain ⟨w, hw1, _⟩ := existsUnique_of_sum_binary_eq_one (hbin a t.succ) hsum_succ
    have hself : 0 ≤ x a t.succ (some v) := (hbin a t.succ (some v)).nonneg
    have hnone : 0 ≤ x a t.succ none := (hbin a t.succ none).nonneg
    have hadj_nn : ∀ x0 : V, 0 ≤ ∑ k ∈ Finset.univ.filter (G.Adj x0 ·), x a t.succ (some k) :=
      fun _ ↦ Finset.sum_nonneg fun k _ ↦ (hbin a t.succ (some k)).nonneg
    cases w with
    | none =>
      have hadj := hadj_nn v
      linarith
    | some u =>
      by_cases huv : u = v
      · subst huv
        have hadj := hadj_nn u
        linarith
      · have hle := (satisfiesStepIn_iff_filter.mp hin) a u t
        rw [hw1] at hle
        have hprev_u : x a t.castSucc (some u) = 0 :=
          eq_zero_of_sum_eq_one_of_eq_one (hbin a t.castSucc) hsum_prev h1
            (fun h ↦ huv (Option.some.inj h))
        rw [hprev_u, zero_add] at hle
        have hadj_vu : G.Adj v u := by
          by_contra hnadj
          have hsum_zero : ∑ k ∈ Finset.univ.filter (G.Adj · u), x a t.castSucc (some k) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hkv : k ≠ v := fun hEq ↦ hnadj (hEq ▸ hk.2)
            exact eq_zero_of_sum_eq_one_of_eq_one (hbin a t.castSucc) hsum_prev h1
              (fun h ↦ hkv (Option.some.inj h))
          linarith
        have hle_sum : x a t.succ (some u) ≤
            ∑ k ∈ Finset.univ.filter (G.Adj v ·), x a t.succ (some k) :=
          Finset.single_le_sum (fun k _ ↦ (hbin a t.succ (some k)).nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj_vu⟩)
        linarith

/-- Auxiliary constructor building `IsMovementFeasible` from `IsBinaryMovementVars`,
`SatisfiesPosSum`, `SatisfiesStepIn`, and `SatisfiesInitPos` (used for walk-indicator and
horizon-extension proofs). -/
theorem isMovementFeasible_of_minimal {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (hsum : SatisfiesPosSum x) (hin : SatisfiesStepIn G x)
    (hinit : SatisfiesInitPos γ x) : IsMovementFeasible G γ T x :=
  ⟨hbin, hsum, hin, satisfiesStepOut_of_movement hbin hsum hin hinit, hinit,
    satisfiesAbsorb_of_movement hbin hsum hin hinit⟩

end PositionSumHelpers

/-! ### Absorbing walks and exact walk characterization -/

section AbsorbingWalks

variable {V α : Type*}

/-- One-step transition admissibility in the augmented vertex space `Option V`: `none` is
absorbing (`none → none`), and from `some u` an agent may move to `none`, stay at `some u`,
or step along an edge `G.Adj u v` to `some v`. -/
def IsAbsorbingStep (G : SimpleGraph V) : Option V → Option V → Prop
  | none, none => True
  | none, some _ => False
  | some _, none => True
  | some u, some v => u = v ∨ G.Adj u v

lemma isAbsorbingStep_def (G : SimpleGraph V) (p q : Option V) :
    IsAbsorbingStep G p q =
      match p, q with
      | none, none => True
      | none, some _ => False
      | some _, none => True
      | some u, some v => u = v ∨ G.Adj u v := rfl

@[simp, grind =]
lemma isAbsorbingStep_none_none (G : SimpleGraph V) : IsAbsorbingStep G none none ↔ True :=
  Iff.rfl
@[simp, grind =]
lemma isAbsorbingStep_none_some (G : SimpleGraph V) (v : V) :
    IsAbsorbingStep G none (some v) ↔ False := Iff.rfl
@[simp, grind =]
lemma isAbsorbingStep_some_none (G : SimpleGraph V) (u : V) :
    IsAbsorbingStep G (some u) none ↔ True := Iff.rfl
@[simp, grind =]
lemma isAbsorbingStep_some_some (G : SimpleGraph V) (u v : V) :
    IsAbsorbingStep G (some u) (some v) ↔ u = v ∨ G.Adj u v := Iff.rfl

/-- An absorbing walk family `pos : α → Fin (T + 1) → Option V` starts each agent `a` at
`some (γ a)` and takes admissible absorbing steps `IsAbsorbingStep G` at every time step. -/
def IsAbsorbingWalk (G : SimpleGraph V) (γ : α → V) (T : ℕ)
    (pos : α → Fin (T + 1) → Option V) : Prop :=
  (∀ a, pos a 0 = some (γ a)) ∧
    ∀ a (t : Fin T), IsAbsorbingStep G (pos a t.castSucc) (pos a t.succ)

lemma isAbsorbingWalk_def (G : SimpleGraph V) (γ : α → V) (T : ℕ)
    (pos : α → Fin (T + 1) → Option V) :
    IsAbsorbingWalk G γ T pos =
      ((∀ a, pos a 0 = some (γ a)) ∧
        ∀ a (t : Fin T), IsAbsorbingStep G (pos a t.castSucc) (pos a t.succ)) := rfl
@[simp, grind =]
lemma isAbsorbingWalk_iff {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} :
    IsAbsorbingWalk G γ T pos ↔
      (∀ a, pos a 0 = some (γ a)) ∧
        ∀ a (t : Fin T), IsAbsorbingStep G (pos a t.castSucc) (pos a t.succ) := Iff.rfl

lemma IsAbsorbingWalk.init {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (h : IsAbsorbingWalk G γ T pos) (a : α) :
    pos a 0 = some (γ a) := h.1 a
lemma IsAbsorbingWalk.step {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (h : IsAbsorbingWalk G γ T pos) (a : α) (t : Fin T) :
    IsAbsorbingStep G (pos a t.castSucc) (pos a t.succ) := h.2 a t

/-- Binary `0`/`1` movement-variable indicator associated to a walk family `pos`. -/
def indicatorOfWalk [DecidableEq V] {T : ℕ} (pos : α → Fin (T + 1) → Option V) :
    α → Fin (T + 1) → Option V → ℝ :=
  fun a t v ↦ if pos a t = v then 1 else 0

lemma indicatorOfWalk_def [DecidableEq V] {T : ℕ} (pos : α → Fin (T + 1) → Option V) :
    indicatorOfWalk pos = fun a t v ↦ if pos a t = v then 1 else 0 := rfl
@[simp, grind =]
lemma indicatorOfWalk_apply [DecidableEq V] {T : ℕ} (pos : α → Fin (T + 1) → Option V)
    (a : α) (t : Fin (T + 1)) (v : Option V) :
    indicatorOfWalk pos a t v = if pos a t = v then 1 else 0 := rfl
@[grind =]
lemma indicatorOfWalk_eq_one_iff [DecidableEq V] {T : ℕ} {pos : α → Fin (T + 1) → Option V}
    {a : α} {t : Fin (T + 1)} {v : Option V} :
    indicatorOfWalk pos a t v = 1 ↔ pos a t = v := by
  rw [indicatorOfWalk_apply]; split_ifs with h <;> simp [h]
@[grind =]
lemma indicatorOfWalk_eq_zero_iff [DecidableEq V] {T : ℕ} {pos : α → Fin (T + 1) → Option V}
    {a : α} {t : Fin (T + 1)} {v : Option V} :
    indicatorOfWalk pos a t v = 0 ↔ pos a t ≠ v := by
  rw [indicatorOfWalk_apply]; split_ifs with h <;> simp [h]

/-- Every entry of `indicatorOfWalk pos` is binary (`0` or `1`). -/
lemma isBinaryMovementVars_indicatorOfWalk [DecidableEq V] {T : ℕ}
    (pos : α → Fin (T + 1) → Option V) : IsBinaryMovementVars (indicatorOfWalk pos) :=
  fun a t v ↦ by rw [indicatorOfWalk_apply]; exact Optimization.isBinary_ite (pos a t = v)

/-- `indicatorOfWalk` is injective on walk families `pos`. -/
lemma indicatorOfWalk_injective [DecidableEq V] {T : ℕ} :
    Function.Injective (indicatorOfWalk (V := V) (α := α) (T := T)) := by
  intro pos₁ pos₂ hEq
  funext a t
  have h1 : indicatorOfWalk pos₁ a t (pos₁ a t) = 1 := by simp
  rw [hEq] at h1
  exact (indicatorOfWalk_eq_one_iff.mp h1).symm

/-- `indicatorOfWalk pos` is movement feasible on `(G, γ, T)` if and only if `pos` is an
absorbing walk. -/
theorem isMovementFeasible_indicatorOfWalk_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {γ : α → V} {T : ℕ} {pos : α → Fin (T + 1) → Option V} :
    IsMovementFeasible G γ T (indicatorOfWalk pos) ↔ IsAbsorbingWalk G γ T pos := by
  classical
  constructor
  · intro hfeas
    refine ⟨fun a ↦ indicatorOfWalk_eq_one_iff.mp (hfeas.initPos.1 a), fun a t ↦ ?_⟩
    cases hprev : pos a t.castSucc with
    | none =>
      have h1 : indicatorOfWalk pos a t.castSucc none = 1 :=
        indicatorOfWalk_eq_one_iff.mpr hprev
      have habs := absorb_all_of_movement hfeas.binary hfeas.posSum hfeas.stepIn
        hfeas.initPos a t
      have hsucc1 : indicatorOfWalk pos a t.succ none = 1 :=
        le_antisymm (hfeas.binary a t.succ none).le_one (by linarith)
      rw [indicatorOfWalk_eq_one_iff.mp hsucc1]
      simp
    | some u =>
      cases hnext : pos a t.succ with
      | none => simp
      | some v =>
        have h1 : indicatorOfWalk pos a t.succ (some v) = 1 :=
          indicatorOfWalk_eq_one_iff.mpr hnext
        have hle := (satisfiesStepIn_iff_filter.mp hfeas.stepIn) a v t
        rw [h1] at hle
        by_contra hbad
        rw [isAbsorbingStep_some_some] at hbad
        push Not at hbad
        have hprev_v : indicatorOfWalk pos a t.castSucc (some v) = 0 :=
          indicatorOfWalk_eq_zero_iff.mpr fun h ↦ by
            rw [hprev] at h; exact hbad.1 (Option.some.inj h)
        have hsum0 : ∑ k ∈ Finset.univ.filter (G.Adj · v),
            indicatorOfWalk pos a t.castSucc (some k) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          exact indicatorOfWalk_eq_zero_iff.mpr fun hku ↦ by
            rw [hprev] at hku
            exact hbad.2 ((Option.some.inj hku).symm ▸ hk.2)
        linarith
  · intro hwalk
    refine isMovementFeasible_of_minimal (isBinaryMovementVars_indicatorOfWalk pos)
      (fun a t _ ↦ ?_) ?_ ⟨fun a ↦ ?_, fun a v hv ↦ ?_⟩
    · rw [Finset.sum_eq_single (pos a t)
        (fun w _ hw ↦ indicatorOfWalk_eq_zero_iff.mpr hw.symm)
        (fun hnot ↦ absurd (Finset.mem_univ (pos a t)) hnot)]
      exact indicatorOfWalk_eq_one_iff.mpr rfl
    · rw [satisfiesStepIn_iff_filter]
      intro a v t
      have hself_nn : 0 ≤ indicatorOfWalk pos a t.castSucc (some v) :=
        (isBinaryMovementVars_indicatorOfWalk pos _ _ _).nonneg
      have hsum_nn : ∀ w : V, 0 ≤ ∑ k ∈ Finset.univ.filter (G.Adj · w),
          indicatorOfWalk pos a t.castSucc (some k) := fun w ↦
        Finset.sum_nonneg fun k _ ↦ (isBinaryMovementVars_indicatorOfWalk pos _ _ _).nonneg
      by_cases hv : pos a t.succ = some v
      · have hstep := hwalk.step a t
        rw [hv] at hstep
        cases hprev : pos a t.castSucc with
        | none => simp [hprev] at hstep
        | some u =>
          rw [hprev, isAbsorbingStep_some_some] at hstep
          rw [indicatorOfWalk_eq_one_iff.mpr hv]
          have hp1 : indicatorOfWalk pos a t.castSucc (some u) = 1 :=
            indicatorOfWalk_eq_one_iff.mpr hprev
          rcases hstep with rfl | hadj
          · have hsn := hsum_nn u
            linarith
          · have hle_sum : indicatorOfWalk pos a t.castSucc (some u) ≤
                ∑ k ∈ Finset.univ.filter (G.Adj · v),
                  indicatorOfWalk pos a t.castSucc (some k) :=
              Finset.single_le_sum
                (fun k _ ↦ (isBinaryMovementVars_indicatorOfWalk pos _ _ _).nonneg)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩)
            linarith
      · rw [indicatorOfWalk_eq_zero_iff.mpr hv]
        have hsn := hsum_nn v
        linarith
    · exact indicatorOfWalk_eq_one_iff.mpr (hwalk.init a)
    · exact indicatorOfWalk_eq_zero_iff.mpr (by rw [hwalk.init a]; exact hv.symm)

/-- Exact walk characterization of movement feasibility: `x` is movement feasible if and only if
`x` is the `0`/`1` indicator of an absorbing walk `pos`. -/
theorem isMovementFeasible_iff_exists_absorbingWalk [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {γ : α → V} {T : ℕ} {x : α → Fin (T + 1) → Option V → ℝ} :
    IsMovementFeasible G γ T x ↔ ∃ pos, IsAbsorbingWalk G γ T pos ∧ x = indicatorOfWalk pos := by
  constructor
  · intro hfeas
    have huniq : ∀ a (t : Fin (T + 1)), ∃! w : Option V, x a t w = 1 := fun a t ↦
      existsUnique_of_sum_binary_eq_one (hfeas.binary a t)
        (hfeas.posSum.sum_eq_one_all hfeas.initPos a t)
    choose pos hpos1 hposUniq using huniq
    have hx : x = indicatorOfWalk pos := by
      funext a t w
      by_cases hw : pos a t = w
      · rw [← hw, hpos1 a t, indicatorOfWalk_eq_one_iff.mpr rfl]
      · have h0 : x a t w = 0 := (hfeas.binary a t w).eq_zero_of_ne_one fun h1 ↦
          hw (hposUniq a t w h1).symm
        rw [h0, indicatorOfWalk_eq_zero_iff.mpr hw]
    exact ⟨pos, isMovementFeasible_indicatorOfWalk_iff.mp (hx ▸ hfeas), hx⟩
  · rintro ⟨pos, hwalk, rfl⟩
    exact isMovementFeasible_indicatorOfWalk_iff.mpr hwalk

/-- Unique walk characterization of movement feasibility. -/
theorem isMovementFeasible_iff_existsUnique_absorbingWalk [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {γ : α → V} {T : ℕ} {x : α → Fin (T + 1) → Option V → ℝ} :
    IsMovementFeasible G γ T x ↔
      ∃! pos, IsAbsorbingWalk G γ T pos ∧ x = indicatorOfWalk pos := by
  refine ⟨fun hfeas ↦ ?_,
    fun ⟨pos, hp, _⟩ ↦ isMovementFeasible_iff_exists_absorbingWalk.mpr ⟨pos, hp⟩⟩
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  exact ⟨pos, ⟨hwalk, hx⟩, fun pos' ⟨_, hx'⟩ ↦ indicatorOfWalk_injective (hx'.symm.trans hx)⟩

/-- Once an absorbing walk enters `none`, it remains at `none` at all later times. -/
theorem IsAbsorbingWalk.eq_none_of_le {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {s t : Fin (T + 1)} (hst : s ≤ t) (hs : pos a s = none) :
    pos a t = none := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t.val = s.val + k := Nat.exists_eq_add_of_le hst
  induction k generalizing t with
  | zero =>
    have hEq : t = s := Fin.ext (by omega)
    simpa [hEq] using hs
  | succ k ih =>
    have hlt : s.val + k < T + 1 := by omega
    let t' : Fin (T + 1) := ⟨s.val + k, hlt⟩
    have ht'_le : s ≤ t' := Nat.le_add_right s.val k
    have hnone' : pos a t' = none := ih ht'_le rfl
    have hltT : s.val + k < T := by
      have : t.val < T + 1 := t.isLt
      omega
    let stepIdx : Fin T := ⟨s.val + k, hltT⟩
    have hcast : stepIdx.castSucc = t' := Fin.ext rfl
    have hsucc : stepIdx.succ = t := Fin.ext (by simp [stepIdx]; omega)
    have hstep := hwalk.step a stepIdx
    rw [hcast, hsucc, hnone'] at hstep
    cases hpt : pos a t with
    | none => rfl
    | some v => rw [hpt] at hstep; simp at hstep

/-- If an absorbing walk visits `some v` at time `t`, then at any earlier time `s ≤ t` it is at
some real vertex `some u` reachable from `v` by a walk of length at most `t.val - s.val`. -/
theorem IsAbsorbingWalk.exists_walk_of_le {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {s t : Fin (T + 1)} (hst : s ≤ t) {v : V} (ht : pos a t = some v) :
    ∃ u : V, ∃ w : G.Walk u v, pos a s = some u ∧ w.length ≤ t.val - s.val := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t.val = s.val + k := Nat.exists_eq_add_of_le hst
  induction k generalizing t v with
  | zero =>
    have hEq : t = s := Fin.ext (by omega)
    subst hEq
    exact ⟨v, .nil, ht, by simp⟩
  | succ k ih =>
    have hlt : s.val + k < T + 1 := by omega
    let t' : Fin (T + 1) := ⟨s.val + k, hlt⟩
    have ht'_le : s ≤ t' := Nat.le_add_right s.val k
    have hltT : s.val + k < T := by
      have : t.val < T + 1 := t.isLt
      omega
    let stepIdx : Fin T := ⟨s.val + k, hltT⟩
    have hcast : stepIdx.castSucc = t' := Fin.ext rfl
    have hsucc : stepIdx.succ = t := Fin.ext (by simp [stepIdx]; omega)
    have hstep := hwalk.step a stepIdx
    rw [hcast, hsucc, ht] at hstep
    cases hpt' : pos a t' with
    | none => rw [hpt'] at hstep; simp at hstep
    | some w =>
      rw [hpt', isAbsorbingStep_some_some] at hstep
      obtain ⟨u, p, hpu, hplen⟩ := ih ht'_le hpt' rfl
      have hlen_bound : t'.val - s.val = k := by simp [t']
      rcases hstep with rfl | hadj
      · exact ⟨u, p, hpu, by omega⟩
      · exact ⟨u, p.concat hadj, hpu, by simp [SimpleGraph.Walk.length_concat]; omega⟩

/-- Extended graph distance along a sub-interval `[s, t]` of an absorbing walk. -/
theorem IsAbsorbingWalk.edist_le_sub_of_le {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {s t : Fin (T + 1)} (hst : s ≤ t) {u v : V}
    (hs : pos a s = some u) (ht : pos a t = some v) :
    G.edist u v ≤ ((t.val - s.val : ℕ) : ℕ∞) := by
  obtain ⟨u', w, hsu', hwlen⟩ := hwalk.exists_walk_of_le hst ht
  have hu : u' = u := Option.some.inj (hsu'.symm.trans hs)
  subst hu
  exact (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hwlen)

/-- Extended distance from an agent's starting vertex `γ a` to any vertex `v` visited at time
`t` is at most `t`. -/
theorem IsAbsorbingWalk.edist_le_of_eq_some {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {t : Fin (T + 1)} {v : V} (ht : pos a t = some v) :
    G.edist (γ a) v ≤ (t.val : ℕ∞) := by
  have hle := hwalk.edist_le_sub_of_le (Fin.zero_le t) (hwalk.init a) ht
  simpa using hle

/-- Under target-exit forcing, any real vertex visited by an absorbing walk
must occur no later than any positive-time visit to `target`. -/
theorem IsAbsorbingWalk.le_of_targetExit [DecidableEq V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {target v : V} {t t' : Fin (T + 1)}
    (hexit : SatisfiesTargetExit (indicatorOfWalk pos) target)
    (ht'pos : 0 < t'.val) (ht' : pos a t' = some target) (ht : pos a t = some v) :
    t ≤ t' := by
  by_contra hnot
  push Not at hnot
  have hltT : t'.val < T := by
    have : t.val < T + 1 := t.isLt
    have : t'.val < t.val := hnot
    omega
  let idx : Fin T := ⟨t'.val, hltT⟩
  have hcast : idx.castSucc = t' := Fin.ext rfl
  have hex := hexit a idx ht'pos
  rw [hcast, indicatorOfWalk_eq_one_iff.mpr ht'] at hex
  have hsucc_one : indicatorOfWalk pos a idx.succ none = 1 :=
    le_antisymm (isBinaryMovementVars_indicatorOfWalk pos a idx.succ none).le_one hex
  have hnone_succ : pos a idx.succ = none := indicatorOfWalk_eq_one_iff.mp hsucc_one
  have hle_t : idx.succ ≤ t := by
    change idx.succ.val ≤ t.val
    simp only [idx, Fin.val_succ]
    exact hnot
  have hnone_t : pos a t = none := hwalk.eq_none_of_le hle_t hnone_succ
  rw [ht] at hnone_t
  cases hnone_t

end AbsorbingWalks

/-! ### Shortest-path variable reductions (Section 2.3) -/

section ShortestPathReductions

variable {V α : Type*} [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}

/-- First shortest-path variable reduction: if the graph distance from
agent `a`'s starting vertex `γ a` to `v` strictly exceeds `t`, then `x a t (some v) = 0`.
Using `G.edist : ℕ∞` handles disconnected graphs cleanly since unreachable vertices have
distance `⊤`. -/
theorem eq_zero_of_lt_edist {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {a : α} {t : Fin (T + 1)} {v : V}
    (hlt : (t.val : ℕ∞) < G.edist (γ a) v) : x a t (some v) = 0 := by
  classical
  obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  rw [indicatorOfWalk_eq_zero_iff]
  intro hpos
  exact absurd (hwalk.edist_le_of_eq_some hpos) (not_le_of_gt hlt)

/-- Time-and-distance bound under target exit forcing: if agent `a` visits
`target` at `t' ≥ 1` and real vertex `v` at time `t`, then `t ≤ t'` and
`t + G.edist v target ≤ t' ≤ T`. -/
theorem IsMovementFeasible.le_and_add_edist_le_of_targetExit
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    {target : V} (hexit : SatisfiesTargetExit x target) {a : α} {t t' : Fin (T + 1)} {v : V}
    (ht'pos : 0 < t'.val) (ht' : x a t' (some target) = 1) (ht : x a t (some v) = 1) :
    t ≤ t' ∧ (t.val : ℕ∞) + G.edist v target ≤ (t'.val : ℕ∞) ∧ (t'.val : ℕ∞) ≤ (T : ℕ∞) := by
  classical
  obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  have hpos_t' : pos a t' = some target := indicatorOfWalk_eq_one_iff.mp ht'
  have hpos_t : pos a t = some v := indicatorOfWalk_eq_one_iff.mp ht
  have htt' : t ≤ t' := hwalk.le_of_targetExit hexit ht'pos hpos_t' hpos_t
  refine ⟨htt', ?_, Nat.cast_le.mpr (Nat.lt_succ_iff.mp t'.isLt)⟩
  have hed : G.edist v target ≤ ((t'.val - t.val : ℕ) : ℕ∞) :=
    hwalk.edist_le_sub_of_le htt' hpos_t hpos_t'
  have hsub : t.val + (t'.val - t.val) = t'.val := Nat.add_sub_of_le htt'
  calc
    (t.val : ℕ∞) + G.edist v target
      ≤ (t.val : ℕ∞) + ((t'.val - t.val : ℕ) : ℕ∞) := add_le_add le_rfl hed
    _ = ((t.val + (t'.val - t.val) : ℕ) : ℕ∞) := by norm_cast
    _ = (t'.val : ℕ∞) := by rw [hsub]

/-- Second shortest-path variable reduction: for any `t ≥ 1`, under
movement feasibility, target-exit forcing, and excess-agent elimination, if `T < t + G.edist v
target`, then `x a t (some v) = 0`. -/
theorem eq_zero_of_add_edist_gt {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {target : V} (hexit : SatisfiesTargetExit x target)
    (hexcess : SatisfiesExcessAgents x target) {a : α} {t : Fin (T + 1)} {v : V}
    (htpos : 0 < t.val) (hgt : (T : ℕ∞) < (t.val : ℕ∞) + G.edist v target) :
    x a t (some v) = 0 := by
  classical
  have hT : 0 < T := by
    have : t.val < T + 1 := t.isLt
    omega
  refine (hfeas.binary a t (some v)).eq_zero_of_ne_one fun h1 ↦ ?_
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  have hpos_t : pos a t = some v := by
    rw [hx] at h1
    exact indicatorOfWalk_eq_one_iff.mp h1
  let tOne : Fin (T + 1) := ⟨1, Nat.succ_lt_succ hT⟩
  have hnone1 : x a tOne none = 0 := by
    rw [hx, indicatorOfWalk_eq_zero_iff]
    intro hnone
    have hnone_t := hwalk.eq_none_of_le htpos hnone
    rw [hpos_t] at hnone_t
    cases hnone_t
  have hex := hexcess a hT
  change 1 - ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val), x a s (some target) ≤
    x a tOne none at hex
  rw [hnone1] at hex
  have hsum1 : 1 ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val),
      x a s (some target) := by linarith
  obtain ⟨t', ht'mem, ht'1⟩ := exists_eq_one_of_one_le_sum_binary
    (Finset.univ.filter (fun s : Fin (T + 1) ↦ 0 < s.val))
    (fun s _ ↦ hfeas.binary a s (some target)) hsum1
  rw [Finset.mem_filter] at ht'mem
  obtain ⟨_, hbound, ht'le⟩ := hfeas.le_and_add_edist_le_of_targetExit hexit ht'mem.2 ht'1 h1
  exact absurd (hbound.trans ht'le) (not_le_of_gt hgt)

/-- Fixed-horizon single-agent variant of `\label{reduction2}`: when `α` is a subsingleton and
`SatisfiesFixedTarget x target` holds, any `v` with `T < t + G.edist v target` has
`x a t (some v) = 0`. -/
theorem eq_zero_of_add_edist_gt_of_subsingleton [Fintype α] [Subsingleton α]
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x) {target : V}
    (hfixed : SatisfiesFixedTarget x target) {a : α} {t : Fin (T + 1)} {v : V}
    (hgt : (T : ℕ∞) < (t.val : ℕ∞) + G.edist v target) : x a t (some v) = 0 := by
  classical
  have hsum1 : x a (Fin.last T) (some target) = 1 := by
    have hle := hfixed
    rw [satisfiesFixedTarget_iff, Finset.sum_eq_single a
      (fun b _ hba ↦ absurd (Subsingleton.elim b a) hba)
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot)] at hle
    exact le_antisymm (hfeas.binary a (Fin.last T) (some target)).le_one hle
  refine (hfeas.binary a t (some v)).eq_zero_of_ne_one fun h1 ↦ ?_
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  rw [hx] at h1 hsum1
  have hpos_t : pos a t = some v := indicatorOfWalk_eq_one_iff.mp h1
  have hpos_last : pos a (Fin.last T) = some target := indicatorOfWalk_eq_one_iff.mp hsum1
  have hle_last : t ≤ Fin.last T := Fin.le_last t
  have hed := hwalk.edist_le_sub_of_le hle_last hpos_t hpos_last
  have hadd : (t.val : ℕ∞) + G.edist v target ≤ (T : ℕ∞) := by
    have hsub : t.val + ((Fin.last T).val - t.val) = T := by
      simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp t.isLt)]
    calc
      (t.val : ℕ∞) + G.edist v target
        ≤ (t.val : ℕ∞) + (((Fin.last T).val - t.val : ℕ) : ℕ∞) := add_le_add le_rfl hed
      _ = ((t.val + ((Fin.last T).val - t.val) : ℕ) : ℕ∞) := by norm_cast
      _ = (T : ℕ∞) := by rw [hsub]
  exact absurd hadd (not_le_of_gt hgt)

end ShortestPathReductions

/-! ### Minimum-time optimality structure (Section 2.2) -/

section MinTimeOptimality

variable {V α : Type*} [Fintype V] {G : SimpleGraph V} {γ : α → V} {T : ℕ}

/-- Under `IsMovementFeasible` and `SatisfiesTargetExit`, each agent visits `target` at most once
among positive time steps `t ≥ 1`. -/
theorem IsMovementFeasible.target_hit_unique_of_targetExit
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    {target : V} (hexit : SatisfiesTargetExit x target) {a : α} {t₁ t₂ : Fin (T + 1)}
    (ht₁pos : 0 < t₁.val) (ht₂pos : 0 < t₂.val)
    (ht₁ : x a t₁ (some target) = 1) (ht₂ : x a t₂ (some target) = 1) : t₁ = t₂ :=
  le_antisymm
    (hfeas.le_and_add_edist_le_of_targetExit hexit ht₂pos ht₂ ht₁).1
    (hfeas.le_and_add_edist_le_of_targetExit hexit ht₁pos ht₁ ht₂).1

omit [Fintype V] in
private lemma absorbAtOne_isAbsorbingWalk [DecidableEq α] {pos : α → Fin (T + 1) → Option V}
    (hwalk : IsAbsorbingWalk G γ T pos) (a₂ : α) :
    IsAbsorbingWalk G γ T (fun a t ↦ if a = a₂ ∧ 0 < t.val then none else pos a t) := by
  refine ⟨fun a ↦ by simp [hwalk.init a], fun a t ↦ ?_⟩
  dsimp only
  rcases eq_or_ne a a₂ with rfl | ha_ne
  · have hsucc : (if a = a ∧ 0 < t.succ.val then none else pos a t.succ) = none := by
      split_ifs with h
      · rfl
      · exact absurd ⟨rfl, by simp [Fin.val_succ]⟩ h
    by_cases ht0 : 0 < t.val
    · have hcast : (if a = a ∧ 0 < t.castSucc.val then none else pos a t.castSucc) = none := by
        split_ifs with h
        · rfl
        · exact absurd ⟨rfl, by simpa [Fin.val_castSucc] using ht0⟩ h
      rw [hcast, hsucc]; simp
    · have hcast_eq : t.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht0)
      have hcast : (if a = a ∧ 0 < t.castSucc.val then none else pos a t.castSucc) =
          pos a t.castSucc := by
        split_ifs with h
        · exact absurd h.2 (by simp [hcast_eq])
        · rfl
      rw [hcast, hsucc, hcast_eq, hwalk.init a]; simp
  · have hcast : (if a = a₂ ∧ 0 < t.castSucc.val then none else pos a t.castSucc) =
        pos a t.castSucc := by split_ifs with h <;> [exact absurd h.1 ha_ne; rfl]
    have hsucc : (if a = a₂ ∧ 0 < t.succ.val then none else pos a t.succ) = pos a t.succ := by
      split_ifs with h <;> [exact absurd h.1 ha_ne; rfl]
    rw [hcast, hsucc]; exact hwalk.step a t

private lemma minTimeObj_strict_drop_of_two_agents [Fintype α]
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    {target : V} (hexit : SatisfiesTargetExit x target)
    {a₁ a₂ : α} {t₁ t₂ : Fin (T + 1)} (ha : a₂ ≠ a₁) (ht₁pos : 0 < t₁.val)
    (ht₂pos : 0 < t₂.val) (hp₁one : x a₁ t₁ (some target) = 1)
    (hp₂one : x a₂ t₂ (some target) = 1) :
    ∃ y, IsMovementFeasible G γ T y ∧ SatisfiesTargetExit y target ∧
      SatisfiesHorizonTarget y target ∧ minTimeObj y target < minTimeObj x target := by
  classical
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  let pos' : α → Fin (T + 1) → Option V := fun a t ↦
    if a = a₂ ∧ 0 < t.val then none else pos a t
  let y := indicatorOfWalk pos'
  have hy_feas : IsMovementFeasible G γ T y :=
    isMovementFeasible_indicatorOfWalk_iff.mpr (absorbAtOne_isAbsorbingWalk hwalk a₂)
  have hy_exit : SatisfiesTargetExit y target := by
    intro a t htpos
    rcases eq_or_ne a a₂ with rfl | ha_ne
    · have hy0 : y a t.castSucc (some target) = 0 := by
        rw [indicatorOfWalk_eq_zero_iff]
        have hp' : pos' a t.castSucc = none := by
          dsimp [pos']
          split_ifs with h
          · rfl
          · exact absurd ⟨rfl, by simpa [Fin.val_castSucc] using htpos⟩ h
        rw [hp']; exact (Option.some_ne_none _).symm
      rw [hy0]; exact (hy_feas.binary a t.succ none).nonneg
    · have hy_eq : ∀ s, y a s = x a s := fun s ↦ by
        rw [hx]; funext w; simp [y, pos', ha_ne]
      rw [hy_eq t.castSucc, hy_eq t.succ]; exact hexit a t htpos
  have hy_tgt : SatisfiesHorizonTarget y target := by
    rw [satisfiesHorizonTarget_iff]
    rw [hx] at hp₁one
    have hpos1 : pos a₁ t₁ = some target := indicatorOfWalk_eq_one_iff.mp hp₁one
    have hterm1 : y a₁ t₁ (some target) = 1 := by simp [y, pos', Ne.symm ha, hpos1]
    have hmem : t₁ ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht₁pos⟩
    have hinner : 1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        y a₁ t (some target) :=
      hterm1.symm.le.trans
        (single_le_sum_binary _ (fun t _ ↦ hy_feas.binary a₁ t (some target)) hmem)
    exact hinner.trans (Finset.single_le_sum
      (fun a _ ↦ sum_binary_nonneg _ fun t _ ↦ hy_feas.binary a t (some target))
      (Finset.mem_univ a₁))
  refine ⟨y, hy_feas, hy_exit, hy_tgt, ?_⟩
  rw [minTimeObj_eq_sum_pos, minTimeObj_eq_sum_pos]
  have hlt_a2 :
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (t.val : ℝ) * y a₂ t (some target) <
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (t.val : ℝ) * x a₂ t (some target) := by
    have hy_a2_zero :
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          (t.val : ℝ) * y a₂ t (some target) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht
      have hy0 : y a₂ t (some target) = 0 := by
        rw [indicatorOfWalk_eq_zero_iff]
        have hp' : pos' a₂ t = none := by
          dsimp [pos']; split_ifs with h <;> [rfl; exact absurd ⟨rfl, ht.2⟩ h]
        rw [hp']; exact (Option.some_ne_none _).symm
      rw [hy0, mul_zero]
    have hmem : t₂ ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, ht₂pos⟩
    have hsingle : (t₂.val : ℝ) * x a₂ t₂ (some target) ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          (t.val : ℝ) * x a₂ t (some target) :=
      Finset.single_le_sum (fun t _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (hfeas.binary a₂ t (some target)).nonneg) hmem
    have ht2_ge1 : (1 : ℝ) ≤ (t₂.val : ℝ) := by exact_mod_cast ht₂pos
    rw [hp₂one, mul_one] at hsingle
    linarith
  refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₂, Finset.mem_univ a₂, hlt_a2⟩
  rcases eq_or_ne a a₂ with rfl | ha_ne
  · exact le_of_lt hlt_a2
  · refine le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [hx]; simp [y, pos', ha_ne]

/-- Any minimizer `x` of `minTimeObj` among solutions satisfying `IsMovementFeasible`,
`SatisfiesTargetExit`, and `SatisfiesHorizonTarget` has a unique positive-time target arrival
`(a, t)` with `0 < t.val` and `x a t (some target) = 1`, and `minTimeObj x target = t.val`. -/
theorem IsMovementFeasible.existsUnique_target_hit_of_minTimeObj_min [Fintype α]
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    {target : V} (hexit : SatisfiesTargetExit x target) (htgt : SatisfiesHorizonTarget x target)
    (hmin : ∀ y, IsMovementFeasible G γ T y → SatisfiesTargetExit y target →
      SatisfiesHorizonTarget y target → minTimeObj x target ≤ minTimeObj y target) :
    (∃! p : α × Fin (T + 1), 0 < p.2.val ∧ x p.1 p.2 (some target) = 1) ∧
      ∀ p : α × Fin (T + 1), 0 < p.2.val → x p.1 p.2 (some target) = 1 →
        minTimeObj x target = (p.2.val : ℝ) := by
  classical
  have hsum_ge : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : α × Fin (T + 1) ↦ 0 < p.2.val),
      x p.1 p.2 (some target) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hrew : ∑ a : α, ∑ t : Fin (T + 1), (if 0 < t.val then x a t (some target) else 0) =
        ∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          x a t (some target) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_filter]
    rw [hrew]
    exact htgt
  obtain ⟨⟨a₁, t₁⟩, hp₁mem, hp₁one⟩ := exists_eq_one_of_one_le_sum_binary
    (Finset.univ.filter (fun p : α × Fin (T + 1) ↦ 0 < p.2.val))
    (fun p _ ↦ hfeas.binary p.1 p.2 (some target)) hsum_ge
  have ht₁pos : 0 < t₁.val := (Finset.mem_filter.mp hp₁mem).2
  have huniq : ∀ p : α × Fin (T + 1), 0 < p.2.val → x p.1 p.2 (some target) = 1 →
      p = (a₁, t₁) := by
    rintro ⟨a₂, t₂⟩ ht₂pos hp₂one
    by_cases ha : a₂ = a₁
    · subst ha
      exact Prod.ext rfl (hfeas.target_hit_unique_of_targetExit hexit ht₂pos ht₁pos hp₂one hp₁one)
    · obtain ⟨y, hy_feas, hy_exit, hy_tgt, hdiff⟩ :=
        minTimeObj_strict_drop_of_two_agents hfeas hexit ha ht₁pos ht₂pos hp₁one hp₂one
      exact absurd (hmin y hy_feas hy_exit hy_tgt) (not_le_of_gt hdiff)
  refine ⟨⟨(a₁, t₁), ⟨ht₁pos, hp₁one⟩, fun p ⟨hppos, hpone⟩ ↦ huniq p hppos hpone⟩, ?_⟩
  rintro ⟨a, t⟩ htpos htone
  have hpeq := huniq (a, t) htpos htone
  have haeq : a = a₁ := congrArg Prod.fst hpeq
  have hteq : t = t₁ := congrArg Prod.snd hpeq
  subst haeq hteq
  rw [minTimeObj_eq_sum_pos]
  rw [Finset.sum_eq_single a
    (fun b _ hba ↦ Finset.sum_eq_zero fun s hs ↦ by
      rw [Finset.mem_filter] at hs
      have h0 : x b s (some target) = 0 := (hfeas.binary b s (some target)).eq_zero_of_ne_one
        fun h1 ↦ hba (congrArg Prod.fst (huniq (b, s) hs.2 h1))
      rw [h0, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_univ a) hnot)]
  rw [Finset.sum_eq_single t
    (fun s hs hst ↦ by
      rw [Finset.mem_filter] at hs
      have h0 : x a s (some target) = 0 := (hfeas.binary a s (some target)).eq_zero_of_ne_one
        fun h1 ↦ hst (congrArg Prod.snd (huniq (a, s) hs.2 h1))
      rw [h0, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htpos⟩) hnot)]
  rw [htone, mul_one]

end MinTimeOptimality

/-! ### Exit strategy shortest-path bounds (Section 2.4.2) -/

section ExitStrategy

variable {V α : Type*} {G : SimpleGraph V} {γ : α → V} {T : ℕ}

/-- Modified shortest-path distance condition for an absorbing walk visiting intermediate target
`ξ` at `t_ξ` and extraction vertex `target` at `t_N ≥ t_ξ`: any real vertex `v` visited at time
`t ≤ t_N` lies either on the pre-`ξ` leg or on the post-`ξ` leg within horizon `T`. -/
theorem IsAbsorbingWalk.edist_exit_bounds_of_le {pos : α → Fin (T + 1) → Option V}
    (hwalk : IsAbsorbingWalk G γ T pos) {a : α} {ξ target v : V}
    {t_ξ t_N t : Fin (T + 1)} (htξ : pos a t_ξ = some ξ) (htN : pos a t_N = some target)
    (htξN : t_ξ ≤ t_N) (ht : pos a t = some v) (ht_le : t ≤ t_N) :
    (G.edist (γ a) v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v ξ + G.edist ξ target ≤ (T : ℕ∞)) ∨
      (G.edist (γ a) ξ + G.edist ξ v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v target ≤ (T : ℕ∞)) := by
  have htN_le_T : (t_N.val : ℕ∞) ≤ (T : ℕ∞) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp t_N.isLt)
  rcases le_total t t_ξ with httξ | htξt
  · left
    refine ⟨hwalk.edist_le_of_eq_some ht, ?_⟩
    have hvξ : G.edist v ξ ≤ ((t_ξ.val - t.val : ℕ) : ℕ∞) :=
      hwalk.edist_le_sub_of_le httξ ht htξ
    have hξN : G.edist ξ target ≤ ((t_N.val - t_ξ.val : ℕ) : ℕ∞) :=
      hwalk.edist_le_sub_of_le htξN htξ htN
    have hsum_nat : t.val + (t_ξ.val - t.val) + (t_N.val - t_ξ.val) = t_N.val := by
      have h1 : t.val ≤ t_ξ.val := httξ
      have h2 : t_ξ.val ≤ t_N.val := htξN
      omega
    calc
      (t.val : ℕ∞) + G.edist v ξ + G.edist ξ target
        ≤ (t.val : ℕ∞) + ((t_ξ.val - t.val : ℕ) : ℕ∞) + ((t_N.val - t_ξ.val : ℕ) : ℕ∞) :=
          add_le_add (add_le_add le_rfl hvξ) hξN
      _ = ((t.val + (t_ξ.val - t.val) + (t_N.val - t_ξ.val) : ℕ) : ℕ∞) := by norm_cast
      _ = (t_N.val : ℕ∞) := by rw [hsum_nat]
      _ ≤ (T : ℕ∞) := htN_le_T
  · right
    have hγξ : G.edist (γ a) ξ ≤ (t_ξ.val : ℕ∞) := hwalk.edist_le_of_eq_some htξ
    have hξv : G.edist ξ v ≤ ((t.val - t_ξ.val : ℕ) : ℕ∞) :=
      hwalk.edist_le_sub_of_le htξt htξ ht
    have hvN : G.edist v target ≤ ((t_N.val - t.val : ℕ) : ℕ∞) :=
      hwalk.edist_le_sub_of_le ht_le ht htN
    have hsum1 : t_ξ.val + (t.val - t_ξ.val) = t.val := Nat.add_sub_of_le htξt
    have hsum2 : t.val + (t_N.val - t.val) = t_N.val := Nat.add_sub_of_le ht_le
    refine ⟨?_, ?_⟩
    · calc
        G.edist (γ a) ξ + G.edist ξ v
          ≤ (t_ξ.val : ℕ∞) + ((t.val - t_ξ.val : ℕ) : ℕ∞) := add_le_add hγξ hξv
        _ = ((t_ξ.val + (t.val - t_ξ.val) : ℕ) : ℕ∞) := by norm_cast
        _ = (t.val : ℕ∞) := by rw [hsum1]
    · calc
        (t.val : ℕ∞) + G.edist v target
          ≤ (t.val : ℕ∞) + ((t_N.val - t.val : ℕ) : ℕ∞) := add_le_add le_rfl hvN
        _ = ((t.val + (t_N.val - t.val) : ℕ) : ℕ∞) := by norm_cast
        _ = (t_N.val : ℕ∞) := by rw [hsum2]
        _ ≤ (T : ℕ∞) := htN_le_T

/-- Exit-strategy modified shortest-path reduction under target-exit forcing:
removing the explicit `t ≤ t_N` hypothesis when `0 < t_N.val` and `SatisfiesTargetExit` holds. -/
theorem IsAbsorbingWalk.edist_exit_bounds_of_targetExit [DecidableEq V]
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} {ξ target v : V} {t_ξ t_N t : Fin (T + 1)}
    (hexit : SatisfiesTargetExit (indicatorOfWalk pos) target)
    (htNpos : 0 < t_N.val) (htξ : pos a t_ξ = some ξ) (htN : pos a t_N = some target)
    (htξN : t_ξ ≤ t_N) (ht : pos a t = some v) :
    (G.edist (γ a) v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v ξ + G.edist ξ target ≤ (T : ℕ∞)) ∨
      (G.edist (γ a) ξ + G.edist ξ v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v target ≤ (T : ℕ∞)) :=
  hwalk.edist_exit_bounds_of_le htξ htN htξN ht
    (hwalk.le_of_targetExit hexit htNpos htN ht)

/-- Variable-elimination form of the exit-strategy reduction (`Section 2.4.2`): if agent `a`
visits intermediate target `ξ` at `t_ξ` and extraction vertex `target` at `t_N ≥ t_ξ` under
`IsMovementFeasible` and `SatisfiesTargetExit` with `0 < t_N.val`, and neither exit-strategy
inequality holds at `(a, t, v)`, then `x a t (some v) = 0`. -/
theorem eq_zero_of_exit_strategy [Fintype V] {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {target ξ : V}
    (hexit : SatisfiesTargetExit x target) {a : α} {t_ξ t_N t : Fin (T + 1)} {v : V}
    (htNpos : 0 < t_N.val) (htξ : x a t_ξ (some ξ) = 1) (htN : x a t_N (some target) = 1)
    (htξN : t_ξ ≤ t_N)
    (hbad : ¬ ((G.edist (γ a) v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v ξ + G.edist ξ target ≤ (T : ℕ∞)) ∨
      (G.edist (γ a) ξ + G.edist ξ v ≤ (t.val : ℕ∞) ∧
        (t.val : ℕ∞) + G.edist v target ≤ (T : ℕ∞)))) :
    x a t (some v) = 0 := by
  classical
  refine (hfeas.binary a t (some v)).eq_zero_of_ne_one fun h1 ↦ ?_
  obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  exact hbad (hwalk.edist_exit_bounds_of_targetExit hexit htNpos
    (indicatorOfWalk_eq_one_iff.mp htξ) (indicatorOfWalk_eq_one_iff.mp htN) htξN
    (indicatorOfWalk_eq_one_iff.mp h1))

end ExitStrategy

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private def witnessStartFin2 (a : Fin 2) : Fin 3 := if a = 0 then 0 else 1

private def witnessWalkFin2 (a : Fin 2) (t : Fin 4) : Option (Fin 3) :=
  if a = 0 then
    match t.val with
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
    | _ => none
  else if t.val = 0 then some 1 else none

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 3` with two agents (`Fin 2`) and
horizon `T = 3`: agent `0` walks `0 → 1 → 2` (visiting intermediate vertex `1` at `t = 1` and
target `2` at `t = 2`, then exiting to `none` at `t = 3`) while unused agent `1` exits directly
to `none` at `t = 1`. Inhabits `IsMovementFeasible`, `SatisfiesHorizonTarget`,
`SatisfiesTargetExit`, `SatisfiesExcessAgents`, `IsSingleUsedAgent`, and `SatisfiesExitVisit`,
with `minTimeObj = 2`. -/
theorem pathGraph_three_movement_witness :
    ∃ (γ : Fin 2 → Fin 3) (x : Fin 2 → Fin 4 → Option (Fin 3) → ℝ),
      IsMovementFeasible (SimpleGraph.pathGraph 3) γ 3 x ∧
        SatisfiesHorizonTarget x 2 ∧
        SatisfiesTargetExit x 2 ∧
        SatisfiesExcessAgents x 2 ∧
        IsSingleUsedAgent x ∧
        SatisfiesExitVisit x 1 ∧
        minTimeObj x 2 = 2 := by
  let x := indicatorOfWalk witnessWalkFin2
  have hwalk : IsAbsorbingWalk (SimpleGraph.pathGraph 3) witnessStartFin2 3 witnessWalkFin2 := by
    refine ⟨fun a ↦ ?_, fun a t ↦ ?_⟩
    · fin_cases a <;> rfl
    · fin_cases a <;> fin_cases t <;> simp [witnessWalkFin2, SimpleGraph.pathGraph_adj]
  refine ⟨witnessStartFin2, x, isMovementFeasible_indicatorOfWalk_iff.mpr hwalk, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
  · intro a t htpos
    fin_cases a <;> fin_cases t
    · exact absurd htpos (by decide)
    · norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
    · exact absurd htpos (by decide)
    · norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
  · intro a _
    fin_cases a <;>
      · simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
        norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
  · intro _
    rw [Fin.sum_univ_two]
    norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
  · rw [satisfiesExitVisit_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]
  · rw [minTimeObj_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, witnessWalkFin2]

private def fixedWalkFin1 (_ : Unit) (t : Fin 3) : Option (Fin 3) :=
  match t.val with
  | 0 => some 0
  | 1 => some 1
  | _ => some 2

/-- Concrete non-vacuity witness for `SatisfiesFixedTarget` on `SimpleGraph.pathGraph 3` at
`T = 2`. -/
theorem pathGraph_three_fixedTarget_witness :
    ∃ x : Unit → Fin 3 → Option (Fin 3) → ℝ,
      IsMovementFeasible (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 2 x ∧
        SatisfiesFixedTarget x 2 := by
  let x := indicatorOfWalk fixedWalkFin1
  have hwalk : IsAbsorbingWalk (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 2
      fixedWalkFin1 := by
    refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [fixedWalkFin1, SimpleGraph.pathGraph_adj]
  exact ⟨x, isMovementFeasible_indicatorOfWalk_iff.mpr hwalk, by
    norm_num [satisfiesFixedTarget_iff, x, indicatorOfWalk_apply, fixedWalkFin1, Fin.last]⟩

/-- Sharpness witnesses for `eq_zero_of_add_edist_gt` on `SimpleGraph.pathGraph 3`:
1. At `t = 0`, `x () 0 (some 0) = 1` even when `0 + G.edist 0 2 = 2 > 1 = T` (showing `0 < t.val`
   is necessary).
2. Without `SatisfiesTargetExit`, an agent reaching `target = 1` at `t = 1` can move to `2` at
   `t = 2` with `2 + G.edist 2 1 = 3 > 2 = T` while still satisfying `IsMovementFeasible` and
   `SatisfiesExcessAgents` (showing `SatisfiesTargetExit` is necessary). -/
theorem reduction2_sharpness_witnesses :
    (∃ x : Unit → Fin 2 → Option (Fin 3) → ℝ,
      IsMovementFeasible (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 1 x ∧
        SatisfiesTargetExit x 1 ∧
        SatisfiesExcessAgents x 1 ∧
        ((1 : ℕ) : ℕ∞) < ((0 : Fin 2).val : ℕ∞) + (SimpleGraph.pathGraph 3).edist 0 2 ∧
        x () 0 (some 0) = 1) ∧
    (∃ x : Unit → Fin 3 → Option (Fin 3) → ℝ,
      IsMovementFeasible (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 2 x ∧
        SatisfiesExcessAgents x 1 ∧
        ((2 : ℕ) : ℕ∞) < ((2 : Fin 3).val : ℕ∞) + (SimpleGraph.pathGraph 3).edist 2 1 ∧
        x () 2 (some 2) = 1) := by
  constructor
  · let pos₀ : Unit → Fin 2 → Option (Fin 3) :=
      fun _ t ↦ if t = 0 then some 0 else some 1
    have hwalk₀ : IsAbsorbingWalk (SimpleGraph.pathGraph 3)
        (fun _ : Unit ↦ (0 : Fin 3)) 1 pos₀ := by
      refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
      fin_cases t
      simp [pos₀, SimpleGraph.pathGraph_adj]
    have hed02 : (SimpleGraph.pathGraph 3).edist 0 2 = 2 := by
      have h02 : (SimpleGraph.pathGraph 3).edist 0 2 ≤ 2 := by
        have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
        have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
        simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h01 h12.toWalk)
      have hgt1 : 1 < (SimpleGraph.pathGraph 3).edist 0 2 := by
        by_contra hle
        push Not at hle
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq, SimpleGraph.pathGraph_adj] at hle
        rcases hle with (h | h) | h <;> simp at h
      exact le_antisymm h02 (Order.add_one_le_of_lt hgt1)
    refine ⟨indicatorOfWalk pos₀, isMovementFeasible_indicatorOfWalk_iff.mpr hwalk₀, ?_, ?_, ?_, ?_⟩
    · intro _ t htpos
      fin_cases t
      exact absurd htpos (by decide)
    · intro _ _
      simp [Finset.sum_filter, Fin.sum_univ_two, indicatorOfWalk_apply, pos₀]
    · simp [hed02]
    · simp [indicatorOfWalk_apply, pos₀]
  · have hwalk₁ : IsAbsorbingWalk (SimpleGraph.pathGraph 3)
        (fun _ : Unit ↦ (0 : Fin 3)) 2 fixedWalkFin1 := by
      refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
      fin_cases t <;> simp [fixedWalkFin1, SimpleGraph.pathGraph_adj]
    have hed21 : (SimpleGraph.pathGraph 3).edist 2 1 = 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj, SimpleGraph.pathGraph_adj]
      right; rfl
    refine ⟨indicatorOfWalk fixedWalkFin1, isMovementFeasible_indicatorOfWalk_iff.mpr hwalk₁,
      ?_, ?_, ?_⟩
    · intro _ _
      simp [Finset.sum_filter, Fin.sum_univ_three, indicatorOfWalk_apply, fixedWalkFin1]
    · simp [hed21]; norm_cast
    · simp [indicatorOfWalk_apply, fixedWalkFin1]

end Witnesses

end Papers.arxiv_2106_08826
