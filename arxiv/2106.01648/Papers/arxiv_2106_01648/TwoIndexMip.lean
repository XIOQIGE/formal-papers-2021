module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mina Roohnavazfar, Seyed Hamid Reza
   Pasandideh, "Decomposition Algorithm for the Multi-Trip Single Vehicle Routing Problem with
   AND-type Precedence Constraints", arXiv:2106.01648, https://arxiv.org/abs/2106.01648.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2106_01648.RoutingProblem
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Index Dummy-Depot Mixed-Integer Programming Formulation for MTVRP-AND

This module formalizes the two-index dummy-depot Mixed-Integer Programming (MIP) formulation of
the Multi-Trip Capacitated Single Vehicle Routing Problem with AND-Type Precedence Constraints
(MTVRP-AND) on the extended vertex set `Fin (n + 1 + I.maxTrips)` consisting of the origin depot
`0`, customers `1..n`, and `p = I.maxTrips` dummy depot copies `n + 1 .. n + p`. We prove that the
literal printed cumulative-demand propagation inequality across dummy depots is infeasible whenever
total customer demand exceeds single-trip vehicle capacity `Q` (in particular on `circleInstance`
and `fig1Instance`), and we establish exact soundness, completeness, and optimal-value equivalence
of the repaired two-index MIP formulation with `IsFeasibleSchedule` and `optimalRoutingCost`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.twoIndexOrigNode`, `Papers.arxiv_2106_01648.IsTwoIndexCustomer`,
  `Papers.arxiv_2106_01648.twoIndexCost`, `Papers.arxiv_2106_01648.twoIndexDemand`, and
  `Papers.arxiv_2106_01648.twoIndexObj`: extended dummy-depot graph projection, customer
  predicate, extended travel cost and demand, and two-index objective function.
- `Papers.arxiv_2106_01648.IsLiteralTwoIndexFeasible`,
  `Papers.arxiv_2106_01648.not_exists_isLiteralTwoIndexFeasible_of_demand_gt_capacity`,
  `Papers.arxiv_2106_01648.not_exists_isLiteralTwoIndexFeasible_circleInstance`, and
  `Papers.arxiv_2106_01648.not_exists_isLiteralTwoIndexFeasible_fig1Instance`: literal printed
  two-index system and its infeasibility when total demand exceeds single-trip capacity.
- `Papers.arxiv_2106_01648.IsTwoIndexFeasible`,
  `Papers.arxiv_2106_01648.IsFeasibleSchedule.exists_isTwoIndexFeasible`,
  `Papers.arxiv_2106_01648.IsTwoIndexFeasible.exists_isFeasibleSchedule`,
  `Papers.arxiv_2106_01648.optimalTwoIndexObj`, and
  `Papers.arxiv_2106_01648.optimalTwoIndexObj_eq_optimalRoutingCost`: repaired two-index MIP
  formulation and exact equivalence with combinatorial multi-trip schedules.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`, Section 3.2
  (``).

## Formalization Notes

- Applying cumulative-demand propagation `cd_i + d_j - M(1 - y_{ij}) ≤ cd_j` (`3-2index`) to dummy
  depot destinations `j ∈ {0_1, ..., 0_p}` in Section 3.2 of `arXiv:2106.01648v1` prevents load
  resetting between trips and makes every genuinely multi-trip instance infeasible, as proved in
  `not_exists_isLiteralTwoIndexFeasible_of_demand_gt_capacity`.
-/

@[expose] public section

namespace Papers.arxiv_2106_01648

open scoped List

/-! ### 1. Extended Dummy-Depot Graph Carriers and Objective -/

/-- Projection from the extended vertex set `Fin (n + 1 + p)` (`0`, customers `1..n`, and `p`
dummy depots `n + 1 .. n + p`) onto the original vertex set `Fin (n + 1)`, sending dummy depots
`v.1 > n` to the physical depot `0`. -/
def twoIndexOrigNode (n p : ℕ) (v : Fin (n + 1 + p)) : Fin (n + 1) :=
  if h : v.1 ≤ n then ⟨v.1, Nat.lt_succ_of_le h⟩ else 0

theorem twoIndexOrigNode_def (n p : ℕ) (v : Fin (n + 1 + p)) :
    twoIndexOrigNode n p v = if h : v.1 ≤ n then ⟨v.1, Nat.lt_succ_of_le h⟩ else 0 := rfl

@[simp, grind =]
theorem twoIndexOrigNode_apply (n p : ℕ) (v : Fin (n + 1 + p)) :
    twoIndexOrigNode n p v = if h : v.1 ≤ n then ⟨v.1, Nat.lt_succ_of_le h⟩ else 0 := rfl

/-- Predicate identifying customer vertices `1 ≤ v.1 ≤ n` inside `Fin (n + 1 + p)`. -/
def IsTwoIndexCustomer {n p : ℕ} (v : Fin (n + 1 + p)) : Prop :=
  1 ≤ v.1 ∧ v.1 ≤ n

theorem isTwoIndexCustomer_def {n p : ℕ} (v : Fin (n + 1 + p)) :
    IsTwoIndexCustomer v = (1 ≤ v.1 ∧ v.1 ≤ n) := rfl

@[simp, grind =]
theorem isTwoIndexCustomer_iff {n p : ℕ} {v : Fin (n + 1 + p)} :
    IsTwoIndexCustomer v ↔ 1 ≤ v.1 ∧ v.1 ≤ n := Iff.rfl

instance instDecidableIsTwoIndexCustomer {n p : ℕ} (v : Fin (n + 1 + p)) :
    Decidable (IsTwoIndexCustomer v) :=
  inferInstanceAs (Decidable (1 ≤ v.1 ∧ v.1 ≤ n))

private lemma twoIndexOrigNode_ne_zero_iff {n p : ℕ} (v : Fin (n + 1 + p)) :
    twoIndexOrigNode n p v ≠ 0 ↔ IsTwoIndexCustomer v := by
  rw [twoIndexOrigNode_apply, isTwoIndexCustomer_iff]
  split_ifs with h
  · refine ⟨fun hne ↦ ⟨?_, h⟩, fun ⟨h1, _⟩ h0 ↦ ?_⟩
    · by_contra hlt; exact hne (Fin.ext (by dsimp; omega))
    · have := congrArg Fin.val h0; dsimp at this; omega
  · simp [h]

private lemma twoIndexOrigNode_inj_on_cust {n p : ℕ} {u v : Fin (n + 1 + p)}
    (hu : IsTwoIndexCustomer u) (hv : IsTwoIndexCustomer v)
    (hEq : twoIndexOrigNode n p u = twoIndexOrigNode n p v) : u = v := by
  rw [twoIndexOrigNode_apply, twoIndexOrigNode_apply] at hEq
  split_ifs at hEq with hu' hv'
  · have hVal := congrArg Fin.val hEq; dsimp at hVal; exact Fin.ext hVal
  · exact absurd hv.2 hv'
  · exact absurd hu.2 hu'
  · exact absurd hu.2 hu'

/-- Extended arc travel cost on `Fin (n + 1 + I.maxTrips)` induced by `twoIndexOrigNode`: dummy
depots inherit all travel costs of depot `0` (with zero inter-depot cost when `I.cost 0 0 = 0`). -/
def twoIndexCost {n : ℕ} (I : RoutingInstance n)
    (u v : Fin (n + 1 + I.maxTrips)) : ℝ :=
  I.cost (twoIndexOrigNode n I.maxTrips u) (twoIndexOrigNode n I.maxTrips v)

theorem twoIndexCost_def {n : ℕ} (I : RoutingInstance n)
    (u v : Fin (n + 1 + I.maxTrips)) :
    twoIndexCost I u v =
      I.cost (twoIndexOrigNode n I.maxTrips u) (twoIndexOrigNode n I.maxTrips v) := rfl

@[simp, grind =]
theorem twoIndexCost_apply {n : ℕ} (I : RoutingInstance n)
    (u v : Fin (n + 1 + I.maxTrips)) :
    twoIndexCost I u v =
      I.cost (twoIndexOrigNode n I.maxTrips u) (twoIndexOrigNode n I.maxTrips v) := rfl

/-- Extended node demand on `Fin (n + 1 + I.maxTrips)` induced by `twoIndexOrigNode`: dummy depots
inherit demand `I.demand 0` (`= 0` on well-formed instances). -/
def twoIndexDemand {n : ℕ} (I : RoutingInstance n)
    (u : Fin (n + 1 + I.maxTrips)) : ℝ :=
  I.demand (twoIndexOrigNode n I.maxTrips u)

theorem twoIndexDemand_def {n : ℕ} (I : RoutingInstance n)
    (u : Fin (n + 1 + I.maxTrips)) :
    twoIndexDemand I u = I.demand (twoIndexOrigNode n I.maxTrips u) := rfl

@[simp, grind =]
theorem twoIndexDemand_apply {n : ℕ} (I : RoutingInstance n)
    (u : Fin (n + 1 + I.maxTrips)) :
    twoIndexDemand I u = I.demand (twoIndexOrigNode n I.maxTrips u) := rfl

/-- Objective function `∑ i, ∑ j ≠ i, c'_{ij} y_{ij}` of the two-index dummy-depot MIP. -/
def twoIndexObj {n : ℕ} (I : RoutingInstance n)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1 + I.maxTrips), ∑ j ∈ Finset.univ.erase i, twoIndexCost I i j * y i j

theorem twoIndexObj_def {n : ℕ} (I : RoutingInstance n)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ) :
    twoIndexObj I y =
      ∑ i : Fin (n + 1 + I.maxTrips), ∑ j ∈ Finset.univ.erase i, twoIndexCost I i j * y i j := rfl

@[simp, grind =]
theorem twoIndexObj_apply {n : ℕ} (I : RoutingInstance n)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ) :
    twoIndexObj I y =
      ∑ i : Fin (n + 1 + I.maxTrips), ∑ j ∈ Finset.univ.erase i, twoIndexCost I i j * y i j := rfl

/-! ### 2. Literal and Repaired Two-Index Constraint Systems -/

/-- Literal printed constraint system of the two-index dummy-depot MIP formulation, applying the
cumulative-demand propagation inequality `cd i + d j - M * (1 - y i j) ≤ cd j` across all pairs
`i ≠ j` in `N'` including dummy depot destinations. -/
def IsLiteralTwoIndexFeasible {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ)
    (po : Fin (n + 1 + I.maxTrips) → ℤ)
    (cd : Fin (n + 1 + I.maxTrips) → ℝ) : Prop :=
  (∀ i, y i i = 0) ∧ (∀ i j, y i j = 0 ∨ y i j = 1) ∧
    (∀ j : Fin (n + 1 + I.maxTrips), j.1 ≠ 0 → ∑ i ∈ Finset.univ.erase j, y i j = 1) ∧
    (∀ i : Fin (n + 1 + I.maxTrips), i.1 ≠ n + I.maxTrips →
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0), y i j = 1) ∧
    (∀ i j : Fin (n + 1 + I.maxTrips), i ≠ j →
      cd i + twoIndexDemand I j - M * (1 - y i j) ≤ cd j) ∧
    (∀ j, 0 ≤ cd j ∧ twoIndexDemand I j ≤ cd j ∧ cd j ≤ I.capacity) ∧
    (∀ i j : Fin (n + 1 + I.maxTrips), i ≠ j →
      (po i : ℝ) + 1 ≤ (po j : ℝ) + M * (1 - y i j)) ∧
    (∀ i, 1 ≤ po i ∧ po i ≤ (n + 1 + I.maxTrips : ℤ)) ∧
    (∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s,
      po ⟨e.1, by omega⟩ < po ⟨s.1, by omega⟩)

/-- Repaired two-index dummy-depot MIP feasibility predicate: restricts cumulative-demand
propagation `cd i + d j - M * (1 - y i j) ≤ cd j` to customer destinations `IsTwoIndexCustomer j`
so that visiting a dummy depot resets cumulative vehicle load for the next trip. -/
def IsTwoIndexFeasible {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ)
    (po : Fin (n + 1 + I.maxTrips) → ℤ)
    (cd : Fin (n + 1 + I.maxTrips) → ℝ) : Prop :=
  (∀ i, y i i = 0) ∧ (∀ i j, y i j = 0 ∨ y i j = 1) ∧
    (∀ j : Fin (n + 1 + I.maxTrips), j.1 ≠ 0 → ∑ i ∈ Finset.univ.erase j, y i j = 1) ∧
    (∀ i : Fin (n + 1 + I.maxTrips), i.1 ≠ n + I.maxTrips →
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0), y i j = 1) ∧
    (∀ i j : Fin (n + 1 + I.maxTrips), IsTwoIndexCustomer j → i ≠ j →
      cd i + twoIndexDemand I j - M * (1 - y i j) ≤ cd j) ∧
    (∀ j, 0 ≤ cd j ∧ twoIndexDemand I j ≤ cd j ∧ cd j ≤ I.capacity) ∧
    (∀ i j : Fin (n + 1 + I.maxTrips), i ≠ j →
      (po i : ℝ) + 1 ≤ (po j : ℝ) + M * (1 - y i j)) ∧
    (∀ i, 1 ≤ po i ∧ po i ≤ (n + 1 + I.maxTrips : ℤ)) ∧
    (∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s,
      po ⟨e.1, by omega⟩ < po ⟨s.1, by omega⟩)

theorem isTwoIndexFeasible_def {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ)
    (po : Fin (n + 1 + I.maxTrips) → ℤ) (cd : Fin (n + 1 + I.maxTrips) → ℝ) :
    IsTwoIndexFeasible I M y po cd = ((∀ i, y i i = 0) ∧ (∀ i j, y i j = 0 ∨ y i j = 1) ∧
      (∀ j : Fin (n + 1 + I.maxTrips), j.1 ≠ 0 → ∑ i ∈ Finset.univ.erase j, y i j = 1) ∧
      (∀ i : Fin (n + 1 + I.maxTrips), i.1 ≠ n + I.maxTrips →
        ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0), y i j = 1) ∧
      (∀ i j : Fin (n + 1 + I.maxTrips), IsTwoIndexCustomer j → i ≠ j →
        cd i + twoIndexDemand I j - M * (1 - y i j) ≤ cd j) ∧
      (∀ j, 0 ≤ cd j ∧ twoIndexDemand I j ≤ cd j ∧ cd j ≤ I.capacity) ∧
      (∀ i j : Fin (n + 1 + I.maxTrips), i ≠ j →
        (po i : ℝ) + 1 ≤ (po j : ℝ) + M * (1 - y i j)) ∧
      (∀ i, 1 ≤ po i ∧ po i ≤ (n + 1 + I.maxTrips : ℤ)) ∧
      (∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s,
        po ⟨e.1, by omega⟩ < po ⟨s.1, by omega⟩)) := rfl

@[simp, grind =]
theorem isTwoIndexFeasible_iff {n : ℕ} {I : RoutingInstance n} {M : ℝ}
    {y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ}
    {po : Fin (n + 1 + I.maxTrips) → ℤ} {cd : Fin (n + 1 + I.maxTrips) → ℝ} :
    IsTwoIndexFeasible I M y po cd ↔ (∀ i, y i i = 0) ∧ (∀ i j, y i j = 0 ∨ y i j = 1) ∧
      (∀ j : Fin (n + 1 + I.maxTrips), j.1 ≠ 0 → ∑ i ∈ Finset.univ.erase j, y i j = 1) ∧
      (∀ i : Fin (n + 1 + I.maxTrips), i.1 ≠ n + I.maxTrips →
        ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0), y i j = 1) ∧
      (∀ i j : Fin (n + 1 + I.maxTrips), IsTwoIndexCustomer j → i ≠ j →
        cd i + twoIndexDemand I j - M * (1 - y i j) ≤ cd j) ∧
      (∀ j, 0 ≤ cd j ∧ twoIndexDemand I j ≤ cd j ∧ cd j ≤ I.capacity) ∧
      (∀ i j : Fin (n + 1 + I.maxTrips), i ≠ j →
        (po i : ℝ) + 1 ≤ (po j : ℝ) + M * (1 - y i j)) ∧
      (∀ i, 1 ≤ po i ∧ po i ≤ (n + 1 + I.maxTrips : ℤ)) ∧
      (∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s,
        po ⟨e.1, by omega⟩ < po ⟨s.1, by omega⟩) := Iff.rfl

/-! ### 3. Hamiltonian Path Extraction and Literal Infeasibility -/

private lemma bin_nonneg {v : ℝ} (hb : v = 0 ∨ v = 1) : 0 ≤ v := by
  rcases hb with rfl | rfl <;> norm_num

private lemma exists_one_of_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hpos : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, f a = 1 := by
  by_contra hno; push Not at hno
  linarith [Finset.sum_eq_zero fun a ha ↦ (hbin a ha).resolve_right (hno a ha)]

private lemma existsUnique_one_of_sum_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hbin : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a, f a = 1) : ∃! a, f a = 1 := by
  classical
  obtain ⟨a, _, ha1⟩ := exists_one_of_pos (fun x _ ↦ hbin x) (by linarith)
  refine ⟨a, ha1, fun b hb1 ↦ ?_⟩
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({b, a} : Finset α))
    fun x _ _ ↦ bin_nonneg (hbin x)
  rw [Finset.sum_pair hne] at this; linarith

private lemma twoIndex_hamiltonian_path {n p : ℕ} (hp : 0 < p) {M : ℝ}
    {y : Fin (n + 1 + p) → Fin (n + 1 + p) → ℝ} {po : Fin (n + 1 + p) → ℤ}
    (hLoop : ∀ i, y i i = 0) (hBin : ∀ i j, y i j = 0 ∨ y i j = 1)
    (hIn : ∀ j : Fin (n + 1 + p), j.1 ≠ 0 → ∑ i ∈ Finset.univ.erase j, y i j = 1)
    (hOut : ∀ i : Fin (n + 1 + p), i.1 ≠ n + p →
      ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0), y i j = 1)
    (hPosLink : ∀ i j : Fin (n + 1 + p), i ≠ j →
      (po i : ℝ) + 1 ≤ (po j : ℝ) + M * (1 - y i j))
    (hPosBnd : ∀ i : Fin (n + 1 + p), 1 ≤ po i ∧ po i ≤ (n + 1 + p : ℤ)) :
    ∃ v : Fin (n + 1 + p) ≃ Fin (n + 1 + p),
      v ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ v ⟨n + p, by omega⟩ = ⟨n + p, by omega⟩ ∧
      (∀ k : Fin (n + 1 + p), po (v k) = (k.1 : ℤ) + 1) ∧
      (∀ i j : Fin (n + 1 + p), y i j = 1 ↔ (v.symm i).1 + 1 = (v.symm j).1) := by
  classical
  let z₀ : Fin (n + 1 + p) := ⟨0, by omega⟩
  let zL : Fin (n + 1 + p) := ⟨n + p, by omega⟩
  have hCardM1 : n + 1 + p - 1 = n + p := by omega
  have hInFull : ∀ j : Fin (n + 1 + p), j ≠ z₀ → ∑ i, y i j = 1 := fun j hj ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLoop j, zero_add]
    exact hIn j fun h0 ↦ hj (Fin.ext h0)
  have hOutErase0 : ∀ i : Fin (n + 1 + p), i ≠ zL → ∑ j ∈ Finset.univ.erase z₀, y i j = 1 := by
    intro i hi
    have hF : (Finset.univ.erase i).filter (fun j : Fin (n + 1 + p) ↦ j.1 ≠ 0) =
        (Finset.univ.erase z₀).erase i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, hj0⟩ ↦ ⟨hne, fun hEq ↦ hj0 (by rw [hEq])⟩,
        fun ⟨hne, hjz⟩ ↦ ⟨hne, fun h0 ↦ hjz (Fin.ext h0)⟩⟩
    have hO := hOut i fun hL ↦ hi (Fin.ext hL)
    rw [hF] at hO
    by_cases hi0 : i = z₀
    · subst hi0; rwa [Finset.erase_eq_of_notMem (Finset.notMem_erase z₀ _)] at hO
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩),
        hLoop i, zero_add, hO]
  have hLastOut0 : ∀ j ≠ z₀, y zL j = 0 := by
    have hDbl : ∑ i : Fin (n + 1 + p), ∑ j ∈ Finset.univ.erase z₀, y i j = ((n + p : ℕ) : ℝ) := by
      rw [Finset.sum_comm, show (∑ j ∈ Finset.univ.erase z₀, ∑ i, y i j) =
          ∑ _j ∈ Finset.univ.erase z₀, (1 : ℝ) from
          Finset.sum_congr rfl fun j hj ↦ hInFull j (Finset.mem_erase.mp hj).1,
        Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin,
        hCardM1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zL),
      show (∑ i ∈ Finset.univ.erase zL, ∑ j ∈ Finset.univ.erase z₀, y i j) =
        ∑ _i ∈ Finset.univ.erase zL, (1 : ℝ) from
        Finset.sum_congr rfl fun i hi ↦ hOutErase0 i (Finset.mem_erase.mp hi).1,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ zL), Finset.card_univ, Fintype.card_fin,
      hCardM1] at hDbl
    have hSumL0 : ∑ j ∈ Finset.univ.erase z₀, y zL j = 0 := by linarith
    intro j hj
    rcases hBin zL j with h0 | h1
    · exact h0
    · have := Finset.single_le_sum (fun k _ ↦ bin_nonneg (hBin zL k))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩); linarith
  let Sin := {x : Fin (n + 1 + p) // x ≠ z₀}
  let Sout := {x : Fin (n + 1 + p) // x ≠ zL}
  have hExPrev : ∀ j : Sin, ∃ i : Sout, y i.1 j.1 = 1 := fun j ↦ by
    obtain ⟨i, hi1, _⟩ := existsUnique_one_of_sum_one (fun i ↦ hBin i j.1) (hInFull j.1 j.2)
    exact ⟨⟨i, fun hiL ↦ by rw [hiL, hLastOut0 j.1 j.2] at hi1; norm_num at hi1⟩, hi1⟩
  choose prev hPrev using hExPrev
  have hPrevInj : Function.Injective prev := fun j₁ j₂ hEq ↦ by
    by_contra hne
    have hneVal : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    have hSub : ({j₁.1, j₂.1} : Finset (Fin (n + 1 + p))) ⊆ Finset.univ.erase z₀ := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_erase.mpr ⟨j₁.2, Finset.mem_univ _⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_erase.mpr ⟨j₂.2, Finset.mem_univ _⟩
    have hSumLe := Finset.sum_le_sum_of_subset_of_nonneg hSub fun k _ _ ↦
      bin_nonneg (hBin (prev j₁).1 k)
    rw [Finset.sum_pair hneVal, hOutErase0 (prev j₁).1 (prev j₁).2] at hSumLe
    have hj₂1 : y (prev j₁).1 j₂.1 = 1 := by rw [hEq]; exact hPrev j₂
    linarith [hPrev j₁]
  have hCardSin : Fintype.card Sin = n + p := by simp [Sin, Fintype.card_subtype_compl]
  have hCardSout : Fintype.card Sout = n + p := by simp [Sout, Fintype.card_subtype_compl]
  let ePrev : Sin ≃ Sout := Equiv.ofBijective prev
    ((Fintype.bijective_iff_injective_and_card prev).mpr ⟨hPrevInj, hCardSin.trans hCardSout.symm⟩)
  have hStepPrev : ∀ j : Sin, po (ePrev j).1 + 1 ≤ po j.1 := fun j ↦ by
    have hy1 : y (ePrev j).1 j.1 = 1 := hPrev j
    have hne : (ePrev j).1 ≠ j.1 := fun h ↦ by rw [h, hLoop j.1] at hy1; norm_num at hy1
    have hR := hPosLink (ePrev j).1 j.1 hne; rw [hy1] at hR
    exact_mod_cast (by linarith : (po (ePrev j).1 : ℝ) + 1 ≤ (po j.1 : ℝ))
  have hSumSin : ∑ j : Sin, po j.1 = (∑ w, po w) - po z₀ := by
    have := Finset.add_sum_erase Finset.univ po (Finset.mem_univ z₀)
    have hSubEq : ∑ j : Sin, po j.1 = ∑ x ∈ Finset.univ.erase z₀, po x := by
      rw [← Finset.sum_subtype (Finset.univ.erase z₀) (fun x ↦ by simp [Finset.mem_erase])]
    linarith
  have hSumSout : ∑ i : Sout, po i.1 = (∑ w, po w) - po zL := by
    have := Finset.add_sum_erase Finset.univ po (Finset.mem_univ zL)
    have hSubEq : ∑ i : Sout, po i.1 = ∑ x ∈ Finset.univ.erase zL, po x := by
      rw [← Finset.sum_subtype (Finset.univ.erase zL) (fun x ↦ by simp [Finset.mem_erase])]
    linarith
  have hSumPrevEq : ∑ j : Sin, po (ePrev j).1 = ∑ i : Sout, po i.1 :=
    Equiv.sum_comp ePrev fun i : Sout ↦ po i.1
  have hTeleLe : ∑ j : Sin, (po (ePrev j).1 + 1) ≤ ∑ j : Sin, po j.1 :=
    Finset.sum_le_sum fun j _ ↦ hStepPrev j
  rw [Finset.sum_add_distrib, hSumPrevEq, hSumSout, hSumSin, Finset.sum_const,
    Finset.card_univ, hCardSin] at hTeleLe
  simp only [nsmul_eq_mul, mul_one] at hTeleLe
  have hpo0 : po z₀ = 1 := by have := (hPosBnd z₀).1; have := (hPosBnd zL).2; omega
  have hpoL : po zL = (n + 1 + p : ℤ) := by have := (hPosBnd z₀).1; have := (hPosBnd zL).2; omega
  have hTeleEq : ∑ j : Sin, (po (ePrev j).1 + 1) = ∑ j : Sin, po j.1 := by
    rw [Finset.sum_add_distrib, hSumPrevEq, hSumSout, hSumSin, Finset.sum_const,
      Finset.card_univ, hCardSin, hpo0, hpoL]
    simp only [nsmul_eq_mul, mul_one]; omega
  have hStepEq : ∀ j : Sin, po (ePrev j).1 + 1 = po j.1 := fun j ↦
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hStepPrev k).mp hTeleEq j (Finset.mem_univ j)
  have hInZ0 : ∀ i, y i z₀ = 0 := fun i ↦ by
    rcases hBin i z₀ with h0 | h1
    · exact h0
    · exfalso
      have hne : i ≠ z₀ := fun h ↦ by subst h; linarith [hLoop z₀]
      have hR := hPosLink i z₀ hne; rw [h1, hpo0] at hR
      have : po i + 1 ≤ 1 := by
        exact_mod_cast (by simpa using hR : (po i : ℝ) + 1 ≤ ((1 : ℤ) : ℝ))
      have := (hPosBnd i).1; omega
  have hSurjPo : ∀ d : ℕ, d ≤ n + p → ∃ w : Fin (n + 1 + p), po w = (n + 1 + p : ℤ) - d := by
    intro d hd; induction d with
    | zero => exact ⟨zL, by simp [hpoL]⟩
    | succ d ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hwNe0 : w ≠ z₀ := fun h ↦ by rw [h, hpo0] at hw; omega
      refine ⟨(ePrev ⟨w, hwNe0⟩).1, ?_⟩
      have hS := hStepEq ⟨w, hwNe0⟩; rw [hw] at hS; push_cast at hS ⊢; omega
  let idxMap : Fin (n + 1 + p) → Fin (n + 1 + p) := fun w ↦
    ⟨(po w - 1).toNat, by have := hPosBnd w; omega⟩
  have hIdxSurj : Function.Surjective idxMap := fun k ↦ by
    obtain ⟨w, hw⟩ := hSurjPo (n + p - k.1) (by omega)
    refine ⟨w, Fin.ext ?_⟩; dsimp [idxMap]; omega
  let eIdx : Fin (n + 1 + p) ≃ Fin (n + 1 + p) :=
    Equiv.ofBijective idxMap ((Finite.surjective_iff_bijective).mp hIdxSurj)
  let v := eIdx.symm
  have hpoIdx : ∀ w, po w = ((v.symm w).1 : ℤ) + 1 := fun w ↦ by
    change po w = ((idxMap w).1 : ℤ) + 1; dsimp [idxMap]; have := hPosBnd w; omega
  have hpoV : ∀ k, po (v k) = (k.1 : ℤ) + 1 := fun k ↦ by simp [hpoIdx (v k)]
  have hv0 : v z₀ = z₀ := by
    apply v.symm.injective; rw [Equiv.symm_apply_apply]
    have h1 := hpoIdx z₀; rw [hpo0] at h1
    apply Fin.ext; change 0 = (v.symm z₀).1; omega
  have hvL : v zL = zL := by
    apply v.symm.injective; rw [Equiv.symm_apply_apply]
    have h1 := hpoIdx zL; rw [hpoL] at h1
    apply Fin.ext; change n + p = (v.symm zL).1; omega
  refine ⟨v, hv0, hvL, hpoV, fun i j ↦ ?_⟩
  by_cases hj0 : j = z₀
  · subst hj0
    have h0Symm : (v.symm z₀).1 = 0 := by have := hpoIdx z₀; omega
    rw [hInZ0 i, h0Symm]; simp
  · refine ⟨fun hy1 ↦ ?_, fun hIdxEq ↦ ?_⟩
    · have hiPrev : i = (ePrev ⟨j, hj0⟩).1 :=
        (existsUnique_one_of_sum_one (fun a ↦ hBin a j) (hInFull j hj0)).unique hy1
          (hPrev ⟨j, hj0⟩)
      have hEqPo : po i + 1 = po j := by rw [hiPrev]; exact hStepEq ⟨j, hj0⟩
      have := hpoIdx i; have := hpoIdx j; omega
    · have hiEq : i = (ePrev ⟨j, hj0⟩).1 := by
        apply v.symm.injective; apply Fin.ext
        have hS := hStepEq ⟨j, hj0⟩
        have h1 := hpoIdx i; have h2 := hpoIdx j; have h3 := hpoIdx (ePrev ⟨j, hj0⟩).1
        have hIdxZ : ((v.symm i).1 : ℤ) + 1 = ((v.symm j).1 : ℤ) := by exact_mod_cast hIdxEq
        exact_mod_cast (by linarith : ((v.symm i).1 : ℤ) = ((v.symm (ePrev ⟨j, hj0⟩).1).1 : ℤ))
      rw [hiEq]; exact hPrev ⟨j, hj0⟩

private lemma sum_twoIndexDemand_eq {n : ℕ} (I : RoutingInstance n) (hd0 : I.demand 0 = 0) :
    (∑ u : Fin (n + 1 + I.maxTrips), twoIndexDemand I u) =
      ∑ j ∈ customerFinset n, I.demand j := by
  let liftC : Fin (n + 1) → Fin (n + 1 + I.maxTrips) := fun j ↦ ⟨j.1, by omega⟩
  have hSub : (customerFinset n).image liftC ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hSub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjLe : j.1 ≤ n := by omega
      rw [twoIndexDemand_apply, twoIndexOrigNode_apply, dite_eq_left_of_eq_true (eq_true hjLe)]
    · intro a _ b _ h; have hV := congrArg Fin.val h; exact Fin.ext hV
  · intro u _ huNot
    rw [twoIndexDemand_apply, twoIndexOrigNode_apply]
    split_ifs with huLe
    · by_cases hu0 : u.1 = 0
      · have : (⟨u.1, Nat.lt_succ_of_le huLe⟩ : Fin (n + 1)) = 0 := Fin.ext hu0
        rw [this, hd0]
      · exfalso; refine huNot (Finset.mem_image.mpr ⟨⟨u.1, Nat.lt_succ_of_le huLe⟩, ?_, rfl⟩)
        exact mem_customerFinset_iff.mpr fun h ↦ hu0 (congrArg Fin.val h)
    · exact hd0

/-- Whenever `0 < I.maxTrips`, `I.demand 0 = 0`, and total customer demand strictly exceeds the
single-trip vehicle capacity `I.capacity`, the literal printed two-index MIP system has no feasible
solution for any `M : ℝ`, because cumulative demand `cd` cannot reset at dummy depots. -/
theorem not_exists_isLiteralTwoIndexFeasible_of_demand_gt_capacity {n : ℕ}
    (I : RoutingInstance n) (hp : 0 < I.maxTrips) (hd0 : I.demand 0 = 0)
    (hgt : I.capacity < ∑ j ∈ customerFinset n, I.demand j) (M : ℝ) :
    ¬ ∃ y po cd, IsLiteralTwoIndexFeasible I M y po cd := by
  rintro ⟨y, po, cd, hLoop, hBin, hIn, hOut, hCdStep, hCdBnd, hPosLink, hPosBnd, _⟩
  obtain ⟨v, hv0, _, _, hyIff⟩ :=
    twoIndex_hamiltonian_path hp hLoop hBin hIn hOut hPosLink hPosBnd
  let f : ℕ → ℝ := fun t ↦
    if ht : t < n + 1 + I.maxTrips then twoIndexDemand I (v ⟨t, ht⟩) else 0
  let g : ℕ → ℝ := fun t ↦
    if ht : t < n + 1 + I.maxTrips then cd (v ⟨t, ht⟩) else 0
  have hStepK : ∀ k : ℕ, k < n + I.maxTrips → f (k + 1) ≤ g (k + 1) - g k := fun k hk ↦ by
    have hk1 : k + 1 < n + 1 + I.maxTrips := by omega
    have hk0 : k < n + 1 + I.maxTrips := by omega
    let a := v ⟨k, hk0⟩; let b := v ⟨k + 1, hk1⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val (v.injective h); dsimp at this; omega
    have hy1 : y a b = 1 := (hyIff a b).mpr (by simp [a, b])
    have hS := hCdStep a b hab; rw [hy1] at hS
    simp only [f, g, dite_eq_left_of_eq_true (eq_true hk1), dite_eq_left_of_eq_true (eq_true hk0)]
    linarith
  have hRangeSum : ∀ m : ℕ, m ≤ n + I.maxTrips →
      (∑ k ∈ Finset.range m, f (k + 1)) ≤ g m - g 0 := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [ih (by omega), hStepK m hm]
  have hTotStep := hRangeSum (n + I.maxTrips) le_rfl
  have hAllSum : (∑ w : Fin (n + 1 + I.maxTrips), twoIndexDemand I (v w)) =
      f 0 + ∑ k ∈ Finset.range (n + I.maxTrips), f (k + 1) := by
    rw [show (∑ w : Fin (n + 1 + I.maxTrips), twoIndexDemand I (v w)) =
        ∑ w : Fin (n + 1 + I.maxTrips), f w.1 from
        Finset.sum_congr rfl fun w _ ↦ by simp [f, dite_eq_left_of_eq_true (eq_true w.2)],
      Fin.sum_univ_eq_sum_range f (n + 1 + I.maxTrips),
      show n + 1 + I.maxTrips = (n + I.maxTrips) + 1 by omega, Finset.sum_range_succ', add_comm]
  have hf0 : f 0 = 0 := by
    have h0Lt : 0 < n + 1 + I.maxTrips := by omega
    simp only [f, dite_eq_left_of_eq_true (eq_true h0Lt), hv0, twoIndexDemand_apply,
      twoIndexOrigNode_apply]
    simp [hd0]
  have hg0Nn : 0 ≤ g 0 := by
    have h0Lt : 0 < n + 1 + I.maxTrips := by omega
    simp only [g, dite_eq_left_of_eq_true (eq_true h0Lt)]; exact (hCdBnd _).1
  have hgLLe : g (n + I.maxTrips) ≤ I.capacity := by
    have hLLt : n + I.maxTrips < n + 1 + I.maxTrips := by omega
    simp only [g, dite_eq_left_of_eq_true (eq_true hLLt)]; exact (hCdBnd _).2.2
  have hPermSum : (∑ w, twoIndexDemand I (v w)) = ∑ u, twoIndexDemand I u :=
    Equiv.sum_comp v (twoIndexDemand I)
  rw [hPermSum, sum_twoIndexDemand_eq I hd0, hf0, zero_add] at hAllSum
  linarith

/-- On `circleInstance` (`∑ d_j = 150 > 100 = Q`), the literal printed two-index MIP formulation
is infeasible for every scalar `M : ℝ`. -/
theorem not_exists_isLiteralTwoIndexFeasible_circleInstance (M : ℝ) :
    ¬ ∃ y po cd, IsLiteralTwoIndexFeasible circleInstance M y po cd := by
  have hMul : ((circleInstance.maxTrips : ℝ) - 1) * circleInstance.capacity =
      circleInstance.capacity := by
    have hp : circleInstance.maxTrips = 2 := rfl; rw [hp]; push_cast; ring
  exact not_exists_isLiteralTwoIndexFeasible_of_demand_gt_capacity circleInstance
    isMetricInstance_circleInstance.1.1 isMetricInstance_circleInstance.1.2.2.1
    (by linarith [circleInstance_demand_bounds.1]) M

/-- On `fig1Instance` (`∑ d_j = 90 > 30 = Q`), the literal printed two-index MIP formulation is
infeasible for every scalar `M : ℝ`. -/
theorem not_exists_isLiteralTwoIndexFeasible_fig1Instance (M : ℝ) :
    ¬ ∃ y po cd, IsLiteralTwoIndexFeasible fig1Instance M y po cd := by
  refine not_exists_isLiteralTwoIndexFeasible_of_demand_gt_capacity fig1Instance
    isMetricInstance_fig1Instance.1.1 isMetricInstance_fig1Instance.1.2.2.1 ?_ M
  have hCap : fig1Instance.capacity = 30 := rfl
  have hDem : fig1Instance.demand = ![0, 5, 5, 10, 10, 5, 10, 5, 10, 5, 5, 10, 10] := rfl
  rw [hCap, hDem, customerFinset_def]
  simp [Fin.sum_univ_succ]; norm_num

/-! ### 4. Completeness of the Repaired Two-Index MIP -/

private lemma chainCost_append_cons₂ {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ (L₁ : List (Fin (n + 1))) (hL₁ : L₁ ≠ []) (x : Fin (n + 1)) (L₂ : List (Fin (n + 1))),
      chainCost c (L₁ ++ x :: L₂) =
        chainCost c L₁ + c (L₁.getLast hL₁) x + chainCost c (x :: L₂)
  | [], hL₁, _, _ => (hL₁ rfl).elim
  | [_], _, _, _ => by simp
  | _ :: b :: rest, _, x, L₂ => by
    have hne := List.cons_ne_nil b rest
    have ih := chainCost_append_cons₂ c (b :: rest) hne x L₂
    simp only [List.cons_append, chainCost_cons_cons, List.getLast_cons hne] at ih ⊢; linarith

private lemma chainCost_blocks_eq_sum_tripCost {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc00 : c 0 0 = 0) :
    ∀ rs : List (List (Fin (n + 1))),
      chainCost c (0 :: (rs.map (· ++ [0])).flatten) = (rs.map (tripCost c)).sum
  | [] => by simp
  | [] :: rest => by
    have ih := chainCost_blocks_eq_sum_tripCost hc00 rest
    change chainCost c (0 :: 0 :: (rest.map (· ++ [0])).flatten) =
      tripCost c [] + (rest.map (tripCost c)).sum
    rw [chainCost_cons_cons, hc00, zero_add, tripCost_nil, zero_add]; exact ih
  | (v :: vs) :: rest => by
    have ih := chainCost_blocks_eq_sum_tripCost hc00 rest
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    have hAssoc : (0 :: ((v :: vs ++ [0]) ++ (rest.map (· ++ [0])).flatten)) =
        (0 :: v :: vs) ++ 0 :: (rest.map (· ++ [0])).flatten := by simp
    rw [hAssoc, chainCost_append_cons₂ c (0 :: v :: vs) (List.cons_ne_nil 0 _) 0 _,
      List.getLast_cons (List.cons_ne_nil v vs), chainCost_cons_cons, ih, tripCost_def]

private lemma chainCost_ofFn_eq_sum {n m : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (f : Fin (m + 1) → Fin (n + 1)) :
    chainCost c (List.ofFn f) = ∑ k : Fin m, c (f k.castSucc) (f k.succ) := by
  induction m with
  | zero => simp [List.ofFn_succ]
  | succ m ih =>
    have h1 : List.ofFn f = f 0 :: List.ofFn (fun i : Fin (m + 1) ↦ f i.succ) :=
      List.ofFn_succ (f := f)
    have h2 : List.ofFn (fun i : Fin (m + 1) ↦ f i.succ) =
        f 1 :: List.ofFn (fun i : Fin m ↦ f i.succ.succ) :=
      List.ofFn_succ (f := fun i ↦ f i.succ)
    rw [h1, h2, chainCost_cons_cons, ← h2, ih (fun i ↦ f i.succ), Fin.sum_univ_succ]
    congr 1

private lemma twoIndexObj_eq_sum_steps {n : ℕ} (I : RoutingInstance n)
    {y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ}
    (e : Fin (n + 1 + I.maxTrips) ≃ Fin (n + 1 + I.maxTrips))
    (hy : ∀ i j, y i j = if (e.symm i).1 + 1 = (e.symm j).1 then 1 else 0) :
    twoIndexObj I y = ∑ k : Fin (n + I.maxTrips),
      twoIndexCost I (e ⟨k.1, by omega⟩) (e ⟨k.1 + 1, by omega⟩) := by
  rw [twoIndexObj_apply]
  have hInner : ∀ i, (∑ j ∈ Finset.univ.erase i, twoIndexCost I i j * y i j) =
      ∑ j, if (e.symm i).1 + 1 = (e.symm j).1 then twoIndexCost I i j else 0 := fun i ↦ by
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [hy, mul_ite, mul_one, mul_zero]
  simp_rw [hInner]
  rw [← Equiv.sum_comp e]
  let gStep : ℕ → ℝ := fun t ↦
    if ht : t < n + I.maxTrips then
      twoIndexCost I (e ⟨t, by omega⟩) (e ⟨t + 1, by omega⟩) else 0
  have hStep : ∀ a : Fin (n + 1 + I.maxTrips),
      (∑ j, if (e.symm (e a)).1 + 1 = (e.symm j).1 then twoIndexCost I (e a) j else 0) =
        gStep a.1 := fun a ↦ by
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    by_cases ha : a.1 < n + I.maxTrips
    · have hIffB : ∀ b : Fin (n + 1 + I.maxTrips),
          (a.1 + 1 = b.1) ↔ b = ⟨a.1 + 1, by omega⟩ := fun b ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by simp [h]⟩
      simp only [gStep, dite_eq_left_of_eq_true (eq_true ha)]
      simp_rw [hIffB]; simp
    · simp only [gStep, dite_eq_right_of_eq_false (eq_false ha)]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  simp_rw [hStep]
  conv_lhs =>
    rw [Fin.sum_univ_eq_sum_range gStep (n + 1 + I.maxTrips),
      show n + 1 + I.maxTrips = (n + I.maxTrips) + 1 by omega, Finset.sum_range_succ,
      show gStep (n + I.maxTrips) = 0 by simp [gStep], add_zero]
  symm
  rw [show (∑ k : Fin (n + I.maxTrips),
      twoIndexCost I (e ⟨k.1, by omega⟩) (e ⟨k.1 + 1, by omega⟩)) =
      ∑ k : Fin (n + I.maxTrips), gStep k.1 from
      Finset.sum_congr rfl fun k _ ↦ by simp only [gStep, dite_eq_left_of_eq_true (eq_true k.2)],
    Fin.sum_univ_eq_sum_range]

private lemma nodup_of_length_le_card_of_surj {α : Type*} [Fintype α]
    {L : List α} (hLen : L.length ≤ Fintype.card α) (hMem : ∀ a : α, a ∈ L) : L.Nodup := by
  classical
  have hUnivSub : (Finset.univ : Finset α) ⊆ L.toFinset := fun a _ ↦ List.mem_toFinset.mpr (hMem a)
  have hCardLe := Finset.card_le_card hUnivSub
  rw [Finset.card_univ, List.card_toFinset] at hCardLe
  exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist L)
    (le_antisymm (List.Sublist.length_le (List.dedup_sublist L)) (le_trans hLen hCardLe)))

private lemma nodup_idxOf_get {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) : xs.idxOf xs[k] = k := by
  have hLt := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  have hInj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (@hInj ⟨_, hLt⟩ ⟨k, hk⟩ (List.getElem_idxOf hLt))

private lemma filter_map_idxOf_lt_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : α → Bool} {f : α → β} (hf : ∀ x y, p x → p y → f x = f y → x = y) :
    ∀ {L : List α} {a b : α}, L.Nodup → a ∈ L → b ∈ L → p a → p b →
      (((L.filter p).map f).idxOf (f a) < ((L.filter p).map f).idxOf (f b) ↔
        L.idxOf a < L.idxOf b)
  | [], _, _, _, ha, _, _, _ => by simp at ha
  | x :: xs, a, b, hnd, ha, hb, hpa, hpb => by
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hax : a = x
    · subst hax
      by_cases hbx : b = a
      · subst hbx; simp
      · have hfbNe : f b ≠ f a := fun hEq ↦ hbx (hf b a hpb hpa hEq)
        simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons, List.idxOf_cons_self,
          List.idxOf_cons_ne _ (Ne.symm hfbNe), List.idxOf_cons_ne _ (Ne.symm hbx)]
        omega
    · by_cases hbx : b = x
      · subst hbx
        have hfaNe : f a ≠ f b := fun hEq ↦ hax (hf a b hpa hpb hEq)
        simp only [List.filter_cons, hpb, ↓reduceIte, List.map_cons, List.idxOf_cons_self,
          List.idxOf_cons_ne _ (Ne.symm hfaNe), List.idxOf_cons_ne _ (Ne.symm hax)]
        omega
      · have haXs : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
        have hbXs : b ∈ xs := (List.mem_cons.mp hb).resolve_left hbx
        rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)]
        have ih := filter_map_idxOf_lt_iff hf hnd' haXs hbXs hpa hpb
        by_cases hpx : p x
        · have hfa : f a ≠ f x := fun hEq ↦ hax (hf a x hpa hpx hEq)
          have hfb : f b ≠ f x := fun hEq ↦ hbx (hf b x hpb hpx hEq)
          simp only [List.filter_cons, hpx, ↓reduceIte, List.map_cons,
            List.idxOf_cons_ne _ (Ne.symm hfa), List.idxOf_cons_ne _ (Ne.symm hfb)]
          rw [Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]; exact ih
        · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.succ_lt_succ_iff]; exact ih

private def pathLoad {n : ℕ} (I : RoutingInstance n) :
    ℝ → List (Fin (n + 1 + I.maxTrips)) → Fin (n + 1 + I.maxTrips) → ℝ
  | _, [], _ => 0
  | cur, x :: xs, w =>
    let next := if IsTwoIndexCustomer x then cur + twoIndexDemand I x else 0
    if w = x then next else pathLoad I next xs w

private lemma pathLoad_step {n : ℕ} (I : RoutingInstance n) :
    ∀ {L : List (Fin (n + 1 + I.maxTrips))} (_hnd : L.Nodup) (cur : ℝ)
      {i j : Fin (n + 1 + I.maxTrips)},
      i ∈ L → j ∈ L → L.idxOf i + 1 = L.idxOf j → IsTwoIndexCustomer j →
      pathLoad I cur L j = pathLoad I cur L i + twoIndexDemand I j
  | [], _, _, _, _, hi, _, _, _ => by simp at hi
  | x :: xs, hnd, cur, i, j, hi, hj, hIdx, hjCust => by
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hix : i = x
    · subst hix
      rw [List.idxOf_cons_self, zero_add] at hIdx
      have hjx : j ≠ i := fun hEq ↦ by rw [hEq, List.idxOf_cons_self] at hIdx; omega
      have hjXs : j ∈ xs := (List.mem_cons.mp hj).resolve_left hjx
      have hjIdx0 : xs.idxOf j = 0 := by rw [List.idxOf_cons_ne _ (Ne.symm hjx)] at hIdx; omega
      cases xs with
      | nil => simp at hjXs
      | cons y ys =>
        have hjy : j = y := by
          by_contra hne; rw [List.idxOf_cons_ne _ (Ne.symm hne)] at hjIdx0; omega
        subst hjy
        simp only [pathLoad, hjx, ↓reduceIte]
        simp only [hjCust, ↓reduceIte]
    · have hjx : j ≠ x := fun hEq ↦ by rw [hEq, List.idxOf_cons_self] at hIdx; omega
      have hiXs : i ∈ xs := (List.mem_cons.mp hi).resolve_left hix
      have hjXs : j ∈ xs := (List.mem_cons.mp hj).resolve_left hjx
      rw [List.idxOf_cons_ne _ (Ne.symm hix), List.idxOf_cons_ne _ (Ne.symm hjx)] at hIdx
      simp only [pathLoad, hix, hjx, ↓reduceIte]
      exact pathLoad_step I hnd' _ hiXs hjXs (by omega) hjCust

private lemma pathLoad_nonneg_and_ge {n : ℕ} (I : RoutingInstance n)
    (hdNn : ∀ u, 0 ≤ twoIndexDemand I u) :
    ∀ {L : List (Fin (n + 1 + I.maxTrips))} {cur : ℝ}, 0 ≤ cur →
      ∀ w, 0 ≤ pathLoad I cur L w ∧
        (w ∈ L → IsTwoIndexCustomer w → twoIndexDemand I w ≤ pathLoad I cur L w)
  | [], _, _, _ => ⟨le_rfl, fun h ↦ by simp at h⟩
  | x :: xs, cur, hcur, w => by
    have hNext : 0 ≤ (if IsTwoIndexCustomer x then cur + twoIndexDemand I x else 0) := by
      split_ifs; exacts [add_nonneg hcur (hdNn x), le_rfl]
    by_cases hwx : w = x
    · subst hwx; simp only [pathLoad, ↓reduceIte]
      exact ⟨hNext, fun _ hwC ↦ by simp only [hwC, ↓reduceIte]; linarith⟩
    · simp only [pathLoad, hwx, ↓reduceIte]
      exact ⟨(pathLoad_nonneg_and_ge I hdNn hNext w).1,
        fun hwMem hwC ↦ (pathLoad_nonneg_and_ge I hdNn hNext w).2
          ((List.mem_cons.mp hwMem).resolve_left hwx) hwC⟩

private lemma pathLoad_append_noncust {n : ℕ} (I : RoutingInstance n)
    (hdNn : ∀ c : Fin (n + 1), c ≠ 0 → 0 ≤ I.demand c) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ (tr : List (Fin (n + 1))) (cur : ℝ) (u_end : Fin (n + 1 + I.maxTrips))
      (rest : List (Fin (n + 1 + I.maxTrips))),
      (∀ c ∈ tr, c ≠ 0) → ¬ IsTwoIndexCustomer u_end →
      cur + tripDemand I.demand tr ≤ Q →
      (∀ w, pathLoad I 0 rest w ≤ Q) →
      ∀ w, pathLoad I cur
        ((tr.map fun c : Fin (n + 1) ↦ (⟨c.1, by omega⟩ : Fin (n + 1 + I.maxTrips))) ++
          u_end :: rest) w ≤ Q
  | [], _, u_end, rest, _, huEnd, _, hRest, w => by
    simp only [List.map_nil, List.nil_append, pathLoad, huEnd, ↓reduceIte]
    split_ifs; exacts [hQ, hRest w]
  | c :: cs, cur, u_end, rest, hNo0, huEnd, hCurLe, hRest, w => by
    let x : Fin (n + 1 + I.maxTrips) := ⟨c.1, by omega⟩
    have hc0 : c ≠ 0 := hNo0 c List.mem_cons_self
    have hxCust : IsTwoIndexCustomer x := by
      simp only [isTwoIndexCustomer_iff, x]; have := Fin.pos_iff_ne_zero.mpr hc0; omega
    have hxDem : twoIndexDemand I x = I.demand c := by
      have hcLe : c.1 ≤ n := by omega
      simp only [twoIndexDemand_apply, twoIndexOrigNode_apply, x,
        dite_eq_left_of_eq_true (eq_true hcLe)]
    rw [tripDemand_cons] at hCurLe
    change pathLoad I cur
      (x :: ((cs.map fun a : Fin (n + 1) ↦ (⟨a.1, by omega⟩ : Fin (n + 1 + I.maxTrips))) ++
        u_end :: rest)) w ≤ Q
    simp only [pathLoad, hxCust, ↓reduceIte, hxDem]
    split_ifs with hwx
    · have hCsNn : 0 ≤ tripDemand I.demand cs := by
        rw [tripDemand_def]; refine List.sum_nonneg fun z hz ↦ ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        exact hdNn a (hNo0 a (List.mem_cons_of_mem c ha))
      linarith
    · exact pathLoad_append_noncust I hdNn Q hQ cs (cur + I.demand c) u_end rest
        (fun a ha ↦ hNo0 a (List.mem_cons_of_mem c ha)) huEnd (by linarith) hRest w

/-- Completeness of the repaired two-index dummy-depot MIP formulation: every feasible multi-trip
schedule `trips` induces a feasible binary/integer two-index solution `(y, po, cd)` with identical
objective value whenever `max (n + 1 + I.maxTrips : ℝ) I.capacity ≤ M`. -/
theorem IsFeasibleSchedule.exists_isTwoIndexFeasible {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hFeas : IsFeasibleSchedule I trips)
    {M : ℝ} (hM : max (n + 1 + I.maxTrips : ℝ) I.capacity ≤ M) :
    ∃ y po cd, IsTwoIndexFeasible I M y po cd ∧
      twoIndexObj I y = scheduleCost I.cost trips := by
  have hp : 0 < I.maxTrips := hWF.1
  have hM_pos : (n + 1 + I.maxTrips : ℝ) ≤ M := le_trans (le_max_left _ _) hM
  have hM_cap : I.capacity ≤ M := le_trans (le_max_right _ _) hM
  let liftN : Fin (n + 1) → Fin (n + 1 + I.maxTrips) := fun c ↦ ⟨c.1, by omega⟩
  let dummyN : Fin I.maxTrips → Fin (n + 1 + I.maxTrips) := fun r ↦ ⟨n + 1 + r.1, by omega⟩
  let block : Fin I.maxTrips → List (Fin (n + 1 + I.maxTrips)) :=
    fun r ↦ (trips r).map liftN ++ [dummyN r]
  let z₀ : Fin (n + 1 + I.maxTrips) := ⟨0, by omega⟩
  let zL : Fin (n + 1 + I.maxTrips) := ⟨n + I.maxTrips, by omega⟩
  let P : List (Fin (n + 1 + I.maxTrips)) := z₀ :: ((List.finRange I.maxTrips).map block).flatten
  have hAllMem : ∀ w : Fin (n + 1 + I.maxTrips), w ∈ P := fun w ↦ by
    by_cases hw0 : w.1 = 0
    · exact (show w = z₀ from Fin.ext hw0) ▸ List.mem_cons_self
    · by_cases hwLe : w.1 ≤ n
      · let c : Fin (n + 1) := ⟨w.1, Nat.lt_succ_of_le hwLe⟩
        have hc0 : c ≠ 0 := fun h ↦ hw0 (congrArg Fin.val h)
        obtain ⟨r, hrMem⟩ := mem_globalVisitList_iff.mp (hFeas.2.2.1 c hc0)
        exact List.mem_cons_of_mem z₀ (List.mem_flatten.mpr ⟨block r,
          List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩,
          List.mem_append_left _ (List.mem_map.mpr ⟨c, hrMem, Fin.ext rfl⟩)⟩)
      · let r : Fin I.maxTrips := ⟨w.1 - (n + 1), by omega⟩
        exact List.mem_cons_of_mem z₀ (List.mem_flatten.mpr ⟨block r,
          List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩,
          List.mem_append_right _ (List.mem_singleton.mpr (Fin.ext (by dsimp [dummyN, r]; omega)))⟩)
  have hGVL_len : (globalVisitList trips).length = n := by
    have hSub1 : (globalVisitList trips).toFinset ⊆ customerFinset n := fun c hc ↦ by
      obtain ⟨r, hr⟩ := mem_globalVisitList_iff.mp (List.mem_toFinset.mp hc)
      exact mem_customerFinset_iff.mpr (hFeas.1 r c hr)
    have hSub2 : customerFinset n ⊆ (globalVisitList trips).toFinset := fun c hc ↦
      List.mem_toFinset.mpr (hFeas.2.2.1 c (mem_customerFinset_iff.mp hc))
    have hCard := congrArg Finset.card (Finset.Subset.antisymm hSub1 hSub2)
    rwa [List.card_toFinset, List.dedup_eq_self.mpr hFeas.2.1, card_customerFinset] at hCard
  have hFlatLen : ∀ rs : List (Fin I.maxTrips),
      ((rs.map block).flatten).length = ((rs.map trips).flatten).length + rs.length := by
    intro rs; induction rs with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, block, List.length_map,
        List.length_singleton]
      rw [ih, List.length_cons]; omega
  have hPLen : P.length = n + 1 + I.maxTrips := by
    simp only [P, List.length_cons]
    rw [hFlatLen (List.finRange I.maxTrips), List.length_finRange,
      show (List.finRange I.maxTrips).map trips = List.ofFn trips by ext; simp [List.ofFn_eq_map],
      ← globalVisitList_def, hGVL_len]; omega
  have hPNodup : P.Nodup := nodup_of_length_le_card_of_surj (by simp [hPLen]) hAllMem
  have hIdxZ0 : P.idxOf z₀ = 0 := List.idxOf_cons_self
  have hIdxLast : P.idxOf zL = n + I.maxTrips := by
    have hFinNe : List.finRange I.maxTrips ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hFlatNe : ((List.finRange I.maxTrips).map block).flatten ≠ [] := fun hEmpty ↦ by
      have hLen0 := congrArg List.length hEmpty
      rw [hFlatLen, List.length_finRange] at hLen0; simp at hLen0; omega
    have hSplit := List.dropLast_append_getLast hFinNe
    have hLastR : (List.finRange I.maxTrips).getLast hFinNe = ⟨I.maxTrips - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp
    have hMapSplit : (List.finRange I.maxTrips).map block =
        ((List.finRange I.maxTrips).dropLast.map block) ++ [block ⟨I.maxTrips - 1, by omega⟩] := by
      conv_lhs => rw [← hSplit, List.map_append, List.map_singleton, hLastR]
    have hFlatSplit : ((List.finRange I.maxTrips).map block).flatten =
        (((List.finRange I.maxTrips).dropLast.map block).flatten ++
          (trips ⟨I.maxTrips - 1, by omega⟩).map liftN) ++ [dummyN ⟨I.maxTrips - 1, by omega⟩] := by
      rw [hMapSplit, List.flatten_append, List.flatten_singleton]; dsimp only [block]
      rw [List.append_assoc]
    have hGetLastP : P.getLast (List.cons_ne_nil _ _) = zL := by
      rw [List.getLast_cons hFlatNe, show (((List.finRange I.maxTrips).map block).flatten).getLast
        hFlatNe = dummyN ⟨I.maxTrips - 1, by omega⟩ by simp [hFlatSplit]]
      ext; dsimp [dummyN, zL]; omega
    rw [← hGetLastP, List.getLast_eq_getElem, nodup_idxOf_get hPNodup (by omega)]; omega
  let y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ :=
    fun i j ↦ if P.idxOf i + 1 = P.idxOf j then 1 else 0
  let po : Fin (n + 1 + I.maxTrips) → ℤ := fun w ↦ (P.idxOf w : ℤ) + 1
  let cd : Fin (n + 1 + I.maxTrips) → ℝ := pathLoad I 0 P
  have hdNnAll : ∀ u, 0 ≤ twoIndexDemand I u := fun u ↦ by
    rw [twoIndexDemand_apply]
    by_cases h0 : twoIndexOrigNode n I.maxTrips u = 0
    · rw [h0, hWF.2.2.1]
    · exact hWF.2.2.2.1 _ h0
  have hBlocksCap : ∀ rs : List (Fin I.maxTrips),
      ∀ w, pathLoad I 0 ((rs.map block).flatten) w ≤ I.capacity := by
    intro rs; induction rs with
    | nil => intro _; simp only [List.map_nil, List.flatten_nil, pathLoad]; exact hWF.2.1
    | cons r rest ih =>
      intro w; simp only [List.map_cons, List.flatten_cons, block, List.append_assoc,
        List.singleton_append]
      exact pathLoad_append_noncust I hWF.2.2.2.1
        I.capacity hWF.2.1 (trips r) 0 (dummyN r) ((rest.map block).flatten)
        (fun c hc ↦ hFeas.1 r c hc) (by simp [isTwoIndexCustomer_iff, dummyN]; omega)
        (by rw [zero_add]; exact hFeas.2.2.2.1 r) ih w
  have hCdCap : ∀ w, cd w ≤ I.capacity := fun w ↦ by
    have hz0Not : ¬ IsTwoIndexCustomer z₀ := by simp [isTwoIndexCustomer_iff, z₀]
    dsimp only [cd, P, pathLoad]; simp only [hz0Not, ↓reduceIte]
    split_ifs; exacts [hWF.2.1, hBlocksCap _ w]
  refine ⟨y, po, cd, ⟨fun i ↦ by simp [y], fun i j ↦ by simp only [y]; split_ifs <;> simp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj0
    have hjIdxPos : 0 < P.idxOf j := by
      by_contra hle0; have h0 : P.idxOf j = 0 := by omega
      have hEq : P[P.idxOf j]'(List.idxOf_lt_length_of_mem (hAllMem j)) = P[0]'(by omega) := by
        simp [h0]
      rw [List.getElem_idxOf] at hEq; exact hj0 (congrArg Fin.val hEq)
    have hjLt := List.idxOf_lt_length_of_mem (hAllMem j)
    let i₀ : Fin (n + 1 + I.maxTrips) := P[P.idxOf j - 1]'(by omega)
    have hi₀Idx : P.idxOf i₀ = P.idxOf j - 1 := nodup_idxOf_get hPNodup (by omega)
    have hi₀Ne : i₀ ≠ j := fun hEq ↦ by rw [hEq] at hi₀Idx; omega
    have hIff : ∀ i, (P.idxOf i + 1 = P.idxOf j) ↔ i = i₀ := fun i ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hi₀Idx]; omega⟩
      have hiLt := List.idxOf_lt_length_of_mem (hAllMem i)
      rw [← List.getElem_idxOf hiLt]; simp [i₀, show P.idxOf i = P.idxOf j - 1 by omega]
    simp_rw [y, hIff]
    rw [Finset.sum_ite_eq' (Finset.univ.erase j) i₀ fun _ ↦ (1 : ℝ)]
    split_ifs with hMem
    · rfl
    · exact absurd (Finset.mem_erase.mpr ⟨hi₀Ne, Finset.mem_univ _⟩) hMem
  · intro i hiL
    have hiLt := List.idxOf_lt_length_of_mem (hAllMem i)
    have hiNotLast : P.idxOf i + 1 < P.length := by
      by_contra hge; have hEqIdx : P.idxOf i = n + I.maxTrips := by omega
      have hEq : P[P.idxOf i]'hiLt = P[P.idxOf zL]'(by omega) := by simp [hEqIdx, hIdxLast]
      rw [List.getElem_idxOf, List.getElem_idxOf] at hEq
      exact hiL (congrArg Fin.val hEq)
    let j₀ : Fin (n + 1 + I.maxTrips) := P[P.idxOf i + 1]'hiNotLast
    have hj₀Idx : P.idxOf j₀ = P.idxOf i + 1 := nodup_idxOf_get hPNodup hiNotLast
    have hj₀NeI : j₀ ≠ i := fun hEq ↦ by rw [hEq] at hj₀Idx; omega
    have hj₀Ne0 : j₀.1 ≠ 0 := fun h0 ↦ by
      have : j₀ = z₀ := Fin.ext h0; rw [this, hIdxZ0] at hj₀Idx; omega
    have hIff : ∀ j, (P.idxOf i + 1 = P.idxOf j) ↔ j = j₀ := fun j ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hj₀Idx]⟩
      have hjLt := List.idxOf_lt_length_of_mem (hAllMem j)
      rw [← List.getElem_idxOf hjLt]; simp [j₀, ← h]
    simp_rw [y, hIff]
    rw [Finset.sum_ite_eq' ((Finset.univ.erase i).filter (fun j ↦ j.1 ≠ 0)) j₀ fun _ ↦ (1 : ℝ)]
    split_ifs with hMem
    · rfl
    · exact absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj₀NeI, Finset.mem_univ _⟩, hj₀Ne0⟩) hMem
  · intro i j hjCust _
    by_cases hStep : P.idxOf i + 1 = P.idxOf j
    · have hy1 : y i j = 1 := by simp [y, hStep]
      rw [hy1]; dsimp only [cd]
      rw [pathLoad_step I hPNodup 0 (hAllMem i) (hAllMem j) hStep hjCust]; linarith
    · have hy0 : y i j = 0 := by simp [y, hStep]
      rw [hy0]; dsimp only [cd]
      have hGe := (pathLoad_nonneg_and_ge I hdNnAll le_rfl j).2 (hAllMem j) hjCust
      linarith [hCdCap i]
  · refine fun j ↦ ⟨(pathLoad_nonneg_and_ge I hdNnAll le_rfl j).1, ?_, hCdCap j⟩
    by_cases hjCust : IsTwoIndexCustomer j
    · exact (pathLoad_nonneg_and_ge I hdNnAll le_rfl j).2 (hAllMem j) hjCust
    · have hj0 : twoIndexOrigNode n I.maxTrips j = 0 :=
        Classical.not_not.mp (mt (twoIndexOrigNode_ne_zero_iff j).mp hjCust)
      rw [twoIndexDemand_apply, hj0, hWF.2.2.1]
      exact (pathLoad_nonneg_and_ge I hdNnAll le_rfl j).1
  · intro i j _
    by_cases hStep : P.idxOf i + 1 = P.idxOf j
    · have hy1 : y i j = 1 := by simp [y, hStep]
      rw [hy1]; dsimp only [po]
      have hStepR : (P.idxOf i : ℝ) + 1 = (P.idxOf j : ℝ) := by exact_mod_cast hStep
      push_cast; linarith
    · have hy0 : y i j = 0 := by simp [y, hStep]
      rw [hy0]; dsimp only [po]
      have hiLt := List.idxOf_lt_length_of_mem (hAllMem i)
      have hLe : (P.idxOf i : ℝ) + 1 ≤ (n : ℝ) + 1 + (I.maxTrips : ℝ) := by
        exact_mod_cast (by omega : P.idxOf i + 1 ≤ n + 1 + I.maxTrips)
      have hjNn : (0 : ℝ) ≤ (P.idxOf j : ℝ) := Nat.cast_nonneg _
      push_cast; linarith
  · intro i; dsimp only [po]
    have hiLt := List.idxOf_lt_length_of_mem (hAllMem i); exact ⟨by omega, by omega⟩
  · intro s hs e hes
    have he0 : e ≠ 0 := fun h0 ↦ hWF.2.2.2.2.2.2.2.1 s (h0 ▸ hes)
    have hs0 := mem_customerFinset_iff.mp hs
    have hFilterBlock : ∀ rs : List (Fin I.maxTrips),
        ((((rs.map block).flatten).filter (fun w ↦ decide (IsTwoIndexCustomer w))).map
          (twoIndexOrigNode n I.maxTrips)) = (rs.map trips).flatten := by
      intro rs; induction rs with
      | nil => simp
      | cons r rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.filter_append, List.map_append, block]
        have hDummy : List.filter (fun w ↦ decide (IsTwoIndexCustomer w)) [dummyN r] = [] := by
          simp [isTwoIndexCustomer_iff, dummyN]; omega
        have hTrip : ((trips r).map liftN).filter (fun w ↦ decide (IsTwoIndexCustomer w)) =
            (trips r).map liftN := List.filter_eq_self.mpr fun w hw ↦ by
          obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hw
          have hcPos := Fin.pos_iff_ne_zero.mpr (hFeas.1 r c hcMem)
          simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftN]; exact ⟨hcPos, by omega⟩
        have hMapOrig : ((trips r).map liftN).map (twoIndexOrigNode n I.maxTrips) = trips r := by
          rw [List.map_map]
          have hId : (twoIndexOrigNode n I.maxTrips ∘ liftN) = id := by
            ext c; simp [twoIndexOrigNode_apply, liftN, show c.1 ≤ n by omega]
          simp [hId]
        rw [hDummy, List.map_nil, List.append_nil, hTrip, hMapOrig, ih]
    have hFilterP : ((P.filter (fun w ↦ decide (IsTwoIndexCustomer w))).map
        (twoIndexOrigNode n I.maxTrips)) = globalVisitList trips := by
      have hz0Not : decide (IsTwoIndexCustomer z₀) = false := by simp [isTwoIndexCustomer_iff, z₀]
      simp only [P, List.filter_cons, hz0Not, Bool.false_eq_true, ↓reduceIte]
      rw [hFilterBlock, globalVisitList_def,
        show (List.finRange I.maxTrips).map trips = List.ofFn trips by ext; simp [List.ofFn_eq_map]]
    have hPrecGVL := hFeas.2.2.2.2.2 (hFeas.2.2.1 e he0) (hFeas.2.2.1 s hs0) hes
    rw [← hFilterP] at hPrecGVL
    have heCust : decide (IsTwoIndexCustomer (liftN e)) = true := by
      simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftN]
      exact ⟨Fin.pos_iff_ne_zero.mpr he0, by omega⟩
    have hsCust : decide (IsTwoIndexCustomer (liftN s)) = true := by
      simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftN]
      exact ⟨Fin.pos_iff_ne_zero.mpr hs0, by omega⟩
    have heOrig : twoIndexOrigNode n I.maxTrips (liftN e) = e := by
      ext; simp [twoIndexOrigNode_apply, liftN, show e.1 ≤ n by omega]
    have hsOrig : twoIndexOrigNode n I.maxTrips (liftN s) = s := by
      ext; simp [twoIndexOrigNode_apply, liftN, show s.1 ≤ n by omega]
    rw [← heOrig, ← hsOrig] at hPrecGVL
    have hIdxLt := (filter_map_idxOf_lt_iff
      (fun a b ha hb hEq ↦ twoIndexOrigNode_inj_on_cust
        (of_decide_eq_true ha) (of_decide_eq_true hb) hEq)
      hPNodup (hAllMem (liftN e)) (hAllMem (liftN s)) heCust hsCust).mp hPrecGVL
    dsimp only [po]; exact_mod_cast Nat.add_lt_add_right hIdxLt 1
  · rw [scheduleCost_apply]
    let fNode : Fin ((n + I.maxTrips) + 1) → Fin (n + 1) := fun k ↦
      twoIndexOrigNode n I.maxTrips (P[k.1]'(by omega))
    have hOfFnP : List.ofFn fNode = P.map (twoIndexOrigNode n I.maxTrips) :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, hPLen]; omega)
        fun k _ _ ↦ by rw [List.getElem_ofFn, List.getElem_map]
    have hMapP : P.map (twoIndexOrigNode n I.maxTrips) =
        0 :: (((List.finRange I.maxTrips).map trips).map (· ++ [0])).flatten := by
      simp only [P, List.map_cons]
      have h0Orig : twoIndexOrigNode n I.maxTrips z₀ = 0 := by
        ext; simp [twoIndexOrigNode_apply, z₀]
      rw [h0Orig]; congr 1
      have hB : ∀ rs : List (Fin I.maxTrips),
          ((rs.map block).flatten).map (twoIndexOrigNode n I.maxTrips) =
            (((rs.map trips).map (· ++ [0])).flatten) := by
        intro rs; induction rs with
        | nil => simp
        | cons r rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, block, ih]
          congr 1
          have hMapOrig : ((trips r).map liftN).map (twoIndexOrigNode n I.maxTrips) = trips r := by
            rw [List.map_map]
            have hId : (twoIndexOrigNode n I.maxTrips ∘ liftN) = id := by
              ext c; simp [twoIndexOrigNode_apply, liftN, show c.1 ≤ n by omega]
            simp [hId]
          have hMapDummy : twoIndexOrigNode n I.maxTrips (dummyN r) = 0 := by
            ext; simp [twoIndexOrigNode_apply, dummyN]; omega
          rw [hMapOrig, hMapDummy, List.map_nil]
      exact hB _
    have hSumTrips : ((((List.finRange I.maxTrips).map trips).map (tripCost I.cost)).sum) =
        ∑ r : Fin I.maxTrips, tripCost I.cost (trips r) := by
      rw [List.map_map, ← List.sum_ofFn]; congr 1; ext r a; simp [List.ofFn_eq_map]
    rw [← hSumTrips, ← chainCost_blocks_eq_sum_tripCost (hWF.2.2.2.2.1 0),
      ← hMapP, ← hOfFnP, chainCost_ofFn_eq_sum I.cost fNode]
    let eP : Fin (n + 1 + I.maxTrips) ≃ Fin (n + 1 + I.maxTrips) :=
      Equiv.ofBijective (fun k : Fin (n + 1 + I.maxTrips) ↦ P[k.1]'(by omega))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hEq ↦ Fin.ext (by
            dsimp at hEq
            have ha := nodup_idxOf_get hPNodup (k := a.1) (by omega)
            have hb := nodup_idxOf_get hPNodup (k := b.1) (by omega)
            rw [hEq] at ha; omega), rfl⟩)
    have hSymmEP : ∀ w : Fin (n + 1 + I.maxTrips), (eP.symm w).1 = P.idxOf w := fun w ↦ by
      have h := nodup_idxOf_get hPNodup (k := (eP.symm w).1) (by omega)
      change P.idxOf (eP (eP.symm w)) = (eP.symm w).1 at h
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    rw [twoIndexObj_eq_sum_steps I eP fun i j ↦ by dsimp [y]; rw [hSymmEP i, hSymmEP j]]
    exact Finset.sum_congr rfl fun k _ ↦ rfl

/-! ### 5. Soundness and Optimal-Value Equivalence of the Repaired Two-Index MIP -/

private def prependHead {α : Type*} (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | g :: gs => (x :: g) :: gs

private def splitAtZero {n : ℕ} : List (Fin (n + 1)) → List (List (Fin (n + 1)))
  | [] => [[]]
  | x :: xs => if x = 0 then [] :: splitAtZero xs else prependHead x (splitAtZero xs)

private lemma splitAtZero_ne_nil {n : ℕ} : ∀ W : List (Fin (n + 1)), splitAtZero W ≠ []
  | [] => by simp [splitAtZero]
  | x :: xs => by
    simp only [splitAtZero]; split_ifs
    · simp
    · cases splitAtZero xs <;> simp [prependHead]

private lemma splitAtZero_length {n : ℕ} :
    ∀ W : List (Fin (n + 1)), (splitAtZero W).length = W.count 0 + 1
  | [] => by simp [splitAtZero]
  | x :: xs => by
    have ih := splitAtZero_length xs
    simp only [splitAtZero]
    by_cases hx0 : x = 0
    · subst hx0; simp [ih]
    · have hCnt : (x :: xs).count 0 = xs.count 0 := by simp [hx0]
      rw [hCnt]; simp only [hx0, ↓reduceIte]
      rcases h : splitAtZero xs with _ | ⟨g, gs⟩
      · exact (splitAtZero_ne_nil xs h).elim
      · rw [h] at ih; simp only [prependHead, List.length_cons] at ih ⊢; exact ih

private lemma splitAtZero_flatten {n : ℕ} :
    ∀ W : List (Fin (n + 1)), (splitAtZero W).flatten = W.filter (· ≠ 0)
  | [] => rfl
  | x :: xs => by
    have ih := splitAtZero_flatten xs
    simp only [splitAtZero, List.filter_cons]
    by_cases hx0 : x = 0
    · subst hx0; simpa using ih
    · have hDec : decide (x ≠ 0) = true := decide_eq_true hx0
      simp only [hx0, hDec, ↓reduceIte]
      rcases h : splitAtZero xs with _ | ⟨g, gs⟩
      · exact (splitAtZero_ne_nil xs h).elim
      · rw [h] at ih; simp only [prependHead, List.flatten_cons, List.cons_append] at ih ⊢
        rw [ih]

private lemma splitAtZero_cost {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ} (hc00 : c 0 0 = 0) :
    ∀ W : List (Fin (n + 1)),
      ((splitAtZero W).map (tripCost c)).sum = chainCost c (0 :: (W ++ [0]))
  | [] => by simp [splitAtZero, hc00]
  | x :: xs => by
    have ih := splitAtZero_cost hc00 xs
    by_cases hx0 : x = 0
    · subst hx0
      simp only [splitAtZero, ↓reduceIte, List.map_cons, List.sum_cons, tripCost_nil, zero_add]
      change _ = chainCost c (0 :: 0 :: (xs ++ [0]))
      rw [chainCost_cons_cons, hc00, zero_add]; exact ih
    · cases xs with
      | nil => simp [splitAtZero, hx0, prependHead]
      | cons y ys =>
        by_cases hy0 : y = 0
        · subst hy0
          have ihY := splitAtZero_cost hc00 ys
          have hSplit : splitAtZero (x :: 0 :: ys) = [x] :: splitAtZero ys := by
            simp [splitAtZero, hx0, prependHead]
          rw [hSplit, List.map_cons, List.sum_cons, tripCost_singleton, ihY]
          change c 0 x + c x 0 + chainCost c (0 :: (ys ++ [0])) =
            chainCost c (0 :: x :: 0 :: (ys ++ [0]))
          rw [chainCost_cons_cons, chainCost_cons_cons]; ring
        · have hSplitY : splitAtZero (y :: ys) = prependHead y (splitAtZero ys) := by
            simp [splitAtZero, hy0]
          rcases hYs : splitAtZero ys with _ | ⟨g, gs⟩
          · exact (splitAtZero_ne_nil ys hYs).elim
          · rw [hYs] at hSplitY
            have hSplitXY : splitAtZero (x :: y :: ys) = (x :: y :: g) :: gs := by
              simp [splitAtZero, hx0, hy0, hYs, prependHead]
            rw [hSplitXY, List.map_cons, List.sum_cons]
            rw [hSplitY, prependHead, List.map_cons, List.sum_cons] at ih
            have hTC : tripCost c (x :: y :: g) =
                c 0 x + c x y - c 0 y + tripCost c (y :: g) := by
              rw [tripCost_cons_cons, tripCost_def]; ring
            change _ = chainCost c (0 :: x :: y :: (ys ++ [0]))
            change _ = chainCost c (0 :: y :: (ys ++ [0])) at ih
            rw [chainCost_cons_cons, chainCost_cons_cons]
            rw [chainCost_cons_cons] at ih
            linarith

private lemma head_of_eq_cons {α : Type*} {L : List α} {x : α} {xs : List α}
    (hne : L ≠ []) (h : L = x :: xs) : L.head hne = x := by
  subst h; rfl

private lemma splitAtZero_loads {n p : ℕ} (d : Fin (n + 1) → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (cd : Fin (n + 1 + p) → ℝ) :
    ∀ (L : List (Fin (n + 1 + p))) (u₀ : Fin (n + 1 + p)),
      0 ≤ cd u₀ →
      (∀ u ∈ L, 0 ≤ cd u ∧ cd u ≤ Q) →
      (∀ k : ℕ, (hk : k < L.length) → IsTwoIndexCustomer L[k] →
        cd (if _hk0 : k = 0 then u₀ else L[k - 1]'(by omega)) +
          d (twoIndexOrigNode n p L[k]) ≤ cd L[k]) →
      let segs := splitAtZero (L.map (twoIndexOrigNode n p))
      (cd u₀ + tripDemand d (segs.head (splitAtZero_ne_nil _)) ≤ Q ∨
        segs.head (splitAtZero_ne_nil _) = []) ∧
      (∀ g ∈ segs.tail, tripDemand d g ≤ Q)
  | [], _, _, _, _ => by simp [splitAtZero]
  | b :: rest, u₀, _, hBnd, hStep => by
    have hbBnd := hBnd b List.mem_cons_self
    have ih := splitAtZero_loads d Q hQ cd rest b hbBnd.1
      (fun u hu ↦ hBnd u (List.mem_cons_of_mem b hu))
      (fun k hk hkC ↦ by
        have hS := hStep (k + 1) (Nat.add_lt_add_right hk 1) hkC
        have hIfEq : (if _hk0 : k = 0 then b else rest[k - 1]'(by omega)) =
            (b :: rest)[k]'(by simp; omega) := by
          rcases k with _ | k'
          · rfl
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, List.getElem_cons_succ]
        rw [hIfEq]; exact hS)
    dsimp only at ih ⊢
    rcases hR : splitAtZero (rest.map (twoIndexOrigNode n p)) with _ | ⟨g₁, gs'⟩
    · exact (splitAtZero_ne_nil _ hR).elim
    · have ih' : (cd b + tripDemand d g₁ ≤ Q ∨ g₁ = []) ∧ (∀ g ∈ gs', tripDemand d g ≤ Q) := by
        simpa [hR] using ih
      by_cases hbCust : IsTwoIndexCustomer b
      · have hbNe0 : twoIndexOrigNode n p b ≠ 0 := (twoIndexOrigNode_ne_zero_iff b).mpr hbCust
        have hHead : splitAtZero ((b :: rest).map (twoIndexOrigNode n p)) =
            (twoIndexOrigNode n p b :: g₁) :: gs' := by
          simp only [List.map_cons, splitAtZero, hbNe0, ↓reduceIte, hR, prependHead]
        rw [head_of_eq_cons _ hHead, show (splitAtZero ((b :: rest).map
          (twoIndexOrigNode n p))).tail = gs' from congrArg List.tail hHead]
        have hStep0 := hStep 0 (by simp) hbCust
        simp only [↓reduceDIte, List.getElem_cons_zero] at hStep0
        refine ⟨Or.inl ?_, ih'.2⟩
        rw [tripDemand_cons]
        rcases ih'.1 with hLe | rfl
        · linarith
        · rw [tripDemand_nil, add_zero]; linarith [hbBnd.2]
      · have hbEq0 : twoIndexOrigNode n p b = 0 :=
          Classical.not_not.mp (mt (twoIndexOrigNode_ne_zero_iff b).mp hbCust)
        have hHead : splitAtZero ((b :: rest).map (twoIndexOrigNode n p)) =
            [] :: g₁ :: gs' := by
          simp only [List.map_cons, splitAtZero, hbEq0, ↓reduceIte, hR]
        rw [head_of_eq_cons _ hHead, show (splitAtZero ((b :: rest).map
          (twoIndexOrigNode n p))).tail = g₁ :: gs' from congrArg List.tail hHead]
        refine ⟨Or.inr rfl, fun g hg ↦ ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · rcases ih'.1 with hLe | rfl
          · linarith [hbBnd.1]
          · rw [tripDemand_nil]; exact hQ
        · exact ih'.2 g hg'

private lemma getElem_framed {α : Type*} (z : α) (W : List α) :
    ∀ (k : ℕ) (_hk : k < (z :: (W ++ [z])).length),
      (z :: (W ++ [z]))[k] =
        if k = 0 then z else if h : k - 1 < W.length then W[k - 1] else z
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem_cons_succ, List.getElem_append]
    split_ifs with h
    · rfl
    · simp only [List.length_cons, List.length_append, List.length_nil] at hk
      have h0 : k - W.length = 0 := by omega
      simp [h0]

/-- Soundness of the repaired two-index dummy-depot MIP formulation: for every scalar `M : ℝ`, any
feasible two-index MIP solution `(y, po, cd)` extracts to a feasible multi-trip schedule `trips`
with the exact same travel cost. -/
theorem IsTwoIndexFeasible.exists_isFeasibleSchedule {n : ℕ} {I : RoutingInstance n}
    {M : ℝ} {y : Fin (n + 1 + I.maxTrips) → Fin (n + 1 + I.maxTrips) → ℝ}
    {po : Fin (n + 1 + I.maxTrips) → ℤ} {cd : Fin (n + 1 + I.maxTrips) → ℝ}
    (hWF : IsWellFormedInstance I) (hFeas : IsTwoIndexFeasible I M y po cd) :
    ∃ trips, IsFeasibleSchedule I trips ∧
      scheduleCost I.cost trips = twoIndexObj I y := by
  classical
  rcases hFeas with ⟨hLoop, hBin, hIn, hOut, hCdStep, hCdBnd, hPosLink, hPosBnd, hPrec⟩
  have hp : 0 < I.maxTrips := hWF.1
  obtain ⟨v, hv0', hvL', hpoV, hyIff⟩ :=
    twoIndex_hamiltonian_path hp hLoop hBin hIn hOut hPosLink hPosBnd
  let z₀ : Fin (n + 1 + I.maxTrips) := ⟨0, by omega⟩
  let zL : Fin (n + 1 + I.maxTrips) := ⟨n + I.maxTrips, by omega⟩
  have hv0 : v z₀ = z₀ := hv0'
  have hvL : v zL = zL := hvL'
  let mid : List (Fin (n + 1 + I.maxTrips)) :=
    (List.finRange (n + I.maxTrips - 1)).map fun t ↦ v ⟨t.1 + 1, by omega⟩
  let W : List (Fin (n + 1)) := mid.map (twoIndexOrigNode n I.maxTrips)
  let segs := splitAtZero W
  let active := segs.filter (· ≠ [])
  have hMidNodup : mid.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro a b hEq
    simp only [mid, List.getElem_map, List.getElem_finRange] at hEq
    have hInj := congrArg Fin.val (v.injective hEq); dsimp at hInj
    exact Fin.ext (by omega)
  have hCount0Le : W.count 0 ≤ I.maxTrips - 1 := by
    have hCntFilter : W.count 0 =
        (mid.filter (fun u ↦ decide (twoIndexOrigNode n I.maxTrips u = 0))).length := by
      rw [List.count_eq_length_filter, List.filter_map, List.length_map]
      exact congrArg (List.length ∘ (mid.filter ·))
        (funext fun u ↦ Bool.beq_eq_decide_eq (twoIndexOrigNode n I.maxTrips u) 0)
    rw [hCntFilter, ← List.dedup_eq_self.mpr (hMidNodup.filter _), ← List.card_toFinset]
    let S0 := (mid.filter (fun u ↦ decide (twoIndexOrigNode n I.maxTrips u = 0))).toFinset
    let fDummy : S0 → Fin (I.maxTrips - 1) := fun u ↦
      ⟨u.1.1 - (n + 1), by
        have hMem := List.mem_filter.mp (List.mem_toFinset.mp u.2)
        have hOrig0 : twoIndexOrigNode n I.maxTrips u.1 = 0 := of_decide_eq_true hMem.2
        have hNotCust : ¬ IsTwoIndexCustomer u.1 := fun hC ↦
          (twoIndexOrigNode_ne_zero_iff u.1).mpr hC hOrig0
        obtain ⟨t, _, htEq⟩ := List.mem_map.mp hMem.1
        have htLt := t.2
        have huNe0 : u.1 ≠ z₀ := fun h0 ↦ by
          rw [h0, ← hv0] at htEq
          have := congrArg Fin.val (v.injective htEq); dsimp [z₀] at this; omega
        have huNeL : u.1 ≠ zL := fun hL ↦ by
          rw [hL, ← hvL] at htEq
          have := congrArg Fin.val (v.injective htEq); dsimp [zL] at this; omega
        have := Fin.pos_iff_ne_zero.mpr huNe0
        have : u.1.1 ≠ n + I.maxTrips := fun h ↦ huNeL (Fin.ext h)
        simp only [isTwoIndexCustomer_iff] at hNotCust; omega⟩
    have hfInj : Function.Injective fDummy := fun a b hEq ↦ by
      apply Subtype.ext; apply Fin.ext
      have haMem := List.mem_filter.mp (List.mem_toFinset.mp a.2)
      have hbMem := List.mem_filter.mp (List.mem_toFinset.mp b.2)
      have haNotC : ¬ IsTwoIndexCustomer a.1 := fun hC ↦
        (twoIndexOrigNode_ne_zero_iff a.1).mpr hC (of_decide_eq_true haMem.2)
      have hbNotC : ¬ IsTwoIndexCustomer b.1 := fun hC ↦
        (twoIndexOrigNode_ne_zero_iff b.1).mpr hC (of_decide_eq_true hbMem.2)
      obtain ⟨ta, _, htaEq⟩ := List.mem_map.mp haMem.1
      obtain ⟨tb, _, htbEq⟩ := List.mem_map.mp hbMem.1
      have haNe0 : a.1.1 ≠ 0 := fun h0 ↦ by
        have hEqZ : a.1 = z₀ := Fin.ext h0; rw [hEqZ, ← hv0] at htaEq
        have := congrArg Fin.val (v.injective htaEq); dsimp [z₀] at this; omega
      have hbNe0 : b.1.1 ≠ 0 := fun h0 ↦ by
        have hEqZ : b.1 = z₀ := Fin.ext h0; rw [hEqZ, ← hv0] at htbEq
        have := congrArg Fin.val (v.injective htbEq); dsimp [z₀] at this; omega
      have hVal := congrArg Fin.val hEq; dsimp [fDummy] at hVal
      simp only [isTwoIndexCustomer_iff] at haNotC hbNotC; omega
    have hCard := Fintype.card_le_of_injective fDummy hfInj
    rwa [Fintype.card_coe, Fintype.card_fin] at hCard
  have hActLenLe : active.length ≤ I.maxTrips := by
    have h1 : active.length ≤ segs.length := List.Sublist.length_le List.filter_sublist
    have h2 : segs.length = W.count 0 + 1 := splitAtZero_length W
    omega
  let padded : List (List (Fin (n + 1))) :=
    active ++ List.replicate (I.maxTrips - active.length) []
  have hPadLen : padded.length = I.maxTrips := by simp [padded, hActLenLe]
  let trips : Fin I.maxTrips → List (Fin (n + 1)) := fun r ↦ padded[r.1]'(by omega)
  have hOfFnTrips : List.ofFn trips = padded :=
    List.ext_getElem (by simp [hPadLen]) fun i _ _ ↦ by simp [trips]
  have hGVL_eq : globalVisitList trips = W.filter (· ≠ 0) := by
    have hRepFlat :
        (List.replicate (I.maxTrips - active.length) ([] : List (Fin (n + 1)))).flatten = [] := by
      simp
    have hActFlat : ∀ L : List (List (Fin (n + 1))),
        (L.filter (· ≠ [])).flatten = L.flatten := by
      intro L; induction L with
      | nil => rfl
      | cons g gs ih =>
        by_cases hg : g = []
        · subst hg; simpa [List.filter_cons] using ih
        · have hDec : decide (g ≠ []) = true := decide_eq_true hg
          simp only [List.filter_cons, hDec, ↓reduceIte, List.flatten_cons, ih]
    rw [globalVisitList_def, hOfFnTrips]
    simp only [padded, List.flatten_append, hRepFlat, List.append_nil]
    exact (hActFlat segs).trans (splitAtZero_flatten W)
  have hWFilter : W.filter (· ≠ 0) =
      (mid.filter (fun u ↦ decide (IsTwoIndexCustomer u))).map
        (twoIndexOrigNode n I.maxTrips) := by
    dsimp only [W]; rw [List.filter_map]
    exact congrArg (List.map (twoIndexOrigNode n I.maxTrips) ∘ (mid.filter ·))
      (funext fun u ↦ decide_eq_decide.mpr (twoIndexOrigNode_ne_zero_iff u))
  let liftC : Fin (n + 1) → Fin (n + 1 + I.maxTrips) := fun c ↦ ⟨c.1, by omega⟩
  have hLiftMemMid : ∀ {c : Fin (n + 1)}, c ≠ 0 →
      liftC c ∈ mid ∧ mid.idxOf (liftC c) = (v.symm (liftC c)).1 - 1 := fun {c} hc0 ↦ by
    let idx := v.symm (liftC c)
    have hNe0 : idx ≠ z₀ := fun h0 ↦ by
      have hEq : liftC c = z₀ := by rw [← hv0, ← h0, Equiv.apply_symm_apply]
      have hV := congrArg Fin.val hEq; exact hc0 (Fin.ext hV)
    have hNeL : idx ≠ zL := fun hL ↦ by
      have hEq : liftC c = zL := by rw [← hvL, ← hL, Equiv.apply_symm_apply]
      have := congrArg Fin.val hEq; dsimp [liftC, zL] at this; omega
    have hIdxPos : 1 ≤ idx.1 := Fin.pos_iff_ne_zero.mpr hNe0
    have hIdxLt : idx.1 < n + I.maxTrips := by
      have : idx.1 ≠ n + I.maxTrips := fun h ↦ hNeL (Fin.ext h)
      omega
    have hLtMid : idx.1 - 1 < mid.length := by simp [mid]; omega
    have hElem : mid[idx.1 - 1]'hLtMid = liftC c := by
      simp only [mid, List.getElem_map, List.getElem_finRange]
      rw [← Equiv.apply_symm_apply v (liftC c)]
      congr 1; apply Fin.ext; dsimp [idx]; omega
    refine ⟨hElem ▸ List.getElem_mem hLtMid, ?_⟩
    have hGetIdx := nodup_idxOf_get hMidNodup hLtMid
    rwa [hElem] at hGetIdx
  have hLoads := splitAtZero_loads I.demand I.capacity hWF.2.1 cd mid (v z₀)
    (hCdBnd (v z₀)).1 (fun u _ ↦ ⟨(hCdBnd u).1, (hCdBnd u).2.2⟩)
    (fun k hk hkC ↦ by
      simp only [mid, List.length_map, List.length_finRange] at hk
      have hbEq : mid[k] = v ⟨k + 1, by omega⟩ := by simp [mid]
      let prevU := if _hk0 : k = 0 then v z₀ else mid[k - 1]'(by simp [mid]; omega)
      have hPrevEq : prevU = v ⟨k, by omega⟩ := by
        by_cases hk0 : k = 0
        · subst hk0; simp [prevU, z₀]
        · simp [prevU, hk0, mid, show k - 1 + 1 = k by omega]
      have hNe : prevU ≠ mid[k] := fun h ↦ by
        rw [hPrevEq, hbEq] at h
        have := congrArg Fin.val (v.injective h); dsimp at this; omega
      have hy1 : y prevU mid[k] = 1 := (hyIff prevU mid[k]).mpr (by simp [hPrevEq, hbEq])
      have hS := hCdStep prevU mid[k] hkC hNe
      rw [hy1, twoIndexDemand_apply] at hS; linarith)
  have hSegDem : ∀ g ∈ segs, tripDemand I.demand g ≤ I.capacity := fun g hg ↦ by
    rcases hS : segs with _ | ⟨g₀, gs⟩
    · exact (splitAtZero_ne_nil W hS).elim
    · rw [hS] at hg
      have hLoads' : (cd (v z₀) + tripDemand I.demand g₀ ≤ I.capacity ∨ g₀ = []) ∧
          (∀ x ∈ gs, tripDemand I.demand x ≤ I.capacity) := by
        dsimp only at hLoads; simpa [segs, W, hS] using hLoads
      rcases List.mem_cons.mp hg with rfl | hgs
      · rcases hLoads'.1 with hLe | rfl
        · linarith [(hCdBnd (v z₀)).1]
        · rw [tripDemand_nil]; exact hWF.2.1
      · exact hLoads'.2 g hgs
  refine ⟨trips, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r c hc hr0
    have hcGVL : c ∈ globalVisitList trips := mem_globalVisitList_iff.mpr ⟨r, hc⟩
    rw [hGVL_eq] at hcGVL
    exact (of_decide_eq_true (List.mem_filter.mp hcGVL).2) hr0
  · rw [hGVL_eq, hWFilter]
    exact (hMidNodup.filter _).map_on fun a ha b hb hEq ↦
      twoIndexOrigNode_inj_on_cust (of_decide_eq_true (List.mem_filter.mp ha).2)
        (of_decide_eq_true (List.mem_filter.mp hb).2) hEq
  · intro j hj0
    rw [hGVL_eq, hWFilter]
    have hjMem := (hLiftMemMid hj0).1
    have hjC : decide (IsTwoIndexCustomer (liftC j)) = true := by
      simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftC]
      exact ⟨Fin.pos_iff_ne_zero.mpr hj0, by omega⟩
    refine List.mem_map.mpr ⟨liftC j, List.mem_filter.mpr ⟨hjMem, hjC⟩, ?_⟩
    ext; simp [twoIndexOrigNode_apply, liftC, show j.1 ≤ n by omega]
  · intro r
    have hMemPad : trips r ∈ padded := List.getElem_mem (by omega)
    rcases List.mem_append.mp hMemPad with hAct | hRep
    · exact hSegDem _ (List.mem_filter.mp hAct).1
    · rw [(List.mem_replicate.mp hRep).2, tripDemand_nil]; exact hWF.2.1
  · intro r' r hlt hrNe
    by_cases hr'Lt : r'.1 < active.length
    · have hEq : trips r' = active[r'.1]'hr'Lt := by
        dsimp [trips, padded]; rw [List.getElem_append_left hr'Lt]
      rw [hEq]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hr'Lt)).2
    · exfalso
      have hrGe : active.length ≤ r.1 := by omega
      have hEq : trips r = [] := by
        dsimp [trips, padded]; rw [List.getElem_append_right hrGe]; simp
      exact hrNe hEq
  · intro e s heMem hsMem hes
    rw [hGVL_eq] at heMem hsMem
    have he0 : e ≠ 0 := of_decide_eq_true (List.mem_filter.mp heMem).2
    have hs0 : s ≠ 0 := of_decide_eq_true (List.mem_filter.mp hsMem).2
    have hPoLt : po (liftC e) < po (liftC s) := hPrec s (mem_customerFinset_iff.mpr hs0) e hes
    have hPoE : po (liftC e) = ((v.symm (liftC e)).1 : ℤ) + 1 := by
      have := hpoV (v.symm (liftC e)); rwa [Equiv.apply_symm_apply] at this
    have hPoS : po (liftC s) = ((v.symm (liftC s)).1 : ℤ) + 1 := by
      have := hpoV (v.symm (liftC s)); rwa [Equiv.apply_symm_apply] at this
    obtain ⟨heMid, heIdx⟩ := hLiftMemMid he0
    obtain ⟨hsMid, hsIdx⟩ := hLiftMemMid hs0
    have hePos : 1 ≤ (v.symm (liftC e)).1 := by
      by_contra h0
      have hEq0 : v.symm (liftC e) = z₀ := Fin.ext (by dsimp [z₀]; omega)
      have hEq : liftC e = z₀ := by rw [← hv0, ← hEq0, Equiv.apply_symm_apply]
      have hV := congrArg Fin.val hEq; exact he0 (Fin.ext hV)
    have hsPos : 1 ≤ (v.symm (liftC s)).1 := by
      by_contra h0
      have hEq0 : v.symm (liftC s) = z₀ := Fin.ext (by dsimp [z₀]; omega)
      have hEq : liftC s = z₀ := by rw [← hv0, ← hEq0, Equiv.apply_symm_apply]
      have hV := congrArg Fin.val hEq; exact hs0 (Fin.ext hV)
    have hMidLt : mid.idxOf (liftC e) < mid.idxOf (liftC s) := by omega
    have heC : decide (IsTwoIndexCustomer (liftC e)) = true := by
      simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftC]
      exact ⟨Fin.pos_iff_ne_zero.mpr he0, by omega⟩
    have hsC : decide (IsTwoIndexCustomer (liftC s)) = true := by
      simp only [decide_eq_true_eq, isTwoIndexCustomer_iff, liftC]
      exact ⟨Fin.pos_iff_ne_zero.mpr hs0, by omega⟩
    have heOrig : twoIndexOrigNode n I.maxTrips (liftC e) = e := by
      ext; simp [twoIndexOrigNode_apply, liftC, show e.1 ≤ n by omega]
    have hsOrig : twoIndexOrigNode n I.maxTrips (liftC s) = s := by
      ext; simp [twoIndexOrigNode_apply, liftC, show s.1 ≤ n by omega]
    rw [hGVL_eq, hWFilter, ← heOrig, ← hsOrig]
    exact (filter_map_idxOf_lt_iff
      (fun a b ha hb hEq ↦ twoIndexOrigNode_inj_on_cust
        (of_decide_eq_true ha) (of_decide_eq_true hb) hEq)
      hMidNodup heMid hsMid heC hsC).mpr hMidLt
  · rw [scheduleCost_apply]
    have hSumPad : ∑ r : Fin I.maxTrips, tripCost I.cost (trips r) =
        (padded.map (tripCost I.cost)).sum := by
      rw [← List.sum_ofFn, ← hOfFnTrips, List.map_ofFn]; rfl
    have hSumAct : (padded.map (tripCost I.cost)).sum = (active.map (tripCost I.cost)).sum := by
      simp [padded]
    have hSumSegs : ∀ L : List (List (Fin (n + 1))),
        ((L.filter (· ≠ [])).map (tripCost I.cost)).sum = (L.map (tripCost I.cost)).sum := by
      intro L; induction L with
      | nil => rfl
      | cons g gs ih =>
        by_cases hg : g = []
        · subst hg; simpa [List.filter_cons] using ih
        · have hDec : decide (g ≠ []) = true := decide_eq_true hg
          simp only [List.filter_cons, hDec, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    rw [hSumPad, hSumAct, show active = segs.filter (· ≠ []) from rfl, hSumSegs,
      splitAtZero_cost (hWF.2.2.2.2.1 0) W]
    let fPath : Fin ((n + I.maxTrips) + 1) → Fin (n + 1) :=
      fun k ↦ twoIndexOrigNode n I.maxTrips (v ⟨k.1, by omega⟩)
    have hWLen : W.length = n + I.maxTrips - 1 := by simp [W, mid]
    have hFramedEq : (0 :: (W ++ [0])) = List.ofFn fPath := by
      refine List.ext_getElem (by simp [hWLen]; omega) fun k hk1 hk2 ↦ ?_
      rw [getElem_framed 0 W k hk1, List.getElem_ofFn]
      by_cases hk0 : k = 0
      · subst hk0
        have h0Eq : (⟨0, by omega⟩ : Fin (n + 1 + I.maxTrips)) = z₀ := rfl
        simp only [↓reduceIte, fPath, h0Eq, hv0]
        ext; simp [twoIndexOrigNode_apply, z₀]
      · simp only [hk0, ↓reduceIte]
        by_cases hkW : k - 1 < W.length
        · simp only [hkW, ↓reduceDIte, W, mid, List.getElem_map, List.getElem_finRange, fPath]
          congr 2; ext; dsimp; omega
        · simp only [List.length_ofFn] at hk2
          have hkLast : k = n + I.maxTrips := by omega
          subst hkLast
          have hLEq : (⟨n + I.maxTrips, by omega⟩ : Fin (n + 1 + I.maxTrips)) = zL := rfl
          simp only [hkW, ↓reduceDIte, fPath, hLEq, hvL]
          rw [twoIndexOrigNode_apply, dite_eq_right_of_eq_false (eq_false (by dsimp [zL]; omega))]
    rw [hFramedEq, chainCost_ofFn_eq_sum I.cost fPath,
      twoIndexObj_eq_sum_steps I v fun i j ↦ by
        rcases hBin i j with hy0 | hy1
        · have hNot : ¬ ((v.symm i).1 + 1 = (v.symm j).1) := fun h ↦ by
            have := (hyIff i j).mpr h; linarith
          simp [hy0, hNot]
        · simp [hy1, (hyIff i j).mp hy1]]
    exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Optimal value `sInf {z | ∃ y po cd, IsTwoIndexFeasible I M y po cd ∧ twoIndexObj I y = z}`
of the repaired two-index dummy-depot MIP formulation. -/
noncomputable def optimalTwoIndexObj {n : ℕ} (I : RoutingInstance n) (M : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ y po cd, IsTwoIndexFeasible I M y po cd ∧ twoIndexObj I y = z}

theorem optimalTwoIndexObj_def {n : ℕ} (I : RoutingInstance n) (M : ℝ) :
    optimalTwoIndexObj I M =
      sInf {z : ℝ | ∃ y po cd, IsTwoIndexFeasible I M y po cd ∧ twoIndexObj I y = z} := rfl

@[simp, grind =]
theorem optimalTwoIndexObj_apply {n : ℕ} (I : RoutingInstance n) (M : ℝ) :
    optimalTwoIndexObj I M =
      sInf {z : ℝ | ∃ y po cd, IsTwoIndexFeasible I M y po cd ∧ twoIndexObj I y = z} := rfl

/-- Exact optimal-value equivalence between the repaired two-index dummy-depot MIP formulation and
the combinatorial multi-trip routing problem whenever `max (n + 1 + I.maxTrips : ℝ) I.capacity ≤ M`.
-/
theorem optimalTwoIndexObj_eq_optimalRoutingCost {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {M : ℝ}
    (hM : max (n + 1 + I.maxTrips : ℝ) I.capacity ≤ M) :
    optimalTwoIndexObj I M = optimalRoutingCost I := by
  rw [optimalTwoIndexObj_apply, optimalRoutingCost_apply]
  congr 1; ext z; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨_, _, _, hF, hC⟩ ↦ by
      obtain ⟨t, hT, hEq⟩ := hF.exists_isFeasibleSchedule hWF; exact ⟨t, hT, hEq.trans hC⟩,
    fun ⟨t, hT, hC⟩ ↦ by
      obtain ⟨y, po, cd, hF, hEq⟩ := hT.exists_isTwoIndexFeasible hWF hM
      exact ⟨y, po, cd, hF, hEq.trans hC⟩⟩

end Papers.arxiv_2106_01648
