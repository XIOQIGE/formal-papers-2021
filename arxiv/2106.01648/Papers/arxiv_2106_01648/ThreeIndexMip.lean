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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Index Mixed-Integer Programming Formulation for MTVRP-AND

This module formalizes the three-index Mixed-Integer Programming (MIP) formulation of the
Multi-Trip Capacitated Single Vehicle Routing Problem with AND-Type Precedence Constraints
(MTVRP-AND), proves infeasibility of the literal printed constraint system and of the partially
adjusted unconditional intra-trip precedence system on concrete planar Euclidean benchmarks, and
proves exact soundness, completeness, and optimal-value equivalence of the repaired three-index
MIP formulation with `IsFeasibleSchedule` and `optimalRoutingCost`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.threeIndexObj`: three-index arc-flow objective function.
- `Papers.arxiv_2106_01648.IsLiteralThreeIndexFeasible`,
  `Papers.arxiv_2106_01648.not_exists_isLiteralThreeIndexFeasible`, and
  `Papers.arxiv_2106_01648.not_exists_isLiteralThreeIndexFeasible_circleInstance`: literal
  printed three-index constraint system and its infeasibility when `1 ≤ n`.
- `Papers.arxiv_2106_01648.IsUncondPrecThreeIndexFeasible`,
  `Papers.arxiv_2106_01648.interTripSplitInstance`, and
  `Papers.arxiv_2106_01648.not_exists_isUncondPrecThreeIndexFeasible_interTripSplitInstance`:
  infeasibility of unconditional intra-trip precedence when capacity forces trip splitting.
- `Papers.arxiv_2106_01648.IsThreeIndexFeasible`,
  `Papers.arxiv_2106_01648.IsFeasibleSchedule.exists_isThreeIndexFeasible`,
  `Papers.arxiv_2106_01648.IsThreeIndexFeasible.exists_isFeasibleSchedule`,
  `Papers.arxiv_2106_01648.optimalThreeIndexObj`, and
  `Papers.arxiv_2106_01648.optimalThreeIndexObj_eq_optimalRoutingCost`: repaired three-index MIP
  formulation and exact equivalence with combinatorial multi-trip schedules.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`, Section 3.1
  (``).

## Formalization Notes

- Including `j = 0` in the arc-position linking inequality (`7-3index`) and omitting a Big-`M`
  co-membership guard in the intra-trip precedence inequality (`8-3index`) of Section 3.1 of
  `arXiv:2106.01648v1` are witnessed via `not_exists_isLiteralThreeIndexFeasible` and
  `not_exists_isUncondPrecThreeIndexFeasible_interTripSplitInstance`.
-/

@[expose] public section

namespace Papers.arxiv_2106_01648

open scoped List

/-! ### 1. Three-Index MIP Formulation (``) -/

/-- Objective function `∑ r, ∑ j, ∑ i ≠ j, c_{ij} x_{ijr}` of the three-index MIP formulation. -/
def threeIndexObj {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) : ℝ :=
  ∑ r : Fin I.maxTrips, ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j, I.cost i j * x i j r

theorem threeIndexObj_def {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) :
    threeIndexObj I x = ∑ r, ∑ j, ∑ i ∈ Finset.univ.erase j, I.cost i j * x i j r := rfl

@[simp, grind =]
theorem threeIndexObj_apply {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ) :
    threeIndexObj I x = ∑ r, ∑ j, ∑ i ∈ Finset.univ.erase j, I.cost i j * x i j r := rfl

/-- Literal printed constraint system of the three-index MIP formulation, including `j = 0` in the
arc-position linking inequality and imposing intra-trip precedence `s i r + 1 ≤ s j r`
unconditionally across all trips `r`. -/
def IsLiteralThreeIndexFeasible {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (s : Fin (n + 1) → Fin I.maxTrips → ℤ) (u : Fin I.maxTrips → ℝ) : Prop :=
  (∀ i r, x i i r = 0) ∧ (∀ i j r, x i j r = 0 ∨ x i j r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
    (∀ r, ∑ j ∈ customerFinset n, x 0 j r = u r) ∧
    (∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, x i j r = 1) ∧
    (∀ j ∈ customerFinset n, ∀ r, ∑ i, x i j r = ∑ i, x j i r) ∧
    (∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * x i j r ≤ I.capacity * u r) ∧
    (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
    (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
      ∑ i, x i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, x i e k) ∧
    (∀ i j : Fin (n + 1), i ≠ j → ∀ r, (s i r : ℝ) + 1 - M * (1 - x i j r) ≤ (s j r : ℝ)) ∧
    (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r, s i r + 1 ≤ s j r) ∧
    (∀ i r, 0 ≤ s i r ∧ (s i r : ℝ) ≤ ∑ a, ∑ b ∈ (customerFinset n).erase a, x a b r)

private lemma flow_balance_at_zero {n : ℕ} {y : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hFlowCust : ∀ j ∈ customerFinset n, ∑ i, y i j = ∑ i, y j i) :
    ∑ i, y i 0 = ∑ j, y 0 j := by
  have hTot : ∑ j : Fin (n + 1), ∑ i, y i j = ∑ i, ∑ j, y i j := Finset.sum_comm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at hTot
  conv_rhs at hTot => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  rw [← customerFinset_def] at hTot
  have hEq := Finset.sum_congr rfl fun x hx ↦ hFlowCust x hx
  linarith

private lemma binary_nonneg {v : ℝ} (hb : v = 0 ∨ v = 1) : 0 ≤ v := by
  rcases hb with rfl | rfl <;> norm_num

private lemma exists_eq_one_of_pos_sum {α : Type*} {s : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hpos : 0 < ∑ a ∈ s, f a) :
    ∃ a ∈ s, f a = 1 := by
  by_contra hno; push Not at hno
  linarith [Finset.sum_eq_zero fun a ha ↦ (hbin a ha).resolve_right (hno a ha)]

private lemma existsUnique_eq_one_of_sum_eq_one {α : Type*} [Fintype α]
    {f : α → ℝ} (hbin : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a, f a = 1) :
    ∃! a, f a = 1 := by
  classical
  obtain ⟨a, _, ha1⟩ := exists_eq_one_of_pos_sum (fun x _ ↦ hbin x) (by linarith)
  refine ⟨a, ha1, fun b hb1 ↦ ?_⟩
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({b, a} : Finset α))
    fun x _ _ ↦ binary_nonneg (hbin x)
  rw [Finset.sum_pair hne] at this; linarith

private lemma sum_weighted_customer_erase {n : ℕ} (w : Fin (n + 1) → ℝ)
    {y : Fin (n + 1) → Fin (n + 1) → ℝ} (hLoop : ∀ i, y i i = 0) :
    (∑ i : Fin (n + 1), ∑ j ∈ (customerFinset n).erase i, w j * y i j) =
      ∑ j ∈ customerFinset n, w j * ∑ i, y i j := by
  calc (∑ i : Fin (n + 1), ∑ j ∈ (customerFinset n).erase i, w j * y i j)
    _ = ∑ i : Fin (n + 1), ∑ j ∈ customerFinset n, if j = i then 0 else w j * y i j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show (customerFinset n).erase i = (customerFinset n).filter (· ≠ i) by
            ext j; simp [Finset.mem_erase, and_comm], Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
    _ = ∑ j ∈ customerFinset n, ∑ i, if j = i then 0 else w j * y i j := Finset.sum_comm
    _ = ∑ j ∈ customerFinset n, w j * ∑ i, y i j := Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hLoop j]
        · simp [hji]

/-- Whenever an instance has at least one customer (`1 ≤ n`), the literal printed three-index
constraint system is infeasible for every scalar `M : ℝ`, because including `j = 0` in the
arc-position inequality forces `s` to increase strictly around the closed tour serving `1`. -/
theorem not_exists_isLiteralThreeIndexFeasible {n : ℕ} (I : RoutingInstance n) (hn : 1 ≤ n)
    (M : ℝ) : ¬ ∃ x s u, IsLiteralThreeIndexFeasible I M x s u := by
  rintro ⟨x, s, u, hLoop, hBin, _, _, hVisit, hFlow, _, _, _, hLink, _, _⟩
  let c₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hc₁ : c₁ ∈ customerFinset n := mem_customerFinset_iff.mpr fun h ↦
    absurd (congrArg Fin.val h) (by simp [c₁])
  obtain ⟨⟨i₀, r⟩, _, hx1⟩ := exists_eq_one_of_pos_sum
    (s := (Finset.univ.erase c₁) ×ˢ (Finset.univ : Finset (Fin I.maxTrips)))
    (fun p _ ↦ hBin p.1 c₁ p.2) (by rw [Finset.sum_product, hVisit c₁ hc₁]; norm_num)
  let Active : Finset (Fin (n + 1)) := Finset.univ.filter fun v ↦ ∃ i, x i v r = 1
  have hNe : Active.Nonempty := ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hx1⟩⟩
  obtain ⟨v, hvAct, hsv⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hNe.image fun z ↦ s z r))
  obtain ⟨_, i_in, hxin⟩ := Finset.mem_filter.mp hvAct
  have hBal : ∑ i, x i v r = ∑ k, x v k r := by
    by_cases hv : v = 0
    · subst hv; exact flow_balance_at_zero fun j hj ↦ hFlow j hj r
    · exact hFlow v (mem_customerFinset_iff.mpr hv) r
  have := Finset.single_le_sum (fun i _ ↦ binary_nonneg (hBin i v r)) (Finset.mem_univ i_in)
  obtain ⟨w, _, hvw⟩ := exists_eq_one_of_pos_sum (fun k _ ↦ hBin v k r) (by linarith)
  have hvwNe : v ≠ w := fun hEq ↦ by subst hEq; linarith [hLoop v r]
  have hwAct : w ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvw⟩
  have hwLe : s w r ≤ s v r :=
    hsv ▸ Finset.le_max' _ (s w r) (Finset.mem_image_of_mem (fun z ↦ s z r) hwAct)
  have hStep := hLink v w hvwNe r; rw [hvw] at hStep
  have hLt : s v r + 1 ≤ s w r := by exact_mod_cast (by linarith : (s v r : ℝ) + 1 ≤ (s w r : ℝ))
  omega

/-- On `circleInstance`, the literal printed three-index formulation is infeasible for any `M`. -/
theorem not_exists_isLiteralThreeIndexFeasible_circleInstance (M : ℝ) :
    ¬ ∃ x s u, IsLiteralThreeIndexFeasible circleInstance M x s u :=
  not_exists_isLiteralThreeIndexFeasible circleInstance (by decide) M

/-- Partially adjusted three-index constraint system that restricts the arc-position linking
inequality to customer destinations `j ∈ customerFinset n` (`j ≠ 0`) while retaining the printed
unconditional intra-trip precedence `s i r + 1 ≤ s j r` across all trips `r`. -/
def IsUncondPrecThreeIndexFeasible {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (s : Fin (n + 1) → Fin I.maxTrips → ℤ) (u : Fin I.maxTrips → ℝ) : Prop :=
  (∀ i r, x i i r = 0) ∧ (∀ i j r, x i j r = 0 ∨ x i j r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
    (∀ r, ∑ j ∈ customerFinset n, x 0 j r = u r) ∧
    (∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, x i j r = 1) ∧
    (∀ j ∈ customerFinset n, ∀ r, ∑ i, x i j r = ∑ i, x j i r) ∧
    (∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * x i j r ≤ I.capacity * u r) ∧
    (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
    (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
      ∑ i, x i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, x i e k) ∧
    (∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, i ≠ j → ∀ r,
      (s i r : ℝ) + 1 - M * (1 - x i j r) ≤ (s j r : ℝ)) ∧
    (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r, s i r + 1 ≤ s j r) ∧
    (∀ i r, 0 ≤ s i r ∧ (s i r : ℝ) ≤ ∑ a, ∑ b ∈ (customerFinset n).erase a, x a b r)

/-- Planar coordinates `(0, 0)`, `(30, 0)`, `(0, 40)` in `[0, 100]^2` for
`interTripSplitInstance`. -/
noncomputable def interTripSplitPts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![euclideanPoint 0 0, euclideanPoint 30 0, euclideanPoint 0 40]

/-- Strictly upper-triangular precedence matrix on `Fin 3` specifying `1 ∈ AND_2`. -/
def interTripSplitPM : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0

/-- Two-customer planar Euclidean metric routing instance (`maxTrips = 2`, `capacity = 100`,
demands `![0, 60, 60]`, `1 ∈ AND_2`) forcing customers `1` and `2` into distinct trips. -/
noncomputable def interTripSplitInstance : RoutingInstance 2 where
  maxTrips := 2
  capacity := 100
  demand := ![0, 60, 60]
  cost := euclideanCost interTripSplitPts
  andPred := andPredOfPM interTripSplitPM

/-- `interTripSplitInstance` is a metric routing instance and admits the feasible two-trip schedule
`![[1], [2]]`. -/
theorem isMetricInstance_and_feasible_interTripSplitInstance :
    IsMetricInstance interTripSplitInstance ∧
      IsFeasibleSchedule interTripSplitInstance ![[1], [2]] := by
  have hPM : IsUpperTriangularPM interTripSplitPM := by
    refine ⟨fun i j ↦ by simp only [interTripSplitPM, Matrix.of_apply]; split_ifs <;> simp,
      fun j ↦ by simp [interTripSplitPM], fun i j hij ↦ ?_⟩
    simp only [interTripSplitPM, Matrix.of_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩; exact absurd hij (by decide)
  refine ⟨⟨⟨by decide, by dsimp [interTripSplitInstance]; norm_num,
      by simp [interTripSplitInstance],
      fun i hi ↦ by fin_cases i <;> simp_all [interTripSplitInstance],
      fun i ↦ euclideanCost_self interTripSplitPts i,
      fun i j ↦ euclideanCost_nonneg interTripSplitPts i j, hPM.isAcyclicAndPred⟩,
    fun i j ↦ euclideanCost_symm interTripSplitPts i j,
    fun i j k ↦ euclideanCost_triangle interTripSplitPts i j k⟩, ?_⟩
  refine ⟨fun r v hv ↦ by fin_cases r <;> revert v hv <;> decide, by decide,
    fun j hj ↦ by fin_cases j <;> simp_all [globalVisitList_def, interTripSplitInstance],
    fun r ↦ by fin_cases r <;> simp [interTripSplitInstance] <;> norm_num,
    fun r' _ _ _ ↦ by fin_cases r' <;> decide, ?_⟩
  intro e s _ _ hes
  have hes' : interTripSplitPM e s = 1 := by
    simpa [interTripSplitInstance, mem_andPredOfPM_iff] using hes
  have hEq : e = 1 ∧ s = 2 := by by_contra hnot; simp [interTripSplitPM, hnot] at hes'
  rcases hEq with ⟨rfl, rfl⟩
  change (_ : List (Fin 3)).idxOf 1 < (_ : List (Fin 3)).idxOf 2; decide

/-- Even after excluding `j = 0` from the arc-position linking constraint, keeping the printed
unconditional intra-trip precedence `s i r + 1 ≤ s j r` leaves `interTripSplitInstance` infeasible
for every `M : ℝ`. -/
theorem not_exists_isUncondPrecThreeIndexFeasible_interTripSplitInstance (M : ℝ) :
    ¬ ∃ x s u, IsUncondPrecThreeIndexFeasible interTripSplitInstance M x s u := by
  rintro ⟨x, s, u, hLoop, hBin, huBin, _, hVisit, hFlow, hCap, _, _, hLink, hPrec, hBnd⟩
  have hc1 : (1 : Fin 3) ∈ customerFinset 2 := by decide
  have hc2 : (2 : Fin 3) ∈ customerFinset 2 := by decide
  have h12 : (1 : Fin 3) ∈ interTripSplitInstance.andPred 2 := by
    simp [interTripSplitInstance, mem_andPredOfPM_iff, interTripSplitPM]
  obtain ⟨⟨i₁, r₁⟩, hi₁Mem, hxi₁⟩ := exists_eq_one_of_pos_sum
    (s := (Finset.univ.erase (1 : Fin 3)) ×ˢ
      (Finset.univ : Finset (Fin interTripSplitInstance.maxTrips)))
    (fun p _ ↦ hBin p.1 1 p.2) (by rw [Finset.sum_product, hVisit 1 hc1]; norm_num)
  have hi₁Ne : i₁ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp hi₁Mem).1).1
  have hIn1Le : ∑ a ∈ Finset.univ.erase (1 : Fin 3), x a 1 r₁ ≤ 1 := by
    have hle := Finset.sum_le_sum (s := Finset.univ.erase (1 : Fin 3)) fun a _ ↦
      Finset.single_le_sum (fun r _ ↦ binary_nonneg (hBin a 1 r)) (Finset.mem_univ r₁)
    have hV1 := hVisit 1 hc1; linarith
  have hIn1Ge : 1 ≤ ∑ a ∈ Finset.univ.erase (1 : Fin 3), x a 1 r₁ := by
    have := Finset.single_le_sum (fun a _ ↦ binary_nonneg (hBin a 1 r₁))
      (Finset.mem_erase.mpr ⟨hi₁Ne, Finset.mem_univ i₁⟩); linarith
  have hIn1Eq : ∑ a ∈ Finset.univ.erase (1 : Fin 3), x a 1 r₁ = 1 := le_antisymm hIn1Le hIn1Ge
  have hNo2 : ∀ a ∈ Finset.univ.erase (2 : Fin 3), x a 2 r₁ = 0 := fun a ha ↦ by
    rcases hBin a 2 r₁ with h0 | h1
    · exact h0
    · exfalso
      have := Finset.single_le_sum (fun b _ ↦ binary_nonneg (hBin b 2 r₁)) ha
      have hDemEq : ∑ i : Fin 3, ∑ j ∈ (customerFinset 2).erase i,
          interTripSplitInstance.demand j * x i j r₁ =
          60 * (∑ b ∈ Finset.univ.erase (1 : Fin 3), x b 1 r₁) +
            60 * (∑ b ∈ Finset.univ.erase (2 : Fin 3), x b 2 r₁) := by
        simp [customerFinset_def, Fin.sum_univ_three, interTripSplitInstance]; ring
      have hCapR := hCap r₁
      have huLe : u r₁ ≤ 1 := by rcases huBin r₁ with h | h <;> linarith
      rw [hDemEq, hIn1Eq, show interTripSplitInstance.capacity = 100 from rfl] at hCapR; linarith
  have hIn2Eq : ∑ a ∈ Finset.univ.erase (2 : Fin 3), x a 2 r₁ = 0 := Finset.sum_eq_zero hNo2
  have hx21 : x 2 1 r₁ = 0 := by
    have hFl2 := hFlow 2 hc2 r₁
    have hIn2Full : ∑ i : Fin 3, x i 2 r₁ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (2 : Fin 3)), hLoop 2 r₁, hIn2Eq, add_zero]
    have := Finset.single_le_sum (fun i _ ↦ binary_nonneg (hBin 2 i r₁)) (Finset.mem_univ 1)
    linarith [binary_nonneg (hBin 2 1 r₁)]
  have hx01 : x 0 1 r₁ = 1 := by
    have : i₁ = 0 := by fin_cases i₁ <;> simp_all
    subst this; exact hxi₁
  have hs1Real := hLink 0 1 hc1 (by decide) r₁; rw [hx01] at hs1Real
  have hs1 : 1 ≤ s 1 r₁ := by
    have : s 0 r₁ + 1 ≤ s 1 r₁ := by exact_mod_cast (by linarith : (s 0 r₁ : ℝ) + 1 ≤ (s 1 r₁ : ℝ))
    have := (hBnd 0 r₁).1; omega
  have hs2Ge : 2 ≤ s 2 r₁ := by have := hPrec 2 hc2 1 h12 r₁; omega
  have hBnd2 := (hBnd 2 r₁).2
  have hTripCnt : ∑ a : Fin 3, ∑ b ∈ (customerFinset 2).erase a, x a b r₁ =
      (∑ a ∈ Finset.univ.erase (1 : Fin 3), x a 1 r₁) +
        (∑ a ∈ Finset.univ.erase (2 : Fin 3), x a 2 r₁) := by
    simp [customerFinset_def, Fin.sum_univ_three]; ring
  rw [hTripCnt, hIn1Eq, hIn2Eq] at hBnd2
  have hs2Le : s 2 r₁ ≤ 1 := by exact_mod_cast (by linarith : (s 2 r₁ : ℝ) ≤ 1)
  omega

/-- Repaired three-index MIP feasibility predicate: restricts the arc-position linking inequality
to customer destinations `j ∈ customerFinset n` and guards intra-trip AND-precedence by the
Big-`M` term `M * (2 - inDeg_r(i) - inDeg_r(j))`. -/
def IsThreeIndexFeasible {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (s : Fin (n + 1) → Fin I.maxTrips → ℤ) (u : Fin I.maxTrips → ℝ) : Prop :=
  (∀ i r, x i i r = 0) ∧ (∀ i j r, x i j r = 0 ∨ x i j r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
    (∀ r, ∑ j ∈ customerFinset n, x 0 j r = u r) ∧
    (∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, x i j r = 1) ∧
    (∀ j ∈ customerFinset n, ∀ r, ∑ i, x i j r = ∑ i, x j i r) ∧
    (∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * x i j r ≤ I.capacity * u r) ∧
    (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
    (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
      ∑ i, x i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, x i e k) ∧
    (∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, i ≠ j → ∀ r,
      (s i r : ℝ) + 1 - M * (1 - x i j r) ≤ (s j r : ℝ)) ∧
    (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r,
      (s i r : ℝ) + 1 - M * (2 - (∑ a ∈ Finset.univ.erase i, x a i r) -
        (∑ a ∈ Finset.univ.erase j, x a j r)) ≤ (s j r : ℝ)) ∧
    (∀ i r, 0 ≤ s i r ∧ (s i r : ℝ) ≤ ∑ a, ∑ b ∈ (customerFinset n).erase a, x a b r)

theorem isThreeIndexFeasible_def {n : ℕ} (I : RoutingInstance n) (M : ℝ)
    (x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (s : Fin (n + 1) → Fin I.maxTrips → ℤ) (u : Fin I.maxTrips → ℝ) :
    IsThreeIndexFeasible I M x s u = ((∀ i r, x i i r = 0) ∧
      (∀ i j r, x i j r = 0 ∨ x i j r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
      (∀ r, ∑ j ∈ customerFinset n, x 0 j r = u r) ∧
      (∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, x i j r = 1) ∧
      (∀ j ∈ customerFinset n, ∀ r, ∑ i, x i j r = ∑ i, x j i r) ∧
      (∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * x i j r ≤ I.capacity * u r) ∧
      (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
      (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
        ∑ i, x i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, x i e k) ∧
      (∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, i ≠ j → ∀ r,
        (s i r : ℝ) + 1 - M * (1 - x i j r) ≤ (s j r : ℝ)) ∧
      (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r, (s i r : ℝ) + 1 -
        M * (2 - (∑ a ∈ Finset.univ.erase i, x a i r) -
          (∑ a ∈ Finset.univ.erase j, x a j r)) ≤ (s j r : ℝ)) ∧
      (∀ i r, 0 ≤ s i r ∧ (s i r : ℝ) ≤ ∑ a, ∑ b ∈ (customerFinset n).erase a, x a b r)) := rfl

@[simp, grind =]
theorem isThreeIndexFeasible_iff {n : ℕ} {I : RoutingInstance n} {M : ℝ}
    {x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {s : Fin (n + 1) → Fin I.maxTrips → ℤ} {u : Fin I.maxTrips → ℝ} :
    IsThreeIndexFeasible I M x s u ↔ (∀ i r, x i i r = 0) ∧
      (∀ i j r, x i j r = 0 ∨ x i j r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
      (∀ r, ∑ j ∈ customerFinset n, x 0 j r = u r) ∧
      (∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, x i j r = 1) ∧
      (∀ j ∈ customerFinset n, ∀ r, ∑ i, x i j r = ∑ i, x j i r) ∧
      (∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * x i j r ≤ I.capacity * u r) ∧
      (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
      (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
        ∑ i, x i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, x i e k) ∧
      (∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, i ≠ j → ∀ r,
        (s i r : ℝ) + 1 - M * (1 - x i j r) ≤ (s j r : ℝ)) ∧
      (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r, (s i r : ℝ) + 1 -
        M * (2 - (∑ a ∈ Finset.univ.erase i, x a i r) -
          (∑ a ∈ Finset.univ.erase j, x a j r)) ≤ (s j r : ℝ)) ∧
      (∀ i r, 0 ≤ s i r ∧ (s i r : ℝ) ≤ ∑ a, ∑ b ∈ (customerFinset n).erase a, x a b r) := Iff.rfl

/-! #### Shared Schedule-to-Arc-Flow and Arc-Flow-to-Schedule Lemmas -/

private lemma chainCost_append_cons' {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ (L₁ : List (Fin (n + 1))) (hL₁ : L₁ ≠ []) (x : Fin (n + 1)) (L₂ : List (Fin (n + 1))),
      chainCost c (L₁ ++ x :: L₂) =
        chainCost c L₁ + c (L₁.getLast hL₁) x + chainCost c (x :: L₂)
  | [], hL₁, _, _ => (hL₁ rfl).elim
  | [_], _, _, _ => by simp
  | _ :: b :: rest, _, x, L₂ => by
    have hne := List.cons_ne_nil b rest
    have ih := chainCost_append_cons' c (b :: rest) hne x L₂
    simp only [List.cons_append, chainCost_cons_cons, List.getLast_cons hne] at ih ⊢; linarith

private lemma tripCost_eq_chainCost_framed' {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {route : List (Fin (n + 1))} (hNe : route ≠ []) :
    tripCost c route = chainCost c (0 :: route ++ [0]) := by
  cases route with
  | nil => exact (hNe rfl).elim
  | cons v vs =>
    have happ := chainCost_append_cons' c (v :: vs) (List.cons_ne_nil v vs) 0 []
    change tripCost c (v :: vs) = chainCost c (0 :: v :: (vs ++ [0]))
    change chainCost c (v :: (vs ++ [0])) = _ at happ
    rw [chainCost_cons_cons, happ, chainCost_singleton, tripCost_def]; ring

private def tourNext {n : ℕ} (L : List (Fin (n + 1))) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : (0 :: L).idxOf i + 1 < (0 :: L).length then (0 :: L)[(0 :: L).idxOf i + 1] else 0

private abbrev isTourArc {n : ℕ} (L : List (Fin (n + 1))) (i j : Fin (n + 1)) : Prop :=
  L ≠ [] ∧ i ∈ 0 :: L ∧ j = tourNext L i

private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) : xs.idxOf xs[k] = k := by
  have hLt := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  have hInj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (@hInj ⟨_, hLt⟩ ⟨k, hk⟩ (List.getElem_idxOf hLt))

private lemma isTourArc_idxOf_succ {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : 0 ∉ L) (hNodup : L.Nodup) {i j : Fin (n + 1)} (hj0 : j ≠ 0)
    (hArc : isTourArc L i j) :
    i ∈ 0 :: L ∧ j ∈ 0 :: L ∧ (0 :: L).idxOf j = (0 :: L).idxOf i + 1 := by
  rcases hArc with ⟨_, hiF, rfl⟩; have hndF := List.nodup_cons.mpr ⟨h0, hNodup⟩
  dsimp only [tourNext] at hj0 ⊢; split_ifs at hj0 ⊢ with hk1
  · exact ⟨hiF, List.getElem_mem hk1, nodup_idxOf_getElem hndF hk1⟩
  · exact (hj0 rfl).elim

private lemma isTourArc_loopless {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : 0 ∉ L) (hNodup : L.Nodup) (i : Fin (n + 1)) : ¬ isTourArc L i i := by
  intro hArc; by_cases hi0 : i = 0
  · subst hi0; rcases hArc with ⟨hNil, _, hEq⟩; cases L with
    | nil => exact hNil rfl
    | cons v vs =>
      simp only [tourNext, List.idxOf_cons_self, zero_add, List.length_cons,
        Nat.lt_add_left_iff_pos, Nat.succ_pos', ↓reduceDIte, List.getElem_cons_succ,
        List.getElem_cons_zero] at hEq
      exact h0 (hEq ▸ List.mem_cons_self)
  · obtain ⟨_, _, hIdx⟩ := isTourArc_idxOf_succ h0 hNodup hi0 hArc; omega

private lemma isTourArc_outDeg {n : ℕ} (L : List (Fin (n + 1))) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), if isTourArc L i j then (1 : ℝ) else 0) =
      if L ≠ [] ∧ (i = 0 ∨ i ∈ L) then 1 else 0 := by
  by_cases h : L ≠ [] ∧ i ∈ 0 :: L
  · rcases h with ⟨hNil, hiF⟩
    simp only [isTourArc, ne_eq, hNil, not_false_eq_true, hiF, List.mem_cons.mp hiF,
      and_self, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · have hNot : ¬ (L ≠ [] ∧ (i = 0 ∨ i ∈ L)) := by rwa [← List.mem_cons]
    simp only [hNot, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun ⟨hNil, hiF, _⟩ ↦ (h ⟨hNil, hiF⟩).elim

private lemma isTourArc_inDeg {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : 0 ∉ L) (hNodup : L.Nodup) (j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if isTourArc L i j then (1 : ℝ) else 0) =
      if L ≠ [] ∧ (j = 0 ∨ j ∈ L) then 1 else 0 := by
  by_cases hNil : L = []
  · simp [isTourArc, hNil]
  · have hndF := List.nodup_cons.mpr ⟨h0, hNodup⟩
    by_cases hjF : j ∈ 0 :: L
    · simp only [ne_eq, hNil, not_false_eq_true, List.mem_cons.mp hjF, and_self, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0
        let i₀ : Fin (n + 1) := (0 :: L)[L.length]'(by simp)
        have hIff : ∀ i, isTourArc L i 0 ↔ i = i₀ := fun i ↦ by
          refine ⟨fun ⟨_, hiF, hEq⟩ ↦ ?_, ?_⟩
          · have hiLt := List.idxOf_lt_length_of_mem hiF
            dsimp only [tourNext] at hEq; split_ifs at hEq with hk1
            · have hEqIdx := nodup_idxOf_getElem hndF hk1
              rw [← hEq, List.idxOf_cons_self] at hEqIdx; omega
            · have hkEq : (0 :: L).idxOf i = L.length := by simp at hiLt hk1; omega
              rw [← List.getElem_idxOf hiLt]; simp [i₀, hkEq]
          · rintro rfl
            have hkEq : (0 :: L).idxOf i₀ = L.length := nodup_idxOf_getElem hndF (by simp)
            exact ⟨hNil, List.getElem_mem (by simp), by simp [tourNext, hkEq]⟩
        simp_rw [hIff]; simp
      · have hjIdxLt := List.idxOf_lt_length_of_mem hjF
        have hjIdxPos : 0 < (0 :: L).idxOf j := by
          rw [List.idxOf_cons_ne _ (Ne.symm hj0)]; omega
        let i₀ : Fin (n + 1) := (0 :: L)[(0 :: L).idxOf j - 1]'(by omega)
        have hIff : ∀ i, isTourArc L i j ↔ i = i₀ := fun i ↦ by
          refine ⟨fun hArc ↦ ?_, ?_⟩
          · obtain ⟨hiF, _, hIdx⟩ := isTourArc_idxOf_succ h0 hNodup hj0 hArc
            rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hiF)]; simp [i₀, hIdx]
          · rintro rfl
            have hkEq : (0 :: L).idxOf i₀ = (0 :: L).idxOf j - 1 :=
              nodup_idxOf_getElem hndF (by omega)
            have hk1 : (0 :: L).idxOf i₀ + 1 < (0 :: L).length := by omega
            refine ⟨hNil, List.getElem_mem (by omega), ?_⟩
            simp only [tourNext, hk1, ↓reduceDIte]
            simp [show (0 :: L).idxOf i₀ + 1 = (0 :: L).idxOf j by omega,
              List.getElem_idxOf hjIdxLt]
        simp_rw [hIff]; simp
    · have hjNotOr : ¬ (j = 0 ∨ j ∈ L) := by rwa [← List.mem_cons]
      simp only [ne_eq, hNil, not_false_eq_true, hjNotOr, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hArc ↦ ?_
      exact (hjF (isTourArc_idxOf_succ h0 hNodup (fun h ↦ hjNotOr (Or.inl h)) hArc).2.1).elim

private lemma chainCost_sum_nodup {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (z : Fin (n + 1)) :
    ∀ {W : List (Fin (n + 1))}, W ≠ [] → W.Nodup →
      (∑ x ∈ W.toFinset,
        c x (if h : W.idxOf x + 1 < W.length then W[W.idxOf x + 1] else z)) =
        chainCost c (W ++ [z])
  | [], hNe, _ => (hNe rfl).elim
  | [_], _, _ => by simp
  | a :: b :: rest, _, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨haNot, hnd'⟩
    have haNotFin : a ∉ (b :: rest).toFinset := by simpa using haNot
    rw [List.toFinset_cons, Finset.sum_insert haNotFin]
    have haTerm : (if h : (a :: b :: rest).idxOf a + 1 < (a :: b :: rest).length then
        (a :: b :: rest)[(a :: b :: rest).idxOf a + 1] else z) = b := by simp
    have hRest : (∑ x ∈ (b :: rest).toFinset,
        c x (if h : (a :: b :: rest).idxOf x + 1 < (a :: b :: rest).length then
          (a :: b :: rest)[(a :: b :: rest).idxOf x + 1] else z)) =
        ∑ x ∈ (b :: rest).toFinset,
          c x (if h : (b :: rest).idxOf x + 1 < (b :: rest).length then
            (b :: rest)[(b :: rest).idxOf x + 1] else z) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxa : x ≠ a := fun hEq ↦ haNotFin (hEq ▸ hx)
        simp [List.idxOf_cons_ne _ hxa.symm]
    rw [haTerm, hRest, chainCost_sum_nodup c z (List.cons_ne_nil b rest) hnd']; rfl

private lemma isTourArc_cost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {L : List (Fin (n + 1))} (h0 : 0 ∉ L) (hNodup : L.Nodup) :
    (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
      c i j * (if isTourArc L i j then 1 else 0)) = tripCost c L := by
  have hSwap : (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
      c i j * (if isTourArc L i j then 1 else 0)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if isTourArc L i j then c i j else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp [isTourArc_loopless h0 hNodup j, mul_ite, mul_one, mul_zero]
  rw [hSwap]
  by_cases hNil : L = []
  · simp [isTourArc, hNil]
  · have hndF := List.nodup_cons.mpr ⟨h0, hNodup⟩
    have hInner : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1), if isTourArc L i j then c i j else 0) =
          if i ∈ (0 :: L).toFinset then c i (tourNext L i) else 0 := fun i ↦ by
      by_cases hiF : i ∈ 0 :: L
      · simp only [isTourArc, ne_eq, hNil, not_false_eq_true, hiF, true_and,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.mem_toFinset]
      · simp only [isTourArc, hiF, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
          List.mem_toFinset]
    simp_rw [hInner]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ (0 :: L).toFinset) =
      (0 :: L).toFinset by ext; simp]
    dsimp only [tourNext]
    rw [chainCost_sum_nodup c 0 (List.cons_ne_nil 0 L) hndF, ← tripCost_eq_chainCost_framed' c hNil]

private lemma schedule_trip_length_le_n {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : 0 ∉ L) (hNodup : L.Nodup) : L.length ≤ n := by
  have hSub : L.toFinset ⊆ customerFinset n := fun x hx ↦
    mem_customerFinset_iff.mpr fun hx0 ↦ h0 (hx0 ▸ List.mem_toFinset.mp hx)
  have hCard := Finset.card_le_card hSub
  rwa [List.card_toFinset, List.dedup_eq_self.mpr hNodup, card_customerFinset] at hCard

private lemma schedule_trip_length_lt_n_of_notMem {n : ℕ} {L : List (Fin (n + 1))}
    (h0 : 0 ∉ L) (hNodup : L.Nodup) {j : Fin (n + 1)}
    (hj : j ∈ customerFinset n) (hjNot : j ∉ L) : L.length + 1 ≤ n := by
  have hSub : L.toFinset ⊆ (customerFinset n).erase j := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxj ↦ hjNot (hxj ▸ List.mem_toFinset.mp hx),
      mem_customerFinset_iff.mpr fun hx0 ↦ h0 (hx0 ▸ List.mem_toFinset.mp hx)⟩
  have hCard := Finset.card_le_card hSub
  rw [List.card_toFinset, List.dedup_eq_self.mpr hNodup, Finset.card_erase_of_mem hj,
    card_customerFinset] at hCard
  have := mem_customerFinset_iff.mp hj; omega

private lemma unique_trip_of_feasible {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))} (hFeas : IsFeasibleSchedule I trips)
    {j : Fin (n + 1)} (hj : j ∈ customerFinset n) :
    ∃! r : Fin I.maxTrips, j ∈ trips r := by
  obtain ⟨r, hr⟩ := mem_globalVisitList_iff.mp (hFeas.2.2.1 j (mem_customerFinset_iff.mp hj))
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  have hNodup := (List.nodup_flatten.mp hFeas.2.1).2
  rcases lt_trichotomy r' r with hlt | hEq | hgt
  · have hP := List.pairwise_iff_getElem.mp hNodup r'.1 r.1 (by simp) (by simp) hlt
    exact List.disjoint_left.mp (by simpa using hP) hr' hr
  · exact hne hEq
  · have hP := List.pairwise_iff_getElem.mp hNodup r.1 r'.1 (by simp) (by simp) hgt
    exact List.disjoint_left.mp (by simpa using hP) hr hr'

private def schedU {n p : ℕ} (trips : Fin p → List (Fin (n + 1))) (r : Fin p) : ℝ :=
  if trips r = [] then 0 else 1

private def schedAssign {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (i : Fin (n + 1)) (r : Fin p) : ℝ :=
  if trips r ≠ [] ∧ (i = 0 ∨ i ∈ trips r) then 1 else 0

private def schedArc {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (i j : Fin (n + 1)) (r : Fin p) : ℝ :=
  if isTourArc (trips r) i j then 1 else 0

private def schedPos {n p : ℕ} (offset : ℤ) (trips : Fin p → List (Fin (n + 1)))
    (i : Fin (n + 1)) (r : Fin p) : ℤ :=
  if trips r = [] then 0 else
    if i ∈ 0 :: trips r then ((0 :: trips r).idxOf i : ℤ) + offset else 0

private lemma schedule_arc_props {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hFeas : IsFeasibleSchedule I trips) :
    (∀ i r, schedArc trips i i r = 0) ∧
      (∀ j r, ∑ i ∈ Finset.univ.erase j, schedArc trips i j r = schedAssign trips j r) ∧
      (∀ i r, ∑ j ∈ Finset.univ.erase i, schedArc trips i j r = schedAssign trips i r) ∧
      (∀ r, schedAssign trips 0 r = schedU trips r) ∧
      (∀ j ∈ customerFinset n, ∀ r, schedAssign trips j r = if j ∈ trips r then 1 else 0) ∧
      (∀ j ∈ customerFinset n, ∑ r, schedAssign trips j r = 1) ∧
      (∀ r, ∑ j ∈ customerFinset n, I.demand j * schedAssign trips j r ≤
        I.capacity * schedU trips r) ∧
      (∀ r' r : Fin I.maxTrips, r' < r → schedU trips r ≤ schedU trips r') ∧
      (∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
        schedAssign trips b r ≤ ∑ k : Fin I.maxTrips with k ≤ r, schedAssign trips e k) ∧
      (∀ r, ∑ j ∈ customerFinset n, schedAssign trips j r = ((trips r).length : ℝ)) ∧
      threeIndexObj I (schedArc trips) = scheduleCost I.cost trips := by
  have h0Not : ∀ r, (0 : Fin (n + 1)) ∉ trips r := fun r h0 ↦ hFeas.1 r 0 h0 rfl
  have hNodup : ∀ r, (trips r).Nodup := fun r ↦ hFeas.nodup_trip r
  have hLoop : ∀ i r, schedArc trips i i r = 0 := fun i r ↦
    ite_eq_right_iff.mpr fun h ↦ (isTourArc_loopless (h0Not r) (hNodup r) i h).elim
  have hIn : ∀ j r, ∑ i ∈ Finset.univ.erase j, schedArc trips i j r = schedAssign trips j r :=
    fun j r ↦ by
      have hAdd := Finset.add_sum_erase Finset.univ
        (fun i ↦ schedArc trips i j r) (Finset.mem_univ j)
      rw [hLoop j r, zero_add] at hAdd; rw [hAdd]; exact isTourArc_inDeg (h0Not r) (hNodup r) j
  have hOut : ∀ i r, ∑ j ∈ Finset.univ.erase i, schedArc trips i j r = schedAssign trips i r :=
    fun i r ↦ by
      have hAdd := Finset.add_sum_erase Finset.univ
        (fun j ↦ schedArc trips i j r) (Finset.mem_univ i)
      rw [hLoop i r, zero_add] at hAdd; rw [hAdd]; exact isTourArc_outDeg (trips r) i
  have hxCust : ∀ j ∈ customerFinset n, ∀ r,
      schedAssign trips j r = if j ∈ trips r then 1 else 0 := fun j hj r ↦ by
    simp only [schedAssign, mem_customerFinset_iff.mp hj, false_or]
    by_cases hm : j ∈ trips r
    · simp [hm, List.ne_nil_of_mem hm]
    · simp [hm]
  have hxSum1 : ∀ j ∈ customerFinset n, ∑ r, schedAssign trips j r = 1 := fun j hj ↦ by
    obtain ⟨r₀, hr₀, hUniq⟩ := unique_trip_of_feasible hFeas hj
    have hC : ∀ r, schedAssign trips j r = if r = r₀ then 1 else 0 := fun r ↦ by
      rw [hxCust j hj r]; by_cases hrr : r = r₀
      · subst hrr; simp [hr₀]
      · simp [show j ∉ trips r from fun h ↦ hrr (hUniq r h), hrr]
    simp [hC]
  have hCustSub : ∀ r, (trips r).toFinset ⊆ customerFinset n := fun r v hv ↦
    mem_customerFinset_iff.mpr (hFeas.1 r v (List.mem_toFinset.mp hv))
  refine ⟨hLoop, hIn, hOut, fun r ↦ by simp [schedAssign, schedU], hxCust, hxSum1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r; by_cases hNil : trips r = []
    · simp [schedAssign, schedU, hNil]
    · rw [show schedU trips r = 1 by simp [schedU, hNil], mul_one, ← Finset.sum_subset (hCustSub r)]
      · rw [show (∑ x ∈ (trips r).toFinset, I.demand x * schedAssign trips x r) =
            tripDemand I.demand (trips r) by
          rw [tripDemand_def, ← List.sum_toFinset _ (hNodup r)]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [hxCust j (hCustSub r hj) r]; simp [List.mem_toFinset.mp hj]]
        exact hFeas.2.2.2.1 r
      · intro j hjCust hjNot; rw [hxCust j hjCust r]
        simp [show j ∉ trips r from fun h ↦ hjNot (List.mem_toFinset.mpr h)]
  · intro r' r hlt; by_cases hrNil : trips r = []
    · simp only [schedU, hrNil, ↓reduceIte]; split_ifs <;> norm_num
    · simp [schedU, hrNil, hFeas.2.2.2.2.1 r' r hlt hrNil]
  · intro b hb e heb r
    have heCust := mem_customerFinset_iff.mpr fun h0 ↦ hWF.2.2.2.2.2.2.2.1 b (h0 ▸ heb)
    rw [hxCust b hb r]; by_cases hbMem : b ∈ trips r
    · simp only [hbMem, ↓reduceIte]
      obtain ⟨r_e, hreMem, _⟩ := unique_trip_of_feasible hFeas heCust
      have hPrec := (respectsPrecedenceOnList_globalVisitList_iff hFeas.2.1).mp
        hFeas.2.2.2.2.2 r_e r hreMem hbMem heb
      have hreLe : r_e ≤ r := by rcases hPrec with h | ⟨rfl, _⟩; exacts [le_of_lt h, le_rfl]
      have hSingle : schedAssign trips e r_e ≤
          ∑ k : Fin I.maxTrips with k ≤ r, schedAssign trips e k :=
        Finset.single_le_sum (fun k _ ↦ by simp only [schedAssign]; split_ifs <;> norm_num)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreLe⟩)
      rw [hxCust e heCust r_e] at hSingle; simpa [hreMem] using hSingle
    · simp only [hbMem, ↓reduceIte]
      exact Finset.sum_nonneg fun k _ ↦ by simp only [schedAssign]; split_ifs <;> norm_num
  · intro r; rw [← Finset.sum_subset (hCustSub r)]
    · rw [show (∑ j ∈ (trips r).toFinset, schedAssign trips j r) =
          ∑ _j ∈ (trips r).toFinset, (1 : ℝ) from Finset.sum_congr rfl fun j hj ↦ by
        rw [hxCust j (hCustSub r hj) r]; simp [List.mem_toFinset.mp hj],
        Finset.sum_const, nsmul_eq_mul, mul_one,
        List.card_toFinset, List.dedup_eq_self.mpr (hNodup r)]
    · intro j hjCust hjNot; rw [hxCust j hjCust r]
      simp [show j ∉ trips r from fun h ↦ hjNot (List.mem_toFinset.mpr h)]
  · rw [threeIndexObj_apply, scheduleCost_apply]
    exact Finset.sum_congr rfl fun r _ ↦ isTourArc_cost I.cost (h0Not r) (hNodup r)

private lemma schedPos_step_and_intra {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hFeas : IsFeasibleSchedule I trips) (offset : ℤ)
    (hoff : 0 ≤ offset ∧ offset ≤ 1) {M : ℝ} (hM : (n : ℝ) + 1 ≤ M) :
    (∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, ∀ r,
      (schedPos offset trips i r : ℝ) + 1 - M * (1 - schedArc trips i j r) ≤
        (schedPos offset trips j r : ℝ)) ∧
    (∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r,
      (schedPos offset trips i r : ℝ) + 1 -
        M * (2 - schedAssign trips i r - schedAssign trips j r) ≤
          (schedPos offset trips j r : ℝ)) := by
  have h0Not : ∀ r, (0 : Fin (n + 1)) ∉ trips r := fun r h0 ↦ hFeas.1 r 0 h0 rfl
  have hNodup : ∀ r, (trips r).Nodup := fun r ↦ hFeas.nodup_trip r
  have hxCust := (schedule_arc_props hWF hFeas).2.2.2.2.1
  have hPosNonneg : ∀ i r, 0 ≤ schedPos offset trips i r := fun i r ↦ by
    dsimp only [schedPos]; split_ifs <;> omega
  have hPosBnd : ∀ i r, schedPos offset trips i r ≤ ((trips r).length : ℤ) + offset := fun i r ↦ by
    dsimp only [schedPos]; split_ifs with hNil hiF
    · simp [hNil]; omega
    · have := List.idxOf_lt_length_of_mem hiF; simp only [List.length_cons] at this; omega
    · omega
  constructor
  · intro i j hj r; have hj0 := mem_customerFinset_iff.mp hj
    by_cases hx1 : isTourArc (trips r) i j
    · have hNil := hx1.1
      rw [show schedArc trips i j r = 1 from ite_eq_left_iff.mpr fun h ↦ (h hx1).elim]
      obtain ⟨hiF, hjF, hIdx⟩ := isTourArc_idxOf_succ (h0Not r) (hNodup r) hj0 hx1
      have hsi : schedPos offset trips i r = ((0 :: trips r).idxOf i : ℤ) + offset := by
        dsimp only [schedPos]; split_ifs <;> first | rfl | contradiction
      have hsj : schedPos offset trips j r = ((0 :: trips r).idxOf j : ℤ) + offset := by
        dsimp only [schedPos]; split_ifs <;> first | rfl | contradiction
      rw [hsi, hsj, hIdx]; push_cast; linarith
    · rw [show schedArc trips i j r = 0 from ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim]
      by_cases hjMem : j ∈ trips r
      · have hNil := List.ne_nil_of_mem hjMem; have hjF := List.mem_cons_of_mem 0 hjMem
        have hsjGe : offset ≤ schedPos offset trips j r := by
          have : schedPos offset trips j r = ((0 :: trips r).idxOf j : ℤ) + offset := by
            dsimp only [schedPos]; split_ifs <;> first | rfl | contradiction
          rw [this, List.idxOf_cons_ne _ hj0.symm]; omega
        have hsiLe : schedPos offset trips i r ≤ (n : ℤ) + offset := by
          have := hPosBnd i r; have := schedule_trip_length_le_n (h0Not r) (hNodup r); omega
        linarith [(by exact_mod_cast hsiLe : (schedPos offset trips i r : ℝ) ≤ n + offset),
          (by exact_mod_cast hsjGe : (offset : ℝ) ≤ schedPos offset trips j r)]
      · have := schedule_trip_length_lt_n_of_notMem (h0Not r) (hNodup r) hj hjMem
        have hsiLe : schedPos offset trips i r ≤ (n : ℤ) := by have := hPosBnd i r; omega
        linarith [(by exact_mod_cast hsiLe : (schedPos offset trips i r : ℝ) ≤ n),
          (by exact_mod_cast hPosNonneg j r : (0 : ℝ) ≤ schedPos offset trips j r)]
  · intro j hj i hij r
    have hi0 : i ≠ 0 := fun h0 ↦ hWF.2.2.2.2.2.2.2.1 j (h0 ▸ hij)
    have hj0 := mem_customerFinset_iff.mp hj
    rw [hxCust i (mem_customerFinset_iff.mpr hi0) r, hxCust j hj r]
    by_cases hBoth : i ∈ trips r ∧ j ∈ trips r
    · rcases hBoth with ⟨hiMem, hjMem⟩
      have hNil := List.ne_nil_of_mem hiMem; simp only [hiMem, hjMem, ↓reduceIte]
      have hPrec := (respectsPrecedenceOnList_globalVisitList_iff hFeas.2.1).mp
        hFeas.2.2.2.2.2 r r hiMem hjMem hij
      have hIdxLt : (trips r).idxOf i < (trips r).idxOf j := by
        rcases hPrec with hlt | ⟨_, hIdx⟩; exacts [(lt_irrefl r hlt).elim, hIdx]
      have hiF := List.mem_cons_of_mem 0 hiMem; have hjF := List.mem_cons_of_mem 0 hjMem
      have hsi : schedPos offset trips i r = ((trips r).idxOf i : ℤ) + 1 + offset := by
        have : schedPos offset trips i r = ((0 :: trips r).idxOf i : ℤ) + offset := by
          dsimp only [schedPos]; split_ifs <;> first | rfl | contradiction
        rw [this, List.idxOf_cons_ne _ hi0.symm]; omega
      have hsj : schedPos offset trips j r = ((trips r).idxOf j : ℤ) + 1 + offset := by
        have : schedPos offset trips j r = ((0 :: trips r).idxOf j : ℤ) + offset := by
          dsimp only [schedPos]; split_ifs <;> first | rfl | contradiction
        rw [this, List.idxOf_cons_ne _ hj0.symm]; omega
      have hR : (schedPos offset trips i r : ℝ) + 1 ≤ (schedPos offset trips j r : ℝ) := by
        exact_mod_cast (by omega : schedPos offset trips i r + 1 ≤ schedPos offset trips j r)
      linarith
    · have hGuardGe1 : 1 ≤ 2 - (if i ∈ trips r then (1 : ℝ) else 0) -
          (if j ∈ trips r then (1 : ℝ) else 0) := by
        by_cases hiMem : i ∈ trips r <;> by_cases hjMem : j ∈ trips r
        · exact (hBoth ⟨hiMem, hjMem⟩).elim
        all_goals norm_num [hiMem, hjMem]
      have hM0 : (0 : ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hMProd := le_mul_of_one_le_right hM0 hGuardGe1
      have hsiLe : schedPos offset trips i r ≤ (n : ℤ) := by
        by_cases hiMem : i ∈ trips r
        · have := schedule_trip_length_lt_n_of_notMem (h0Not r) (hNodup r) hj
            fun hjMem ↦ hBoth ⟨hiMem, hjMem⟩
          have := hPosBnd i r; omega
        · have : schedPos offset trips i r = 0 := by simp [schedPos, hi0, hiMem]
          omega
      linarith [(by exact_mod_cast hsiLe : (schedPos offset trips i r : ℝ) ≤ n),
        (by exact_mod_cast hPosNonneg j r : (0 : ℝ) ≤ schedPos offset trips j r)]

/-- Completeness of the repaired three-index MIP formulation: every feasible multi-trip schedule
`trips` induces a feasible binary/integer three-index solution `(x, s, u)` with identical objective
value whenever `(n : ℝ) + 1 ≤ M`. -/
theorem IsFeasibleSchedule.exists_isThreeIndexFeasible {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))}
    (hWF : IsWellFormedInstance I) (hFeas : IsFeasibleSchedule I trips)
    {M : ℝ} (hM : (n : ℝ) + 1 ≤ M) :
    ∃ x s u, IsThreeIndexFeasible I M x s u ∧
      threeIndexObj I x = scheduleCost I.cost trips := by
  obtain ⟨hLoop, hIn, hOut, hx0, _, hxSum1, hCap, hMono, hInter, hxCnt, hCost⟩ :=
    schedule_arc_props hWF hFeas
  obtain ⟨hLink, hPrec⟩ := schedPos_step_and_intra hWF hFeas 0 ⟨le_rfl, zero_le_one⟩ hM
  have hInFull : ∀ j r, ∑ i, schedArc trips i j r =
      ∑ i ∈ Finset.univ.erase j, schedArc trips i j r := fun j r ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLoop j r, zero_add]
  have hOutFull : ∀ i r, ∑ j, schedArc trips i j r =
      ∑ j ∈ Finset.univ.erase i, schedArc trips i j r := fun i r ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hLoop i r, zero_add]
  refine ⟨schedArc trips, schedPos 0 trips, schedU trips, ⟨hLoop,
    fun i j r ↦ by simp only [schedArc]; split_ifs <;> simp,
    fun r ↦ by simp only [schedU]; split_ifs <;> simp,
    fun r ↦ by rw [customerFinset_def, hOut 0 r, hx0 r],
    fun j hj ↦ by
      rw [Finset.sum_comm, show (∑ r, ∑ i ∈ Finset.univ.erase j, schedArc trips i j r) =
        ∑ r, schedAssign trips j r from Finset.sum_congr rfl fun r _ ↦ hIn j r, hxSum1 j hj],
    fun j _ r ↦ by rw [hInFull, hOutFull, hIn, hOut],
    fun r ↦ by
      rw [sum_weighted_customer_erase I.demand (fun i ↦ hLoop i r),
        show (∑ j ∈ customerFinset n, I.demand j * ∑ i, schedArc trips i j r) =
          ∑ j ∈ customerFinset n, I.demand j * schedAssign trips j r from
          Finset.sum_congr rfl fun j _ ↦ by rw [hInFull, hIn]]
      exact hCap r,
    hMono,
    fun b hb e heb r ↦ by
      rw [hInFull, hIn b r, Finset.sum_comm,
        show (∑ k : Fin I.maxTrips with k ≤ r, ∑ i, schedArc trips i e k) =
          ∑ k : Fin I.maxTrips with k ≤ r, schedAssign trips e k from
          Finset.sum_congr rfl fun k _ ↦ by rw [hInFull, hIn]]
      exact hInter b hb e heb r,
    fun i j hj _ r ↦ hLink i j hj r,
    fun j hj i hij r ↦ by rw [hIn i r, hIn j r]; exact hPrec j hj i hij r, ?_⟩, hCost⟩
  intro i r
  have hCnt : (∑ a : Fin (n + 1), ∑ b ∈ (customerFinset n).erase a, schedArc trips a b r) =
      ((trips r).length : ℝ) := by
    have h1 := sum_weighted_customer_erase (y := fun a b ↦ schedArc trips a b r)
      (fun _ ↦ (1 : ℝ)) (fun a ↦ hLoop a r)
    simp only [one_mul] at h1
    rw [h1, show (∑ j ∈ customerFinset n, ∑ a, schedArc trips a j r) =
        ∑ j ∈ customerFinset n, schedAssign trips j r from
        Finset.sum_congr rfl fun j _ ↦ by rw [hInFull, hIn], hxCnt r]
  rw [hCnt]
  dsimp only [schedPos]; split_ifs with hNil hiF
  · exact ⟨le_rfl, by simp [hNil]⟩
  · have hLt := List.idxOf_lt_length_of_mem hiF
    simp only [List.length_cons, add_zero] at hLt ⊢
    exact ⟨Nat.cast_nonneg _, by simp [Nat.le_of_lt_succ hLt]⟩
  · simp only [Int.cast_zero]; exact ⟨le_rfl, Nat.cast_nonneg _⟩

/-! #### Arc-Flow-to-Schedule Extraction -/

private lemma single_trip_cycle_extraction {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {y : Fin (n + 1) → Fin (n + 1) → ℝ} {s : Fin (n + 1) → ℤ} {u : ℝ}
    (hLoop : ∀ i, y i i = 0) (hBin : ∀ i j, y i j = 0 ∨ y i j = 1) (huBin : u = 0 ∨ u = 1)
    (hDepotOut : ∑ j ∈ customerFinset n, y 0 j = u)
    (hInLe1 : ∀ j ∈ customerFinset n, ∑ i, y i j = 0 ∨ ∑ i, y i j = 1)
    (hFlow : ∀ j ∈ customerFinset n, ∑ i, y i j = ∑ k, y j k)
    (hStep : ∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, y i j = 1 → s i + 1 ≤ s j) :
    ∃ route : List (Fin (n + 1)), 0 ∉ route ∧ route.Nodup ∧ (u = 0 ↔ route = []) ∧
      (∀ j ∈ customerFinset n, j ∈ route ↔ ∑ i, y i j = 1) ∧
      (∀ a ∈ route, ∀ b ∈ route, s a < s b → route.idxOf a < route.idxOf b) ∧
      (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j, c i j * y i j) = tripCost c route := by
  classical
  have hOut0 : ∑ k, y 0 k = u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), hLoop 0, zero_add]
    exact hDepotOut
  have hOutEqIn : ∀ v : Fin (n + 1), ∑ k, y v k = ∑ i, y i v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; rw [hOut0, flow_balance_at_zero hFlow, hOut0]
    · exact (hFlow v (mem_customerFinset_iff.mpr hv)).symm
  have hDegBin : ∀ v : Fin (n + 1), ∑ k, y v k = 0 ∨ ∑ k, y v k = 1 := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; rw [hOut0]; exact huBin
    · rw [hOutEqIn v]; exact hInLe1 v (mem_customerFinset_iff.mpr hv)
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun v ↦ ∑ k, y v k = 1
  let succ : Fin (n + 1) → Fin (n + 1) := fun v ↦
    if h : ∑ k, y v k = 1 then
      Classical.choose (existsUnique_eq_one_of_sum_eq_one (fun k ↦ hBin v k) h).exists else 0
  have hSuccY : ∀ v ∈ A, y v (succ v) = 1 := fun v hv ↦ by
    have h1 := (Finset.mem_filter.mp hv).2; simp only [succ, h1, ↓reduceDIte]
    exact Classical.choose_spec (existsUnique_eq_one_of_sum_eq_one (fun k ↦ hBin v k) h1).exists
  have hSuccMem : ∀ v ∈ A, succ v ∈ A := fun v hv ↦ by
    have := Finset.single_le_sum (fun i _ ↦ binary_nonneg (hBin i (succ v))) (Finset.mem_univ v)
    rcases hDegBin (succ v) with h0 | h1
    · rw [hOutEqIn] at h0; linarith [hSuccY v hv]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hSuccInj : Set.InjOn succ (A : Set (Fin (n + 1))) := fun v₁ hv₁ v₂ hv₂ hEq ↦ by
    have hInW : ∑ i, y i (succ v₁) = 1 := by
      rw [← hOutEqIn]; exact (Finset.mem_filter.mp (hSuccMem v₁ hv₁)).2
    exact (existsUnique_eq_one_of_sum_eq_one (fun i ↦ hBin i (succ v₁)) hInW).unique
      (hSuccY v₁ hv₁) (hEq ▸ hSuccY v₂ hv₂)
  have hYiffSucc : ∀ i j : Fin (n + 1), y i j = 1 ↔ i ∈ A ∧ succ i = j := fun i j ↦ by
    refine ⟨fun hy1 ↦ ?_, fun ⟨hiA, hEq⟩ ↦ hEq ▸ hSuccY i hiA⟩
    have := Finset.single_le_sum (fun k _ ↦ binary_nonneg (hBin i k)) (Finset.mem_univ j)
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hDegBin i).resolve_left (by linarith)⟩
    exact ⟨hiA, (existsUnique_eq_one_of_sum_eq_one (fun k ↦ hBin i k)
      (Finset.mem_filter.mp hiA).2).unique (hSuccY i hiA) hy1⟩
  rcases huBin with hu0 | hu1
  · have h0NotA : (0 : Fin (n + 1)) ∉ A := by simp [A, hOut0, hu0]
    have hAEmpty : A = ∅ := by
      by_contra hNe
      obtain ⟨v, hvA, hsv⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ ((Finset.nonempty_iff_ne_empty.mpr hNe).image s))
      have hwA := hSuccMem v hvA
      have hLt := hStep v (succ v) (mem_customerFinset_iff.mpr fun h0 ↦ h0NotA (h0 ▸ hwA))
        (hSuccY v hvA)
      have := hsv ▸ Finset.le_max' _ (s (succ v)) (Finset.mem_image_of_mem s hwA); omega
    refine ⟨[], by simp, List.nodup_nil, by simp [hu0], fun j _ ↦ ?_, by simp, ?_⟩
    · simp only [List.not_mem_nil, false_iff, ← hOutEqIn j]; intro h1
      exact Finset.notMem_empty j (hAEmpty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · simp only [tripCost_nil]; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hBin i j with hy0 | hy1
      · simp [hy0]
      · exact (Finset.notMem_empty i (hAEmpty ▸ ((hYiffSucc i j).mp hy1).1)).elim
  · have h0A : (0 : Fin (n + 1)) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hOut0, hu1]⟩
    have hIterMemA : ∀ k : ℕ, succ^[k] 0 ∈ A := fun k ↦ by
      induction k with
      | zero => exact h0A
      | succ k ih => rw [Function.iterate_succ_apply']; exact hSuccMem _ ih
    have hMonoIter : ∀ {a b : ℕ}, 1 ≤ a → a < b →
        (∀ t, 1 ≤ t → t ≤ b → succ^[t] 0 ≠ 0) → s (succ^[a] 0) < s (succ^[b] 0) := by
      intro a b _ hab hNo0; induction b with
      | zero => omega
      | succ b ih =>
        have hk1Ne0 : succ^[b + 1] 0 ≠ 0 := hNo0 (b + 1) (by omega) le_rfl
        rw [Function.iterate_succ_apply'] at hk1Ne0
        have hStepB : s (succ^[b] 0) + 1 ≤ s (succ^[b + 1] 0) := by
          rw [Function.iterate_succ_apply']
          exact hStep _ _ (mem_customerFinset_iff.mpr hk1Ne0) (hSuccY _ (hIterMemA b))
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · omega
        · have := ih hlt fun t ht1 htb ↦ hNo0 t ht1 (by omega); omega
    have hExRet : ∃ k : ℕ, 1 ≤ k ∧ succ^[k] 0 = 0 := by
      by_contra hNoRet; push Not at hNoRet
      let f : Fin (n + 2) → Fin (n + 1) := fun i ↦ succ^[i.1 + 1] 0
      have hfInj : Function.Injective f := fun i j hij ↦ by
        rcases lt_trichotomy i.1 j.1 with hlt | hEq | hgt
        · have hltS := hMonoIter (a := i.1 + 1) (b := j.1 + 1) (by omega) (by omega)
            fun t ht1 _ ↦ hNoRet t ht1
          change s (f i) < s (f j) at hltS; exact (lt_irrefl _ (hij ▸ hltS)).elim
        · exact Fin.ext hEq
        · have hltS := hMonoIter (a := j.1 + 1) (b := i.1 + 1) (by omega) (by omega)
            fun t ht1 _ ↦ hNoRet t ht1
          change s (f j) < s (f i) at hltS; exact (lt_irrefl _ (hij ▸ hltS)).elim
      have hCard := Fintype.card_le_of_injective f hfInj
      simp only [Fintype.card_fin] at hCard; omega
    let k₀ := Nat.find hExRet
    have hk₀Spec : 1 ≤ k₀ ∧ succ^[k₀] 0 = 0 := Nat.find_spec hExRet
    have hk₀Min : ∀ t, 1 ≤ t → t < k₀ → succ^[t] 0 ≠ 0 :=
      fun t ht1 htk hEq0 ↦ Nat.find_min hExRet htk ⟨ht1, hEq0⟩
    have hk₀Ge2 : 2 ≤ k₀ := by
      by_contra hlt2; have h00 : succ 0 = 0 := by simpa [show k₀ = 1 by omega] using hk₀Spec.2
      have hy00 := hSuccY 0 h0A; rw [h00, hLoop 0] at hy00; norm_num at hy00
    let route : List (Fin (n + 1)) := (List.range (k₀ - 1)).map fun t ↦ succ^[t + 1] 0
    have hRouteNe : route ≠ [] := by
      simp only [route, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
    have h0NotRoute : (0 : Fin (n + 1)) ∉ route := by
      simp only [route, List.mem_map, List.mem_range]
      rintro ⟨t, ht, hEq0⟩; exact hk₀Min (t + 1) (by omega) (by omega) hEq0
    have hRouteMono : ∀ {i j : ℕ}, i < k₀ - 1 → j < k₀ - 1 → i < j →
        s (succ^[i + 1] 0) < s (succ^[j + 1] 0) :=
      fun _ hj hij ↦ hMonoIter (by omega) (by omega) fun t ht1 _ ↦ hk₀Min t ht1 (by omega)
    have hRouteElem : ∀ {i : ℕ} (_hi : i < route.length), route[i] = succ^[i + 1] 0 := by
      intro i _; simp only [route, List.getElem_map, List.getElem_range]
    have hRouteNodup : route.Nodup := by
      rw [List.nodup_iff_injective_getElem]; intro i j hij
      change route[i.1] = route[j.1] at hij; rw [hRouteElem i.2, hRouteElem j.2] at hij
      have hi' : i.1 < k₀ - 1 := by simpa [route] using i.2
      have hj' : j.1 < k₀ - 1 := by simpa [route] using j.2
      rcases lt_trichotomy i.1 j.1 with hlt | hEq | hgt
      · exact (lt_irrefl _ (hij ▸ hRouteMono hi' hj' hlt)).elim
      · exact Fin.ext hEq
      · exact (lt_irrefl _ (hij ▸ hRouteMono hj' hi' hgt)).elim
    let C : Finset (Fin (n + 1)) := insert 0 route.toFinset
    have hCSubA : C ⊆ A := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hvR
      · exact h0A
      · simp only [route, List.mem_toFinset, List.mem_map, List.mem_range] at hvR
        rcases hvR with ⟨t, _, rfl⟩; exact hIterMemA (t + 1)
    have hImgCSub : C.image succ ⊆ C := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨v, hvC, rfl⟩
      rcases Finset.mem_insert.mp hvC with rfl | hvR
      · refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
        simp only [route, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩
      · simp only [route, List.mem_toFinset, List.mem_map, List.mem_range] at hvR
        rcases hvR with ⟨t, ht, rfl⟩
        rw [← Function.iterate_succ_apply' succ (t + 1) 0]; change succ^[t + 2] 0 ∈ C
        by_cases htLast : t + 1 = k₀ - 1
        · rw [show t + 2 = k₀ by omega, hk₀Spec.2]; exact Finset.mem_insert_self 0 _
        · refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
          simp only [route, List.mem_map, List.mem_range]; exact ⟨t + 1, by omega, rfl⟩
    have hImgCEq : C.image succ = C := Finset.eq_of_subset_of_card_le hImgCSub
      (by rw [Finset.card_image_of_injOn (hSuccInj.mono hCSubA)])
    have hAEqC : A = C := by
      refine Finset.Subset.antisymm ?_ hCSubA; by_contra hNotSub
      obtain ⟨v, hvDiff, hsv⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ ((Finset.sdiff_nonempty.mpr hNotSub).image s))
      rcases Finset.mem_sdiff.mp hvDiff with ⟨hvA, hvNotC⟩
      have hwA := hSuccMem v hvA
      have hwNotC : succ v ∉ C := fun hwC ↦ by
        rw [← hImgCEq] at hwC; rcases Finset.mem_image.mp hwC with ⟨u_c, huC, hEqS⟩
        exact hvNotC (hSuccInj hvA (hCSubA huC) hEqS.symm ▸ huC)
      have hLt := hStep v (succ v)
        (mem_customerFinset_iff.mpr fun h0 ↦ hwNotC (h0 ▸ Finset.mem_insert_self 0 _))
        (hSuccY v hvA)
      have := hsv ▸ Finset.le_max' _ (s (succ v))
        (Finset.mem_image_of_mem s (Finset.mem_sdiff.mpr ⟨hwA, hwNotC⟩)); omega
    have h0Route : (0 :: route) = (List.range k₀).map (fun t ↦ succ^[t] 0) := by
      conv_rhs => rw [show k₀ = (k₀ - 1) + 1 by omega, List.range_succ_eq_map]
      simp [route, Function.comp_def]
    have h0RouteElem : ∀ {t : ℕ} (_ht : t < (0 :: route).length), (0 :: route)[t] = succ^[t] 0 := by
      intro t _; simp only [h0Route, List.getElem_map, List.getElem_range]
    have hSuccEqNext : ∀ v ∈ 0 :: route, succ v = tourNext route v := fun v hv ↦ by
      have hvLt := List.idxOf_lt_length_of_mem hv
      have hvVal : v = succ^[(0 :: route).idxOf v] 0 := by
        rw [← h0RouteElem hvLt, List.getElem_idxOf hvLt]
      have hLen : (0 :: route).length = k₀ := by simp [h0Route]
      dsimp only [tourNext]; split_ifs with hk1
      · rw [h0RouteElem hk1]; conv_lhs => rw [hvVal]
        rw [← Function.iterate_succ_apply' succ ((0 :: route).idxOf v) 0]
      · conv_lhs => rw [hvVal]
        rw [← Function.iterate_succ_apply' succ ((0 :: route).idxOf v) 0]
        change succ^[(0 :: route).idxOf v + 1] 0 = 0
        rw [show (0 :: route).idxOf v + 1 = k₀ by omega, hk₀Spec.2]
    have hArcIff : ∀ i j : Fin (n + 1), y i j = 1 ↔ isTourArc route i j := fun i j ↦ by
      rw [hYiffSucc, hAEqC, show (i ∈ C) ↔ i ∈ 0 :: route by simp [C]]
      exact ⟨fun ⟨hiF, rfl⟩ ↦ ⟨hRouteNe, hiF, hSuccEqNext i hiF⟩,
        fun ⟨_, hiF, hEq⟩ ↦ ⟨hiF, (hSuccEqNext i hiF).trans hEq.symm⟩⟩
    refine ⟨route, h0NotRoute, hRouteNodup, by simp [hu1, hRouteNe], ?_, ?_, ?_⟩
    · intro j hj; rw [← hOutEqIn j, show (∑ k, y j k = 1) ↔ j ∈ A by simp [A],
        hAEqC, Finset.mem_insert, List.mem_toFinset]; simp [mem_customerFinset_iff.mp hj]
    · intro a ha b hb hsLt
      have haIdx := List.idxOf_lt_length_of_mem ha; have hbIdx := List.idxOf_lt_length_of_mem hb
      have haEq := List.getElem_idxOf haIdx; have hbEq := List.getElem_idxOf hbIdx
      by_contra hNotLt
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hNotLt) with hEqIdx | hGtIdx
      · exact lt_irrefl _ ((by rw [← haEq, ← hbEq]; simp [hEqIdx] : a = b) ▸ hsLt)
      · have hMonoBA := hRouteMono (by simpa [route] using hbIdx)
          (by simpa [route] using haIdx) hGtIdx
        rw [hRouteElem haIdx] at haEq; rw [hRouteElem hbIdx] at hbEq
        rw [haEq, hbEq] at hMonoBA; omega
    · rw [← isTourArc_cost c h0NotRoute hRouteNodup]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hBin i j with hy0 | hy1
      · have hNot : ¬ isTourArc route i j := by rw [← hArcIff]; linarith
        rw [hy0, ite_eq_right_iff.mpr fun h ↦ (hNot h).elim]
      · rw [hy1, ite_eq_left_iff.mpr fun h ↦ (h ((hArcIff i j).mp hy1)).elim]

private lemma exists_isFeasibleSchedule_of_arcFlow {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {s : Fin (n + 1) → Fin I.maxTrips → ℤ} {u : Fin I.maxTrips → ℝ}
    (hLoop : ∀ i r, y i i r = 0) (hBin : ∀ i j r, y i j r = 0 ∨ y i j r = 1)
    (huBin : ∀ r, u r = 0 ∨ u r = 1) (hDepotOut : ∀ r, ∑ j ∈ customerFinset n, y 0 j r = u r)
    (hVisit : ∀ j ∈ customerFinset n, ∑ i ∈ Finset.univ.erase j, ∑ r, y i j r = 1)
    (hFlow : ∀ j ∈ customerFinset n, ∀ r, ∑ i, y i j r = ∑ i, y j i r)
    (hCap : ∀ r, ∑ i, ∑ j ∈ (customerFinset n).erase i, I.demand j * y i j r ≤ I.capacity * u r)
    (hMono : ∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r')
    (hInter : ∀ b ∈ customerFinset n, ∀ e ∈ I.andPred b, ∀ r : Fin I.maxTrips,
      ∑ i, y i b r ≤ ∑ i, ∑ k : Fin I.maxTrips with k ≤ r, y i e k)
    (hStep : ∀ i : Fin (n + 1), ∀ j ∈ customerFinset n, ∀ r, y i j r = 1 → s i r + 1 ≤ s j r)
    (hIntra : ∀ j ∈ customerFinset n, ∀ i ∈ I.andPred j, ∀ r,
      ∑ a, y a i r = 1 → ∑ a, y a j r = 1 → s i r + 1 ≤ s j r) :
    ∃ trips : Fin I.maxTrips → List (Fin (n + 1)),
      IsFeasibleSchedule I trips ∧ scheduleCost I.cost trips = threeIndexObj I y := by
  classical
  have hVisitFull : ∀ j ∈ customerFinset n, ∑ r : Fin I.maxTrips, ∑ i, y i j r = 1 := fun j hj ↦ by
    rw [show (∑ r : Fin I.maxTrips, ∑ i, y i j r) = ∑ r, ∑ i ∈ Finset.univ.erase j, y i j r from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLoop j r, zero_add],
      Finset.sum_comm, hVisit j hj]
  have hInLe1 : ∀ r, ∀ j ∈ customerFinset n, ∑ i, y i j r = 0 ∨ ∑ i, y i j r = 1 := fun r j hj ↦ by
    have hNn : ∀ r', 0 ≤ ∑ i, y i j r' :=
      fun r' ↦ Finset.sum_nonneg fun i _ ↦ binary_nonneg (hBin i j r')
    have hLe1 : ∑ i, y i j r ≤ 1 := by
      have := Finset.single_le_sum (fun r' _ ↦ hNn r') (Finset.mem_univ r)
      linarith [hVisitFull j hj]
    by_cases hPos : 0 < ∑ i, y i j r
    · obtain ⟨i₀, _, hy1⟩ := exists_eq_one_of_pos_sum (fun i _ ↦ hBin i j r) hPos
      have := Finset.single_le_sum (fun i _ ↦ binary_nonneg (hBin i j r)) (Finset.mem_univ i₀)
      exact Or.inr (le_antisymm hLe1 (by linarith))
    · exact Or.inl (le_antisymm (le_of_not_gt hPos) (hNn r))
  have hExR := fun r ↦ single_trip_cycle_extraction I.cost (fun i ↦ hLoop i r)
    (fun i j ↦ hBin i j r) (huBin r) (hDepotOut r) (hInLe1 r) (fun j hj ↦ hFlow j hj r)
    (fun i j hj ↦ hStep i j hj r)
  choose trips hSpec using hExR
  have hUniqTrip : ∀ j ∈ customerFinset n, ∃! r : Fin I.maxTrips, j ∈ trips r := fun j hj ↦ by
    obtain ⟨r, hr1, hrUniq⟩ := existsUnique_eq_one_of_sum_eq_one
      (fun r ↦ hInLe1 r j hj) (hVisitFull j hj)
    exact ⟨r, ((hSpec r).2.2.2.1 j hj).mpr hr1,
      fun r' hr' ↦ hrUniq r' (((hSpec r').2.2.2.1 j hj).mp hr')⟩
  have hGlobalNodup : (globalVisitList trips).Nodup := by
    rw [globalVisitList_def, List.nodup_flatten]
    refine ⟨fun l hl ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl; exact (hSpec r).2.1, ?_⟩
    rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hlt
    simp only [List.length_ofFn] at hi₁ hi₂; simp only [List.getElem_ofFn, List.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, _, hUniq⟩ := hUniqTrip v
      (mem_customerFinset_iff.mpr fun hv0 ↦ (hSpec ⟨i₁, hi₁⟩).1 (hv0 ▸ hv₁))
    exact absurd (congrArg Fin.val ((hUniq ⟨i₁, hi₁⟩ hv₁).trans (hUniq ⟨i₂, hi₂⟩ hv₂).symm))
      (by dsimp; omega)
  refine ⟨trips, ⟨fun r v hv hv0 ↦ (hSpec r).1 (hv0 ▸ hv), hGlobalNodup,
    fun j hj0 ↦ mem_globalVisitList_iff.mpr
      ⟨_, (hUniqTrip j (mem_customerFinset_iff.mpr hj0)).choose_spec.1⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro r; rcases huBin r with hu0 | hu1
    · rw [((hSpec r).2.2.1).mp hu0, tripDemand_nil]; exact hWF.2.1
    · have hDemEq : tripDemand I.demand (trips r) =
          ∑ i : Fin (n + 1), ∑ j ∈ (customerFinset n).erase i, I.demand j * y i j r := by
        rw [sum_weighted_customer_erase I.demand (fun i ↦ hLoop i r),
          tripDemand_def, ← List.sum_toFinset _ (hSpec r).2.1]
        have hSub : (trips r).toFinset ⊆ customerFinset n := fun v hv ↦
          mem_customerFinset_iff.mpr fun hv0 ↦ (hSpec r).1 (hv0 ▸ List.mem_toFinset.mp hv)
        rw [← Finset.sum_subset hSub]
        · exact Finset.sum_congr rfl fun j hjMem ↦ by
            rw [((hSpec r).2.2.2.1 j (hSub hjMem)).mp (List.mem_toFinset.mp hjMem), mul_one]
        · intro j hjCust hjNot; rcases hInLe1 r j hjCust with h0 | h1
          · rw [h0, mul_zero]
          · exact (hjNot (List.mem_toFinset.mpr (((hSpec r).2.2.2.1 j hjCust).mpr h1))).elim
      have hCapR := hCap r; rw [hu1, mul_one, ← hDemEq] at hCapR; exact hCapR
  · intro r' r hlt hrNe hr'Nil
    have hu0' : u r' = 0 := ((hSpec r').2.2.1).mpr hr'Nil
    rcases huBin r with hu0 | hu1
    · exact hrNe (((hSpec r).2.2.1).mp hu0)
    · linarith [hMono r' r hlt]
  · rw [respectsPrecedenceOnList_globalVisitList_iff hGlobalNodup]
    intro r_e r_b e b he hb heb
    have hbCust := mem_customerFinset_iff.mpr fun hb0 ↦ (hSpec r_b).1 (hb0 ▸ hb)
    have heCust := mem_customerFinset_iff.mpr fun he0 ↦ hWF.2.2.2.2.2.2.2.1 b (he0 ▸ heb)
    have hbIn1 := ((hSpec r_b).2.2.2.1 b hbCust).mp hb
    have heIn1 := ((hSpec r_e).2.2.2.1 e heCust).mp he
    have hInt := hInter b hbCust e heb r_b; rw [hbIn1, Finset.sum_comm] at hInt
    have hreLe : r_e ≤ r_b := by
      by_contra hNotLe
      have hZ : (∑ k : Fin I.maxTrips with k ≤ r_b, ∑ i, y i e k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkNe : k ≠ r_e := fun hEq ↦ hNotLe (hEq ▸ (Finset.mem_filter.mp hk).2)
          rcases hInLe1 k e heCust with h0 | h1
          · exact h0
          · obtain ⟨_, _, hUniq⟩ := hUniqTrip e heCust
            exact (hkNe ((hUniq k (((hSpec k).2.2.2.1 e heCust).mpr h1)).trans
              (hUniq r_e he).symm)).elim
      linarith
    rcases lt_or_eq_of_le hreLe with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, (hSpec r_e).2.2.2.2.1 e he b hb
        (by have := hIntra b hbCust e heb r_e heIn1 hbIn1; omega)⟩
  · rw [scheduleCost_apply, threeIndexObj_apply]
    exact Finset.sum_congr rfl fun r _ ↦ ((hSpec r).2.2.2.2.2).symm

/-- Soundness of the repaired three-index MIP formulation: for every scalar `M : ℝ`, any feasible
three-index MIP solution `(x, s, u)` extracts to a feasible multi-trip schedule `trips` with the
exact same travel cost. -/
theorem IsThreeIndexFeasible.exists_isFeasibleSchedule {n : ℕ} {I : RoutingInstance n}
    {M : ℝ} {x : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {s : Fin (n + 1) → Fin I.maxTrips → ℤ} {u : Fin I.maxTrips → ℝ}
    (hWF : IsWellFormedInstance I) (hFeas : IsThreeIndexFeasible I M x s u) :
    ∃ trips, IsFeasibleSchedule I trips ∧
      scheduleCost I.cost trips = threeIndexObj I x := by
  rcases hFeas with ⟨hLoop, hBin, huBin, hDepotOut, hVisit, hFlow, hCap, hMono, hInter,
    hLink, hPrec, _⟩
  refine exists_isFeasibleSchedule_of_arcFlow (s := s) hWF hLoop hBin huBin hDepotOut hVisit hFlow
    hCap hMono hInter ?_ ?_
  · intro i j hj r hx1
    have hij : i ≠ j := fun hEq ↦ by subst hEq; linarith [hLoop i r]
    have hReal := hLink i j hj hij r; rw [hx1] at hReal
    exact_mod_cast (by linarith : (s i r : ℝ) + 1 ≤ (s j r : ℝ))
  · intro j hj i hij r hi1 hj1
    have hiE : ∑ a ∈ Finset.univ.erase i, x a i r = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hLoop i r, zero_add] at hi1; exact hi1
    have hjE : ∑ a ∈ Finset.univ.erase j, x a j r = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLoop j r, zero_add] at hj1; exact hj1
    have hReal := hPrec j hj i hij r; rw [hiE, hjE] at hReal
    exact_mod_cast (by linarith : (s i r : ℝ) + 1 ≤ (s j r : ℝ))

/-- Optimal value `sInf {z | ∃ x s u, IsThreeIndexFeasible I M x s u ∧ threeIndexObj I x = z}`
of the repaired three-index MIP formulation. -/
noncomputable def optimalThreeIndexObj {n : ℕ} (I : RoutingInstance n) (M : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ x s u, IsThreeIndexFeasible I M x s u ∧ threeIndexObj I x = z}

theorem optimalThreeIndexObj_def {n : ℕ} (I : RoutingInstance n) (M : ℝ) :
    optimalThreeIndexObj I M =
      sInf {z : ℝ | ∃ x s u, IsThreeIndexFeasible I M x s u ∧ threeIndexObj I x = z} := rfl

@[simp, grind =]
theorem optimalThreeIndexObj_apply {n : ℕ} (I : RoutingInstance n) (M : ℝ) :
    optimalThreeIndexObj I M =
      sInf {z : ℝ | ∃ x s u, IsThreeIndexFeasible I M x s u ∧ threeIndexObj I x = z} := rfl

/-- Exact optimal-value equivalence between the repaired three-index MIP formulation and the
combinatorial multi-trip routing problem whenever `(n : ℝ) + 1 ≤ M`. -/
theorem optimalThreeIndexObj_eq_optimalRoutingCost {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I) {M : ℝ} (hM : (n : ℝ) + 1 ≤ M) :
    optimalThreeIndexObj I M = optimalRoutingCost I := by
  rw [optimalThreeIndexObj_apply, optimalRoutingCost_apply]
  congr 1; ext z; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨_, _, _, hF, hC⟩ ↦ by
      obtain ⟨t, hT, hEq⟩ := hF.exists_isFeasibleSchedule hWF; exact ⟨t, hT, hEq.trans hC⟩,
    fun ⟨t, hT, hC⟩ ↦ by
      obtain ⟨x, s, u, hF, hEq⟩ := hT.exists_isThreeIndexFeasible hWF hM
      exact ⟨x, s, u, hF, hEq.trans hC⟩⟩

end Papers.arxiv_2106_01648
