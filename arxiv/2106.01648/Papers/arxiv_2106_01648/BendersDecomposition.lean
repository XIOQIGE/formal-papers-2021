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
public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2106_01648.RoutingProblem
import PaperLib.Combinatorics.Optimization.BipartiteAssignment
import Mathlib.Data.Set.Finite.List

/-!
# Logic-Based Benders Master Relaxation, TSP-AND Subproblems, and Benchmark Bounds

This module formalizes the Logic-Based Benders Decomposition (LBBD) master problem, its loopless
assignment linear-programming subproblem relaxation, the precedence-constrained traveling salesman
subproblem (combinatorially and via continuous-position Miller–Tucker–Zemlin mixed-integer
programming), and master-to-global upper and lower bounding theorems, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.IsMasterAssignment`, `Papers.arxiv_2106_01648.masterCluster`,
  `Papers.arxiv_2106_01648.masterClusterCard`,
  `Papers.arxiv_2106_01648.IsRelaxedSubproblemFeasible`.
- `Papers.arxiv_2106_01648.IsClusterFractionalFlow`,
  `Papers.arxiv_2106_01648.clusterAssignmentBound`,
  `Papers.arxiv_2106_01648.exists_fractional_clusterFractionalFlow`,
  `Papers.arxiv_2106_01648.exists_binary_min_clusterFractionalFlow`.
- `Papers.arxiv_2106_01648.IsClusterTour`, `Papers.arxiv_2106_01648.clusterOptimalCost`,
  `Papers.arxiv_2106_01648.exists_isClusterTour_of_acyclic`,
  `Papers.arxiv_2106_01648.not_exists_isLiteralSubproblemMipFeasible`,
  `Papers.arxiv_2106_01648.IsSubproblemMipFeasible`,
  `Papers.arxiv_2106_01648.subproblemMip_optimal_eq_clusterOptimalCost`.
- `Papers.arxiv_2106_01648.exists_feasibleSchedule_of_masterAssignment`,
  `Papers.arxiv_2106_01648.tourSucc`, `Papers.arxiv_2106_01648.tourFlow`,
  `Papers.arxiv_2106_01648.tourFlow_props`, `Papers.arxiv_2106_01648.tourFlow_no_two_cycle`,
  `Papers.arxiv_2106_01648.IsTripOptimalityCut`,
  `Papers.arxiv_2106_01648.isTripOptimalityCut_of_isBendersCut`,
  `Papers.arxiv_2106_01648.IsMasterWithCutsFeasible`,
  `Papers.arxiv_2106_01648.schedule_induces_masterWithCutsFeasible`,
  `Papers.arxiv_2106_01648.zMaster_le_optimalRoutingCost_of_isMin`.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`: Sections 4, 4.1
  (``), 4.2 (``), and 4.3 (``).

## Formalization Notes

- Section 4.1 (``, line 649): continuous relaxed flows `y_{ijr} ∈ [0, 1]` admit
  fractional interior points (`exists_fractional_clusterFractionalFlow`), while minimum cost is
  always attained at a `{0, 1}`-flow (`exists_binary_min_clusterFractionalFlow`).
- Section 4.2 (``, ``): including `j = 0` in the MTZ constraint
  makes the literal system infeasible if `0 ∈ H` (`not_exists_isLiteralSubproblemMipFeasible`);
  restricting to `j ∈ H \ {0}`, `i ≠ j` (`IsSubproblemMipFeasible`) restores exact equivalence
  with continuous `po : Fin (n + 1) → ℝ` (`subproblemMip_optimal_eq_clusterOptimalCost`).
-/

@[expose] public section

namespace Papers.arxiv_2106_01648

open scoped List
open PaperLib

/-! ### 1. Master Problem Assignment and Relaxed Subproblem -/

/-- Binary master node-to-trip allocation `(x, u)` with depot/activation coupling, customer
partitioning, trip capacity, prefix trip ordering, and inter-trip AND-precedence. -/
def IsMasterAssignment {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ) : Prop :=
  (∀ i r, x i r = 0 ∨ x i r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧ (∀ r, x 0 r = u r) ∧
    (∀ i r, x i r ≤ u r) ∧ (∀ i ∈ customerFinset n, ∑ r : Fin I.maxTrips, x i r = 1) ∧
    (∀ r, ∑ i ∈ customerFinset n, I.demand i * x i r ≤ I.capacity * u r) ∧
    (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
    ∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s, ∀ r : Fin I.maxTrips,
      x s r ≤ ∑ k ∈ Finset.univ.filter (· ≤ r), x e k
theorem isMasterAssignment_def {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ) :
    IsMasterAssignment I x u = ((∀ i r, x i r = 0 ∨ x i r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
      (∀ r, x 0 r = u r) ∧ (∀ i r, x i r ≤ u r) ∧
      (∀ i ∈ customerFinset n, ∑ r : Fin I.maxTrips, x i r = 1) ∧
      (∀ r, ∑ i ∈ customerFinset n, I.demand i * x i r ≤ I.capacity * u r) ∧
      (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
      ∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s, ∀ r : Fin I.maxTrips,
        x s r ≤ ∑ k ∈ Finset.univ.filter (· ≤ r), x e k) := rfl
@[simp, grind =] theorem isMasterAssignment_iff {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ} :
    IsMasterAssignment I x u ↔ (∀ i r, x i r = 0 ∨ x i r = 1) ∧ (∀ r, u r = 0 ∨ u r = 1) ∧
      (∀ r, x 0 r = u r) ∧ (∀ i r, x i r ≤ u r) ∧
      (∀ i ∈ customerFinset n, ∑ r : Fin I.maxTrips, x i r = 1) ∧
      (∀ r, ∑ i ∈ customerFinset n, I.demand i * x i r ≤ I.capacity * u r) ∧
      (∀ r' r : Fin I.maxTrips, r' < r → u r ≤ u r') ∧
      ∀ s ∈ customerFinset n, ∀ e ∈ I.andPred s, ∀ r : Fin I.maxTrips,
        x s r ≤ ∑ k ∈ Finset.univ.filter (· ≤ r), x e k := Iff.rfl

/-- Under strictly positive customer demands, `x i r ≤ u r` follows from binary domains,
`x 0 r = u r`, and the trip capacity inequality. -/
theorem master_le_u_of_pos_demand {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hxBin : ∀ i r, x i r = 0 ∨ x i r = 1) (huBin : ∀ r, u r = 0 ∨ u r = 1)
    (hx0 : ∀ r, x 0 r = u r) (hPos : ∀ i ∈ customerFinset n, 0 < I.demand i)
    (hCap : ∀ r, ∑ i ∈ customerFinset n, I.demand i * x i r ≤ I.capacity * u r)
    (i : Fin (n + 1)) (r : Fin I.maxTrips) : x i r ≤ u r := by
  by_cases hi0 : i = 0; · exact hi0 ▸ (hx0 r).le
  rcases huBin r with hu0 | hu1
  · rcases hxBin i r with hx0' | hx1; · linarith
    exfalso; have hiMem := mem_customerFinset_iff.mpr hi0
    have hSingle : I.demand i * x i r ≤ ∑ k ∈ customerFinset n, I.demand k * x k r :=
      Finset.single_le_sum (f := fun k ↦ I.demand k * x k r) (fun k hk ↦ by
        rcases hxBin k r with h | h <;> [simp [h]; simp [h, (hPos k hk).le]]) hiMem
    have hBound := hCap r; rw [hu0, mul_zero] at hBound
    rw [hx1, mul_one] at hSingle; linarith [hPos i hiMem]
  · rcases hxBin i r with hx0' | hx1 <;> linarith

/-- Cluster `masterCluster x r = {i | x i r = 1}` of nodes assigned to trip `r`. -/
noncomputable def masterCluster {n p : ℕ} (x : Fin (n + 1) → Fin p → ℝ) (r : Fin p) :
    Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun i ↦ x i r = 1) (Classical.decPred _) Finset.univ
theorem masterCluster_def {n p : ℕ} (x : Fin (n + 1) → Fin p → ℝ) (r : Fin p) :
    masterCluster x r =
      @Finset.filter (Fin (n + 1)) (fun i ↦ x i r = 1) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_masterCluster_iff {n p : ℕ} {x : Fin (n + 1) → Fin p → ℝ}
    {r : Fin p} {i : Fin (n + 1)} : i ∈ masterCluster x r ↔ x i r = 1 := by simp [masterCluster]

/-- Cardinality `(masterCluster x r).card` of the node cluster assigned to trip `r`. -/
noncomputable def masterClusterCard {n p : ℕ} (x : Fin (n + 1) → Fin p → ℝ) (r : Fin p) : ℕ :=
  (masterCluster x r).card
theorem masterClusterCard_def {n p : ℕ} (x : Fin (n + 1) → Fin p → ℝ) (r : Fin p) :
    masterClusterCard x r = (masterCluster x r).card := rfl
@[simp, grind =] theorem masterClusterCard_apply {n p : ℕ} (x : Fin (n + 1) → Fin p → ℝ)
    (r : Fin p) : masterClusterCard x r = (masterCluster x r).card := rfl

theorem IsMasterAssignment.nonneg_x {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hM : IsMasterAssignment I x u) (i : Fin (n + 1)) (r : Fin I.maxTrips) : 0 ≤ x i r := by
  rcases hM.1 i r with h0 | h1 <;> linarith

theorem IsMasterAssignment.apply_eq_ite_mem_masterCluster {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hM : IsMasterAssignment I x u) (i : Fin (n + 1)) (r : Fin I.maxTrips) :
    x i r = if i ∈ masterCluster x r then 1 else 0 := by
  rcases hM.1 i r with h | h <;> simp [h]

/-- Every customer node `i ≠ 0` belongs to `masterCluster x r` for a unique trip `r`. -/
theorem IsMasterAssignment.existsUnique_trip_of_customer {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hM : IsMasterAssignment I x u) {i : Fin (n + 1)} (hi : i ∈ customerFinset n) :
    ∃! r : Fin I.maxTrips, i ∈ masterCluster x r := by
  have hSum : ∑ r : Fin I.maxTrips, x i r = 1 := hM.2.2.2.2.1 i hi
  have hEx : ∃ r : Fin I.maxTrips, x i r = 1 := by
    by_contra hNone; push Not at hNone
    simp [fun r ↦ (hM.1 i r).resolve_right (hNone r)] at hSum
  rcases hEx with ⟨r₀, hr₀⟩; refine ⟨r₀, mem_masterCluster_iff.mpr hr₀, fun r₁ hr₁ ↦ ?_⟩
  dsimp only at hr₁; rw [mem_masterCluster_iff] at hr₁; by_contra hNe
  have hPair : x i r₁ + x i r₀ ≤ ∑ r : Fin I.maxTrips, x i r := by
    simpa [Finset.sum_pair hNe] using Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {r₁, r₀}) fun r _ _ ↦ hM.nonneg_x i r
  linarith

/-- Feasibility of `(y, σ, zMaster)` for the continuous loopless assignment relaxation. -/
def IsRelaxedSubproblemFeasible {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) (zMaster : ℝ) : Prop :=
  (∀ i r, y i i r = 0) ∧ (∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧
    (∀ j r, ∑ i ∈ Finset.univ.erase j, y i j r = x j r) ∧
    (∀ i r, ∑ j ∈ Finset.univ.erase i, y i j r = x i r) ∧
    (∀ r, ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * y i j r ≤ σ r) ∧ ∑ r, σ r ≤ zMaster
theorem isRelaxedSubproblemFeasible_def {n : ℕ} (I : RoutingInstance n)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) (zMaster : ℝ) :
    IsRelaxedSubproblemFeasible I x y σ zMaster = ((∀ i r, y i i r = 0) ∧
      (∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧ (∀ j r, ∑ i ∈ Finset.univ.erase j, y i j r = x j r) ∧
      (∀ i r, ∑ j ∈ Finset.univ.erase i, y i j r = x i r) ∧
      (∀ r, ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * y i j r ≤ σ r) ∧ ∑ r, σ r ≤ zMaster) := rfl
@[simp, grind =] theorem isRelaxedSubproblemFeasible_iff {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ} :
    IsRelaxedSubproblemFeasible I x y σ zMaster ↔ (∀ i r, y i i r = 0) ∧
      (∀ i j r, 0 ≤ y i j r ∧ y i j r ≤ 1) ∧ (∀ j r, ∑ i ∈ Finset.univ.erase j, y i j r = x j r) ∧
      (∀ i r, ∑ j ∈ Finset.univ.erase i, y i j r = x i r) ∧
      (∀ r, ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * y i j r ≤ σ r) ∧ ∑ r, σ r ≤ zMaster :=
  Iff.rfl

/-- Inactive trips (`u r = 0`) have empty clusters and zero flow, whereas active trips (`u r = 1`)
contain depot `0` and at least one customer (`2 ≤ (masterCluster x r).card`). -/
theorem IsRelaxedSubproblemFeasible.two_le_card_masterCluster_of_active {n : ℕ}
    {I : RoutingInstance n} {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ} {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ}
    (hM : IsMasterAssignment I x u) (hRel : IsRelaxedSubproblemFeasible I x y σ zMaster)
    (r : Fin I.maxTrips) :
    (u r = 0 → masterCluster x r = ∅ ∧ ∀ i j, y i j r = 0) ∧
      (u r = 1 → 0 ∈ masterCluster x r ∧
        (∃ j ∈ customerFinset n, j ∈ masterCluster x r) ∧ 2 ≤ (masterCluster x r).card) := by
  refine ⟨fun hu0 ↦ ?_, fun hu1 ↦ ?_⟩
  · have hxZero : ∀ i, x i r = 0 := fun i ↦ by linarith [hM.2.2.2.1 i r, hM.nonneg_x i r]
    refine ⟨by ext i; simp [hxZero i], fun i j ↦ ?_⟩
    by_cases hij : i = j; · exact hij ▸ hRel.1 i r
    have hOut := hRel.2.2.2.1 i r; rw [hxZero i] at hOut
    linarith [Finset.single_le_sum (fun k _ ↦ (hRel.2.1 i k r).1)
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), (hRel.2.1 i j r).1]
  · have hx0 : x 0 r = 1 := (hM.2.2.1 r).trans hu1
    have h0Mem : 0 ∈ masterCluster x r := mem_masterCluster_iff.mpr hx0
    have hCust : ∃ j ∈ customerFinset n, j ∈ masterCluster x r := by
      by_contra hNoCust; push Not at hNoCust
      have hy0Zero : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), y 0 j r = 0 := fun j hj ↦ by
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hxj0 : x j r = 0 := (hM.1 j r).resolve_right fun h1 ↦
          hNoCust j (mem_customerFinset_iff.mpr hj0) (mem_masterCluster_iff.mpr h1)
        have hIn := hRel.2.2.1 j r; rw [hxj0] at hIn
        linarith [Finset.single_le_sum (fun i _ ↦ (hRel.2.1 i j r).1)
          (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ 0⟩), (hRel.2.1 0 j r).1]
      have hOut0 := hRel.2.2.2.1 0 r
      rw [hx0, Finset.sum_eq_zero hy0Zero] at hOut0; norm_num at hOut0
    rcases hCust with ⟨j, hjCust, hjMem⟩; have hj0 := mem_customerFinset_iff.mp hjCust
    have hSub : ({0, j} : Finset (Fin (n + 1))) ⊆ masterCluster x r := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0Mem
      · exact Finset.mem_singleton.mp hv' ▸ hjMem
    exact ⟨h0Mem, ⟨j, hjCust, hjMem⟩,
      by linarith [Finset.card_le_card hSub, Finset.card_pair hj0.symm]⟩

/-! ### 2. Birkhoff Integrality vs. Fractional Interior of the Relaxed Subproblem -/

/-- Continuous loopless unit-degree fractional flow supported on a node cluster `H`. -/
def IsClusterFractionalFlow {n : ℕ} (H : Finset (Fin (n + 1)))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) ∧
    (∀ j, ∑ i ∈ Finset.univ.erase j, w i j = if j ∈ H then 1 else 0) ∧
    ∀ i, ∑ j ∈ Finset.univ.erase i, w i j = if i ∈ H then 1 else 0
theorem isClusterFractionalFlow_def {n : ℕ} (H : Finset (Fin (n + 1)))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) :
    IsClusterFractionalFlow H w = ((∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) ∧
      (∀ j, ∑ i ∈ Finset.univ.erase j, w i j = if j ∈ H then 1 else 0) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, w i j = if i ∈ H then 1 else 0) := rfl
@[simp, grind =] theorem isClusterFractionalFlow_iff {n : ℕ} {H : Finset (Fin (n + 1))}
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} :
    IsClusterFractionalFlow H w ↔ (∀ i, w i i = 0) ∧ (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) ∧
      (∀ j, ∑ i ∈ Finset.univ.erase j, w i j = if j ∈ H then 1 else 0) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, w i j = if i ∈ H then 1 else 0 := Iff.rfl

/-- Every flow in `IsClusterFractionalFlow H` vanishes outside `H`. -/
theorem IsClusterFractionalFlow.eq_zero_of_notMem {n : ℕ} {H : Finset (Fin (n + 1))}
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} (hw : IsClusterFractionalFlow H w)
    {i j : Fin (n + 1)} (hOut : i ∉ H ∨ j ∉ H) : w i j = 0 := by
  by_cases hij : i = j; · exact hij ▸ hw.1 i
  rcases hOut with hi | hj
  · have hSum := hw.2.2.2 i; simp only [hi, ↓reduceIte] at hSum
    linarith [Finset.single_le_sum (fun k _ ↦ (hw.2.1 i k).1)
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), (hw.2.1 i j).1]
  · have hSum := hw.2.2.1 j; simp only [hj, ↓reduceIte] at hSum
    linarith [Finset.single_le_sum (fun k _ ↦ (hw.2.1 k j).1)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), (hw.2.1 i j).1]

/-- Minimum loopless assignment LP cost on cluster `H`. -/
noncomputable def clusterAssignmentBound {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) : ℝ :=
  sInf ((fun w ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w i j) ''
    {w | IsClusterFractionalFlow H w})
theorem clusterAssignmentBound_def {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1))) :
    clusterAssignmentBound I H = sInf ((fun w ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w i j)
      '' {w | IsClusterFractionalFlow H w}) := rfl
@[simp, grind =] theorem clusterAssignmentBound_apply {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) :
    clusterAssignmentBound I H = sInf ((fun w ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w i j)
      '' {w | IsClusterFractionalFlow H w}) := rfl

/-- Pointwise fractional interior witness on `Fin 3` with off-diagonal entries `1 / 2`. -/
theorem exists_fractional_clusterFractionalFlow :
    ∃ w : Fin 3 → Fin 3 → ℝ, IsClusterFractionalFlow (Finset.univ : Finset (Fin 3)) w ∧
      w 0 1 = 1 / 2 ∧ w 0 1 ∉ ({0, 1} : Set ℝ) := by
  let w : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1 / 2
  exact ⟨w, ⟨fun i ↦ by simp [w], fun i j ↦ by dsimp [w]; split_ifs <;> constructor <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [w, Fin.sum_univ_three] <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [w, Fin.sum_univ_three] <;> norm_num⟩, by simp [w], by simp [w]⟩
private lemma exists_derangement_of_two_le_card {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) : ∃ π : Equiv.Perm α, ∀ a : α, π a ≠ a := by
  classical
  let k := Fintype.card α; have hk : 0 < k := by omega
  let e : α ≃ Fin k := Fintype.equivFin α
  let shift : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun i ↦ ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        ext; dsimp only; rw [Nat.mod_add_mod, show i + 1 + (k - 1) = i + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext; dsimp only; rw [Nat.mod_add_mod, show i + (k - 1) + 1 = i + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  refine ⟨e.trans (shift.trans e.symm), fun a hFix ↦ ?_⟩
  have hVal : ((e a).1 + 1) % k = (e a).1 :=
    congrArg Fin.val (show shift (e a) = e a by simpa [Equiv.trans_apply] using congrArg e hFix)
  have hlt := (e a).2
  by_cases hLast : (e a).1 + 1 < k
  · rw [Nat.mod_eq_of_lt hLast] at hVal; omega
  · rw [show (e a).1 + 1 = k by omega, Nat.mod_self] at hVal; omega

/-- Birkhoff–von Neumann integrality: whenever `H = ∅` or `2 ≤ H.card`, `clusterAssignmentBound I H`
is attained at a binary `{0, 1}`-flow. -/
theorem exists_binary_min_clusterFractionalFlow {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) (hH : H = ∅ ∨ 2 ≤ H.card) :
    ∃ w₀ : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsClusterFractionalFlow H w₀ ∧ (∀ i j, w₀ i j = 0 ∨ w₀ i j = 1) ∧
        (∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w₀ i j = clusterAssignmentBound I H) ∧
        ∀ w, IsClusterFractionalFlow H w →
          ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w₀ i j ≤
            ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w i j := by
  classical
  let obj := fun w : Fin (n + 1) → Fin (n + 1) → ℝ ↦
    ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * w i j
  rcases hH with rfl | hCard
  · let w₀ : Fin (n + 1) → Fin (n + 1) → ℝ := fun _ _ ↦ 0
    have hw₀ : IsClusterFractionalFlow ∅ w₀ := by simp [w₀]
    have hUniq : ∀ w, IsClusterFractionalFlow ∅ w → obj w = 0 := fun w hw ↦ by
      have hZ : ∀ i j, w i j = 0 := fun i j ↦ hw.eq_zero_of_notMem (Or.inl (Finset.notMem_empty i))
      simp [obj, hZ]
    have hB : ∀ z ∈ obj '' {w | IsClusterFractionalFlow ∅ w}, 0 ≤ z := by
      rintro _ ⟨w, hw, rfl⟩; rw [hUniq w hw]
    have hBound : clusterAssignmentBound I ∅ = 0 := le_antisymm
      (csInf_le ⟨0, hB⟩ ⟨w₀, hw₀, hUniq w₀ hw₀⟩) (le_csInf ⟨0, w₀, hw₀, hUniq w₀ hw₀⟩ hB)
    exact ⟨w₀, hw₀, fun _ _ ↦ Or.inl rfl, by rw [hBound]; simp [w₀],
      fun w hw ↦ by change obj w₀ ≤ obj w; rw [hUniq w₀ hw₀, hUniq w hw]⟩
  · let α := {v : Fin (n + 1) // v ∈ H}; let aCost : α → α → ℝ := fun a b ↦ I.cost a.1 b.1
    have hαCard : 2 ≤ Fintype.card α := by simpa [α, Fintype.card_coe] using hCard
    obtain ⟨π₀, hπ₀⟩ := exists_derangement_of_two_le_card (α := α) hαCard
    obtain ⟨m, hmMin⟩ := BipartiteAssignment.exists_isMinWeightMatching_of_exists aCost
      ⟨π₀, fun a ↦ (hπ₀ a).symm⟩
    let w₀ : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦
      if hi : i ∈ H then
        if hj : j ∈ H then BipartiteAssignment.indicatorMatching (K := ℝ) m ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0
    have hw₀Diag : ∀ i, w₀ i i = 0 := fun i ↦ by
      by_cases hi : i ∈ H
      · simp only [w₀, hi, ↓reduceDIte, BipartiteAssignment.indicatorMatching_def]
        exact ite_eq_right_iff.mpr fun hEq ↦ (hmMin.1 ⟨i, hi⟩ hEq).elim
      · simp [w₀, hi]
    have hw₀Bin : ∀ i j, w₀ i j = 0 ∨ w₀ i j = 1 := fun i j ↦ by
      dsimp only [w₀]; split_ifs
      · rw [BipartiteAssignment.indicatorMatching_def]; split_ifs <;> simp
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hw₀Bnd : ∀ i j, 0 ≤ w₀ i j ∧ w₀ i j ≤ 1 := fun i j ↦ by
      rcases hw₀Bin i j with h | h <;> [rw [h]; rw [h]] <;> norm_num
    have hIndFrac := BipartiteAssignment.isFractionalPerfectMatching_indicatorMatching
      (K := ℝ) hmMin.1
    have hw₀In : ∀ j, ∑ i ∈ Finset.univ.erase j, w₀ i j = if j ∈ H then 1 else 0 := fun j ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hw₀Diag j, sub_zero]
      by_cases hj : j ∈ H
      · simp only [hj, ↓reduceIte]
        rw [(Finset.sum_subset (Finset.subset_univ H) fun i _ hi ↦ by simp [w₀, hi]).symm,
          ← Finset.sum_attach H, ← Finset.univ_eq_attach]
        exact (Finset.sum_congr rfl fun a _ ↦ by simp [w₀, a.2, hj]).trans (hIndFrac.2.2.2 ⟨j, hj⟩)
      · simp [w₀, hj]
    have hw₀Out : ∀ i, ∑ j ∈ Finset.univ.erase i, w₀ i j = if i ∈ H then 1 else 0 := fun i ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hw₀Diag i, sub_zero]
      by_cases hi : i ∈ H
      · simp only [hi, ↓reduceIte]
        rw [(Finset.sum_subset (Finset.subset_univ H) fun j _ hj ↦ by simp [w₀, hi, hj]).symm,
          ← Finset.sum_attach H, ← Finset.univ_eq_attach]
        exact (Finset.sum_congr rfl fun b _ ↦ by simp [w₀, hi, b.2]).trans (hIndFrac.2.2.1 ⟨i, hi⟩)
      · simp [w₀, hi]
    have hw₀Flow : IsClusterFractionalFlow H w₀ := ⟨hw₀Diag, hw₀Bnd, hw₀In, hw₀Out⟩
    have hObjEq : ∀ w, IsClusterFractionalFlow H w →
        obj w = ∑ a : α, ∑ b : α, aCost a b * w a.1 b.1 := fun w hw ↦ by
      have hFull : obj w = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), I.cost i j * w i j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hw.1 i, mul_zero, sub_zero]
      have hOuter : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), I.cost i j * w i j =
          ∑ i ∈ H, ∑ j ∈ H, I.cost i j * w i j := by
        trans ∑ i ∈ H, ∑ j : Fin (n + 1), I.cost i j * w i j
        · exact (Finset.sum_subset (Finset.subset_univ H) fun i _ hi ↦
            Finset.sum_eq_zero fun j _ ↦ by rw [hw.eq_zero_of_notMem (Or.inl hi), mul_zero]).symm
        · exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset (Finset.subset_univ H)
            fun j _ hj ↦ by rw [hw.eq_zero_of_notMem (Or.inr hj), mul_zero]).symm
      rw [hFull, hOuter, ← Finset.sum_attach H, ← Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_attach H, ← Finset.univ_eq_attach]
    have hw₀Weight : obj w₀ = BipartiteAssignment.matchingWeight aCost m := by
      rw [hObjEq w₀ hw₀Flow, ← BipartiteAssignment.sum_mul_indicatorMatching aCost m]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp [w₀, a.2, b.2]
    have hMinAll : ∀ w, IsClusterFractionalFlow H w → obj w₀ ≤ obj w := fun w hw ↦ by
      have hxSub : BipartiteAssignment.IsFractionalPerfectMatching (· ≠ ·)
          (fun a b : α ↦ w a.1 b.1) := by
        refine ⟨fun a b ↦ (hw.2.1 a.1 b.1).1, fun a b hNotR ↦ not_ne_iff.mp hNotR ▸ hw.1 a.1,
          fun a ↦ ?_, fun b ↦ ?_⟩
        · have hOut := hw.2.2.2 a.1; simp only [a.2, ↓reduceIte] at hOut
          have hFull : ∑ j : Fin (n + 1), w a.1 j = 1 := by
            rw [← hOut, Finset.sum_erase_eq_sub (Finset.mem_univ a.1), hw.1 a.1, sub_zero]
          change ∑ b : α, w a.1 b.1 = 1
          rw [Finset.univ_eq_attach, Finset.sum_attach H,
            Finset.sum_subset (Finset.subset_univ H) fun j _ hj ↦ hw.eq_zero_of_notMem (Or.inr hj),
            hFull]
        · have hIn := hw.2.2.1 b.1; simp only [b.2, ↓reduceIte] at hIn
          have hFull : ∑ i : Fin (n + 1), w i b.1 = 1 := by
            rw [← hIn, Finset.sum_erase_eq_sub (Finset.mem_univ b.1), hw.1 b.1, sub_zero]
          change ∑ a : α, w a.1 b.1 = 1
          rw [Finset.univ_eq_attach, Finset.sum_attach H (fun i ↦ w i b.1),
            Finset.sum_subset (Finset.subset_univ H) fun i _ hi ↦ hw.eq_zero_of_notMem (Or.inl hi),
            hFull]
      rw [hw₀Weight, hObjEq w hw]
      exact BipartiteAssignment.matchingWeight_le_sum_of_isFractionalPerfectMatching hmMin hxSub
    have hB : ∀ z ∈ obj '' {w | IsClusterFractionalFlow H w}, obj w₀ ≤ z := by
      rintro _ ⟨w, hw, rfl⟩; exact hMinAll w hw
    exact ⟨w₀, hw₀Flow, hw₀Bin, le_antisymm (le_csInf ⟨obj w₀, w₀, hw₀Flow, rfl⟩ hB)
      (csInf_le ⟨obj w₀, hB⟩ ⟨w₀, hw₀Flow, rfl⟩), hMinAll⟩

/-! ### 3. Precedence-Constrained TSP Subproblem and Continuous-`po` MIP Equivalence -/

/-- Combinatorial feasibility of a single-trip customer sequence `route` on node cluster `H`. -/
def IsClusterTour {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1)))
    (route : List (Fin (n + 1))) : Prop :=
  (H = ∅ ∧ route = []) ∨ (0 ∈ H ∧ 2 ≤ H.card ∧ (∀ v ∈ route, v ≠ 0) ∧ route.Nodup ∧
    (∀ v, v ∈ route ↔ v ∈ H.erase 0) ∧ RespectsPrecedenceOnList I.andPred route)
theorem isClusterTour_def {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1)))
    (route : List (Fin (n + 1))) :
    IsClusterTour I H route = ((H = ∅ ∧ route = []) ∨ (0 ∈ H ∧ 2 ≤ H.card ∧ (∀ v ∈ route, v ≠ 0) ∧
      route.Nodup ∧ (∀ v, v ∈ route ↔ v ∈ H.erase 0) ∧ RespectsPrecedenceOnList I.andPred route)) :=
  rfl
@[simp, grind =] theorem isClusterTour_iff {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {route : List (Fin (n + 1))} :
    IsClusterTour I H route ↔ (H = ∅ ∧ route = []) ∨ (0 ∈ H ∧ 2 ≤ H.card ∧ (∀ v ∈ route, v ≠ 0) ∧
      route.Nodup ∧ (∀ v, v ∈ route ↔ v ∈ H.erase 0) ∧ RespectsPrecedenceOnList I.andPred route) :=
  Iff.rfl

/-- Optimal precedence-constrained TSP travel cost on cluster `H`. -/
noncomputable def clusterOptimalCost {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) : ℝ := sInf (tripCost I.cost '' {route | IsClusterTour I H route})
theorem clusterOptimalCost_def {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1))) :
    clusterOptimalCost I H = sInf (tripCost I.cost '' {route | IsClusterTour I H route}) := rfl
@[simp, grind =] theorem clusterOptimalCost_apply {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) :
    clusterOptimalCost I H = sInf (tripCost I.cost '' {route | IsClusterTour I H route}) := rfl

theorem clusterOptimalCost_empty {n : ℕ} (I : RoutingInstance n) : clusterOptimalCost I ∅ = 0 := by
  have hSet : {route | IsClusterTour I ∅ route} = {[]} := by ext route; simp [IsClusterTour]
  rw [clusterOptimalCost_def, hSet, Set.image_singleton, tripCost_nil, csInf_singleton]

/-- The set of valid cluster tours on `H` is finite because every valid tour is duplicate-free. -/
theorem finite_isClusterTour {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1))) :
    {route | IsClusterTour I H route}.Finite := by
  refine (List.finite_length_le (Fin (n + 1)) (n + 1)).subset fun route hTour ↦ ?_
  rcases hTour with ⟨_, rfl⟩ | ⟨_, _, _, hNodup, _, _⟩ <;> [simp; simpa using hNodup.length_le_card]

theorem clusterOptimalCost_le_of_isClusterTour {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {route : List (Fin (n + 1))} (hTour : IsClusterTour I H route) :
    clusterOptimalCost I H ≤ tripCost I.cost route :=
  csInf_le ((finite_isClusterTour I H).image (tripCost I.cost)).bddBelow ⟨route, hTour, rfl⟩

/-- Whenever `{route | IsClusterTour I H route}` is nonempty, an optimal tour attains
`clusterOptimalCost I H`. -/
theorem exists_optimal_clusterTour {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} (hNe : {route | IsClusterTour I H route}.Nonempty) :
    ∃ route, IsClusterTour I H route ∧ tripCost I.cost route = clusterOptimalCost I H ∧
      ∀ route', IsClusterTour I H route' → tripCost I.cost route ≤ tripCost I.cost route' := by
  have hImgFin := (finite_isClusterTour I H).image (tripCost I.cost)
  rcases hImgFin.isCompact.isClosed.csInf_mem (hNe.image (tripCost I.cost)) hImgFin.bddBelow
    with ⟨route, hTour, hEq⟩
  exact ⟨route, hTour, hEq, fun route' hTour' ↦ hEq ▸ clusterOptimalCost_le_of_isClusterTour hTour'⟩

/-- Universal subproblem feasibility under an acyclic AND-precedence relation. -/
theorem exists_isClusterTour_of_acyclic {n : ℕ} {I : RoutingInstance n}
    (hAcyc : IsAcyclicAndPred I.andPred) {H : Finset (Fin (n + 1))}
    (h0H : 0 ∈ H) (hCard : 2 ≤ H.card) : {route | IsClusterTour I H route}.Nonempty := by
  obtain ⟨L, _, hNodup, hCover, _, hResp, _⟩ := hAcyc.exists_topological_list
  refine ⟨L.filter (· ∈ H.erase 0), Or.inr ⟨h0H, hCard, fun v hv ↦ ?_, hNodup.filter _,
    fun v ↦ ?_, hResp.filter hNodup _⟩⟩
  · exact (Finset.mem_erase.mp (by simpa using (List.mem_filter.mp hv).2)).1
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hCover v (Finset.mem_erase.mp hv).1, hv⟩⟩
/-- Cyclic successor along the depot-framed tour `0 :: route`. -/
def tourSucc {n : ℕ} (route : List (Fin (n + 1))) (i : Fin (n + 1)) : Fin (n + 1) :=
  let framed := 0 :: route
  if h : framed.idxOf i + 1 < framed.length then framed[framed.idxOf i + 1] else 0
theorem tourSucc_eq {n : ℕ} (route : List (Fin (n + 1))) (i : Fin (n + 1)) :
    tourSucc route i = if h : (0 :: route).idxOf i + 1 < (0 :: route).length then
      (0 :: route)[(0 :: route).idxOf i + 1] else 0 := rfl

/-- Arc-indicator flow `tourFlow route i j ∈ {0, 1}` along the depot-framed tour `0 :: route`. -/
def tourFlow {n : ℕ} (route : List (Fin (n + 1))) (i j : Fin (n + 1)) : ℝ :=
  if route = [] then 0 else if i ∈ (0 :: route).toFinset ∧ j = tourSucc route i then 1 else 0
theorem tourFlow_def {n : ℕ} (route : List (Fin (n + 1))) (i j : Fin (n + 1)) :
    tourFlow route i j = if route = [] then 0
      else if i ∈ (0 :: route).toFinset ∧ j = tourSucc route i then 1 else 0 := rfl
private lemma framed_tour_props {n : ℕ} {H : Finset (Fin (n + 1))} {route : List (Fin (n + 1))}
    (h0H : 0 ∈ H) (hCard : 2 ≤ H.card) (hNo0 : ∀ v ∈ route, v ≠ 0) (hNodup : route.Nodup)
    (hMem : ∀ v, v ∈ route ↔ v ∈ H.erase 0) :
    route ≠ [] ∧ (0 :: route).Nodup ∧ (∀ v, v ∈ (0 :: route) ↔ v ∈ H) ∧
      (0 :: route).toFinset = H ∧ (0 :: route).length = H.card ∧
      ∀ i j, tourFlow route i j = if i ∈ H ∧ j = tourSucc route i then 1 else 0 := by
  have hNe : route ≠ [] := fun hNil ↦ by
    have hSub : H.erase 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have := (hMem v).mpr hv; simp [hNil] at this
    have := Finset.card_erase_of_mem h0H; rw [hSub] at this; simp at this; omega
  have hLNodup : (0 :: route).Nodup := List.nodup_cons.mpr ⟨fun h0 ↦ hNo0 0 h0 rfl, hNodup⟩
  have hLMem : ∀ v, v ∈ (0 :: route) ↔ v ∈ H := fun v ↦ by
    simp only [List.mem_cons]
    by_cases hv0 : v = 0
    · subst hv0; simp [h0H]
    · simp [hv0, hMem v, Finset.mem_erase]
  have hLFin : (0 :: route).toFinset = H := by ext v; rw [List.mem_toFinset]; exact hLMem v
  exact ⟨hNe, hLNodup, hLMem, hLFin, by rw [← hLFin, List.toFinset_card_of_nodup hLNodup],
    fun i j ↦ by simp [tourFlow, hNe, hLFin]⟩
private lemma chainAdjSum {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ L : List (Fin (n + 1)), L.Nodup →
      ∑ i ∈ L.toFinset, (if h : L.idxOf i + 1 < L.length then c i L[L.idxOf i + 1] else c i 0) =
      match L with
      | [] => 0 | [a] => c a 0
      | a :: b :: rest => c a b + chainCost c (b :: rest) + c ((b :: rest).getLast (by simp)) 0
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: rest, hNodup => by
    rcases List.nodup_cons.mp hNodup with ⟨haNot, hNodupTail⟩
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using haNot)]
    have hTail : ∑ i ∈ (b :: rest).toFinset,
        (if h : (a :: b :: rest).idxOf i + 1 < (a :: b :: rest).length then
          c i (a :: b :: rest)[(a :: b :: rest).idxOf i + 1] else c i 0) =
        ∑ i ∈ (b :: rest).toFinset, (if h : (b :: rest).idxOf i + 1 < (b :: rest).length then
          c i (b :: rest)[(b :: rest).idxOf i + 1] else c i 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hia : i ≠ a := fun hEq ↦ haNot (hEq ▸ List.mem_toFinset.mp hi)
        simp [List.idxOf_cons_ne _ hia.symm]
    rw [show (if h : (a :: b :: rest).idxOf a + 1 < (a :: b :: rest).length then
        c a (a :: b :: rest)[(a :: b :: rest).idxOf a + 1] else c a 0) = c a b by simp,
      hTail, chainAdjSum c (b :: rest) hNodupTail]
    cases rest with
    | nil => simp
    | cons d ds => simp only [chainCost_cons_cons, List.getLast_cons (List.cons_ne_nil d ds)]; ring

/-- Properties of `tourFlow route`: fractional flow feasibility, binary entries, and cost
equality with `tripCost I.cost route`. -/
theorem tourFlow_props {n : ℕ} {I : RoutingInstance n} {H : Finset (Fin (n + 1))}
    {route : List (Fin (n + 1))} (hTour : IsClusterTour I H route) :
    IsClusterFractionalFlow H (tourFlow route) ∧
      (∀ i j, tourFlow route i j = 0 ∨ tourFlow route i j = 1) ∧
      ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * tourFlow route i j = tripCost I.cost route := by
  rcases hTour with ⟨rfl, rfl⟩ | ⟨h0H, hCard, hNo0, hNodup, hMem, _⟩
  · exact ⟨by simp [tourFlow], fun _ _ ↦ Or.inl rfl, by simp [tourFlow]⟩
  · obtain ⟨hNe, hLNodup, hLMem, hLFin, hLLen0, hEqFlow⟩ :=
      framed_tour_props h0H hCard hNo0 hNodup hMem
    let L := 0 :: route; have hLLen : L.length = H.card := hLLen0
    have hSuccMem : ∀ i ∈ H, tourSucc route i ∈ H ∧ tourSucc route i ≠ i := fun i hi ↦ by
      have hIdxLt : L.idxOf i < L.length := List.idxOf_lt_length_of_mem ((hLMem i).mpr hi)
      have hGetIdx : L[L.idxOf i] = i := List.getElem_idxOf hIdxLt
      rw [tourSucc_eq]
      change (if h : L.idxOf i + 1 < L.length then L[L.idxOf i + 1] else 0) ∈ H ∧
        (if h : L.idxOf i + 1 < L.length then L[L.idxOf i + 1] else 0) ≠ i
      split_ifs with hNext
      · refine ⟨(hLMem _).mp (List.getElem_mem hNext), fun hEq ↦ ?_⟩
        have := (hLNodup.getElem_inj_iff).mp (hEq.trans hGetIdx.symm); omega
      · refine ⟨h0H, fun h0Eq ↦ ?_⟩; subst h0Eq; have : L.idxOf 0 = 0 := by simp [L]
        omega
    have hDiag : ∀ i, tourFlow route i i = 0 := fun i ↦ by
      rw [hEqFlow i i]; split_ifs with hC
      · exact ((hSuccMem i hC.1).2 hC.2.symm).elim
      · rfl
    have hBin : ∀ i j, tourFlow route i j = 0 ∨ tourFlow route i j = 1 := fun i j ↦ by
      rw [hEqFlow]; split_ifs <;> simp
    have hBnd : ∀ i j, 0 ≤ tourFlow route i j ∧ tourFlow route i j ≤ 1 := fun i j ↦ by
      rcases hBin i j with h | h <;> [rw [h]; rw [h]] <;> norm_num
    have hOut : ∀ i, ∑ j ∈ Finset.univ.erase i, tourFlow route i j = if i ∈ H then 1 else 0 :=
      fun i ↦ by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hDiag i, sub_zero]
        simp_rw [hEqFlow i]; by_cases hi : i ∈ H <;> simp [hi]
    have hSuccInj : ∀ i₁ ∈ H, ∀ i₂ ∈ H, tourSucc route i₁ = tourSucc route i₂ → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ hEqS
      have hLt₁ : L.idxOf i₁ < L.length := List.idxOf_lt_length_of_mem ((hLMem i₁).mpr hi₁)
      have hLt₂ : L.idxOf i₂ < L.length := List.idxOf_lt_length_of_mem ((hLMem i₂).mpr hi₂)
      have hGet₁ : L[L.idxOf i₁] = i₁ := List.getElem_idxOf hLt₁
      have hGet₂ : L[L.idxOf i₂] = i₂ := List.getElem_idxOf hLt₂
      rw [tourSucc_eq, tourSucc_eq] at hEqS
      change (if h : L.idxOf i₁ + 1 < L.length then L[L.idxOf i₁ + 1] else 0) =
        (if h : L.idxOf i₂ + 1 < L.length then L[L.idxOf i₂ + 1] else 0) at hEqS
      have h0At0 : L[0]'(by omega) = 0 := rfl
      split_ifs at hEqS with hN₁ hN₂ hN₂
      · have hEqIdx : L.idxOf i₁ = L.idxOf i₂ := by
          have := (hLNodup.getElem_inj_iff).mp hEqS; omega
        exact hGet₁.symm.trans ((by simp [hEqIdx] : _ = L[L.idxOf i₂]).trans hGet₂)
      · exact (by have := (hLNodup.getElem_inj_iff).mp (hEqS.trans h0At0.symm); omega : False).elim
      · exact (by have := (hLNodup.getElem_inj_iff).mp (h0At0.trans hEqS).symm; omega : False).elim
      · have hEqIdx : L.idxOf i₁ = L.idxOf i₂ := by omega
        exact hGet₁.symm.trans ((by simp [hEqIdx] : _ = L[L.idxOf i₂]).trans hGet₂)
    have hIn : ∀ j, ∑ i ∈ Finset.univ.erase j, tourFlow route i j = if j ∈ H then 1 else 0 :=
      fun j ↦ by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hDiag j, sub_zero]
        simp_rw [fun i ↦ hEqFlow i j]
        by_cases hj : j ∈ H
        · simp only [hj, ↓reduceIte]
          let g : {v // v ∈ H} → {v // v ∈ H} := fun a ↦ ⟨tourSucc route a.1, (hSuccMem a.1 a.2).1⟩
          have hgInj : Function.Injective g := fun a₁ a₂ hEq ↦
            Subtype.ext (hSuccInj a₁.1 a₁.2 a₂.1 a₂.2 (congrArg Subtype.val hEq))
          obtain ⟨a₀, ha₀⟩ := (Finite.injective_iff_surjective.mp hgInj) ⟨j, hj⟩
          have ha₀Val : tourSucc route a₀.1 = j := congrArg Subtype.val ha₀
          have hIff : ∀ i, (i ∈ H ∧ j = tourSucc route i) ↔ i = a₀.1 := fun i ↦
            ⟨fun ⟨hi, hEq⟩ ↦ hSuccInj i hi a₀.1 a₀.2 (hEq.symm.trans ha₀Val.symm),
              fun hEq ↦ hEq ▸ ⟨a₀.2, ha₀Val.symm⟩⟩
          simp_rw [hIff]; simp
        · simp [hj, show ∀ i, ¬(i ∈ H ∧ j = tourSucc route i) from
            fun i ⟨hi, hEq⟩ ↦ hj (hEq ▸ (hSuccMem i hi).1)]
    have hCostEq : ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * tourFlow route i j =
        tripCost I.cost route := by
      have hStep1 : ∑ i, ∑ j ∈ Finset.univ.erase i, I.cost i j * tourFlow route i j =
          ∑ i ∈ H, I.cost i (tourSucc route i) := by
        rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hDiag i, mul_zero, sub_zero]]
        simp_rw [hEqFlow]
        trans ∑ i ∈ H, ∑ j : Fin (n + 1),
            I.cost i j * (if i ∈ H ∧ j = tourSucc route i then 1 else 0)
        · exact (Finset.sum_subset (Finset.subset_univ H) fun i _ hi ↦ by simp [hi]).symm
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, mul_ite]
      have hTS : ∑ i ∈ L.toFinset, I.cost i (tourSucc route i) =
          ∑ i ∈ L.toFinset, (if h : L.idxOf i + 1 < L.length then I.cost i L[L.idxOf i + 1]
            else I.cost i 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [tourSucc_eq]; split_ifs <;> rfl
      rw [hStep1, ← hLFin, hTS, chainAdjSum I.cost L hLNodup]
      cases route with
      | nil => exact (hNe rfl).elim
      | cons v vs => rw [tripCost_def]
    exact ⟨⟨hDiag, hBnd, hIn, hOut⟩, hBin, hCostEq⟩

/-- On clusters of size at least `3`, `tourFlow route` has no 2-cycles on distinct nodes. -/
theorem tourFlow_no_two_cycle {n : ℕ} {I : RoutingInstance n} {H : Finset (Fin (n + 1))}
    {route : List (Fin (n + 1))} (hCard3 : 3 ≤ H.card) (hTour : IsClusterTour I H route)
    {i j : Fin (n + 1)} (hij : i ≠ j) : tourFlow route i j + tourFlow route j i ≤ 1 := by
  rcases hTour with ⟨rfl, _⟩ | ⟨h0H, hCard, hNo0, hNodup, hMem, _⟩; · simp at hCard3
  obtain ⟨_, hLNodup, hLMem, _, hLLen0, hEqFlow⟩ := framed_tour_props h0H hCard hNo0 hNodup hMem
  let L := 0 :: route; have hLLen : L.length = H.card := hLLen0
  by_contra hGt; rw [hEqFlow i j, hEqFlow j i] at hGt
  have hBoth : (i ∈ H ∧ j = tourSucc route i) ∧ (j ∈ H ∧ i = tourSucc route j) := by
    split_ifs at hGt <;> first | exact ⟨‹_›, ‹_›⟩ | linarith
  obtain ⟨⟨hiH, hijS⟩, ⟨hjH, hjiS⟩⟩ := hBoth
  have hLtI : L.idxOf i < L.length := List.idxOf_lt_length_of_mem ((hLMem i).mpr hiH)
  have hLtJ : L.idxOf j < L.length := List.idxOf_lt_length_of_mem ((hLMem j).mpr hjH)
  rw [tourSucc_eq] at hijS hjiS
  change j = if h : L.idxOf i + 1 < L.length then L[L.idxOf i + 1] else 0 at hijS
  change i = if h : L.idxOf j + 1 < L.length then L[L.idxOf j + 1] else 0 at hjiS
  have hIdx0 : L.idxOf 0 = 0 := by simp [L]
  split_ifs at hijS with hNI <;> split_ifs at hjiS with hNJ
  · have h1 : L.idxOf L[L.idxOf i + 1] = _ := hLNodup.idxOf_getElem (L.idxOf i + 1) hNI
    have h2 : L.idxOf L[L.idxOf j + 1] = _ := hLNodup.idxOf_getElem (L.idxOf j + 1) hNJ
    rw [← hijS] at h1; rw [← hjiS] at h2; omega
  · have h1 : L.idxOf L[1] = 1 := hLNodup.idxOf_getElem 1 (by omega)
    simp only [hjiS, hIdx0, zero_add] at hijS; have : L.idxOf j = 1 := hijS ▸ h1; omega
  · have h1 : L.idxOf L[1] = 1 := hLNodup.idxOf_getElem 1 (by omega)
    simp only [hijS, hIdx0, zero_add] at hjiS; have : L.idxOf i = 1 := hjiS ▸ h1; omega
  · exact hij (hjiS.trans hijS.symm)

/-- Every valid cluster tour's travel cost bounds `clusterAssignmentBound I H` from above. -/
theorem clusterAssignmentBound_le_tripCost {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {route : List (Fin (n + 1))} (hTour : IsClusterTour I H route) :
    clusterAssignmentBound I H ≤ tripCost I.cost route := by
  have hH : H = ∅ ∨ 2 ≤ H.card := by
    rcases hTour with ⟨rfl, _⟩ | ⟨_, hCard, _⟩ <;> [exact Or.inl rfl; exact Or.inr hCard]
  obtain ⟨w₀, _, _, hw₀Bound, hw₀Min⟩ := exists_binary_min_clusterFractionalFlow I H hH
  obtain ⟨hFlow, _, hCostEq⟩ := tourFlow_props hTour
  rw [← hw₀Bound, ← hCostEq]; exact hw₀Min (tourFlow route) hFlow

/-- `clusterAssignmentBound I H` underestimates `clusterOptimalCost I H` whenever feasible. -/
theorem clusterAssignmentBound_le_clusterOptimalCost {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} (hNe : {route | IsClusterTour I H route}.Nonempty) :
    clusterAssignmentBound I H ≤ clusterOptimalCost I H := by
  obtain ⟨route, hTour, hOpt, _⟩ := exists_optimal_clusterTour hNe
  exact hOpt ▸ clusterAssignmentBound_le_tripCost hTour

/-- Literal printed single-trip subproblem MIP constraints on cluster `H` (including `j = 0` and
`i = j` in the MTZ inequality `1 ≤ po j - po i + M * (1 - y i j)`). -/
def IsLiteralSubproblemMipFeasible {n : ℕ} (I : RoutingInstance n) (H : Finset (Fin (n + 1)))
    (M : ℝ) (y : Fin (n + 1) → Fin (n + 1) → ℝ) (po : Fin (n + 1) → ℝ) : Prop :=
  (∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧
    (∀ j ∈ H, ∑ i : Fin (n + 1), y i j = 1) ∧ (∀ i ∈ H, ∑ j : Fin (n + 1), y i j = 1) ∧
    (∀ i ∈ H, ∀ j ∈ H, 1 ≤ po j - po i + M * (1 - y i j)) ∧
    (∀ i ∈ H, ∀ j ∈ H, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
    (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j
theorem isLiteralSubproblemMipFeasible_def {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) (M : ℝ) (y : Fin (n + 1) → Fin (n + 1) → ℝ) (po : Fin (n + 1) → ℝ) :
    IsLiteralSubproblemMipFeasible I H M y po = ((∀ i j, y i j = 0 ∨ y i j = 1) ∧
      (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧ (∀ j ∈ H, ∑ i : Fin (n + 1), y i j = 1) ∧
      (∀ i ∈ H, ∑ j : Fin (n + 1), y i j = 1) ∧
      (∀ i ∈ H, ∀ j ∈ H, 1 ≤ po j - po i + M * (1 - y i j)) ∧
      (∀ i ∈ H, ∀ j ∈ H, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
      (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j) := rfl
@[simp, grind =] theorem isLiteralSubproblemMipFeasible_iff {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {M : ℝ} {y : Fin (n + 1) → Fin (n + 1) → ℝ} {po : Fin (n + 1) → ℝ} :
    IsLiteralSubproblemMipFeasible I H M y po ↔ (∀ i j, y i j = 0 ∨ y i j = 1) ∧
      (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧ (∀ j ∈ H, ∑ i : Fin (n + 1), y i j = 1) ∧
      (∀ i ∈ H, ∑ j : Fin (n + 1), y i j = 1) ∧
      (∀ i ∈ H, ∀ j ∈ H, 1 ≤ po j - po i + M * (1 - y i j)) ∧
      (∀ i ∈ H, ∀ j ∈ H, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
      (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j := Iff.rfl

/-- Including `j = 0` in the MTZ constraint makes the literal subproblem MIP infeasible whenever
`0 ∈ H`. -/
theorem not_exists_isLiteralSubproblemMipFeasible {n : ℕ} (I : RoutingInstance n)
    {H : Finset (Fin (n + 1))} (h0H : 0 ∈ H) (M : ℝ) :
    ¬ ∃ y po, IsLiteralSubproblemMipFeasible I H M y po := by
  rintro ⟨y, po, hyBin, hySupp, hyIn, hyOut, hMTZ, _, _, _⟩
  have hInH : ∀ j ∈ H, ∑ i ∈ H, y i j = 1 := fun j hj ↦
    (Finset.sum_subset (Finset.subset_univ H) fun i _ hi ↦ hySupp i j (Or.inl hi)).trans (hyIn j hj)
  have hOutH : ∀ i ∈ H, ∑ j ∈ H, y i j = 1 := fun i hi ↦
    (Finset.sum_subset (Finset.subset_univ H)
      fun j _ hj ↦ hySupp i j (Or.inr hj)).trans (hyOut i hi)
  have hSumLe : ∑ i ∈ H, ∑ j ∈ H, y i j ≤ ∑ i ∈ H, ∑ j ∈ H, (y i j * po j - y i j * po i) :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
      rcases hyBin i j with h0 | h1; · simp [h0]
      · have hM := hMTZ i hi j hj; rw [h1] at hM ⊢; linarith
  have hLHS : ∑ i ∈ H, ∑ j ∈ H, y i j = (H.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ hOutH i hi]; simp
  have hRHS : ∑ i ∈ H, ∑ j ∈ H, (y i j * po j - y i j * po i) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ H, ∑ j ∈ H, y i j * po j = ∑ j ∈ H, po j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [← Finset.sum_mul, hInH j hj, one_mul]
    have h2 : ∑ i ∈ H, ∑ j ∈ H, y i j * po i = ∑ i ∈ H, po i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.sum_mul, hOutH i hi, one_mul]
    linarith
  have hCardPos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0H⟩
  linarith

/-- Repaired single-trip TSP-AND subproblem MIP on active cluster `H` with continuous position
variables `po : Fin (n + 1) → ℝ` and MTZ restricted to customer targets `j ∈ H.erase 0`, `i ≠ j`. -/
def IsSubproblemMipFeasible {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) (M : ℝ)
    (y : Fin (n + 1) → Fin (n + 1) → ℝ) (po : Fin (n + 1) → ℝ) : Prop :=
  (∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, y i i = 0) ∧
    (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧
    (∀ j ∈ H, ∑ i ∈ H.erase j, y i j = 1) ∧ (∀ i ∈ H, ∑ j ∈ H.erase i, y i j = 1) ∧
    (∀ i ∈ H, ∀ j ∈ H.erase 0, i ≠ j → po i + 1 ≤ po j + M * (1 - y i j)) ∧
    (∀ i ∈ H.erase 0, ∀ j ∈ H.erase 0, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
    (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j

theorem isSubproblemMipFeasible_def {n : ℕ} (I : RoutingInstance n)
    (H : Finset (Fin (n + 1))) (M : ℝ)
    (y : Fin (n + 1) → Fin (n + 1) → ℝ) (po : Fin (n + 1) → ℝ) :
    IsSubproblemMipFeasible I H M y po =
      ((∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, y i i = 0) ∧
        (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧
        (∀ j ∈ H, ∑ i ∈ H.erase j, y i j = 1) ∧ (∀ i ∈ H, ∑ j ∈ H.erase i, y i j = 1) ∧
        (∀ i ∈ H, ∀ j ∈ H.erase 0, i ≠ j → po i + 1 ≤ po j + M * (1 - y i j)) ∧
        (∀ i ∈ H.erase 0, ∀ j ∈ H.erase 0, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
        (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j) := rfl

@[simp, grind =] theorem isSubproblemMipFeasible_iff {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {M : ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → ℝ} {po : Fin (n + 1) → ℝ} :
    IsSubproblemMipFeasible I H M y po ↔
      (∀ i j, y i j = 0 ∨ y i j = 1) ∧ (∀ i, y i i = 0) ∧
        (∀ i j, (i ∉ H ∨ j ∉ H) → y i j = 0) ∧
        (∀ j ∈ H, ∑ i ∈ H.erase j, y i j = 1) ∧ (∀ i ∈ H, ∑ j ∈ H.erase i, y i j = 1) ∧
        (∀ i ∈ H, ∀ j ∈ H.erase 0, i ≠ j → po i + 1 ≤ po j + M * (1 - y i j)) ∧
        (∀ i ∈ H.erase 0, ∀ j ∈ H.erase 0, i ∈ I.andPred j → po i + 1 ≤ po j) ∧
        (∀ i ∈ H, 1 ≤ po i ∧ po i ≤ (H.card : ℝ)) ∧ ∀ j, 0 ≤ po j := Iff.rfl

private lemma clusterTour_to_subproblemMip {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {M : ℝ} (hM : (H.card : ℝ) ≤ M)
    {route : List (Fin (n + 1))} (h0H : 0 ∈ H) (hTour : IsClusterTour I H route) :
    ∃ y po, IsSubproblemMipFeasible I H M y po ∧
      ∑ i, ∑ j, I.cost i j * y i j = tripCost I.cost route := by
  rcases hTour with ⟨rfl, _⟩ | ⟨_, hCard, hNo0, hNodup, hMem, hResp⟩
  · exact (Finset.notMem_empty 0 h0H).elim
  · obtain ⟨hFlow, hBin, hCostErase⟩ :=
      tourFlow_props (I := I) (Or.inr ⟨h0H, hCard, hNo0, hNodup, hMem, hResp⟩)
    obtain ⟨_, hLNodup, hLMem, _, hLLen, hEqFlow⟩ := framed_tour_props h0H hCard hNo0 hNodup hMem
    let L := 0 :: route
    let po : Fin (n + 1) → ℝ := fun i ↦ if i ∈ H then ((L.idxOf i : ℝ) + 1) else 0
    refine ⟨tourFlow route, po, ⟨hBin, hFlow.1, fun i j hOut ↦ hFlow.eq_zero_of_notMem hOut,
      ?_, ?_, ?_, ?_, ?_, fun j ↦ by dsimp [po]; split_ifs <;> positivity⟩, ?_⟩
    · intro j hj; have hIn := hFlow.2.2.1 j; simp only [hj, ↓reduceIte] at hIn; rw [← hIn]
      exact Finset.sum_subset (Finset.erase_subset_erase j (Finset.subset_univ H))
        fun i hiU hiNot ↦ hFlow.eq_zero_of_notMem (Or.inl fun hiH ↦
          hiNot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hiU).1, hiH⟩))
    · intro i hi; have hOut := hFlow.2.2.2 i; simp only [hi, ↓reduceIte] at hOut; rw [← hOut]
      exact Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ H))
        fun j hjU hjNot ↦ hFlow.eq_zero_of_notMem (Or.inr fun hjH ↦
          hjNot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjU).1, hjH⟩))
    · intro i hi j hjErase _
      rcases Finset.mem_erase.mp hjErase with ⟨hj0, hjH⟩
      have hiLt : L.idxOf i < H.card := hLLen ▸ List.idxOf_lt_length_of_mem ((hLMem i).mpr hi)
      simp only [po, hi, hjH, ↓reduceIte]
      rcases hBin i j with h0 | h1
      · rw [h0]
        linarith [show (L.idxOf i : ℝ) + 1 ≤ (H.card : ℝ) by exact_mod_cast hiLt,
          Nat.cast_nonneg (α := ℝ) (L.idxOf j)]
      · rw [h1]
        have hSuccEq : j = tourSucc route i := by
          rw [hEqFlow] at h1; split_ifs at h1 with hC <;> [exact hC.2; norm_num at h1]
        rw [tourSucc_eq] at hSuccEq
        change j = if h : L.idxOf i + 1 < L.length then L[L.idxOf i + 1] else 0 at hSuccEq
        split_ifs at hSuccEq with hNextLt
        · have hjIdx : L.idxOf j = L.idxOf i + 1 := by
            rw [hSuccEq]; exact hLNodup.idxOf_getElem (L.idxOf i + 1) hNextLt
          have hjIdxR : (L.idxOf j : ℝ) = (L.idxOf i : ℝ) + 1 := by exact_mod_cast hjIdx
          linarith
        · exact (hj0 hSuccEq).elim
    · intro i hiErase j hjErase hijPred
      rcases Finset.mem_erase.mp hiErase with ⟨hi0, hiH⟩
      rcases Finset.mem_erase.mp hjErase with ⟨hj0, hjH⟩
      have hLtR := hResp ((hMem i).mpr hiErase) ((hMem j).mpr hjErase) hijPred
      have hiIdx : L.idxOf i = route.idxOf i + 1 := List.idxOf_cons_ne route hi0.symm
      have hjIdx : L.idxOf j = route.idxOf j + 1 := List.idxOf_cons_ne route hj0.symm
      simp only [po, hiH, hjH, ↓reduceIte]
      have hLeR : (L.idxOf i : ℝ) + 1 ≤ (L.idxOf j : ℝ) := by
        exact_mod_cast (show L.idxOf i + 1 ≤ L.idxOf j by omega)
      linarith
    · intro i hi
      have hiLt : L.idxOf i < H.card := hLLen ▸ List.idxOf_lt_length_of_mem ((hLMem i).mpr hi)
      simp only [po, hi, ↓reduceIte]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (L.idxOf i)], by exact_mod_cast hiLt⟩
    · rw [← hCostErase]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hFlow.1 i, mul_zero, sub_zero]

private lemma subproblemMip_to_clusterTour {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {M : ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → ℝ} {po : Fin (n + 1) → ℝ}
    (h0H : 0 ∈ H) (hCard : 2 ≤ H.card) (hFeas : IsSubproblemMipFeasible I H M y po) :
    ∃ route, IsClusterTour I H route ∧
      ∑ i, ∑ j, I.cost i j * y i j = tripCost I.cost route := by
  classical
  rcases hFeas with ⟨hyBin, hyDiag, hySupp, hyIn, hyOut, hMTZ, hPred, hPoBnd, _⟩
  let α := {v : Fin (n + 1) // v ∈ H}; let z₀ : α := ⟨0, h0H⟩
  have hyNonneg : ∀ i j, 0 ≤ y i j := fun i j ↦ by rcases hyBin i j with h | h <;> linarith
  have hExOut : ∀ a : α, ∃ b : α, b ≠ a ∧ y a.1 b.1 = 1 := fun a ↦ by
    by_contra hNone; push Not at hNone
    have hSum := hyOut a.1 a.2
    rw [Finset.sum_eq_zero fun j hj ↦ (hyBin a.1 j).resolve_right
      (hNone ⟨j, (Finset.mem_erase.mp hj).2⟩ fun hEq ↦
        (Finset.mem_erase.mp hj).1 (congrArg Subtype.val hEq))] at hSum; norm_num at hSum
  choose f hfNe hfOne using hExOut
  have hfUnique : ∀ a b : α, y a.1 b.1 = 1 ↔ b = f a := fun a b ↦
    ⟨fun h1 ↦ by
      by_contra hbf
      have hba : b.1 ≠ a.1 := fun hEq ↦ by linarith [hEq ▸ h1, hyDiag a.1]
      have hfa : (f a).1 ≠ a.1 := fun hEq ↦ hfNe a (Subtype.ext hEq)
      have hSub : ({b.1, (f a).1} : Finset (Fin (n + 1))) ⊆ H.erase a.1 := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_erase.mpr ⟨hba, b.2⟩
        · exact Finset.mem_singleton.mp hv' ▸ Finset.mem_erase.mpr ⟨hfa, (f a).2⟩
      have hPair := Finset.sum_le_sum_of_subset_of_nonneg hSub fun j _ _ ↦ hyNonneg a.1 j
      rw [Finset.sum_pair fun hEq ↦ hbf (Subtype.ext hEq)] at hPair
      linarith [hyOut a.1 a.2, hfOne a], fun hEq ↦ hEq ▸ hfOne a⟩
  have hfSurj : Function.Surjective f := fun b ↦ by
    have hExIn : ∃ i ∈ H.erase b.1, y i b.1 = 1 := by
      by_contra hNone; push Not at hNone
      have hSum := hyIn b.1 b.2
      rw [Finset.sum_eq_zero fun i hi ↦ (hyBin i b.1).resolve_right (hNone i hi)] at hSum
      norm_num at hSum
    rcases hExIn with ⟨i, hiErase, hi1⟩
    exact ⟨⟨i, Finset.mem_of_mem_erase hiErase⟩,
      ((hfUnique ⟨i, Finset.mem_of_mem_erase hiErase⟩ b).mp hi1).symm⟩
  let π : Equiv.Perm α := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp hfSurj)
  have hStepPo : ∀ a : α, π a ≠ z₀ → po a.1 + 1 ≤ po (π a).1 := fun a hNe0 ↦ by
    have hM := hMTZ a.1 a.2 (π a).1
      (Finset.mem_erase.mpr ⟨fun hEq ↦ hNe0 (Subtype.ext hEq), (π a).2⟩)
      (fun hEq ↦ hfNe a (Subtype.ext hEq.symm))
    rw [show y a.1 (π a).1 = 1 from hfOne a] at hM; linarith
  have hIterCancelLeft : ∀ (m : ℕ) (x : α), (π^[m]) ((π.symm^[m]) x) = x := fun m x ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        π.apply_symm_apply, ih]
  have hBackReach : ∀ c : α, ∃ t ≤ H.card - 1, (π^[t]) z₀ = c := fun c ↦ by
    by_contra hNever
    have hDec : ∀ m ≤ H.card, po ((π.symm^[m]) c).1 + (m : ℝ) ≤ po c.1 := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmLe
        have hSuccEq : π ((π.symm^[m + 1]) c) = (π.symm^[m]) c := by
          rw [Function.iterate_succ_apply']; exact π.apply_symm_apply _
        have hStep := hStepPo ((π.symm^[m + 1]) c) fun hEq ↦ hNever ⟨m, by omega,
          (congrArg (π^[m]) (hSuccEq.symm.trans hEq)).symm.trans (hIterCancelLeft m c)⟩
        rw [hSuccEq] at hStep; have := ih (by omega); push_cast; linarith
    have := hDec H.card le_rfl
    linarith [(hPoBnd ((π.symm^[H.card]) c).1 ((π.symm^[H.card]) c).2).1, (hPoBnd c.1 c.2).2]
  let k := H.card - 1; have hkPos : 1 ≤ k := by omega
  have hNoZeroBefore : ∀ s, 1 ≤ s → s ≤ k → (π^[s]) z₀ ≠ z₀ := by
    by_contra hExZero; push Not at hExZero; rcases hExZero with ⟨s₀, hs₀1, hs₀k, hs₀Eq⟩
    let O : Finset α := (Finset.range s₀).image (fun r ↦ (π^[r]) z₀)
    have hOCard : O.card < (Finset.univ : Finset α).card := by
      have hLe : O.card ≤ s₀ := le_trans Finset.card_image_le (by simp)
      rw [Finset.card_univ, Fintype.card_coe]; omega
    obtain ⟨c, _, hcNotO⟩ := Finset.exists_mem_notMem_of_card_lt_card hOCard
    obtain ⟨t, _, rfl⟩ := hBackReach c
    have hMod : (π^[t]) z₀ = (π^[t % s₀]) z₀ := by
      conv_lhs => rw [(Nat.div_add_mod t s₀).symm]
      rw [add_comm, Function.iterate_add_apply]; congr 1; generalize t / s₀ = q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hs₀Eq]
    exact hcNotO (hMod ▸ Finset.mem_image.mpr
      ⟨t % s₀, Finset.mem_range.mpr (Nat.mod_lt t (by omega)), rfl⟩)
  have hStrictPo : ∀ {a b : ℕ}, a < b → b ≤ k →
      po ((π^[a]) z₀).1 + ((b - a : ℕ) : ℝ) ≤ po ((π^[b]) z₀).1 := by
    intro a b hab hbk
    induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
    | base =>
      have hStep := hStepPo ((π^[a]) z₀) (by
        rw [← Function.iterate_succ_apply' π a z₀]; exact hNoZeroBefore (a + 1) (by omega) hbk)
      rw [← Function.iterate_succ_apply' π a z₀] at hStep; simpa using hStep
    | succ m hm ih =>
      have ihVal := ih (by omega) (by omega)
      have hStep := hStepPo ((π^[m]) z₀) (by
        rw [← Function.iterate_succ_apply' π m z₀]; exact hNoZeroBefore (m + 1) (by omega) hbk)
      rw [← Function.iterate_succ_apply' π m z₀] at hStep
      rw [show m + 1 - a = (m - a) + 1 by omega]; push_cast; linarith
  let route : List (Fin (n + 1)) := (List.range k).map (fun r ↦ ((π^[r + 1]) z₀).1)
  have hRouteLen : route.length = k := by simp [route]
  have hRouteGet : ∀ r (hr : r < route.length), route[r] = ((π^[r + 1]) z₀).1 :=
    fun _ _ ↦ by simp [route]
  have hRouteNo0 : ∀ v ∈ route, v ≠ 0 := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv; have := List.mem_range.mp hr
    exact fun hEq ↦ hNoZeroBefore (r + 1) (by omega) (by omega) (Subtype.ext hEq)
  have hRouteInj : ∀ {i j : ℕ}, i < j → j < k → ((π^[i + 1]) z₀).1 ≠ ((π^[j + 1]) z₀).1 := by
    intro i j hij hjk hEq
    have hlt := hStrictPo (Nat.succ_lt_succ hij) (by omega)
    have hDiff : (1 : ℝ) ≤ ((j + 1 - (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ j + 1 - (i + 1) by omega)
    linarith [congrArg po hEq]
  have hRouteNodup : route.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq; simp only [hRouteGet] at hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hRouteInj hij (hRouteLen ▸ hj) hEq).elim
    · rfl
    · exact (hRouteInj hji (hRouteLen ▸ hi) hEq.symm).elim
  have hRouteMem : ∀ v, v ∈ route ↔ v ∈ H.erase 0 := fun v ↦
    ⟨fun hv ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
      exact Finset.mem_erase.mpr ⟨hRouteNo0 _ hv, ((π^[r + 1]) z₀).2⟩,
     fun hv ↦ by
      rcases Finset.mem_erase.mp hv with ⟨hv0, hvH⟩
      obtain ⟨t, htk, hIter⟩ := hBackReach ⟨v, hvH⟩
      have htPos : 1 ≤ t := by
        by_contra ht0; obtain rfl : t = 0 := by omega
        exact hv0 (congrArg Subtype.val hIter).symm
      exact List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega),
        by rw [show t - 1 + 1 = t by omega, hIter]⟩⟩
  have hRouteResp : RespectsPrecedenceOnList I.andPred route := fun e s he hs hes ↦ by
    have heLt := List.idxOf_lt_length_of_mem he; have hsLt := List.idxOf_lt_length_of_mem hs
    have heGet := List.getElem_idxOf heLt; have hsGet := List.getElem_idxOf hsLt
    have hPoLt := hPred e ((hRouteMem e).mp he) s ((hRouteMem s).mp hs) hes
    by_contra hNotLt
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hNotLt) with hEqIdx | hGtIdx
    · have hEqVal : s = e :=
        hsGet.symm.trans ((by simp [hEqIdx] : _ = route[route.idxOf e]).trans heGet)
      subst hEqVal; linarith
    · have hRev := hStrictPo (Nat.succ_lt_succ hGtIdx) (by rw [hRouteLen] at heLt; omega)
      rw [← hsGet, ← heGet, hRouteGet _ hsLt, hRouteGet _ heLt] at hPoLt
      linarith [Nat.cast_nonneg (α := ℝ) (route.idxOf e + 1 - (route.idxOf s + 1))]
  have hTour : IsClusterTour I H route :=
    Or.inr ⟨h0H, hCard, hRouteNo0, hRouteNodup, hRouteMem, hRouteResp⟩
  have hCycleClose : (π^[k + 1]) z₀ = z₀ := by
    obtain ⟨t, htk, hIter⟩ := hBackReach (π.symm z₀)
    obtain rfl : t = k := by
      by_contra hNeK
      exact hNoZeroBefore (t + 1) (by omega) (by omega)
        (by rw [Function.iterate_succ_apply', hIter]; exact π.apply_symm_apply z₀)
    rw [Function.iterate_succ_apply', hIter]; exact π.apply_symm_apply z₀
  obtain ⟨hFlow, _, hCostErase⟩ := tourFlow_props hTour
  obtain ⟨_, _, hLMem, _, _, hEqFlow⟩ :=
    framed_tour_props h0H hCard hRouteNo0 hRouteNodup hRouteMem
  have hyEqTourFlow : y = tourFlow route := by
    ext i j
    let L := 0 :: route
    have hLLen : L.length = k + 1 := by simp [L, hRouteLen]
    have hLGet : ∀ m (hm : m < L.length), L[m] = ((π^[m]) z₀).1 := fun m hm ↦ by
      cases m with
      | zero => rfl
      | succ r => simpa [L] using hRouteGet r (Nat.lt_of_succ_lt_succ hm)
    by_cases hiH : i ∈ H
    · by_cases hjH : j ∈ H
      · have hiIdxLt : L.idxOf i < L.length := List.idxOf_lt_length_of_mem ((hLMem i).mpr hiH)
        have hiIter : ((π^[L.idxOf i]) z₀) = ⟨i, hiH⟩ :=
          Subtype.ext ((hLGet (L.idxOf i) hiIdxLt).symm.trans (List.getElem_idxOf hiIdxLt))
        have hSuccEq : tourSucc route i = (π ⟨i, hiH⟩).1 := by
          rw [tourSucc_eq]
          change (if h : L.idxOf i + 1 < L.length then L[L.idxOf i + 1] else 0) = (π ⟨i, hiH⟩).1
          split_ifs with hNext
          · rw [hLGet (L.idxOf i + 1) hNext, Function.iterate_succ_apply', hiIter]
          · have hCloseVal := congrArg Subtype.val hCycleClose
            rw [← show L.idxOf i + 1 = k + 1 by omega, Function.iterate_succ_apply', hiIter]
              at hCloseVal
            exact hCloseVal.symm
        rw [hEqFlow i j]
        rcases hyBin i j with h0 | h1
        · rw [h0]
          have hjNot : ¬(j = (π ⟨i, hiH⟩).1) := fun hEq ↦ by
            linarith [(hfUnique ⟨i, hiH⟩ ⟨j, hjH⟩).mpr (Subtype.ext hEq)]
          simp [hiH, hSuccEq, hjNot]
        · rw [h1]
          have hjEq : j = (π ⟨i, hiH⟩).1 :=
            congrArg Subtype.val ((hfUnique ⟨i, hiH⟩ ⟨j, hjH⟩).mp h1)
          simp [hiH, hSuccEq, hjEq]
      · rw [hySupp i j (Or.inr hjH), hFlow.eq_zero_of_notMem (Or.inr hjH)]
    · rw [hySupp i j (Or.inl hiH), hFlow.eq_zero_of_notMem (Or.inl hiH)]
  refine ⟨route, hTour, ?_⟩
  rw [hyEqTourFlow, ← hCostErase]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hFlow.1 i, mul_zero, sub_zero]

/-- Exact equivalence between the repaired continuous-`po` single-trip TSP-AND subproblem MIP and
combinatorial `clusterOptimalCost`. -/
theorem subproblemMip_optimal_eq_clusterOptimalCost {n : ℕ} {I : RoutingInstance n}
    {H : Finset (Fin (n + 1))} {M : ℝ} (h0H : 0 ∈ H) (hCard : 2 ≤ H.card)
    (hAcyc : IsAcyclicAndPred I.andPred) (hM : (H.card : ℝ) ≤ M) :
    {pair : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) |
        IsSubproblemMipFeasible I H M pair.1 pair.2}.Nonempty ∧
      sInf ((fun pair : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          ∑ i, ∑ j, I.cost i j * pair.1 i j) ''
        {pair | IsSubproblemMipFeasible I H M pair.1 pair.2}) = clusterOptimalCost I H := by
  obtain ⟨rOpt, hrOptTour, hrOptEq, hrOptMin⟩ :=
    exists_optimal_clusterTour (exists_isClusterTour_of_acyclic hAcyc h0H hCard)
  obtain ⟨yOpt, poOpt, hMipOpt, hCostOpt⟩ := clusterTour_to_subproblemMip hM h0H hrOptTour
  let mipObj : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ :=
    fun pair ↦ ∑ i, ∑ j, I.cost i j * pair.1 i j
  have hB : ∀ z ∈ mipObj '' {pair | IsSubproblemMipFeasible I H M pair.1 pair.2},
      mipObj (yOpt, poOpt) ≤ z := by
    rintro _ ⟨⟨y, po⟩, hFeas, rfl⟩
    obtain ⟨route, hTour, hEqCost⟩ := subproblemMip_to_clusterTour h0H hCard hFeas
    change ∑ i, ∑ j, I.cost i j * yOpt i j ≤ ∑ i, ∑ j, I.cost i j * y i j
    rw [hCostOpt, hEqCost]; exact hrOptMin route hTour
  refine ⟨⟨(yOpt, poOpt), hMipOpt⟩, ?_⟩
  rw [← hrOptEq, ← hCostOpt]
  exact le_antisymm (csInf_le ⟨mipObj (yOpt, poOpt), hB⟩ ⟨(yOpt, poOpt), hMipOpt, rfl⟩)
    (le_csInf ⟨mipObj (yOpt, poOpt), (yOpt, poOpt), hMipOpt, rfl⟩ hB)

/-! ### 4. Master-to-Global Upper Bound and Benders Relaxation Lower Bound -/

private lemma tripDemand_eq_sum_toFinset {n : ℕ} (d : Fin (n + 1) → ℝ) :
    ∀ {L : List (Fin (n + 1))}, L.Nodup → tripDemand d L = ∑ v ∈ L.toFinset, d v
  | [], _ => by simp
  | a :: as, hN => by
    rcases List.nodup_cons.mp hN with ⟨ha, hNas⟩
    rw [tripDemand_cons, List.toFinset_cons, Finset.sum_insert (by simpa using ha),
      tripDemand_eq_sum_toFinset d hNas]

/-- Master-to-global upper bound reconstruction: every feasible master allocation `(x, u)` on a
well-formed instance whose active trips satisfy `2 ≤ (masterCluster x r).card` admits a globally
feasible multi-trip schedule achieving `∑ r, clusterOptimalCost I (masterCluster x r)`. -/
theorem exists_feasibleSchedule_of_masterAssignment {n : ℕ} {I : RoutingInstance n}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    (hWF : IsWellFormedInstance I) (hM : IsMasterAssignment I x u)
    (hActive : ∀ r, u r = 1 → 2 ≤ (masterCluster x r).card) :
    ∃ trips : Fin I.maxTrips → List (Fin (n + 1)), IsFeasibleSchedule I trips ∧
      (∀ r, IsClusterTour I (masterCluster x r) (trips r)) ∧
      (∀ r, tripCost I.cost (trips r) = clusterOptimalCost I (masterCluster x r)) ∧
      scheduleCost I.cost trips = ∑ r, clusterOptimalCost I (masterCluster x r) ∧
      optimalRoutingCost I ≤ ∑ r, clusterOptimalCost I (masterCluster x r) := by
  have hClustEmpty : ∀ r, u r = 0 → masterCluster x r = ∅ := fun r hu0 ↦ by
    ext i; simp only [mem_masterCluster_iff, Finset.notMem_empty, iff_false]
    linarith [hM.2.2.2.1 i r, hM.nonneg_x i r]
  have hTourEx : ∀ r, ∃ route, IsClusterTour I (masterCluster x r) route ∧
      tripCost I.cost route = clusterOptimalCost I (masterCluster x r) := fun r ↦ by
    have hNe : {route | IsClusterTour I (masterCluster x r) route}.Nonempty := by
      rcases hM.2.1 r with hu0 | hu1
      · exact ⟨[], Or.inl ⟨hClustEmpty r hu0, rfl⟩⟩
      · exact exists_isClusterTour_of_acyclic hWF.2.2.2.2.2.2
          (mem_masterCluster_iff.mpr ((hM.2.2.1 r).trans hu1)) (hActive r hu1)
    obtain ⟨route, hT, hOpt, _⟩ := exists_optimal_clusterTour hNe; exact ⟨route, hT, hOpt⟩
  choose trips hTour hTripOpt using hTourEx
  have hCustMem : ∀ (r : Fin I.maxTrips) {v : Fin (n + 1)}, v ≠ 0 →
      (v ∈ trips r ↔ v ∈ masterCluster x r) := fun r v hv0 ↦ by
    rcases hTour r with ⟨hEmpty, hNil⟩ | ⟨_, _, _, _, hMem, _⟩
    · simp [hEmpty, hNil]
    · rw [hMem v, Finset.mem_erase]; simp [hv0]
  have hNo0 : ∀ r, ∀ v ∈ trips r, v ≠ 0 := fun r v hv ↦ by
    rcases hTour r with ⟨_, hNil⟩ | ⟨_, _, hN0, _⟩ <;> [simp [hNil] at hv; exact hN0 v hv]
  have hTripNodup : ∀ r, (trips r).Nodup := fun r ↦ by
    rcases hTour r with ⟨_, hNil⟩ | ⟨_, _, _, hNd, _⟩ <;> [simp [hNil]; exact hNd]
  have hGlobNodup : (globalVisitList trips).Nodup := by
    rw [globalVisitList_def, List.nodup_flatten]
    refine ⟨fun l hl ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl; exact hTripNodup r, ?_⟩
    rw [List.pairwise_ofFn]; intro r₁ r₂ hlt; refine List.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨_, _, hUniq⟩ := hM.existsUnique_trip_of_customer
      (mem_customerFinset_iff.mpr (hNo0 r₁ v hv₁))
    exact (ne_of_lt hlt) ((hUniq r₁ ((hCustMem r₁ (hNo0 r₁ v hv₁)).mp hv₁)).trans
      (hUniq r₂ ((hCustMem r₂ (hNo0 r₁ v hv₁)).mp hv₂)).symm)
  have hCover : ∀ j ≠ 0, j ∈ globalVisitList trips := fun j hj0 ↦ by
    obtain ⟨r, hr, _⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr hj0)
    exact mem_globalVisitList_iff.mpr ⟨r, (hCustMem r hj0).mpr hr⟩
  have hCap : ∀ r, tripDemand I.demand (trips r) ≤ I.capacity := fun r ↦ by
    rw [tripDemand_eq_sum_toFinset I.demand (hTripNodup r)]
    have hSub : (trips r).toFinset ⊆ customerFinset n := fun v hv ↦
      mem_customerFinset_iff.mpr (hNo0 r v (List.mem_toFinset.mp hv))
    have hEqSum : ∑ v ∈ (trips r).toFinset, I.demand v =
        ∑ v ∈ customerFinset n, I.demand v * x v r := by
      rw [← Finset.sum_subset hSub]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [mem_masterCluster_iff.mp ((hCustMem r (hNo0 r v (List.mem_toFinset.mp hv))).mp
          (List.mem_toFinset.mp hv)), mul_one]
      · intro v hvCust hvNot; have hv0 := mem_customerFinset_iff.mp hvCust
        rw [(hM.1 v r).resolve_right (fun h1 ↦ hvNot (List.mem_toFinset.mpr
          ((hCustMem r hv0).mpr (mem_masterCluster_iff.mpr h1)))), mul_zero]
    rw [hEqSum]; have hCapR := hM.2.2.2.2.2.1 r; have := hWF.2.1
    rcases hM.2.1 r with hu0 | hu1 <;> [rw [hu0, mul_zero] at hCapR; rw [hu1, mul_one] at hCapR] <;>
      linarith
  have hTripNonemptyIff : ∀ r, trips r ≠ [] ↔ u r = 1 := fun r ↦
    ⟨fun hNe ↦ (hM.2.1 r).resolve_left fun hu0 ↦ hNe (by
      rcases hTour r with ⟨_, hNil⟩ | ⟨_, hCard, _⟩
      · exact hNil
      · rw [hClustEmpty r hu0] at hCard; simp at hCard),
     fun hu1 hNil ↦ by
      have h0Mem := mem_masterCluster_iff.mpr ((hM.2.2.1 r).trans hu1)
      have := hActive r hu1; have := Finset.card_erase_of_mem h0Mem
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((masterCluster x r).erase 0).card by omega)
      have hcT := (hCustMem r (Finset.mem_erase.mp hc).1).mpr (Finset.mem_erase.mp hc).2
      simp [hNil] at hcT⟩
  have hPrefix : ∀ r' r : Fin I.maxTrips, r' < r → trips r ≠ [] → trips r' ≠ [] := by
    intro r' r hlt hNe; rw [hTripNonemptyIff] at hNe ⊢
    have := hM.2.2.2.2.2.2.1 r' r hlt; rcases hM.2.1 r' with h | h <;> [linarith; exact h]
  have hPrec : RespectsPrecedenceOnList I.andPred (globalVisitList trips) := by
    rw [respectsPrecedenceOnList_globalVisitList_iff hGlobNodup]
    intro r_e r_s e s he hs hes; have he0 := hNo0 r_e e he; have hs0 := hNo0 r_s s hs
    have hxe1 := mem_masterCluster_iff.mp ((hCustMem r_e he0).mp he)
    have hInter := hM.2.2.2.2.2.2.2 s (mem_customerFinset_iff.mpr hs0) e hes r_s
    rw [mem_masterCluster_iff.mp ((hCustMem r_s hs0).mp hs)] at hInter
    have hreLe : r_e ≤ r_s := by
      by_contra hNotLe
      rw [Finset.sum_eq_zero fun k hk ↦ (hM.1 e k).resolve_right fun h1 ↦ by
        obtain ⟨_, _, hUniq⟩ := hM.existsUnique_trip_of_customer (mem_customerFinset_iff.mpr he0)
        exact hNotLe (((hUniq k (mem_masterCluster_iff.mpr h1)).trans
          (hUniq r_e (mem_masterCluster_iff.mpr hxe1)).symm) ▸
          (Finset.mem_filter.mp hk).2)] at hInter
      norm_num at hInter
    rcases lt_or_eq_of_le hreLe with hlt | rfl
    · exact Or.inl hlt
    · refine Or.inr ⟨rfl, ?_⟩; rcases hTour r_e with ⟨_, hNil⟩ | ⟨_, _, _, _, _, hResp⟩ <;>
        [simp [hNil] at he; exact hResp he hs hes]
  have hFeas : IsFeasibleSchedule I trips := ⟨hNo0, hGlobNodup, hCover, hCap, hPrefix, hPrec⟩
  have hSchedEq : scheduleCost I.cost trips = ∑ r, clusterOptimalCost I (masterCluster x r) :=
    Finset.sum_congr rfl fun r _ ↦ hTripOpt r
  exact ⟨trips, hFeas, hTour, hTripOpt, hSchedEq,
    hSchedEq ▸ optimalRoutingCost_le_of_feasible hFeas⟩

/-- Active-cluster master domain for `Optimization.IsBendersCut`. -/
def masterActiveDomain {n : ℕ} (I : RoutingInstance n) :
    Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :=
  {p | IsMasterAssignment I p.1 p.2 ∧ ∀ r, p.2 r = 1 → 2 ≤ (masterCluster p.1 r).card}
theorem masterActiveDomain_def {n : ℕ} (I : RoutingInstance n) :
    masterActiveDomain I =
      {p | IsMasterAssignment I p.1 p.2 ∧ ∀ r, p.2 r = 1 → 2 ≤ (masterCluster p.1 r).card} := rfl
@[simp, grind =] theorem mem_masterActiveDomain_iff {n : ℕ} {I : RoutingInstance n}
    {p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)} :
    p ∈ masterActiveDomain I ↔
      IsMasterAssignment I p.1 p.2 ∧ ∀ r, p.2 r = 1 → 2 ≤ (masterCluster p.1 r).card := Iff.rfl

/-- Trip-activation indicator `u r ∈ {0, 1}` induced by a multi-trip schedule `trips`. -/
def scheduleTripActive {n p : ℕ} (trips : Fin p → List (Fin (n + 1))) (r : Fin p) : ℝ :=
  if trips r = [] then 0 else 1
theorem scheduleTripActive_def {n p : ℕ} (trips : Fin p → List (Fin (n + 1))) (r : Fin p) :
    scheduleTripActive trips r = if trips r = [] then 0 else 1 := rfl
@[simp, grind =] theorem scheduleTripActive_apply {n p : ℕ}
    (trips : Fin p → List (Fin (n + 1))) (r : Fin p) :
    scheduleTripActive trips r = if trips r = [] then 0 else 1 := rfl

/-- Node-to-trip master indicator `x i r ∈ {0, 1}` induced by a multi-trip schedule `trips`. -/
def scheduleAssignment {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (i : Fin (n + 1)) (r : Fin p) : ℝ :=
  if trips r ≠ [] ∧ (i = 0 ∨ i ∈ trips r) then 1 else 0
theorem scheduleAssignment_def {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (i : Fin (n + 1)) (r : Fin p) :
    scheduleAssignment trips i r = if trips r ≠ [] ∧ (i = 0 ∨ i ∈ trips r) then 1 else 0 := rfl
@[simp, grind =] theorem scheduleAssignment_apply {n p : ℕ}
    (trips : Fin p → List (Fin (n + 1))) (i : Fin (n + 1)) (r : Fin p) :
    scheduleAssignment trips i r = if trips r ≠ [] ∧ (i = 0 ∨ i ∈ trips r) then 1 else 0 := rfl

/-- Validity of a trip-level Benders optimality cut `cut x u σ`. -/
def IsTripOptimalityCut {n : ℕ} (I : RoutingInstance n)
    (cut : (Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop) : Prop :=
  ∀ x u σ, IsMasterAssignment I x u → (∀ r, u r = 1 → 2 ≤ (masterCluster x r).card) →
    (∀ r, clusterOptimalCost I (masterCluster x r) ≤ σ r) → cut x u σ
theorem isTripOptimalityCut_def {n : ℕ} (I : RoutingInstance n)
    (cut : (Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop) :
    IsTripOptimalityCut I cut =
      (∀ x u σ, IsMasterAssignment I x u → (∀ r, u r = 1 → 2 ≤ (masterCluster x r).card) →
        (∀ r, clusterOptimalCost I (masterCluster x r) ≤ σ r) → cut x u σ) := rfl
@[simp, grind =] theorem isTripOptimalityCut_iff {n : ℕ} {I : RoutingInstance n}
    {cut : (Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop} :
    IsTripOptimalityCut I cut ↔
      ∀ x u σ, IsMasterAssignment I x u → (∀ r, u r = 1 → 2 ≤ (masterCluster x r).card) →
        (∀ r, clusterOptimalCost I (masterCluster x r) ≤ σ r) → cut x u σ := Iff.rfl

/-- Every per-trip `Optimization.IsBendersCut` underestimating `clusterOptimalCost` on
`masterActiveDomain I` induces a valid `IsTripOptimalityCut` via `cutFn (x, u) ≤ σ r`. -/
theorem isTripOptimalityCut_of_isBendersCut {n : ℕ} {I : RoutingInstance n} (r : Fin I.maxTrips)
    {cutFn : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ) → ℝ}
    (hc : Optimization.IsBendersCut (masterActiveDomain I)
      (fun p ↦ clusterOptimalCost I (masterCluster p.1 r)) cutFn) :
    IsTripOptimalityCut I (fun x u σ ↦ cutFn (x, u) ≤ σ r) :=
  fun x u _ hM hAct hLe ↦ (hc (x, u) ⟨hM, hAct⟩).trans (hLe r)

/-- Feasibility of `(x, u, y, σ, zMaster)` for the LBBD master problem with cut family `cuts`. -/
def IsMasterWithCutsFeasible {n : ℕ} (I : RoutingInstance n)
    (cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop))
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) (zMaster : ℝ) : Prop :=
  IsMasterAssignment I x u ∧ IsRelaxedSubproblemFeasible I x y σ zMaster ∧ ∀ cut ∈ cuts, cut x u σ
theorem isMasterWithCutsFeasible_def {n : ℕ} (I : RoutingInstance n)
    (cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop))
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) (zMaster : ℝ) :
    IsMasterWithCutsFeasible I cuts x u y σ zMaster =
      (IsMasterAssignment I x u ∧ IsRelaxedSubproblemFeasible I x y σ zMaster ∧
        ∀ cut ∈ cuts, cut x u σ) := rfl
@[simp, grind =] theorem isMasterWithCutsFeasible_iff {n : ℕ} {I : RoutingInstance n}
    {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ} :
    IsMasterWithCutsFeasible I cuts x u y σ zMaster ↔
      IsMasterAssignment I x u ∧ IsRelaxedSubproblemFeasible I x y σ zMaster ∧
        ∀ cut ∈ cuts, cut x u σ := Iff.rfl

/-- Every globally feasible multi-trip schedule `trips` induces a master-feasible solution
satisfying all valid Benders optimality cuts. -/
theorem schedule_induces_masterWithCutsFeasible {n : ℕ} {I : RoutingInstance n}
    {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
    (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    {trips : Fin I.maxTrips → List (Fin (n + 1))} (hFeas : IsFeasibleSchedule I trips) :
    ∃ y σ, IsMasterWithCutsFeasible I cuts (scheduleAssignment trips)
      (scheduleTripActive trips) y σ (scheduleCost I.cost trips) ∧
      (∀ r, σ r = tripCost I.cost (trips r)) ∧
      (∀ r, IsClusterTour I (masterCluster (scheduleAssignment trips) r) (trips r)) := by
  let x := scheduleAssignment trips; let u := scheduleTripActive trips
  let y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ := fun i j r ↦ tourFlow (trips r) i j
  let σ : Fin I.maxTrips → ℝ := fun r ↦ tripCost I.cost (trips r)
  have hCustUniq : ∀ i ∈ customerFinset n, ∃! r : Fin I.maxTrips, i ∈ trips r := fun i hi ↦ by
    obtain ⟨r₀, hr₀⟩ := mem_globalVisitList_iff.mp (hFeas.2.2.1 i (mem_customerFinset_iff.mp hi))
    refine ⟨r₀, hr₀, fun r₁ hr₁ ↦ ?_⟩
    by_contra hNe; have hSplit := hFeas.2.1; rw [globalVisitList_def, List.nodup_flatten] at hSplit
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · exact List.disjoint_left.mp ((List.pairwise_ofFn.mp hSplit.2) hlt) hr₁ hr₀
    · exact List.disjoint_left.mp ((List.pairwise_ofFn.mp hSplit.2) hgt) hr₀ hr₁
  have hMaster : IsMasterAssignment I x u := by
    refine ⟨fun i r ↦ by dsimp [x, scheduleAssignment]; split_ifs <;> simp,
      fun r ↦ by dsimp [u, scheduleTripActive]; split_ifs <;> simp,
      fun r ↦ by by_cases hNil : trips r = [] <;> simp [x, u, hNil],
      fun i r ↦ by by_cases hNil : trips r = [] <;> simp [x, u, hNil]; split_ifs <;> norm_num,
      ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain ⟨r₀, hr₀, hUniq⟩ := hCustUniq i hi
      have hi0 := mem_customerFinset_iff.mp hi
      have hIff : ∀ r, (trips r ≠ [] ∧ (i = 0 ∨ i ∈ trips r)) ↔ r = r₀ := fun r ↦
        ⟨fun ⟨_, hOr⟩ ↦ hUniq r (hOr.resolve_left hi0),
          fun hEq ↦ hEq ▸ ⟨List.ne_nil_of_mem hr₀, Or.inr hr₀⟩⟩
      simp_rw [x, scheduleAssignment_apply, hIff]; simp
    · intro r; by_cases hNil : trips r = []
      · simp [x, u, hNil]
      · rw [show u r = 1 by simp [u, hNil], mul_one]
        have hSub : (trips r).toFinset ⊆ customerFinset n := fun v hv ↦
          mem_customerFinset_iff.mpr (hFeas.1 r v (List.mem_toFinset.mp hv))
        have h1 : ∑ i ∈ customerFinset n, I.demand i * x i r =
            ∑ i ∈ (trips r).toFinset, I.demand i := by
          rw [← Finset.sum_subset hSub]
          · exact Finset.sum_congr rfl fun i hiT ↦ by simp [x, hNil, List.mem_toFinset.mp hiT]
          · intro i hiCust hiNot
            simp [x, hNil, mem_customerFinset_iff.mp hiCust,
              show i ∉ trips r from fun h ↦ hiNot (List.mem_toFinset.mpr h)]
        rw [h1, ← tripDemand_eq_sum_toFinset I.demand (hFeas.nodup_trip r)]; exact hFeas.2.2.2.1 r
    · intro r' r hlt; by_cases hNil : trips r = []
      · rw [show u r = 0 by simp [u, hNil]]; dsimp [u, scheduleTripActive]; split_ifs <;> norm_num
      · simp [u, hNil, hFeas.2.2.2.2.1 r' r hlt hNil]
    · intro s hsCust e hes r; have hs0 := mem_customerFinset_iff.mp hsCust
      have hxNN : ∀ k, 0 ≤ x e k := fun k ↦ by dsimp [x, scheduleAssignment]; split_ifs <;> norm_num
      by_cases hxs : s ∈ trips r
      · have hNeR := List.ne_nil_of_mem hxs; rw [show x s r = 1 by simp [x, hNeR, hxs]]
        by_cases he0 : e = 0
        · subst he0; rw [← show x 0 r = 1 by simp [x, hNeR]]
          exact Finset.single_le_sum (fun k _ ↦ hxNN k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩)
        · obtain ⟨r_e, heMem⟩ := mem_globalVisitList_iff.mp (hFeas.2.2.1 e he0)
          have hPrec := (respectsPrecedenceOnList_globalVisitList_iff hFeas.2.1).mp
            hFeas.2.2.2.2.2 r_e r heMem hxs hes
          have hreLe : r_e ≤ r := by
            rcases hPrec with hlt | ⟨rfl, _⟩ <;> [exact le_of_lt hlt; exact le_rfl]
          rw [← show x e r_e = 1 by simp [x, List.ne_nil_of_mem heMem, heMem]]
          exact Finset.single_le_sum (fun k _ ↦ hxNN k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ r_e, hreLe⟩)
      · rw [show x s r = 0 by simp [x, hs0, hxs]]; exact Finset.sum_nonneg fun k _ ↦ hxNN k
  have hTour : ∀ r, IsClusterTour I (masterCluster x r) (trips r) := fun r ↦ by
    by_cases hNil : trips r = []
    · exact Or.inl ⟨by ext i; simp [x, hNil], hNil⟩
    · obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil (trips r) hNil; have hc₀0 := hFeas.1 r c₀ hc₀
      have h0Mem : 0 ∈ masterCluster x r := by simp [x, hNil]
      have hc₀Mem : c₀ ∈ masterCluster x r := by simp [x, hNil, hc₀]
      have hSubPair : ({0, c₀} : Finset (Fin (n + 1))) ⊆ masterCluster x r := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact h0Mem
        · exact Finset.mem_singleton.mp hv' ▸ hc₀Mem
      refine Or.inr ⟨h0Mem, by linarith [Finset.card_le_card hSubPair, Finset.card_pair hc₀0.symm],
        hFeas.1 r, hFeas.nodup_trip r, fun v ↦ ?_, hFeas.2.2.2.2.2.sublist hFeas.2.1 (by
          rw [globalVisitList_def]; exact List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨r, rfl⟩))⟩
      simp only [Finset.mem_erase, mem_masterCluster_iff, x, scheduleAssignment_apply, hNil,
        ne_eq, not_false_eq_true, true_and, ite_eq_left_iff]
      exact ⟨fun hv ↦ ⟨hFeas.1 r v hv, fun hNot ↦ (hNot (Or.inr hv)).elim⟩,
        fun ⟨hv0, hImp⟩ ↦ by
          by_contra hvNot
          have hZero := hImp fun hOr ↦ hvNot (hOr.resolve_left hv0); norm_num at hZero⟩
  have hFP := fun r ↦ tourFlow_props (hTour r)
  have hRel : IsRelaxedSubproblemFeasible I x y σ (scheduleCost I.cost trips) :=
    ⟨fun i r ↦ (hFP r).1.1 i, fun i j r ↦ (hFP r).1.2.1 i j,
      fun j r ↦ ((hFP r).1.2.2.1 j).trans (hMaster.apply_eq_ite_mem_masterCluster j r).symm,
      fun i r ↦ ((hFP r).1.2.2.2 i).trans (hMaster.apply_eq_ite_mem_masterCluster i r).symm,
      fun r ↦ (hFP r).2.2.le, le_rfl⟩
  have hAct : ∀ r, u r = 1 → 2 ≤ (masterCluster x r).card :=
    fun r hu1 ↦ (hRel.two_le_card_masterCluster_of_active hMaster r).2 hu1 |>.2.2
  exact ⟨y, σ, ⟨hMaster, hRel, fun cut hcut ↦ hCuts cut hcut x u σ hMaster hAct
    fun r ↦ clusterOptimalCost_le_of_isClusterTour (hTour r)⟩, fun _ ↦ rfl, hTour⟩

/-- Any minimum objective value `zMaster` of `IsMasterWithCutsFeasible I cuts` over valid cuts
bounds the cost of every globally feasible schedule from below. -/
theorem zMaster_le_scheduleCost_of_isMin {n : ℕ} {I : RoutingInstance n}
    {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
    (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut) {zMaster : ℝ}
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z')
    {trips : Fin I.maxTrips → List (Fin (n + 1))} (hFeas : IsFeasibleSchedule I trips) :
    zMaster ≤ scheduleCost I.cost trips := by
  obtain ⟨y, σ, hMFeas, _, _⟩ := schedule_induces_masterWithCutsFeasible hCuts hFeas
  exact hMin _ _ y σ _ hMFeas

/-- Master-with-cuts lower bound theorem: any minimum of `IsMasterWithCutsFeasible I cuts` over a
valid optimality-cut family satisfies `zMaster ≤ optimalRoutingCost I`. -/
theorem zMaster_le_optimalRoutingCost_of_isMin {n : ℕ} {I : RoutingInstance n}
    {cuts : Set ((Fin (n + 1) → Fin I.maxTrips → ℝ) →
      (Fin I.maxTrips → ℝ) → (Fin I.maxTrips → ℝ) → Prop)}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {y : Fin (n + 1) → Fin (n + 1) → Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} {zMaster : ℝ} (hWF : IsWellFormedInstance I)
    (hCuts : ∀ cut ∈ cuts, IsTripOptimalityCut I cut)
    (hFeas : IsMasterWithCutsFeasible I cuts x u y σ zMaster)
    (hMin : ∀ x' u' y' σ' z', IsMasterWithCutsFeasible I cuts x' u' y' σ' z' → zMaster ≤ z') :
    zMaster ≤ optimalRoutingCost I := by
  obtain ⟨trips₀, hTrips₀, _, _, _, _⟩ := exists_feasibleSchedule_of_masterAssignment hWF hFeas.1
    fun r hu1 ↦ (hFeas.2.1.two_le_card_masterCluster_of_active hFeas.1 r).2 hu1 |>.2.2
  exact le_optimalRoutingCost ⟨trips₀, hTrips₀⟩ fun trips hT ↦
    zMaster_le_scheduleCost_of_isMin hCuts hMin hT

end Papers.arxiv_2106_01648
