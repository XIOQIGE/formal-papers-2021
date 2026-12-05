module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Tobias Heuer, Peter
   Sanders, Christian Schulz, Daniel Seemaier, "Deep Multilevel Graph Partitioning",
   arXiv:2105.02022, https://arxiv.org/abs/2105.02022. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2105_02022.Balance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep Multilevel Graph Partitioning Scheme, Invariants, and Cost Model

Formalizes the generic Deep MGP scheme (`alg:deep_mgp`, `alg:bipartition_blocks`), invariants
**(P)** and **(B)**, parallel best-of-two partition selection, and the parallel running-time
execution model from Section 3 (`sec:deep_mgp`, `main.tex:635-825`) of Gottesbüren, Heuer,
Sanders, Schulz, and Seemaier, *Deep Multilevel Graph Partitioning* (`arXiv:2105.02022`):

## Main definitions

- `subTargetBlockCount`, `targetBlockCount`: Target block counts maintaining invariant **(P)**
  (`main.tex:676-682, 721-722`).
- `Partition.bipartitionBlocks`, `selectBetterPartition`, `CoarseningHierarchy`,
  `CoarseningHierarchy.runUncoarsening`, `CoarseningHierarchy.runDeepMGP`: Block bipartitioning,
  parallel best-of-two selection, and bottom-up Deep MGP execution on a multilevel coarsening
  hierarchy (`main.tex:663-775`).
- `ParallelCostModel`, `IsHalvingCoarsening`, `HasScalableComponents`, `maxUnitBlockSize`:
  Formalization of Assumptions (1)–(5) (`main.tex:816-825`).
- `bipartitionRoundTime`, `bipartitionLoopTime`, `recursiveBipartitionSeqTime`,
  `deepMGPHierarchyRun`, `finestExtraBipartTime`, `deepMGPTime`: Recursive parallel execution
  time of Deep MGP (`main.tex:663-775, 1198-1221`).

## Main results

- `CoarseningHierarchy.runUncoarsening_isBalanced`, `CoarseningHierarchy.runDeepMGP_isBalanced`:
  Deep MGP maintains invariants **(P)** and **(B)** at every uncoarsening level and produces an
  `L_{max, k}`-balanced `k`-way partition (`main.tex:721-747`).
- `selectBetterPartition_isBalanced`, `selectBetterPartition_cut_of_both_balanced`: Parallel
  best-of-two selection preserves feasibility and minimizes edge cut (`main.tex:769-771`).
- `unit_blockWeight_le_maxUnitBlockSize`: Connects Invariant **(B)** on unit-weighted graphs to
  the block-size bound used in bipartitioning cost analysis.
- `deepMGPHierarchyRun_blocks`: Invariant **(P)** for the recursive parallel execution tree.
-/

public section

namespace Papers.arxiv_2105_02022

/-! ### Target block counts and Invariant (P) (`main.tex:676-682, 721-722`) -/

/-- Target number of blocks on a coarse graph of `nCur` vertices:
`max(min(k, ceil₂(nCur / C)), 2)` (`main.tex:679-682, 721-722`). -/
def subTargetBlockCount (nCur k C : ℕ) : ℕ :=
  max (min k (ceilPow2 nCur C)) 2

/-- Target number of blocks in Algorithm 1 (`main.tex:676-682`): `k` at the finest level
`nCur = nOrig` and `ceil₂(nCur / C)` on coarser levels, clamped to `[2, k]`. -/
def targetBlockCount (nOrig nCur k C : ℕ) : ℕ :=
  let k' := if nCur = nOrig then k else ceilPow2 nCur C
  max (min k k') 2

/-- Explicit formula for `subTargetBlockCount`. -/
theorem subTargetBlockCount_eq (nCur k C : ℕ) :
    subTargetBlockCount nCur k C = max (min k (ceilPow2 nCur C)) 2 := by
  unfold subTargetBlockCount; rfl

/-- At the finest level (`nCur = nOrig`), `targetBlockCount` equals `k` whenever `2 ≤ k`. -/
theorem targetBlockCount_self {n k C : ℕ} (hk : 2 ≤ k) :
    targetBlockCount n n k C = k := by
  simp [targetBlockCount, hk]

/-- When `nCur ≠ nOrig`, `targetBlockCount` coincides with `subTargetBlockCount`. -/
theorem targetBlockCount_of_ne {nOrig nCur k C : ℕ} (hne : nCur ≠ nOrig) :
    targetBlockCount nOrig nCur k C = subTargetBlockCount nCur k C := by
  simp [targetBlockCount, subTargetBlockCount, hne]

/-- `subTargetBlockCount nCur k C` is always a power of two when `k` is a power of two. -/
theorem isPowTwo_subTargetBlockCount {nCur k C : ℕ} (hk : IsPowTwo k) :
    IsPowTwo (subTargetBlockCount nCur k C) :=
  isPowTwo_max (isPowTwo_min hk (isPowTwo_ceilPow2 nCur C)) (isPowTwo_pow 1)

/-- `targetBlockCount` is always a power of two when `k` is a power of two. -/
theorem isPowTwo_targetBlockCount {nOrig nCur k C : ℕ} (hk : IsPowTwo k) :
    IsPowTwo (targetBlockCount nOrig nCur k C) := by
  unfold targetBlockCount
  split_ifs
  · exact isPowTwo_max (isPowTwo_min hk hk) (isPowTwo_pow 1)
  · exact isPowTwo_max (isPowTwo_min hk (isPowTwo_ceilPow2 nCur C)) (isPowTwo_pow 1)

/-- For `2 ≤ k`, `subTargetBlockCount` lies in `[2, k]`. -/
theorem subTargetBlockCount_bounds {nCur k C : ℕ} (hk : 2 ≤ k) :
    2 ≤ subTargetBlockCount nCur k C ∧ subTargetBlockCount nCur k C ≤ k := by
  unfold subTargetBlockCount
  exact ⟨le_max_right _ _, max_le (min_le_left _ _) hk⟩

/-- For `m ≤ 2 * C` (`0 < C`), `subTargetBlockCount m k C = 2`. -/
theorem subTargetBlockCount_eq_two_of_le {m k C : ℕ} (hC : 0 < C)
    (hm : m ≤ 2 * C) : subTargetBlockCount m k C = 2 := by
  have hceil : ceilPow2 m C ≤ 2 := (ceilPow2_le_pow_iff (r := 1) hC).mpr (by simpa using hm)
  unfold subTargetBlockCount
  omega

/-- `subTargetBlockCount` is monotone in the vertex count `m`. -/
theorem subTargetBlockCount_mono {m₁ m₂ k C : ℕ} (hC : 0 < C) (h : m₁ ≤ m₂) :
    subTargetBlockCount m₁ k C ≤ subTargetBlockCount m₂ k C := by
  have hceil := ceilPow2_mono hC h
  unfold subTargetBlockCount
  omega

/-! ### Block bipartitioning, best-of-two selection, and Deep MGP hierarchy execution -/

section HierarchyExecution

/-- Double a `b`-way partition into a `2 * b`-way partition by bipartitioning each block
`i : Fin b` according to `split i : V → Bool` (`alg:bipartition_blocks`, `main.tex:692-705`). -/
def Partition.bipartitionBlocks {V : Type*} {b : ℕ} (P : Partition V b)
    (split : Fin b → V → Bool) : Partition V (2 * b) where
  blockOf := fun v ↦
    ⟨2 * (P.blockOf v).1 + (if split (P.blockOf v) v then 1 else 0), by
      have h := (P.blockOf v).2
      split_ifs <;> omega⟩

/-- Every vertex in block `i` is mapped by `bipartitionBlocks` to either `2 * i` or `2 * i + 1`. -/
theorem Partition.bipartitionBlocks_div_two {V : Type*} {b : ℕ} (P : Partition V b)
    (split : Fin b → V → Bool) (v : V) :
    ((P.bipartitionBlocks split).blockOf v).1 / 2 = (P.blockOf v).1 := by
  unfold Partition.bipartitionBlocks
  dsimp only
  split_ifs <;> omega

/-- Select the better of two `k`-way partitions `P₁, P₂` of `G` (`main.tex:769-771`): if only
one is `L_{max, k}`-balanced, choose that one; otherwise choose the one with smaller edge cut. -/
noncomputable def selectBetterPartition {V : Type*} [Fintype V] {k : ℕ}
    (G : WeightedGraph V) [DecidableRel G.graph.Adj] (ε : ℝ)
    (P₁ P₂ : Partition V k) : Partition V k :=
  if P₁.natTotalOverload G ε = 0 ∧ P₂.natTotalOverload G ε ≠ 0 then P₁
  else if P₂.natTotalOverload G ε = 0 ∧ P₁.natTotalOverload G ε ≠ 0 then P₂
  else if P₁.cut G ≤ P₂.cut G then P₁ else P₂

/-- If at least one of `P₁, P₂` is `L_{max, k}`-balanced, `selectBetterPartition` returns an
`L_{max, k}`-balanced partition (`main.tex:769-771`). -/
theorem selectBetterPartition_isBalanced {V : Type*} [Fintype V] {k : ℕ}
    (G : WeightedGraph V) [DecidableRel G.graph.Adj] (ε : ℝ) {P₁ P₂ : Partition V k}
    (h : P₁.IsBalanced G ε ∨ P₂.IsBalanced G ε) :
    (selectBetterPartition G ε P₁ P₂).IsBalanced G ε := by
  unfold selectBetterPartition
  have h1 := P₁.isBalanced_iff_natTotalOverload_eq_zero G ε
  have h2 := P₂.isBalanced_iff_natTotalOverload_eq_zero G ε
  split_ifs with ha hb hc
  · exact h1.mpr ha.1
  · exact h2.mpr hb.1
  · rcases h with hP₁ | hP₂
    · exact hP₁
    · have h20 := h2.mp hP₂
      have h10 : P₁.natTotalOverload G ε = 0 := by tauto
      exact h1.mpr h10
  · rcases h with hP₁ | hP₂
    · have h10 := h1.mp hP₁
      have h20 : P₂.natTotalOverload G ε = 0 := by tauto
      exact h2.mpr h20
    · exact hP₂

/-- When both `P₁` and `P₂` are `L_{max, k}`-balanced, `selectBetterPartition` achieves the
minimum edge cut `min (P₁.cut G) (P₂.cut G)` (`main.tex:769-771`). -/
theorem selectBetterPartition_cut_of_both_balanced {V : Type*} [Fintype V]
    {k : ℕ} (G : WeightedGraph V) [DecidableRel G.graph.Adj] (ε : ℝ) {P₁ P₂ : Partition V k}
    (h₁ : P₁.IsBalanced G ε) (h₂ : P₂.IsBalanced G ε) :
    (selectBetterPartition G ε P₁ P₂).cut G = min (P₁.cut G) (P₂.cut G) := by
  unfold selectBetterPartition
  have h10 : P₁.natTotalOverload G ε = 0 :=
    (P₁.isBalanced_iff_natTotalOverload_eq_zero G ε).mp h₁
  have h20 : P₂.natTotalOverload G ε = 0 :=
    (P₂.isBalanced_iff_natTotalOverload_eq_zero G ε).mp h₂
  simp only [h10, h20, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  split_ifs with hle
  · exact (min_eq_left hle).symm
  · exact (min_eq_right (le_of_not_ge hle)).symm

/-- Re-index a partition along a proof of equal block counts. -/
def Partition.castBlocks {V : Type*} {b₁ b₂ : ℕ} (h : b₁ = b₂) (P : Partition V b₁) :
    Partition V b₂ :=
  h ▸ P

/-- Repeatedly apply `bipartitionBlocks` until the partition has `kTarget` blocks
(when `b` and `kTarget` are powers of two with `b ≤ kTarget`), matching Lines 683–685 of
Algorithm 1 (`main.tex:683-685`). -/
def Partition.bipartitionToTarget {V : Type*} (b kTarget : ℕ)
    (hb : IsPowTwo b) (hk : IsPowTwo kTarget) (hle : b ≤ kTarget)
    (P : Partition V b) (oracle : ∀ m : ℕ, Fin m → V → Bool) : Partition V kTarget :=
  if hlt : b < kTarget then
    Partition.bipartitionToTarget (2 * b) kTarget (isPowTwo_two_mul hb) hk
      (isPowTwo_two_mul_le_of_lt hb hk hlt) (P.bipartitionBlocks (oracle b)) oracle
  else
    P.castBlocks (by omega)
termination_by kTarget - b
decreasing_by
  have hb_pos := isPowTwo_pos hb
  omega

/-- A coarsening hierarchy `G_0, G_1, ..., G_ℓ` of finite weighted graphs where each coarser level
is obtained by contracting a clustering `𝒞` (`main.tex:710-714`). -/
inductive CoarseningHierarchy : {n : ℕ} → WeightedGraph (Fin n) → Type where
  /-- Coarsest level `G_ℓ` (base case of recursion). -/
  | base {n : ℕ} (G : WeightedGraph (Fin n)) : CoarseningHierarchy G
  /-- Coarsening step contracting `G` along clustering `𝒞` to `G.contract 𝒞`. -/
  | step {n l : ℕ} (G : WeightedGraph (Fin n)) [DecidableRel G.graph.Adj]
      (𝒞 : Clustering (Fin n) l)
      (hl : l ≤ n)
      (coarse : CoarseningHierarchy (G.contract 𝒞)) : CoarseningHierarchy G

/-- Execute bottom-up Deep MGP (Algorithm 1, `main.tex:663-688, 716-748`) along a coarsening
hierarchy `H`, producing at each level `G` a partition with `subTargetBlockCount n k C` blocks
satisfying invariants **(P)** and **(B)** (using `bipartitionToTarget`, `rebalancePartition`, and
a balance-preserving local refinement `refine`). -/
noncomputable def CoarseningHierarchy.runUncoarsening {n : ℕ} {G : WeightedGraph (Fin n)}
    (H : CoarseningHierarchy G)
    (k C : ℕ) (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) (ε : ℝ)
    (bipartOracle : ∀ m b : ℕ, Fin b → Fin m → Bool)
    (refine : ∀ {m b : ℕ}, WeightedGraph (Fin m) → Partition (Fin m) b → Partition (Fin m) b) :
    Partition (Fin n) (subTargetBlockCount n k C) :=
  match H with
  | .base G =>
      let P0 : Partition (Fin n) 1 := ⟨fun _ ↦ ⟨0, Nat.one_pos⟩⟩
      let kt := subTargetBlockCount n k C
      have hkt_pow : IsPowTwo kt := isPowTwo_subTargetBlockCount hkPow
      have h1_le : 1 ≤ kt := by
        have := (subTargetBlockCount_bounds (nCur := n) (C := C) hk2).1; omega
      let P1 := P0.bipartitionToTarget 1 kt (isPowTwo_pow 0) hkt_pow h1_le (bipartOracle n)
      let P2 := P1.rebalancePartition (isPowTwo_pos hkt_pow) G ε
      refine G P2
  | @CoarseningHierarchy.step n l G _ 𝒞 hl coarse =>
      let Pc := coarse.runUncoarsening k C hC hkPow hk2 ε bipartOracle refine
      let Pproj := Pc.project 𝒞
      let bc := subTargetBlockCount l k C
      let kt := subTargetBlockCount n k C
      have hbc_pow : IsPowTwo bc := isPowTwo_subTargetBlockCount hkPow
      have hkt_pow : IsPowTwo kt := isPowTwo_subTargetBlockCount hkPow
      have hle : bc ≤ kt := subTargetBlockCount_mono hC hl
      let P1 := Pproj.bipartitionToTarget bc kt hbc_pow hkt_pow hle (bipartOracle n)
      let P2 := P1.rebalancePartition (isPowTwo_pos hkt_pow) G ε
      refine G P2

/-- Full Deep MGP execution (`alg:deep_mgp`, `main.tex:663-688, 744-747`): uncoarsens through `H`
and performs any final recursive bipartitioning + rebalancing + refinement needed to reach `k`
blocks on the finest graph `G`. -/
noncomputable def CoarseningHierarchy.runDeepMGP {n : ℕ} {G : WeightedGraph (Fin n)}
    (H : CoarseningHierarchy G)
    (k C : ℕ) (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) (ε : ℝ)
    (bipartOracle : ∀ m b : ℕ, Fin b → Fin m → Bool)
    (refine : ∀ {m b : ℕ}, WeightedGraph (Fin m) → Partition (Fin m) b → Partition (Fin m) b) :
    Partition (Fin n) k :=
  let Psub := H.runUncoarsening k C hC hkPow hk2 ε bipartOracle refine
  let kt := subTargetBlockCount n k C
  have hkt_pow : IsPowTwo kt := isPowTwo_subTargetBlockCount hkPow
  have hle : kt ≤ k := (subTargetBlockCount_bounds hk2).2
  let P1 := Psub.bipartitionToTarget kt k hkt_pow hkPow hle (bipartOracle n)
  let P2 := P1.rebalancePartition (isPowTwo_pos hkPow) G ε
  refine G P2

/-- Invariant **(B)** at every uncoarsening level (`main.tex:724, 740-742`): if local refinement
preserves `L_{max, b}`-balance, then `runUncoarsening` outputs an `L_{max, k_i}`-balanced
partition with `k_i = subTargetBlockCount n k C` blocks (Invariant **(P)**). -/
theorem CoarseningHierarchy.runUncoarsening_isBalanced {n : ℕ} {G : WeightedGraph (Fin n)}
    (H : CoarseningHierarchy G)
    (k C : ℕ) (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) (ε : ℝ)
    (bipartOracle : ∀ m b : ℕ, Fin b → Fin m → Bool)
    (refine : ∀ {m b : ℕ}, WeightedGraph (Fin m) → Partition (Fin m) b → Partition (Fin m) b)
    (hrefine : ∀ {m b : ℕ} (Gm : WeightedGraph (Fin m)) (P : Partition (Fin m) b),
      P.IsBalanced Gm ε → (refine Gm P).IsBalanced Gm ε) :
    (H.runUncoarsening k C hC hkPow hk2 ε bipartOracle refine).IsBalanced G ε := by
  cases H with
  | base G =>
    unfold CoarseningHierarchy.runUncoarsening
    dsimp only
    exact hrefine G _ (Partition.rebalancePartition_isBalanced _ G ε _)
  | step G 𝒞 hl coarse =>
    unfold CoarseningHierarchy.runUncoarsening
    dsimp only
    exact hrefine G _ (Partition.rebalancePartition_isBalanced _ G ε _)

/-- Invariants **(P)** and **(B)** for full Deep MGP (`main.tex:721-747`): `runDeepMGP` produces
a `k`-way partition of `G` satisfying the `L_{max, k}` balance constraint. -/
theorem CoarseningHierarchy.runDeepMGP_isBalanced {n : ℕ} {G : WeightedGraph (Fin n)}
    (H : CoarseningHierarchy G)
    (k C : ℕ) (hC : 0 < C) (hkPow : IsPowTwo k) (hk2 : 2 ≤ k) (ε : ℝ)
    (bipartOracle : ∀ m b : ℕ, Fin b → Fin m → Bool)
    (refine : ∀ {m b : ℕ}, WeightedGraph (Fin m) → Partition (Fin m) b → Partition (Fin m) b)
    (hrefine : ∀ {m b : ℕ} (Gm : WeightedGraph (Fin m)) (P : Partition (Fin m) b),
      P.IsBalanced Gm ε → (refine Gm P).IsBalanced Gm ε) :
    (H.runDeepMGP k C hC hkPow hk2 ε bipartOracle refine).IsBalanced G ε := by
  unfold CoarseningHierarchy.runDeepMGP
  dsimp only
  exact hrefine G _ (Partition.rebalancePartition_isBalanced _ G ε _)

end HierarchyExecution

/-! ### Parallel cost model and recursive Deep MGP running time (`main.tex:806-832`) -/

section RunningTimeModel

/-- Component parallel running-time functions for Deep MGP (`main.tex:816-825`). -/
@[ext]
structure ParallelCostModel where
  /-- Time `T_coarsen(m, q)` for `q` PEs to coarsen an `m`-node graph. -/
  coarsenTime : ℕ → ℕ → ℝ
  /-- Time `T_uncoarsen(m, q)` for `q` PEs to uncoarsen, replicate/select, balance, and refine
  an `m`-node graph. -/
  uncoarsenBalanceTime : ℕ → ℕ → ℝ
  /-- Time `T_bipart(m)` for a single PE to sequentially bipartition an `m`-node subgraph. -/
  bipartitionTime : ℕ → ℝ
  /-- Coarsening time is nonnegative. -/
  coarsenTime_nonneg : ∀ m q, 0 ≤ coarsenTime m q
  /-- Uncoarsening/balancing time is nonnegative. -/
  uncoarsenBalanceTime_nonneg : ∀ m q, 0 ≤ uncoarsenBalanceTime m q
  /-- Sequential bipartitioning time is nonnegative. -/
  bipartitionTime_nonneg : ∀ m, 0 ≤ bipartitionTime m

/-- Assumption (3) (`main.tex:819`): coarsening halves the number of vertices (satisfied by both
`m ↦ ⌊m / 2⌋` and `m ↦ ⌈m / 2⌉`). -/
def IsHalvingCoarsening (halve : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, m / 2 ≤ halve m ∧ halve m ≤ (m + 1) / 2

/-- Characterization of `IsHalvingCoarsening`. -/
theorem isHalvingCoarsening_iff (halve : ℕ → ℕ) :
    IsHalvingCoarsening halve ↔ ∀ m : ℕ, m / 2 ≤ halve m ∧ halve m ≤ (m + 1) / 2 := by
  unfold IsHalvingCoarsening; rfl

/-- Floor halving `m ↦ m / 2` satisfies `IsHalvingCoarsening`. -/
theorem isHalvingCoarsening_div_two : IsHalvingCoarsening (fun m ↦ m / 2) :=
  fun m ↦ ⟨le_rfl, Nat.div_le_div_right (Nat.le_succ m)⟩

/-- Ceiling halving `m ↦ (m + 1) / 2` satisfies `IsHalvingCoarsening`. -/
theorem isHalvingCoarsening_ceil_div_two : IsHalvingCoarsening (fun m ↦ (m + 1) / 2) :=
  fun m ↦ ⟨Nat.div_le_div_right (Nat.le_succ m), le_rfl⟩

/-- Assumptions (4) and (5) (`main.tex:820-821`):
(4) coarsening and uncoarsening/balancing an `m`-node graph on `q` PEs take time
`≤ A₁ * (m / q + log₂ m + 1)` (`O(m / q + log m)`), and
(5) sequential bipartitioning of an `m`-node graph takes linear time `≤ A₂ * m`. -/
def HasScalableComponents (M : ParallelCostModel) (A₁ A₂ : ℝ) : Prop :=
  0 ≤ A₁ ∧ 0 ≤ A₂ ∧
  (∀ m q : ℕ, 1 ≤ m → 1 ≤ q →
    M.coarsenTime m q ≤ A₁ * ((m : ℝ) / q + Real.logb 2 m + 1) ∧
    M.uncoarsenBalanceTime m q ≤ A₁ * ((m : ℝ) / q + Real.logb 2 m + 1)) ∧
  (∀ m : ℕ, M.bipartitionTime m ≤ A₂ * m)

/-- Characterization of `HasScalableComponents`. -/
theorem hasScalableComponents_iff (M : ParallelCostModel) (A₁ A₂ : ℝ) :
    HasScalableComponents M A₁ A₂ ↔
      0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      (∀ m q : ℕ, 1 ≤ m → 1 ≤ q →
        M.coarsenTime m q ≤ A₁ * ((m : ℝ) / q + Real.logb 2 m + 1) ∧
        M.uncoarsenBalanceTime m q ≤ A₁ * ((m : ℝ) / q + Real.logb 2 m + 1)) ∧
      (∀ m : ℕ, M.bipartitionTime m ≤ A₂ * m) := by
  unfold HasScalableComponents; rfl

/-- Maximum integer size `⌊L_{max, b}⌋₊` of any block in an `L_{max, b}`-balanced `b`-way
partition of an `m`-node unit-weighted graph (`main.tex:517, 724, 817`). -/
noncomputable def maxUnitBlockSize (m b : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (max ((1 + ε) * ((m : ℝ) / b)) ((m : ℝ) / b + 1))

/-- Every block of an `L_{max, b}`-balanced partition of a nonempty unit-weighted graph has
size at most `maxUnitBlockSize (Fintype.card V) b ε`. -/
theorem unit_blockWeight_le_maxUnitBlockSize {V : Type*} [Fintype V] [Nonempty V] {b : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (P : Partition V b) (ε : ℝ)
    (hbal : P.IsBalanced (WeightedGraph.ofSimpleGraph H) ε) (i : Fin b) :
    P.blockWeight (WeightedGraph.ofSimpleGraph H) i ≤
      maxUnitBlockSize (Fintype.card V) b ε := by
  have hle := (Partition.isBalanced_iff P (WeightedGraph.ofSimpleGraph H) ε).mp hbal i
  rw [WeightedGraph.maxBalanceBound_eq_max, WeightedGraph.ofSimpleGraph_totalNodeWeight,
    WeightedGraph.ofSimpleGraph_maxNodeWeight, Nat.cast_one] at hle
  have hnonneg : 0 ≤ max ((1 + ε) * ((Fintype.card V : ℝ) / b))
      ((Fintype.card V : ℝ) / b + 1) := le_trans (by positivity) (le_max_right _ _)
  exact (Nat.le_floor_iff hnonneg).mpr hle

/-- Real upper bound on `maxUnitBlockSize m b ε`. -/
theorem maxUnitBlockSize_le (m b : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (maxUnitBlockSize m b ε : ℝ) ≤ (1 + ε) * ((m : ℝ) / b) + 1 := by
  have hnonneg : 0 ≤ max ((1 + ε) * ((m : ℝ) / b)) ((m : ℝ) / b + 1) :=
    le_trans (by positivity) (le_max_right _ _)
  calc (maxUnitBlockSize m b ε : ℝ)
      ≤ max ((1 + ε) * ((m : ℝ) / b)) ((m : ℝ) / b + 1) := Nat.floor_le hnonneg
    _ ≤ (1 + ε) * ((m : ℝ) / b) + 1 := by
        apply max_le
        · linarith
        · have havg : 0 ≤ (m : ℝ) / b := by positivity
          nlinarith

/-- Parallel time of one round of `bipartitionBlocks` (`alg:bipartition_blocks`,
`main.tex:692-705`) doubling `b` balanced blocks of an `m`-node unit-weighted graph across `q` PEs:
each PE handles at most `⌈b / q⌉` blocks of size at most `maxUnitBlockSize m b ε`. -/
noncomputable def bipartitionRoundTime (M : ParallelCostModel) (ε : ℝ)
    (m b q : ℕ) : ℝ :=
  (((b + q - 1) / q : ℕ) : ℝ) * M.bipartitionTime (maxUnitBlockSize m b ε)

/-- Explicit formula for `bipartitionRoundTime`. -/
theorem bipartitionRoundTime_eq (M : ParallelCostModel) (ε : ℝ) (m b q : ℕ) :
    bipartitionRoundTime M ε m b q =
      (((b + q - 1) / q : ℕ) : ℝ) * M.bipartitionTime (maxUnitBlockSize m b ε) := by
  unfold bipartitionRoundTime; rfl

/-- Nonnegativity of `bipartitionRoundTime`. -/
theorem bipartitionRoundTime_nonneg (M : ParallelCostModel) (ε : ℝ) (m b q : ℕ) :
    0 ≤ bipartitionRoundTime M ε m b q :=
  mul_nonneg (Nat.cast_nonneg _) (M.bipartitionTime_nonneg _)

/-- Total parallel time of the `while |Π| < kTarget` bipartitioning loop (`alg:deep_mgp`,
Lines 683–685) starting from `b` blocks up to `kTarget` blocks on `q` PEs. -/
noncomputable def bipartitionLoopTime (M : ParallelCostModel) (ε : ℝ) (m q : ℕ)
    (b kTarget : ℕ) : ℝ :=
  if 0 < b ∧ b < kTarget then
    bipartitionRoundTime M ε m b q + bipartitionLoopTime M ε m q (2 * b) kTarget
  else 0
termination_by kTarget - b
decreasing_by
  omega

/-- Equation lemma for `bipartitionLoopTime` when `0 < b` and `b < kTarget`. -/
theorem bipartitionLoopTime_of_lt (M : ParallelCostModel) (ε : ℝ) {m q b kTarget : ℕ}
    (hb : 0 < b) (hlt : b < kTarget) :
    bipartitionLoopTime M ε m q b kTarget =
      bipartitionRoundTime M ε m b q + bipartitionLoopTime M ε m q (2 * b) kTarget := by
  conv_lhs => unfold bipartitionLoopTime
  simp [hb, hlt]

/-- `bipartitionLoopTime` vanishes once `kTarget ≤ b`. -/
theorem bipartitionLoopTime_eq_zero_of_ge (M : ParallelCostModel) (ε : ℝ) (m q b kTarget : ℕ)
    (h : kTarget ≤ b) : bipartitionLoopTime M ε m q b kTarget = 0 := by
  conv_lhs => unfold bipartitionLoopTime
  have hnot : ¬ (0 < b ∧ b < kTarget) := by omega
  simp [hnot]

/-- Nonnegativity of `bipartitionLoopTime`. -/
theorem bipartitionLoopTime_nonneg (M : ParallelCostModel) (ε : ℝ) (m q b kTarget : ℕ) :
    0 ≤ bipartitionLoopTime M ε m q b kTarget := by
  unfold bipartitionLoopTime
  split_ifs
  · exact add_nonneg (bipartitionRoundTime_nonneg M ε m b q)
      (bipartitionLoopTime_nonneg M ε m q (2 * b) kTarget)
  · exact le_rfl
termination_by kTarget - b
decreasing_by
  omega

/-- Sequential recursive bipartitioning time of a single block of size `s` into `2 ^ d` sub-blocks
(`main.tex:744-747, 1219`). -/
noncomputable def recursiveBipartitionSeqTime (M : ParallelCostModel) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
      M.bipartitionTime s +
        recursiveBipartitionSeqTime M (s / 2) d +
        recursiveBipartitionSeqTime M ((s + 1) / 2) d

/-- Sequential recursive bipartitioning of a block of size `s` into `2 ^ d` sub-blocks takes
time at most `A₂ * s * d` under Assumption (5) (`main.tex:1219`). -/
theorem recursiveBipartitionSeqTime_le {M : ParallelCostModel} {A₂ : ℝ}
    (hbip : ∀ m : ℕ, M.bipartitionTime m ≤ A₂ * m) (s d : ℕ) :
    recursiveBipartitionSeqTime M s d ≤ A₂ * (s : ℝ) * (d : ℝ) := by
  induction d generalizing s with
  | zero => simp [recursiveBipartitionSeqTime]
  | succ d ih =>
    unfold recursiveBipartitionSeqTime
    have h1 := hbip s
    have h2 := ih (s / 2)
    have h3 := ih ((s + 1) / 2)
    have hsum : ((s / 2 : ℕ) : ℝ) + (((s + 1) / 2 : ℕ) : ℝ) = (s : ℝ) := by
      exact_mod_cast (by omega : s / 2 + (s + 1) / 2 = s)
    have hcomb : A₂ * ((s / 2 : ℕ) : ℝ) * (d : ℝ) +
        A₂ * (((s + 1) / 2 : ℕ) : ℝ) * (d : ℝ) = A₂ * (s : ℝ) * (d : ℝ) := by
      calc A₂ * ((s / 2 : ℕ) : ℝ) * (d : ℝ) + A₂ * (((s + 1) / 2 : ℕ) : ℝ) * (d : ℝ)
          = A₂ * (((s / 2 : ℕ) : ℝ) + (((s + 1) / 2 : ℕ) : ℝ)) * (d : ℝ) := by ring
        _ = A₂ * (s : ℝ) * (d : ℝ) := by rw [hsum]
    have hfin : A₂ * (s : ℝ) + A₂ * (s : ℝ) * (d : ℝ) = A₂ * (s : ℝ) * ((d + 1 : ℕ) : ℝ) := by
      push_cast; ring
    linarith

/-- Nonnegativity of `recursiveBipartitionSeqTime`. -/
theorem recursiveBipartitionSeqTime_nonneg (M : ParallelCostModel) (s d : ℕ) :
    0 ≤ recursiveBipartitionSeqTime M s d := by
  induction d generalizing s with
  | zero => simp [recursiveBipartitionSeqTime]
  | succ d ih =>
    unfold recursiveBipartitionSeqTime
    exact add_nonneg (add_nonneg (M.bipartitionTime_nonneg s) (ih (s / 2)))
      (ih ((s + 1) / 2))

/-- Parallel time of the recursive Deep MGP hierarchy execution (`main.tex:663-775`), returning
`(outputBlocks, parallelTime)` on an `m`-node graph with `q` PEs. -/
noncomputable def deepMGPHierarchyRun (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    (k C : ℕ) (m q : ℕ) : ℕ × ℝ :=
  if 2 * C < m ∧ q * C < m ∧ halve m < m then
    let recRes := deepMGPHierarchyRun M ε halve k C (halve m) q
    let kt := subTargetBlockCount m k C
    let tbip := bipartitionLoopTime M ε m q recRes.1 kt
    (max recRes.1 kt, M.coarsenTime m q + recRes.2 + tbip + M.uncoarsenBalanceTime m q)
  else if 2 ≤ q then
    let qL := q / 2
    let qR := q - q / 2
    if 2 * C < m ∧ halve m < m then
      let resL := deepMGPHierarchyRun M ε halve k C (halve m) qL
      let resR := deepMGPHierarchyRun M ε halve k C (halve m) qR
      let tpar := max (M.coarsenTime m qL + resL.2) (M.coarsenTime m qR + resR.2)
      let bc := min resL.1 resR.1
      let kt := subTargetBlockCount m k C
      let tbip := bipartitionLoopTime M ε m q bc kt
      (max bc kt, M.uncoarsenBalanceTime m q + tpar + tbip + M.uncoarsenBalanceTime m q)
    else
      let resL := deepMGPHierarchyRun M ε halve k C m qL
      let resR := deepMGPHierarchyRun M ε halve k C m qR
      let tpar := max resL.2 resR.2
      (min k 2, M.uncoarsenBalanceTime m q + tpar + M.uncoarsenBalanceTime m q)
  else
    let tbip := if 2 ≤ k then M.bipartitionTime m else 0
    (min k 2, tbip + M.uncoarsenBalanceTime m 1)
termination_by m + q
decreasing_by
  all_goals omega

/-- Equation lemma for the top-coarsening branch of `deepMGPHierarchyRun`. -/
theorem deepMGPHierarchyRun_time_top (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    {k C m q : ℕ} (htop : 2 * C < m ∧ q * C < m ∧ halve m < m) :
    (deepMGPHierarchyRun M ε halve k C m q).2 =
      M.coarsenTime m q + (deepMGPHierarchyRun M ε halve k C (halve m) q).2 +
        bipartitionLoopTime M ε m q (deepMGPHierarchyRun M ε halve k C (halve m) q).1
          (subTargetBlockCount m k C) + M.uncoarsenBalanceTime m q := by
  conv_lhs => unfold deepMGPHierarchyRun
  simp [htop]

/-- Equation lemma for the replicated-coarsening branch of `deepMGPHierarchyRun`. -/
theorem deepMGPHierarchyRun_time_rep_coarsen (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    {k C m q : ℕ} (hntop : ¬ (2 * C < m ∧ q * C < m ∧ halve m < m)) (hq : 2 ≤ q)
    (hc : 2 * C < m ∧ halve m < m) :
    (deepMGPHierarchyRun M ε halve k C m q).2 =
      M.uncoarsenBalanceTime m q +
        max (M.coarsenTime m (q / 2) + (deepMGPHierarchyRun M ε halve k C (halve m) (q / 2)).2)
          (M.coarsenTime m (q - q / 2) +
            (deepMGPHierarchyRun M ε halve k C (halve m) (q - q / 2)).2) +
        bipartitionLoopTime M ε m q
          (min (deepMGPHierarchyRun M ε halve k C (halve m) (q / 2)).1
            (deepMGPHierarchyRun M ε halve k C (halve m) (q - q / 2)).1)
          (subTargetBlockCount m k C) +
        M.uncoarsenBalanceTime m q := by
  conv_lhs => unfold deepMGPHierarchyRun
  have hnqC : ¬ (q * C < m) := fun h ↦ hntop ⟨hc.1, h, hc.2⟩
  simp [hnqC, hq, hc]

/-- Equation lemma for the replicated-base branch of `deepMGPHierarchyRun`. -/
theorem deepMGPHierarchyRun_time_rep_base (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    {k C m q : ℕ} (hntop : ¬ (2 * C < m ∧ q * C < m ∧ halve m < m)) (hq : 2 ≤ q)
    (hnc : ¬ (2 * C < m ∧ halve m < m)) :
    (deepMGPHierarchyRun M ε halve k C m q).2 =
      M.uncoarsenBalanceTime m q +
        max (deepMGPHierarchyRun M ε halve k C m (q / 2)).2
          (deepMGPHierarchyRun M ε halve k C m (q - q / 2)).2 +
        M.uncoarsenBalanceTime m q := by
  conv_lhs => unfold deepMGPHierarchyRun
  simp [hntop, hq, hnc]

/-- Equation lemma for the single-PE base case of `deepMGPHierarchyRun`. -/
theorem deepMGPHierarchyRun_time_base (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    {k C m q : ℕ} (hntop : ¬ (2 * C < m ∧ q * C < m ∧ halve m < m)) (hnq : ¬ 2 ≤ q) :
    (deepMGPHierarchyRun M ε halve k C m q).2 =
      (if 2 ≤ k then M.bipartitionTime m else 0) + M.uncoarsenBalanceTime m 1 := by
  conv_lhs => unfold deepMGPHierarchyRun
  simp [hntop, hnq]

/-- Extra finest-level recursive bipartitioning and final balance/refine time when
`k > subTargetBlockCount n k C` (Case (c), `main.tex:744-747, 1217-1220`). -/
noncomputable def finestExtraBipartTime (M : ParallelCostModel) (ε : ℝ)
    (n p k C : ℕ) : ℝ :=
  let k0 := subTargetBlockCount n k C
  if k0 < k then
    let d := Nat.log 2 (k / k0)
    let blocksPerPE := (k0 + p - 1) / p
    let s := maxUnitBlockSize n k0 ε
    (blocksPerPE : ℝ) * recursiveBipartitionSeqTime M s d + M.uncoarsenBalanceTime n p
  else 0

/-- Equation lemma for `finestExtraBipartTime` when `subTargetBlockCount n k C < k`. -/
theorem finestExtraBipartTime_of_lt (M : ParallelCostModel) (ε : ℝ) {n p k C : ℕ}
    (hlt : subTargetBlockCount n k C < k) :
    finestExtraBipartTime M ε n p k C =
      (((subTargetBlockCount n k C + p - 1) / p : ℕ) : ℝ) *
          recursiveBipartitionSeqTime M (maxUnitBlockSize n (subTargetBlockCount n k C) ε)
            (Nat.log 2 (k / subTargetBlockCount n k C)) +
        M.uncoarsenBalanceTime n p := by
  unfold finestExtraBipartTime
  dsimp only
  simp only [hlt, ↓reduceIte]

/-- `finestExtraBipartTime` vanishes when `k ≤ subTargetBlockCount n k C`. -/
theorem finestExtraBipartTime_eq_zero_of_ge (M : ParallelCostModel) (ε : ℝ) {n p k C : ℕ}
    (hge : k ≤ subTargetBlockCount n k C) :
    finestExtraBipartTime M ε n p k C = 0 := by
  unfold finestExtraBipartTime
  dsimp only
  have hnot : ¬ subTargetBlockCount n k C < k := not_lt.mpr hge
  simp only [hnot, ↓reduceIte]

/-- Total parallel running time of Deep MGP on an `n`-node unit-weighted graph with `p` PEs,
`k` blocks, coarsening threshold `C`, and imbalance `ε` (`main.tex:806-830`). -/
noncomputable def deepMGPTime (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    (n p k C : ℕ) : ℝ :=
  (deepMGPHierarchyRun M ε halve k C n p).2 + finestExtraBipartTime M ε n p k C

/-- Explicit sum decomposition of `deepMGPTime`. -/
theorem deepMGPTime_eq (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ) (n p k C : ℕ) :
    deepMGPTime M ε halve n p k C =
      (deepMGPHierarchyRun M ε halve k C n p).2 + finestExtraBipartTime M ε n p k C := by
  unfold deepMGPTime; rfl

/-- Nonnegativity of `deepMGPHierarchyRun`'s time component. -/
theorem deepMGPHierarchyRun_time_nonneg (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    (k C m q : ℕ) : 0 ≤ (deepMGPHierarchyRun M ε halve k C m q).2 := by
  by_cases htop : 2 * C < m ∧ q * C < m ∧ halve m < m
  · rw [deepMGPHierarchyRun_time_top M ε halve htop]
    exact add_nonneg (add_nonneg (add_nonneg (M.coarsenTime_nonneg m q)
      (deepMGPHierarchyRun_time_nonneg M ε halve k C (halve m) q))
      (bipartitionLoopTime_nonneg M ε m q _ _))
      (M.uncoarsenBalanceTime_nonneg m q)
  · by_cases hrep : 2 ≤ q
    · by_cases hc : 2 * C < m ∧ halve m < m
      · rw [deepMGPHierarchyRun_time_rep_coarsen M ε halve htop hrep hc]
        have hL := add_nonneg (M.coarsenTime_nonneg m (q / 2))
          (deepMGPHierarchyRun_time_nonneg M ε halve k C (halve m) (q / 2))
        exact add_nonneg (add_nonneg (add_nonneg (M.uncoarsenBalanceTime_nonneg m q)
          (le_trans hL (le_max_left _ _)))
          (bipartitionLoopTime_nonneg M ε m q _ _))
          (M.uncoarsenBalanceTime_nonneg m q)
      · rw [deepMGPHierarchyRun_time_rep_base M ε halve htop hrep hc]
        have hL := deepMGPHierarchyRun_time_nonneg M ε halve k C m (q / 2)
        exact add_nonneg (add_nonneg (M.uncoarsenBalanceTime_nonneg m q)
          (le_trans hL (le_max_left _ _)))
          (M.uncoarsenBalanceTime_nonneg m q)
    · rw [deepMGPHierarchyRun_time_base M ε halve htop hrep]
      apply add_nonneg
      · split_ifs
        · exact M.bipartitionTime_nonneg m
        · exact le_rfl
      · exact M.uncoarsenBalanceTime_nonneg m 1
termination_by m + q
decreasing_by
  all_goals omega

/-- Nonnegativity of `finestExtraBipartTime`. -/
theorem finestExtraBipartTime_nonneg (M : ParallelCostModel) (ε : ℝ) (n p k C : ℕ) :
    0 ≤ finestExtraBipartTime M ε n p k C := by
  by_cases hlt : subTargetBlockCount n k C < k
  · rw [finestExtraBipartTime_of_lt M ε hlt]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (recursiveBipartitionSeqTime_nonneg M _ _))
      (M.uncoarsenBalanceTime_nonneg n p)
  · rw [finestExtraBipartTime_eq_zero_of_ge M ε (not_lt.mp hlt)]

/-- Nonnegativity of `deepMGPTime`. -/
theorem deepMGPTime_nonneg (M : ParallelCostModel) (ε : ℝ) (halve : ℕ → ℕ)
    (n p k C : ℕ) : 0 ≤ deepMGPTime M ε halve n p k C :=
  add_nonneg (deepMGPHierarchyRun_time_nonneg M ε halve k C n p)
    (finestExtraBipartTime_nonneg M ε n p k C)

/-- The output block count of `deepMGPHierarchyRun` is always `subTargetBlockCount m k C`,
independent of the number of PEs `q` (Invariant **(P)**, `main.tex:721-722`). -/
theorem deepMGPHierarchyRun_blocks (M : ParallelCostModel) (ε : ℝ) {halve : ℕ → ℕ}
    (hhalve : IsHalvingCoarsening halve) {k C : ℕ} (hC : 0 < C) (hk2 : 2 ≤ k) (m q : ℕ) :
    (deepMGPHierarchyRun M ε halve k C m q).1 = subTargetBlockCount m k C := by
  unfold deepMGPHierarchyRun
  split_ifs with htop hrep hcoarsen
  · have hrec := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) q
    have hle : subTargetBlockCount (halve m) k C ≤ subTargetBlockCount m k C :=
      subTargetBlockCount_mono hC (le_of_lt htop.2.2)
    simpa [hrec] using max_eq_right hle
  · have hL := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) (q / 2)
    have hR := deepMGPHierarchyRun_blocks M ε hhalve hC hk2 (halve m) (q - q / 2)
    have hle : subTargetBlockCount (halve m) k C ≤ subTargetBlockCount m k C :=
      subTargetBlockCount_mono hC (le_of_lt hcoarsen.2)
    simpa [hL, hR] using max_eq_right hle
  · have hm_le : m ≤ 2 * C := by
      by_contra hgt
      push Not at hgt
      have hlt : halve m < m := by have := (hhalve m).2; omega
      exact hcoarsen ⟨hgt, hlt⟩
    rw [subTargetBlockCount_eq_two_of_le hC hm_le]
    exact min_eq_right hk2
  · have hq1 : q ≤ 1 := by omega
    have hm_le : m ≤ 2 * C := by
      by_contra hgt
      push Not at hgt
      have hlt : halve m < m := by have := (hhalve m).2; omega
      have hqC : q * C < m := by
        have h1 : q * C ≤ 1 * C := Nat.mul_le_mul_right C hq1
        omega
      exact htop ⟨hgt, hqC, hlt⟩
    rw [subTargetBlockCount_eq_two_of_le hC hm_le]
    exact min_eq_right hk2
termination_by m + q
decreasing_by
  all_goals omega

end RunningTimeModel

end Papers.arxiv_2105_02022
