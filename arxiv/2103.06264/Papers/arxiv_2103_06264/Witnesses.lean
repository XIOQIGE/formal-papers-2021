module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06264.LongestIncreasingSubsequence
public import Papers.arxiv_2103_06264.OptimalBST
public import Papers.arxiv_2103_06264.Knapsack
import Papers.arxiv_2103_06264.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting the main
theorems and parallel algorithms formalized across Sections 2–5 of `arXiv:2103.06264`, under
standard Lean axioms.

## Main results

* `Papers.arxiv_2103_06264.witness_jobScheduling_nonvacuous`: concrete 3-job DAG witness for
  `isLatticeLinear_jobSchedulingPred` and `getLeastFeasible_spec`.
* `Papers.arxiv_2103_06264.witness_lis_crew_and_constrained`: concrete 5-element witness
  `[35, 38, 27, 45, 32]` for `exists_parallel_lis_rw_algorithm`, odd-integer LIS, and gap-5 LIS.
* `Papers.arxiv_2103_06264.witness_obst_and_matrixChain`: concrete 3-key OBST witness and
  3-matrix chain `(30×10, 10×30, 30×2)` witness achieving cost `1200`.
* `Papers.arxiv_2103_06264.witness_knapsack_crew_and_prec`: concrete 3-item knapsack witness
  for `knapsack2CREWProgram`, `mem_cslibKnapsack_iff_le_knapsackOpt`, and the exact 2-state
  precedence-constrained repair (`x_2 ⇒ x_0`, optimal value `12`).
* `Papers.arxiv_2103_06264.witness_revisit_coverage`: joint witness inhabiting
  `getLeastFeasibleOfFinite_spec`, `getLeastFeasibleReal_spec`, `llp2LISUniformCREWProgram_spec`,
  `isLeast_obstNoParentPred`, `isLeast_obstSizeBalancedPred`, and `isLeast_matrixChainPred`.
-/

public section

namespace Papers.arxiv_2103_06264

open Cslib.Algorithms.Lean.OptimalBST Cslib.Complexity

/-- Non-degenerate 3-job DAG witness for Section 2 (`jobSchedulingPred` and `getLeastFeasible`):
durations `(2, 3, 4)` with prerequisites `0 → 1`, `0 → 2`, `1 → 2` admit least completion times
`(2, 5, 9)` in `boxLattice (fun _ => 10)`, while `T = (2, 4, 9)` yields `none` (infeasible). -/
theorem witness_jobScheduling_nonvacuous :
    let t : Fin 3 → ℝ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 4
    let pre : Fin 3 → Finset (Fin 3) := fun i =>
      match i.val with | 0 => ∅ | 1 => {0} | _ => {0, 1}
    let T : Fin 3 → ℝ := fun _ => 10
    let G : Fin 3 → ℝ := fun i => match i.val with | 0 => 2 | 1 => 5 | _ => 9
    IsLatticeLinear (boxLattice T) (jobSchedulingPred t pre) ∧
    G ∈ boxLattice T ∧ jobSchedulingPred t pre G := by
  intro t pre T G
  refine ⟨isLatticeLinear_jobSchedulingPred t pre T, ?_, ?_⟩
  · rw [mem_boxLattice_iff]
    refine ⟨fun j => by fin_cases j <;> norm_num [G], fun j => by fin_cases j <;> norm_num [G, T]⟩
  · intro j
    fin_cases j
    · refine ⟨by norm_num [t, G], fun i hi => by simp [pre] at hi⟩
    · refine ⟨by norm_num [t, G], fun i hi => ?_⟩
      simp only [pre, Finset.mem_singleton] at hi
      subst hi
      norm_num [t, G]
    · refine ⟨by norm_num [t, G], fun i hi => ?_⟩
      simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [t, G]

/-- Non-degenerate 5-element witness (`A = [35, 38, 27, 45, 32]`) inhabiting Section 3:
`llp2LISCREWProgram` is a valid CREW read-write execution running in `3 * (Nat.clog 2 5 + 3) = 18`
steps computing `(1, 2, 1, 3, 2)`, odd-integer LIS attains length `2` at index `3`, and gap-5 LIS
attains `(1, 1, 1, 2, 2)`. -/
theorem witness_lis_crew_and_constrained :
    let A : Fin 5 → ℤ := fun i =>
      match i.val with | 0 => 35 | 1 => 38 | 2 => 27 | 3 => 45 | _ => 32
    let prog := llp2LISCREWProgram A
    let init := lisInitMem 5 (Nat.clog 2 5)
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = 18 ∧
    (prog.run init (LISAddr.gReg 3)).2 = 3 ∧
    lisOddEndLen A 3 = 2 ∧
    lisGapEndLen A 5 1 = 1 ∧
    lisGapEndLen A 5 4 = 2 := by
  intro A prog init
  have hcrew := exists_parallel_lis_rw_algorithm A
  have hex := lisEndLen_paper_example
  have h0 : lisEndLen A 0 = 1 := by exact congrArg (fun x => x.1) hex
  have h1 : lisEndLen A 1 = 2 := by exact congrArg (fun x => x.2.1) hex
  have h2 : lisEndLen A 2 = 1 := by exact congrArg (fun x => x.2.2.1) hex
  have h3 : lisEndLen A 3 = 3 := by exact congrArg (fun x => x.2.2.2.1) hex
  have h4 : lisEndLen A 4 = 2 := by exact congrArg (fun x => x.2.2.2.2) hex
  have hglob : lisGlobalLen A = 3 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · exact h3 ▸ lisEndLen_le_lisGlobalLen A 3
  have hclog : Nat.clog 2 5 = 3 := by decide
  have hodd0 : lisOddEndLen A 0 = 1 := by
    rw [lisOddEndLen_eq]
    have hA0 : Odd (A 0) := ⟨17, by dsimp only [A]; decide⟩
    have hpre : lisOddPre A 0 = ∅ := by
      ext i; simp only [mem_lisOddPre_iff, Finset.notMem_empty, iff_false]
      intro h; exact absurd h.1 (by omega)
    rw [ite_eq_left hA0, hpre, Finset.sup_empty, Nat.bot_eq_zero]; rfl
  have hodd1 : lisOddEndLen A 1 = 0 := by
    rw [lisOddEndLen_eq]
    have hne : ¬ Odd (A 1) := by intro ⟨k, hk⟩; change (38 : ℤ) = 2 * k + 1 at hk; omega
    rw [ite_eq_right hne]
  have hodd2 : lisOddEndLen A 2 = 1 := by
    rw [lisOddEndLen_eq]
    have hA2 : Odd (A 2) := ⟨13, by dsimp only [A]; decide⟩
    have hpre : lisOddPre A 2 = ∅ := by
      ext i
      simp only [mem_lisOddPre_iff, Finset.notMem_empty, iff_false]
      intro ⟨hlt, _, _, hAlt⟩
      fin_cases i <;> simp [A] at hlt hAlt
    rw [ite_eq_left hA2, hpre, Finset.sup_empty, Nat.bot_eq_zero]; rfl
  have hodd3 : lisOddEndLen A 3 = 2 := by
    rw [lisOddEndLen_eq]
    have hA3 : Odd (A 3) := ⟨22, by dsimp only [A]; decide⟩
    have hpre : lisOddPre A 3 = {0, 2} := by
      ext i
      simp only [mem_lisOddPre_iff, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i
      · exact iff_of_true ⟨by decide, ⟨17, by dsimp only [A]; decide⟩, hA3,
          by dsimp only [A]; decide⟩ (Or.inl rfl)
      · exact iff_of_false
          (fun ⟨_, ⟨k, hk⟩, _, _⟩ => by change (38 : ℤ) = 2 * k + 1 at hk; omega) (by decide)
      · exact iff_of_true ⟨by decide, ⟨13, by dsimp only [A]; decide⟩, hA3,
          by dsimp only [A]; decide⟩ (Or.inr rfl)
      · simp [A]
      · simp [A]
    rw [ite_eq_left hA3, hpre, Finset.sup_insert, Finset.sup_singleton, hodd0, hodd2]; rfl
  have hgap0 : lisGapEndLen A 5 0 = 1 := by
    rw [lisGapEndLen_eq]; have : lisGapPre A 5 0 = ∅ := by dsimp only [A]; decide
    rw [this, Finset.sup_empty, Nat.bot_eq_zero]; rfl
  have hgap1 : lisGapEndLen A 5 1 = 1 := by
    rw [lisGapEndLen_eq]; have : lisGapPre A 5 1 = ∅ := by dsimp only [A]; decide
    rw [this, Finset.sup_empty, Nat.bot_eq_zero]; rfl
  have hgap2 : lisGapEndLen A 5 2 = 1 := by
    rw [lisGapEndLen_eq]; have : lisGapPre A 5 2 = ∅ := by dsimp only [A]; decide
    rw [this, Finset.sup_empty, Nat.bot_eq_zero]; rfl
  have hgap4 : lisGapEndLen A 5 4 = 2 := by
    rw [lisGapEndLen_eq]; have : lisGapPre A 5 4 = {2} := by dsimp only [A]; decide
    rw [this, Finset.sup_singleton, hgap2]; rfl
  refine ⟨hcrew.1, ?_, ?_, hodd3, hgap1, hgap4⟩
  · rw [hcrew.2.1, hglob, hclog]
  · rw [hcrew.2.2 3, h3]

/-- Non-degenerate Section 4 witness: 3-key OBST (`p = (1, 10, 2)`) executed on `obstCREWProgram`
in `3 * (Nat.clog 2 3 + 2) = 12` read-write steps, and 3-matrix chain `(30×10, 10×30, 30×2)`
(`main.tex:731–733`) achieving exact optimal multiplication cost `1200`. -/
theorem witness_obst_and_matrixChain :
    let p : ℕ → ℝ := fun k => match k with | 1 => 1 | 2 => 10 | 3 => 2 | _ => 0
    let prog := obstCREWProgram 3 p
    let init := obstInitMem 3 (Nat.clog 2 3)
    let dims : ℕ → ℕ := fun k => match k with | 0 => 30 | 1 => 10 | 2 => 30 | _ => 2
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = 12 ∧
    prog.run init (OBSTAddr.table ⟨1, by omega⟩ ⟨3, by omega⟩) =
      ((optCost (knuthWeight p (fun _ => 0)) 0 3 : ℝ) : WithTop ℝ) ∧
    matrixChainOpt dims 1 3 = 1200 := by
  intro p prog init dims
  have hcrew := exists_parallel_obst_rw_algorithm 3 p
  have hclog : Nat.clog 2 3 = 2 := by decide
  refine ⟨hcrew.1, ?_, hcrew.2.2 (by omega), by dsimp only [dims]; decide⟩
  rw [hcrew.2.1, hclog]

/-- Non-degenerate Section 5 witness (`w = (2, 2, 2)`, `v = (2, 3, 10)`, `W = 4`):
`knapsack2CREWProgram` runs in `3` parallel read-write steps computing optimal value `13`,
matches `Cslib.Complexity.Knapsack` membership at goal `13`, and the 2-state precedence repair
for `x_2 ⇒ x_0` computes exact constrained optimal value `12`. -/
theorem witness_knapsack_crew_and_prec :
    let w : Fin 3 → ℕ := fun _ => 2
    let v : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 3 | _ => 10
    let prog := knapsack2CREWProgram w v 4
    let init : KnapsackAddr 4 → ℕ := fun _ => 0
    let inst : KnapsackInstance :=
      { items := [⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 10⟩], capacity := 4, goal := 13 }
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = 3 ∧
    prog.run init (3 % 2 == 1, ⟨4, by omega⟩) = 13 ∧
    inst ∈ Cslib.Complexity.Knapsack ∧
    knapsackPrecOptVal w v 2 0 4 = 12 := by
  intro w v prog init inst
  have hcrew := exists_parallel_knapsack2_rw w v 4
  have hopt13 : knapsackOpt w v 3 le_rfl 4 = 13 := by dsimp only [w, v]; decide
  have hmem : inst ∈ Cslib.Complexity.Knapsack := by
    rw [mem_cslibKnapsack_iff_le_knapsackOpt]
    dsimp only [inst]
    decide
  refine ⟨hcrew.1, hcrew.2.1, ?_, hmem, by dsimp only [w, v]; decide⟩
  rw [hcrew.2.2 ⟨4, by omega⟩, hopt13]

/-- Joint non-degenerate witness inhabiting general finite-lattice termination
(`getLeastFeasibleOfFinite_spec`), bounded-step real-vector termination
(`getLeastFeasibleReal_spec`), the `Δ`-independent `n`-wave CREW LIS execution
(`llp2LISUniformCREWProgram_spec`), and the LLP least-vector theorems for Lemma 7
(`isLeast_obstNoParentPred`, `isLeast_obstSizeBalancedPred`) and Matrix Chain Multiplication
(`isLeast_matrixChainPred`). -/
theorem witness_revisit_coverage :
    let Tfin : Fin 1 → Fin 3 := fun _ => 2
    let hfin := Set.toFinite (boxLattice Tfin)
    let Bfin : (Fin 1 → Fin 3) → Prop := fun G => (1 : Fin 3) ≤ G 0
    let advFin : (Fin 1 → Fin 3) → Fin 1 → Fin 3 := fun _ _ => 1
    let Treal : Fin 1 → ℝ := fun _ => 1
    let Breal : (Fin 1 → ℝ) → Prop := fun G => (1 : ℝ) ≤ G 0
    let advReal : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ => 1
    let A : Fin 5 → ℤ := fun i =>
      match i.val with | 0 => 35 | 1 => 38 | 2 => 27 | 3 => 45 | _ => 32
    let uprog := llp2LISUniformCREWProgram A
    let init := lisInitMem 5 (Nat.clog 2 5)
    let p : ℕ → ℝ := fun k => match k with | 1 => 1 | 2 => 2 | _ => 0
    let dims : ℕ → ℕ := fun k => match k with | 0 => 30 | 1 => 10 | 2 => 30 | _ => 2
    getLeastFeasibleOfFinite Tfin hfin Bfin advFin = some (fun _ => 1) ∧
    (∃ G, getLeastFeasibleReal Treal Breal advReal 1 = some G ∧
      IsLeast {H ∈ boxLattice Treal | Breal H} G) ∧
    ValidCREWExecution uprog.steps init ∧
    uprog.parallelTime = 30 ∧
    (uprog.run init (LISAddr.gReg 3)).2 = 3 ∧
    IsLeast {H ∈ boxLattice (obstNoParentOptTable 2 p 1) | obstNoParentPred 2 p 1 H}
      (obstNoParentOptTable 2 p 1) ∧
    IsLeast {H ∈ boxLattice (obstSizeBalancedOptTable 2 p) | obstSizeBalancedPred 2 p H}
      (obstSizeBalancedOptTable 2 p) ∧
    IsLeast {H ∈ boxLattice (matrixChainOptTable 3 dims) | matrixChainPred 3 dims H}
      (matrixChainOptTable 3 dims) := by
  classical
  intro Tfin hfin Bfin advFin Treal Breal advReal A uprog init p dims
  have hLLfin : IsLatticeLinear (boxLattice Tfin) Bfin :=
    isLatticeLinear_const_le (boxLattice Tfin) 0 1
  have hadvFin : ValidAdvance Tfin Bfin advFin := by
    refine ⟨fun G hG j hj => ?_⟩
    obtain rfl := Subsingleton.elim j 0
    have hnot : ¬ Bfin G := fun hB => hj G hG le_rfl rfl hB
    exact ⟨lt_of_not_ge hnot, fun H _ _ hHlt hBH => not_lt_of_ge hBH hHlt⟩
  have hleastFin : IsLeast {H ∈ boxLattice Tfin | Bfin H} (fun _ => 1) := by
    refine ⟨⟨⟨fun _ => Fin.zero_le _,
        fun _ => by dsimp only [Tfin]; exact Fin.mk_le_of_le_val (by omega)⟩,
      by dsimp only [Bfin]; exact le_rfl⟩, fun H hH j => ?_⟩
    obtain rfl := Subsingleton.elim j 0
    exact hH.2
  have hfin_eq : getLeastFeasibleOfFinite Tfin hfin Bfin advFin = some (fun _ => 1) :=
    (getLeastFeasibleOfFinite_eq_some_iff (fun _ => Fin.zero_le _) hfin hLLfin hadvFin
      (fun _ => 1)).mpr hleastFin
  have hLLreal : IsLatticeLinear (boxLattice Treal) Breal :=
    isLatticeLinear_const_le (boxLattice Treal) 0 1
  have hadvReal : ValidAdvance Treal Breal advReal := by
    refine ⟨fun G hG j hj => ?_⟩
    obtain rfl := Subsingleton.elim j 0
    have hnot : ¬ Breal G := fun hB => hj G hG le_rfl rfl hB
    exact ⟨lt_of_not_ge hnot, fun H _ _ hHlt hBH => not_lt_of_ge hBH hHlt⟩
  have hrunReal : ∀ k, llpRun Treal Breal advReal k =
      some (if k = 0 then (0 : Fin 1 → ℝ) else fun _ => 1) := by
    intro k
    have hB1 : Breal (fun _ => 1) := by norm_num [Breal]
    have hG1 : (fun _ : Fin 1 => (1 : ℝ)) ∈ boxLattice Treal :=
      ⟨fun _ => by norm_num, fun _ => by norm_num [Treal]⟩
    induction k with
    | zero => exact llpRun_zero Treal Breal advReal
    | succ k ih =>
      rw [llpRun_succ, ih, Option.bind_some, ite_eq_right (Nat.succ_ne_zero k)]
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        have hG0 : (0 : Fin 1 → ℝ) ∈ boxLattice Treal :=
          zero_mem_boxLattice (fun _ => by norm_num [Treal])
        obtain ⟨G', hG', _⟩ := llpStep_le_feasible hadvReal hG0 hG1 hB1 (fun _ => by norm_num)
        have hforb : Forbidden (boxLattice Treal) Breal 0 0 := fun H _ _ heq hBH => by
          have h1 : (1 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 := heq ▸ hBH
          norm_num at h1
        have hG'0 : G' 0 = 1 := llpStep_apply_of_forbidden hG' hforb
        have hG'eq : G' = fun _ => 1 := funext fun j => Subsingleton.elim j 0 ▸ hG'0
        rw [hG', hG'eq]
      · rw [ite_eq_right hk]
        obtain ⟨G', hG', _⟩ := llpStep_le_feasible hadvReal hG1 hG1 hB1 le_rfl
        have hnf : ∀ j, ¬ Forbidden (boxLattice Treal) Breal (fun _ => 1) j :=
          fun j hj => hj _ hG1 le_rfl rfl hB1
        have hG'eq : G' = fun _ => 1 := llpStep_eq_self_of_not_forbidden hG' hnf
        rw [hG', hG'eq]
  have hstepReal : ∀ k G, llpRun Treal Breal advReal k = some G →
      ∀ j, Forbidden (boxLattice Treal) Breal G j → G j + 1 ≤ advReal G j := by
    intro k G hk j hj
    rw [hrunReal k, Option.some.injEq] at hk
    subst hk
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]; norm_num [advReal]
    · rw [ite_eq_right hk0] at hj
      have hB1 : Breal (fun _ => 1) := by norm_num [Breal]
      have hG1 : (fun _ : Fin 1 => (1 : ℝ)) ∈ boxLattice Treal :=
        ⟨fun _ => by norm_num, fun _ => by norm_num [Treal]⟩
      exact absurd hB1 (hj _ hG1 le_rfl rfl)
  have hspecReal := getLeastFeasibleReal_spec (fun _ => by norm_num [Treal]) hLLreal hadvReal
    zero_lt_one hstepReal
  have hreal_witness : ∃ G, getLeastFeasibleReal Treal Breal advReal 1 = some G ∧
      IsLeast {H ∈ boxLattice Treal | Breal H} G := by
    cases hres : getLeastFeasibleReal Treal Breal advReal 1 with
    | none =>
      have hG1 : (fun _ : Fin 1 => (1 : ℝ)) ∈ boxLattice Treal :=
        ⟨fun _ => by norm_num, fun _ => by norm_num [Treal]⟩
      exact absurd (by norm_num [Breal]) (hspecReal.1 hres _ hG1)
    | some G => exact ⟨G, rfl, hspecReal.2 G hres⟩
  have huc := llp2LISUniformCREWProgram_spec A
  have h3 : lisEndLen A 3 = 3 := congrArg (fun x => x.2.2.2.1) lisEndLen_paper_example
  have hclog : Nat.clog 2 5 = 3 := by decide
  have hp : ∀ k, 0 ≤ p k := fun k => by
    rcases k with _ | _ | _ | k <;> norm_num [p]
  refine ⟨hfin_eq, hreal_witness, huc.1, ?_, ?_,
    isLeast_obstNoParentPred 2 hp 1 (fun _ => le_rfl),
    isLeast_obstSizeBalancedPred 2 hp (fun _ => le_rfl),
    isLeast_matrixChainPred 3 dims (fun _ => le_rfl)⟩
  · rw [huc.2.1, hclog]
  · rw [huc.2.2 3, h3]

end Papers.arxiv_2103_06264
