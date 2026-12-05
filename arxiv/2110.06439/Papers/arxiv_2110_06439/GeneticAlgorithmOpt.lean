module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GlobalOptimization.GeneticAlgorithm.Basic
public import Papers.arxiv_2110_06439.ScalingAndOpt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Algorithm 1: Elitist Genetic Algorithm & Complexity for RIS Phase Optimization

Formalizes Section IV, Algorithm 1 and its computational complexity (`HWI.tex:313-331`) of
Dai et al., `arXiv:2110.06439v1`:
- Ordered two-point crossover `twoPointCrossover` using `GeneticAlgorithm.crossoverLeft` with
  `min c₁ c₂` and `max c₁ c₂` (`HWI.tex:326`).
- Descending objective ranking `rankedPop` via `Tuple.sortDesc` and exact three-way partition into
  top-`S_e` elites, middle-`S_p` crossover pool, and bottom-`S_m` mutation pool (`HWI.tex:323-326`).
- Uniform mutation `uniformMutate` on the bottom `S_m` ranked individuals (`HWI.tex:325`).
- Baker's stochastic universal sampling (SUS) `susSelectIdx` on the middle `S_p` ranked individuals
  with exact interval characterization, positive-weight guarantee, and `< 1` zero-bias spread
  (`HWI.tex:326`).
- Complete generation transition `gaStep`, `100 * N`-bounded run `gaTrace` / `gaOutput` returning
  the fittest chromosome (`HWI.tex:322,329`), invariants via `GeneticAlgorithm.IsElitistTransition`,
  specializations to `sumRate` (compiled eq. (18) ``) and `minRate` (compiled eq. (20)
  ``), and evaluation complexity `gaRunEvalCost` (`100 * S * M * N^3` at `q = 100 * N`).
-/

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Ordered Two-Point Crossover & Population Fitness Helpers -/

/-- Ordered two-point crossover on RIS phase chromosomes via `GeneticAlgorithm.crossoverLeft`,
taking `y` on `[min c₁ c₂, max c₁ c₂)` and `x` outside (`HWI.tex:326`). -/
def twoPointCrossover {N : ℕ} (c₁ c₂ : ℕ) (x y : Fin N → ℝ) : Fin N → ℝ :=
  GeneticAlgorithm.crossoverLeft (min c₁ c₂) x
    (GeneticAlgorithm.crossoverLeft (max c₁ c₂) y x)

/-- Definitional unfolding of `twoPointCrossover`. -/
theorem twoPointCrossover_def {N : ℕ} (c₁ c₂ : ℕ) (x y : Fin N → ℝ) :
    twoPointCrossover c₁ c₂ x y =
      GeneticAlgorithm.crossoverLeft (min c₁ c₂) x
        (GeneticAlgorithm.crossoverLeft (max c₁ c₂) y x) := by
  unfold twoPointCrossover; rfl

/-- Coordinatewise evaluation of ordered `twoPointCrossover`. -/
@[simp]
lemma twoPointCrossover_apply {N : ℕ} (c₁ c₂ : ℕ) (x y : Fin N → ℝ) (n : Fin N) :
    twoPointCrossover c₁ c₂ x y n =
      if n.1 < min c₁ c₂ then x n else if n.1 < max c₁ c₂ then y n else x n := by
  simp [twoPointCrossover_def, GeneticAlgorithm.crossoverLeft_apply]

/-- Cut-point symmetry of `twoPointCrossover`. -/
theorem twoPointCrossover_comm_cuts {N : ℕ} (c₁ c₂ : ℕ) (x y : Fin N → ℝ) :
    twoPointCrossover c₁ c₂ x y = twoPointCrossover c₂ c₁ x y := by
  ext n; simp [min_comm, max_comm]

/-- Between `min c₁ c₂` and `max c₁ c₂`, `twoPointCrossover` copies parent `y`. -/
theorem twoPointCrossover_eq_right {N : ℕ} {c₁ c₂ : ℕ} (x y : Fin N → ℝ) {n : Fin N}
    (hlo : min c₁ c₂ ≤ n.1) (hhi : n.1 < max c₁ c₂) :
    twoPointCrossover c₁ c₂ x y n = y n := by
  simp [twoPointCrossover_apply, not_lt.mpr hlo, hhi]

/-- Ordered two-point crossover preserves membership in `[0, 2π)^N`. -/
theorem twoPointCrossover_mem_phaseBox {N : ℕ} (c₁ c₂ : ℕ) {x y : Fin N → ℝ}
    (hx : x ∈ phaseBox N) (hy : y ∈ phaseBox N) :
    twoPointCrossover c₁ c₂ x y ∈ phaseBox N := by
  rw [phaseBox_def] at hx hy ⊢
  intro n hn; rw [twoPointCrossover_apply]
  split_ifs <;> [exact hx n hn; exact hy n hn; exact hx n hn]

/-- Best objective value attained across a finite nonempty population `P`. -/
noncomputable def bestPopObj {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) : ℝ :=
  -GeneticAlgorithm.bestPopVal (fun θ ↦ -obj θ) P

/-- Definitional unfolding of `bestPopObj`. -/
theorem bestPopObj_def {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) :
    bestPopObj obj P = -GeneticAlgorithm.bestPopVal (fun θ ↦ -obj θ) P := by
  unfold bestPopObj; rfl

/-- Every member's objective is bounded above by `bestPopObj`. -/
theorem le_bestPopObj {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) (i : ι) : obj (P i) ≤ bestPopObj obj P := by
  rw [bestPopObj_def, le_neg]; exact GeneticAlgorithm.bestPopVal_le (fun θ ↦ -obj θ) P i

/-- Fittest chromosome in population `P` maximizing `obj` (`HWI.tex:329`). -/
noncomputable def fittestChromosome {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) : Fin N → ℝ :=
  P (GeneticAlgorithm.bestPopIdx (fun θ ↦ -obj θ) P)

/-- Definitional unfolding of `fittestChromosome`. -/
theorem fittestChromosome_def {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) :
    fittestChromosome obj P = P (GeneticAlgorithm.bestPopIdx (fun θ ↦ -obj θ) P) := by
  unfold fittestChromosome; rfl

/-- `obj (fittestChromosome obj P)` attains `bestPopObj obj P`. -/
theorem obj_fittestChromosome {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) :
    obj (fittestChromosome obj P) = bestPopObj obj P := by
  rw [fittestChromosome_def, bestPopObj_def, GeneticAlgorithm.bestPopVal_def, neg_neg]

/-- `fittestChromosome` dominates every member of `P`. -/
theorem le_obj_fittestChromosome {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (obj : (Fin N → ℝ) → ℝ) (P : ι → Fin N → ℝ) (i : ι) :
    obj (P i) ≤ obj (fittestChromosome obj P) := by
  rw [obj_fittestChromosome obj P]; exact le_bestPopObj obj P i

/-- If every member of `P` lies in `phaseBox N`, so does `fittestChromosome`. -/
theorem fittestChromosome_mem_phaseBox {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] (obj : (Fin N → ℝ) → ℝ) {P : ι → Fin N → ℝ}
    (hP : ∀ i, P i ∈ phaseBox N) : fittestChromosome obj P ∈ phaseBox N :=
  hP _

/-! ### 2. Descending Ranking & Three-Way Partition (`HWI.tex:323-326`) -/

/-- Sorting permutation placing population `P` in descending order of `obj` (`HWI.tex:323`). -/
noncomputable def rankPerm (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) : Equiv.Perm (Fin (g.popPred + 1)) :=
  Tuple.sortDesc (fun i ↦ obj (P i))

/-- Population `P` sorted in descending order of `obj` (`HWI.tex:323`). -/
noncomputable def rankedPop (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) : Fin (g.popPred + 1) → Fin g.N → ℝ :=
  fun i ↦ P (rankPerm g obj P i)

/-- Definitional unfolding of `rankedPop`. -/
theorem rankedPop_def (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (i : Fin (g.popPred + 1)) :
    rankedPop g obj P i = P (Tuple.sortDesc (fun j ↦ obj (P j)) i) := by
  unfold rankedPop rankPerm; rfl

/-- Objective values along `rankedPop` are descending (`Antitone`). -/
theorem antitone_obj_rankedPop (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    Antitone (fun i ↦ obj (rankedPop g obj P i)) :=
  Tuple.antitone_sortDesc (fun i ↦ obj (P i))

/-- `rankedPop` preserves `phaseBox g.N` feasibility. -/
theorem rankedPop_mem_phaseBox (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    {P : Fin (g.popPred + 1) → Fin g.N → ℝ} (hP : ∀ i, P i ∈ phaseBox g.N)
    (i : Fin (g.popPred + 1)) : rankedPop g obj P i ∈ phaseBox g.N :=
  hP _

/-- The top ranked chromosome `rankedPop g obj P 0` attains `bestPopObj obj P`. -/
theorem obj_rankedPop_zero_eq_bestPopObj (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    obj (rankedPop g obj P 0) = bestPopObj obj P := by
  apply le_antisymm
  · rw [rankedPop_def]; exact le_bestPopObj obj P _
  · rw [← obj_fittestChromosome obj P, fittestChromosome_def]
    set j := GeneticAlgorithm.bestPopIdx (fun θ ↦ -obj θ) P
    have hidx : rankPerm g obj P ((rankPerm g obj P).symm j) = j :=
      (rankPerm g obj P).apply_symm_apply j
    calc obj (P j) = obj (rankedPop g obj P ((rankPerm g obj P).symm j)) := by
          rw [rankedPop, hidx]
      _ ≤ obj (rankedPop g obj P 0) :=
          antitone_obj_rankedPop g obj P (Fin.zero_le _)

/-- Top `S_e` ranked elites (`0 .. S_e - 1`, `HWI.tex:324`). -/
noncomputable def eliteSlice (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (e : Fin g.S_e) : Fin g.N → ℝ :=
  rankedPop g obj P ⟨e.1, by
    have he := e.2; have h1 := g.popPred_succ; have h2 := g.popSize_def; omega⟩

/-- Middle `S_p` ranked individuals for crossover (`S_e .. S_e + S_p - 1`, `HWI.tex:326`). -/
noncomputable def middleSlice (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (j : Fin g.S_p) : Fin g.N → ℝ :=
  rankedPop g obj P ⟨g.S_e + j.1, by
    have hj := j.2; have h1 := g.popPred_succ; have h2 := g.popSize_def; omega⟩

/-- Bottom `S_m` ranked individuals for mutation (`S_e + S_p .. S - 1`, `HWI.tex:325`). -/
noncomputable def bottomSlice (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (j : Fin g.S_m) : Fin g.N → ℝ :=
  rankedPop g obj P ⟨g.S_e + g.S_p + j.1, by
    have hj := j.2; have h1 := g.popPred_succ; have h2 := g.popSize_def; omega⟩

/-- Elite `0` equals `rankedPop g obj P 0`. -/
theorem eliteSlice_zero_eq_rankedPop_zero (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    eliteSlice g obj P ⟨0, g.hSe⟩ = rankedPop g obj P 0 := by
  unfold eliteSlice; rfl

/-- Every bottom-slice member has fitness at most every middle-slice member. -/
theorem obj_bottomSlice_le_middleSlice (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (b : Fin g.S_m) (m : Fin g.S_p) :
    obj (bottomSlice g obj P b) ≤ obj (middleSlice g obj P m) :=
  antitone_obj_rankedPop g obj P (Fin.mk_le_mk.mpr (by have := m.2; omega))

/-- Every middle-slice member has fitness at most every elite-slice member. -/
theorem obj_middleSlice_le_eliteSlice (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (m : Fin g.S_p) (e : Fin g.S_e) :
    obj (middleSlice g obj P m) ≤ obj (eliteSlice g obj P e) :=
  antitone_obj_rankedPop g obj P (Fin.mk_le_mk.mpr (by have := e.2; omega))

/-- `eliteSlice` preserves `[0, 2π)^N`. -/
theorem eliteSlice_mem_phaseBox (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    {P : Fin (g.popPred + 1) → Fin g.N → ℝ} (hP : ∀ i, P i ∈ phaseBox g.N)
    (e : Fin g.S_e) : eliteSlice g obj P e ∈ phaseBox g.N :=
  rankedPop_mem_phaseBox g obj hP _

/-- `middleSlice` preserves `[0, 2π)^N`. -/
theorem middleSlice_mem_phaseBox (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    {P : Fin (g.popPred + 1) → Fin g.N → ℝ} (hP : ∀ i, P i ∈ phaseBox g.N)
    (m : Fin g.S_p) : middleSlice g obj P m ∈ phaseBox g.N :=
  rankedPop_mem_phaseBox g obj hP _

/-- `bottomSlice` preserves `[0, 2π)^N`. -/
theorem bottomSlice_mem_phaseBox (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    {P : Fin (g.popPred + 1) → Fin g.N → ℝ} (hP : ∀ i, P i ∈ phaseBox g.N)
    (b : Fin g.S_m) : bottomSlice g obj P b ∈ phaseBox g.N :=
  rankedPop_mem_phaseBox g obj hP _

/-! ### 3. Uniform Mutation & Stochastic Universal Sampling (`HWI.tex:325-326`) -/

/-- Uniform mutation on a phase chromosome (`HWI.tex:325`): replaces each mutated locus `n`
(`mask n = true`) with a uniform draw `draw n ∈ [0, 2π)` while preserving unmutated loci. -/
def uniformMutate {N : ℕ} (mask : Fin N → Bool) (draw x : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ if mask n then draw n else x n

/-- Definitional unfolding of `uniformMutate`. -/
theorem uniformMutate_def {N : ℕ} (mask : Fin N → Bool) (draw x : Fin N → ℝ) :
    uniformMutate mask draw x = fun n ↦ if mask n then draw n else x n := by
  unfold uniformMutate; rfl

/-- Coordinatewise evaluation of `uniformMutate`. -/
@[simp]
lemma uniformMutate_apply {N : ℕ} (mask : Fin N → Bool) (draw x : Fin N → ℝ) (n : Fin N) :
    uniformMutate mask draw x n = if mask n then draw n else x n := by
  unfold uniformMutate; rfl

/-- Uniform mutation preserves `[0, 2π)^N` whenever `draw, x ∈ phaseBox N`. -/
theorem uniformMutate_mem_phaseBox {N : ℕ} (mask : Fin N → Bool) {draw x : Fin N → ℝ}
    (hdraw : draw ∈ phaseBox N) (hx : x ∈ phaseBox N) :
    uniformMutate mask draw x ∈ phaseBox N := by
  rw [phaseBox_def] at hdraw hx ⊢
  intro n hn; rw [uniformMutate_apply]
  split_ifs <;> [exact hdraw n hn; exact hx n hn]

/-- Nonnegative SUS selection weights for the middle `S_p` ranked individuals. -/
noncomputable def susWeights (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (j : Fin g.S_p) : ℝ :=
  max 0 (obj (middleSlice g obj P j))

/-- For nonnegative objectives (`sumRate`, `minRate`), `susWeights` equals `obj ∘ middleSlice`. -/
theorem susWeights_eq_obj_of_nonneg (g : GAParams) {obj : (Fin g.N → ℝ) → ℝ}
    (hnn : ∀ θ, 0 ≤ obj θ) (P : Fin (g.popPred + 1) → Fin g.N → ℝ) (j : Fin g.S_p) :
    susWeights g obj P j = obj (middleSlice g obj P j) :=
  max_eq_right (hnn _)

/-- Inclusive cumulative weight prefix sum `∑_{t ≤ j} w t`. -/
def susCumSum {m : ℕ} (w : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ t : Fin m, if t.1 ≤ j.1 then w t else 0

/-- Exclusive cumulative weight prefix sum `∑_{t < j} w t`. -/
def susPrevCum {m : ℕ} (w : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ t : Fin m, if t.1 < j.1 then w t else 0

/-- Total weight `∑_t w t` across the SUS pool. -/
def susTotalFit {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  ∑ t : Fin m, w t

/-- Equally spaced SUS pointer `(u + r) * (totalFit / P_cnt)` for `r : Fin P_cnt`. -/
noncomputable def susPointer {m : ℕ} (w : Fin m → ℝ) (P_cnt : ℕ) (u : ℝ) (r : Fin P_cnt) : ℝ :=
  (u + (r.1 : ℝ)) * (susTotalFit w / (P_cnt : ℝ))

/-- Baker's stochastic universal sampling (SUS) parent selector (`HWI.tex:326`): selects the first
index `j : Fin m` whose inclusive cumulative weight strictly exceeds `susPointer w P_cnt u r`. -/
noncomputable def susSelectIdx {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (P_cnt : ℕ) (u : ℝ)
    (r : Fin P_cnt) : Fin m :=
  let s := Finset.univ.filter fun j : Fin m ↦ susPointer w P_cnt u r < susCumSum w j
  if hs : s.Nonempty then s.min' hs else ⟨0, hm⟩

private lemma susCumSum_eq_prev_add {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    susCumSum w j = susPrevCum w j + w j := by
  rw [susCumSum, susPrevCum]
  have hsplit : ∀ t : Fin m,
      (if t.1 ≤ j.1 then w t else 0) =
        (if t.1 < j.1 then w t else 0) + (if t = j then w t else 0) := by
    intro t
    by_cases hlt : t.1 < j.1
    · have hne : t ≠ j := fun h ↦ by subst h; omega
      simp [hlt, hlt.le, hne]
    · by_cases heq : t = j
      · subst heq; simp
      · have hle : ¬ t.1 ≤ j.1 := fun h ↦ by
          have : t.1 = j.1 := by omega
          exact heq (Fin.ext this)
        simp [hlt, hle, heq]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma susCumSum_le_susPrevCum_of_lt {m : ℕ} {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t)
    {t j : Fin m} (htj : t < j) : susCumSum w t ≤ susPrevCum w j := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (Nat.lt_of_le_of_lt h1 htj) h2
  · exact hw x
  · exact le_rfl

private lemma susPrevCum_zero {m : ℕ} (w : Fin m → ℝ) (hm : 0 < m) :
    susPrevCum w ⟨0, hm⟩ = 0 := by
  simp [susPrevCum]

private lemma susPrevCum_succ_val {m : ℕ} (w : Fin m → ℝ) {j : Fin m} (hj : 0 < j.1) :
    susPrevCum w j = susCumSum w ⟨j.1 - 1, by omega⟩ := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hiff : t.1 < j.1 ↔ t.1 ≤ j.1 - 1 := by omega
  simp [hiff]

private lemma susCumSum_last {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) :
    susCumSum w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = susTotalFit w := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : t.1 ≤ m - 1 := by omega
  simp [ht]

private lemma susCumSum_le_total {m : ℕ} {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t) (j : Fin m) :
    susCumSum w j ≤ susTotalFit w := by
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hw t

private lemma susPrevCum_nonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t) (j : Fin m) :
    0 ≤ susPrevCum w j :=
  Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hw t; exact le_rfl]

/-- Exact interval characterization of Baker's SUS selection when `0 ≤ u < 1` and `0 < totalFit`. -/
theorem susSelectIdx_eq_iff {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hW : 0 < susTotalFit w) {P_cnt : ℕ} (hP : 0 < P_cnt) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (r : Fin P_cnt) (j : Fin m) :
    susSelectIdx hm w P_cnt u r = j ↔
      susPrevCum w j ≤ susPointer w P_cnt u r ∧ susPointer w P_cnt u r < susCumSum w j := by
  set ptr := susPointer w P_cnt u r
  set s := Finset.univ.filter fun i : Fin m ↦ ptr < susCumSum w i
  have hP_pos : (0 : ℝ) < (P_cnt : ℝ) := Nat.cast_pos.mpr hP
  have hptr_nn : 0 ≤ ptr := by
    have hur : 0 ≤ u + (r.1 : ℝ) := add_nonneg hu0 (Nat.cast_nonneg _)
    exact mul_nonneg hur (div_nonneg hW.le hP_pos.le)
  have hptr_lt : ptr < susTotalFit w := by
    have hr_lt : u + (r.1 : ℝ) < (P_cnt : ℝ) := by
      have : (r.1 : ℝ) + 1 ≤ (P_cnt : ℝ) := by exact_mod_cast r.2
      linarith
    have hdiv : (u + (r.1 : ℝ)) / (P_cnt : ℝ) < 1 := (div_lt_one hP_pos).mpr hr_lt
    calc ptr = ((u + (r.1 : ℝ)) / (P_cnt : ℝ)) * susTotalFit w := by
          simp only [ptr, susPointer]; ring
      _ < 1 * susTotalFit w := mul_lt_mul_of_pos_right hdiv hW
      _ = susTotalFit w := one_mul _
  have hs_ne : s.Nonempty := by
    refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [susCumSum_last hm w]
  have hsel : susSelectIdx hm w P_cnt u r = s.min' hs_ne := by
    change (if hs : s.Nonempty then s.min' hs else ⟨0, hm⟩) = s.min' hs_ne
    simp [hs_ne]
  rw [hsel]
  constructor
  · intro hmin
    have hj_mem : j ∈ s := hmin ▸ Finset.min'_mem s hs_ne
    have hgt : ptr < susCumSum w j := (Finset.mem_filter.mp hj_mem).2
    refine ⟨?_, hgt⟩
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
      rw [hj_eq, susPrevCum_zero w hm]
      exact hptr_nn
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      let k : Fin m := ⟨j.1 - 1, by omega⟩
      have hkj : k < j := Fin.mk_lt_mk.mpr (by omega)
      have hk_not : k ∉ s := fun hk ↦ not_le_of_gt hkj (hmin ▸ Finset.min'_le s k hk)
      have hk_le : susCumSum w k ≤ ptr := not_lt.mp (fun h ↦ hk_not (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
      rwa [susPrevCum_succ_val w hj_pos]
  · rintro ⟨hlo, hhi⟩
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
    apply le_antisymm (Finset.min'_le s j hj_mem)
    refine Finset.le_min' s hs_ne j fun t ht ↦ ?_
    by_contra hlt; push Not at hlt
    have ht_lt : susCumSum w t ≤ ptr :=
      (susCumSum_le_susPrevCum_of_lt hw hlt).trans hlo
    exact not_lt_of_ge ht_lt (Finset.mem_filter.mp ht).2

/-- SUS never selects a zero-weight individual when `0 ≤ u < 1` and `0 < totalFit`. -/
theorem pos_weight_of_susSelectIdx {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hW : 0 < susTotalFit w) {P_cnt : ℕ} (hP : 0 < P_cnt) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (r : Fin P_cnt) : 0 < w (susSelectIdx hm w P_cnt u r) := by
  have h := (susSelectIdx_eq_iff hm hw hW hP hu0 hu1 r _).mp rfl
  rw [susCumSum_eq_prev_add] at h
  linarith

/-- Baker's zero-bias and minimal-spread property: the number of SUS pointers selecting `j`
differs from the expected selection count `P_cnt * w j / susTotalFit w` by strictly less than
`1`. -/
theorem susSelectIdx_count_bounds {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hW : 0 < susTotalFit w) {P_cnt : ℕ} (hP : 0 < P_cnt) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (j : Fin m) :
    let cnt := ((Finset.univ.filter fun r : Fin P_cnt ↦
      susSelectIdx hm w P_cnt u r = j).card : ℝ)
    let expected := (P_cnt : ℝ) * (w j / susTotalFit w)
    expected - 1 < cnt ∧ cnt < expected + 1 := by
  dsimp only
  set Δ := susTotalFit w / (P_cnt : ℝ)
  have hP_pos : (0 : ℝ) < (P_cnt : ℝ) := Nat.cast_pos.mpr hP
  have hΔ : 0 < Δ := div_pos hW hP_pos
  set a := susPrevCum w j / Δ - u
  set b := susCumSum w j / Δ - u
  have hab : a ≤ b := by
    have hle : susPrevCum w j ≤ susCumSum w j := by
      rw [susCumSum_eq_prev_add]; exact le_add_of_nonneg_right (hw j)
    exact sub_le_sub_right (div_le_div_of_nonneg_right hle hΔ.le) u
  have hba_eq : b - a = (P_cnt : ℝ) * (w j / susTotalFit w) := by
    simp only [a, b, Δ]
    rw [sub_sub_sub_cancel_right, ← sub_div, susCumSum_eq_prev_add, add_sub_cancel_left]
    field_simp
  have ha_gt : -1 < a := by
    have hnn : 0 ≤ susPrevCum w j / Δ := div_nonneg (susPrevCum_nonneg hw j) hΔ.le
    linarith
  have hb_le : b ≤ (P_cnt : ℝ) := by
    have h1 : susCumSum w j / Δ ≤ susTotalFit w / Δ :=
      div_le_div_of_nonneg_right (susCumSum_le_total hw j) hΔ.le
    have h2 : susTotalFit w / Δ = (P_cnt : ℝ) := by simp only [Δ]; field_simp
    linarith
  have hceil_b_le : Nat.ceil b ≤ P_cnt := Nat.ceil_le.mpr hb_le
  have hceil_a_le_b : Nat.ceil a ≤ Nat.ceil b := Nat.ceil_mono hab
  have hcard : (Finset.univ.filter fun r : Fin P_cnt ↦
      susSelectIdx hm w P_cnt u r = j).card = Nat.ceil b - Nat.ceil a := by
    have hfilt : Finset.univ.filter (fun r : Fin P_cnt ↦ susSelectIdx hm w P_cnt u r = j) =
        Finset.univ.filter (fun r : Fin P_cnt ↦ Nat.ceil a ≤ r.1 ∧ r.1 < Nat.ceil b) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        susSelectIdx_eq_iff hm hw hW hP hu0 hu1 r j, Nat.ceil_le, Nat.lt_ceil]
      change susPrevCum w j ≤ (u + (r.1 : ℝ)) * Δ ∧ (u + (r.1 : ℝ)) * Δ < susCumSum w j ↔
        susPrevCum w j / Δ - u ≤ (r.1 : ℝ) ∧ (r.1 : ℝ) < susCumSum w j / Δ - u
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : susPrevCum w j / Δ ≤ u + (r.1 : ℝ) := (div_le_iff₀ hΔ).mpr h1
        have h2' : u + (r.1 : ℝ) < susCumSum w j / Δ := (lt_div_iff₀ hΔ).mpr h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have h1' : susPrevCum w j / Δ ≤ u + (r.1 : ℝ) := by linarith
        have h2' : u + (r.1 : ℝ) < susCumSum w j / Δ := by linarith
        exact ⟨(div_le_iff₀ hΔ).mp h1', (lt_div_iff₀ hΔ).mp h2'⟩
    rw [hfilt]
    have hbij : (Finset.univ.filter fun r : Fin P_cnt ↦
        Nat.ceil a ≤ r.1 ∧ r.1 < Nat.ceil b).card =
        (Finset.Ico (Nat.ceil a) (Nat.ceil b)).card := by
      refine Finset.card_bij (fun r _ ↦ r.1)
        (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hceil_b_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  rw [hcard, Nat.cast_sub hceil_a_le_b, ← hba_eq]
  have ha_ceil_lt : (Nat.ceil a : ℝ) < a + 1 := by
    by_cases ha0 : 0 ≤ a
    · exact Nat.ceil_lt_add_one ha0
    · rw [Nat.ceil_eq_zero.mpr (not_le.mp ha0).le, Nat.cast_zero]; linarith
  by_cases hb0 : b ≤ 0
  · have ha_neg : a ≤ 0 := hab.trans hb0
    rw [Nat.ceil_eq_zero.mpr hb0, Nat.ceil_eq_zero.mpr ha_neg, Nat.cast_zero, sub_self]
    have hnn : 0 ≤ b - a := sub_nonneg.mpr hab
    exact ⟨by linarith, by linarith⟩
  · have hb_pos : 0 ≤ b := (not_le.mp hb0).le
    have hb_ceil_lt : (Nat.ceil b : ℝ) < b + 1 := Nat.ceil_lt_add_one hb_pos
    have hb_le_ceil : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have ha_le_ceil : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
    exact ⟨by linarith, by linarith⟩

/-! ### 4. Complete Algorithm 1 Dynamics, Bounded Run & Complexity (`HWI.tex:313-331`) -/

/-- Single generation transition of Algorithm 1 (`HWI.tex`, lines 323–327):
1. Rank `P` in descending order of `obj` (`Tuple.sortDesc`).
2. Keep the top `S_e` ranked individuals as elites.
3. Mutate the bottom `S_m` ranked individuals with `uniformMutate`.
4. Select `2 * S_p` parents from the middle `S_p` ranked individuals via Baker's SUS
   (`susSelectIdx` with offset `susOffset ∈ [0, 1)`) and cross pairs via ordered
   `twoPointCrossover`. -/
noncomputable def gaStep (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool)
    (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ)
    (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) : Fin (g.popPred + 1) → Fin g.N → ℝ :=
  fun i ↦
    if h1 : i.1 < g.S_e then
      eliteSlice g obj P ⟨i.1, h1⟩
    else if h2 : i.1 < g.S_e + g.S_m then
      let j : Fin g.S_m := ⟨i.1 - g.S_e, by omega⟩
      uniformMutate (mutMask j) (mutDraw j) (bottomSlice g obj P j)
    else
      let t : Fin g.S_p := ⟨i.1 - (g.S_e + g.S_m), by
        have hi := i.2; have h1' := g.popPred_succ; have h2' := g.popSize_def; omega⟩
      let hm : 0 < g.S_p := Nat.zero_lt_of_lt t.2
      let w := susWeights g obj P
      let p₁ := susSelectIdx hm w (2 * g.S_p) susOffset ⟨2 * t.1, by omega⟩
      let p₂ := susSelectIdx hm w (2 * g.S_p) susOffset ⟨2 * t.1 + 1, by omega⟩
      twoPointCrossover (cut₁ t) (cut₂ t) (middleSlice g obj P p₁) (middleSlice g obj P p₂)

/-- Slot `0` of `gaStep` retains the globally fittest chromosome `rankedPop g obj P 0`. -/
theorem gaStep_zero_eq_rankedPop_zero (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P 0 = rankedPop g obj P 0 := by
  simp only [gaStep, Fin.val_zero, g.hSe, ↓reduceDIte]
  exact eliteSlice_zero_eq_rankedPop_zero g obj P

/-- Every top-`S_e` elite slot of `gaStep` preserves `eliteSlice g obj P`. -/
theorem gaStep_elite_eq (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) {i : Fin (g.popPred + 1)} (hi : i.1 < g.S_e) :
    gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P i = eliteSlice g obj P ⟨i.1, hi⟩ := by
  simp only [gaStep, hi, ↓reduceDIte]

/-- `gaStep` preserves `[0, 2π)^N` feasibility whenever `mutDraw` lies in `phaseBox g.N`. -/
theorem gaStep_mem_phaseBox (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (hmut : ∀ j, mutDraw j ∈ phaseBox g.N)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    {P : Fin (g.popPred + 1) → Fin g.N → ℝ} (hP : ∀ i, P i ∈ phaseBox g.N)
    (i : Fin (g.popPred + 1)) :
    gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P i ∈ phaseBox g.N := by
  dsimp only [gaStep]
  split_ifs with h1 h2
  · exact eliteSlice_mem_phaseBox g obj hP _
  · exact uniformMutate_mem_phaseBox _ (hmut _) (bottomSlice_mem_phaseBox g obj hP _)
  · exact twoPointCrossover_mem_phaseBox _ _ (middleSlice_mem_phaseBox g obj hP _)
      (middleSlice_mem_phaseBox g obj hP _)

/-- Every bottom-`S_m` mutation slot of `gaStep` mutates `bottomSlice g obj P`. -/
theorem gaStep_mut_eq (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) {i : Fin (g.popPred + 1)}
    (hlo : g.S_e ≤ i.1) (hhi : i.1 < g.S_e + g.S_m) :
    let j : Fin g.S_m := ⟨i.1 - g.S_e, by omega⟩
    gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P i =
      uniformMutate (mutMask j) (mutDraw j) (bottomSlice g obj P j) := by
  have hnot : ¬ i.1 < g.S_e := not_lt.mpr hlo
  simp only [gaStep, hnot, ↓reduceDIte, hhi]

/-- Every top-`S_p` crossover slot of `gaStep` crosses two Baker-SUS-selected parents from
`middleSlice g obj P` via `twoPointCrossover`. -/
theorem gaStep_cross_eq (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) {i : Fin (g.popPred + 1)}
    (hlo : g.S_e + g.S_m ≤ i.1) :
    let t : Fin g.S_p := ⟨i.1 - (g.S_e + g.S_m), by
      have := i.2; have h1' := g.popPred_succ; have h2' := g.popSize_def; omega⟩
    let hm : 0 < g.S_p := Nat.zero_lt_of_lt t.2
    let w := susWeights g obj P
    let p₁ := susSelectIdx hm w (2 * g.S_p) susOffset ⟨2 * t.1, by omega⟩
    let p₂ := susSelectIdx hm w (2 * g.S_p) susOffset ⟨2 * t.1 + 1, by omega⟩
    gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P i =
      twoPointCrossover (cut₁ t) (cut₂ t) (middleSlice g obj P p₁) (middleSlice g obj P p₂) := by
  have h1 : ¬ i.1 < g.S_e := by omega
  have h2 : ¬ i.1 < g.S_e + g.S_m := not_lt.mpr hlo
  simp only [gaStep, h1, ↓reduceDIte, h2]

/-- Every `gaStep` transition never lowers `bestPopObj`. -/
theorem bestPopObj_le_gaStep (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    bestPopObj obj P ≤ bestPopObj obj (gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P) := by
  calc bestPopObj obj P = obj (rankedPop g obj P 0) :=
        (obj_rankedPop_zero_eq_bestPopObj g obj P).symm
    _ = obj (gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P 0) := by
        rw [gaStep_zero_eq_rankedPop_zero]
    _ ≤ bestPopObj obj (gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P) :=
        le_bestPopObj obj _ 0

/-- `gaStep` satisfies `GeneticAlgorithm.IsElitistTransition` for minimizing `-obj`. -/
theorem isElitistTransition_gaStep (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : Fin g.S_m → Fin g.N → Bool) (mutDraw : Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℝ) (cut₁ cut₂ : Fin g.S_p → ℕ)
    (P : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    GeneticAlgorithm.IsElitistTransition (fun θ ↦ -obj θ) P
      (gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P) := by
  rw [GeneticAlgorithm.isElitistTransition_def]
  rw [← neg_neg (GeneticAlgorithm.bestPopVal (fun θ ↦ -obj θ) _),
    ← neg_neg (GeneticAlgorithm.bestPopVal (fun θ ↦ -obj θ) P)]
  rw [← bestPopObj_def, ← bestPopObj_def]
  exact neg_le_neg (bestPopObj_le_gaStep g obj mutMask mutDraw susOffset cut₁ cut₂ P)

/-- Generational population trajectory of Algorithm 1 iterating `gaStep` (`HWI.tex:322-328`). -/
noncomputable def gaTrace (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : ℕ → Fin g.S_m → Fin g.N → Bool)
    (mutDraw : ℕ → Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℕ → ℝ)
    (cut₁ cut₂ : ℕ → Fin g.S_p → ℕ)
    (initPop : Fin (g.popPred + 1) → Fin g.N → ℝ) :
    ℕ → Fin (g.popPred + 1) → Fin g.N → ℝ
  | 0 => initPop
  | q + 1 =>
    gaStep g obj (mutMask q) (mutDraw q) (susOffset q) (cut₁ q) (cut₂ q)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q)

/-- Iteration bound `100 * N` for Algorithm 1's `while q ≤ N * 100` loop (`HWI.tex:322`). -/
def gaMaxIter (N : ℕ) : ℕ := 100 * N

/-- Definitional unfolding of `gaMaxIter`. -/
theorem gaMaxIter_def (N : ℕ) : gaMaxIter N = 100 * N := by
  unfold gaMaxIter; rfl

/-- Algorithm 1 output (`HWI.tex:329`): fittest chromosome in the population after `100 * g.N`
generations. -/
noncomputable def gaOutput (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : ℕ → Fin g.S_m → Fin g.N → Bool)
    (mutDraw : ℕ → Fin g.S_m → Fin g.N → ℝ)
    (susOffset : ℕ → ℝ)
    (cut₁ cut₂ : ℕ → Fin g.S_p → ℕ)
    (initPop : Fin (g.popPred + 1) → Fin g.N → ℝ) : Fin g.N → ℝ :=
  fittestChromosome obj (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop (gaMaxIter g.N))

/-- Every generation along `gaTrace` maintains population size `S_e + S_m + S_p`, stays inside
`[0, 2π)^N`, satisfies `GeneticAlgorithm.IsElitistTransition`, and has monotonically non-decreasing
`bestPopObj`. -/
theorem gaTrace_invariants (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : ℕ → Fin g.S_m → Fin g.N → Bool)
    (mutDraw : ℕ → Fin g.S_m → Fin g.N → ℝ)
    (hmut : ∀ q j, mutDraw q j ∈ phaseBox g.N)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin g.S_p → ℕ)
    (initPop : Fin (g.popPred + 1) → Fin g.N → ℝ)
    (hinit : ∀ i, initPop i ∈ phaseBox g.N) :
    Fintype.card (Fin (g.popPred + 1)) = g.S_e + g.S_m + g.S_p ∧
    (∀ q i, gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q i ∈ phaseBox g.N) ∧
    (∀ q, GeneticAlgorithm.IsElitistTransition (fun θ ↦ -obj θ)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop (q + 1))) ∧
    Monotone (fun q ↦ bestPopObj obj
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q)) := by
  have hmem : ∀ q i,
      gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q i ∈ phaseBox g.N := by
    intro q
    induction q with
    | zero => exact hinit
    | succ q ih =>
      intro i; exact gaStep_mem_phaseBox g obj _ _ (hmut q) _ _ _ ih i
  have helite : ∀ q, GeneticAlgorithm.IsElitistTransition (fun θ ↦ -obj θ)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop (q + 1)) :=
    fun q ↦ isElitistTransition_gaStep g obj _ _ _ _ _ _
  have hanti : Antitone (fun q ↦ GeneticAlgorithm.bestPopVal (fun θ ↦ -obj θ)
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q)) :=
    GeneticAlgorithm.antitone_bestPopVal_of_forall_isElitistTransition helite
  refine ⟨by rw [Fintype.card_fin, g.popPred_succ, g.popSize_def], hmem, helite, ?_⟩
  intro q₁ q₂ hq
  dsimp only
  rw [bestPopObj_def, bestPopObj_def, neg_le_neg_iff]
  exact hanti hq

/-- Specification of Algorithm 1's `100 * g.N`-step output `gaOutput`: feasibility in `[0, 2π)^N`,
attainment of final `bestPopObj`, and dominance over every individual in generations
`0 .. 100 * N`. -/
theorem gaOutput_spec (g : GAParams) (obj : (Fin g.N → ℝ) → ℝ)
    (mutMask : ℕ → Fin g.S_m → Fin g.N → Bool)
    (mutDraw : ℕ → Fin g.S_m → Fin g.N → ℝ)
    (hmut : ∀ q j, mutDraw q j ∈ phaseBox g.N)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin g.S_p → ℕ)
    (initPop : Fin (g.popPred + 1) → Fin g.N → ℝ)
    (hinit : ∀ i, initPop i ∈ phaseBox g.N) :
    let out := gaOutput g obj mutMask mutDraw susOffset cut₁ cut₂ initPop
    out ∈ phaseBox g.N ∧
    obj out = bestPopObj obj
      (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop (gaMaxIter g.N)) ∧
    (∀ q ≤ gaMaxIter g.N, ∀ i,
      obj (gaTrace g obj mutMask mutDraw susOffset cut₁ cut₂ initPop q i) ≤ obj out) := by
  dsimp only
  obtain ⟨_, hmem, _, hmono⟩ :=
    gaTrace_invariants g obj mutMask mutDraw hmut susOffset cut₁ cut₂ initPop hinit
  refine ⟨fittestChromosome_mem_phaseBox obj (hmem (gaMaxIter g.N)),
    obj_fittestChromosome obj _, fun q hq i ↦ ?_⟩
  rw [gaOutput, obj_fittestChromosome obj _]
  exact (le_bestPopObj obj _ i).trans (hmono hq)

/-- Algorithm 1 specialized to sum-rate maximization (compiled eq. (18) ``). -/
noncomputable def gaSumRateOutput (sys : SystemParams) (S_e S_m S_p : ℕ) (hSe : 0 < S_e)
    (mutMask : ℕ → Fin S_m → Fin sys.N → Bool)
    (mutDraw : ℕ → Fin S_m → Fin sys.N → ℝ)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin S_p → ℕ)
    (initPop : Fin (S_e - 1 + S_m + S_p + 1) → Fin sys.N → ℝ) : Fin sys.N → ℝ :=
  gaOutput ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩ (sumRate sys)
    mutMask mutDraw susOffset cut₁ cut₂ initPop

/-- Algorithm 1 specialized to max-min user-rate maximization (compiled eq. (20) ``). -/
noncomputable def gaMinRateOutput (sys : SystemParams) (S_e S_m S_p : ℕ) (hSe : 0 < S_e)
    (mutMask : ℕ → Fin S_m → Fin sys.N → Bool)
    (mutDraw : ℕ → Fin S_m → Fin sys.N → ℝ)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin S_p → ℕ)
    (initPop : Fin (S_e - 1 + S_m + S_p + 1) → Fin sys.N → ℝ) : Fin sys.N → ℝ :=
  gaOutput ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩ (minRate sys)
    mutMask mutDraw susOffset cut₁ cut₂ initPop

/-- Guarantees for `gaSumRateOutput` on `sumRate sys` after `100 * sys.N` generations. -/
theorem gaSumRateOutput_spec (sys : SystemParams) (S_e S_m S_p : ℕ) (hSe : 0 < S_e)
    (mutMask : ℕ → Fin S_m → Fin sys.N → Bool)
    (mutDraw : ℕ → Fin S_m → Fin sys.N → ℝ) (hmut : ∀ q j, mutDraw q j ∈ phaseBox sys.N)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin S_p → ℕ)
    (initPop : Fin (S_e - 1 + S_m + S_p + 1) → Fin sys.N → ℝ)
    (hinit : ∀ i, initPop i ∈ phaseBox sys.N) :
    let g : GAParams := ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩
    let out := gaSumRateOutput sys S_e S_m S_p hSe mutMask mutDraw susOffset cut₁ cut₂ initPop
    out ∈ phaseBox sys.N ∧
    (∀ q ≤ gaMaxIter sys.N, ∀ i,
      sumRate sys (gaTrace g (sumRate sys) mutMask mutDraw susOffset cut₁ cut₂ initPop q i) ≤
        sumRate sys out) := by
  dsimp only
  have hs := gaOutput_spec ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩ (sumRate sys)
    mutMask mutDraw hmut susOffset cut₁ cut₂ initPop hinit
  exact ⟨hs.1, hs.2.2⟩

/-- Guarantees for `gaMinRateOutput` on `minRate sys` after `100 * sys.N` generations. -/
theorem gaMinRateOutput_spec (sys : SystemParams) (S_e S_m S_p : ℕ) (hSe : 0 < S_e)
    (mutMask : ℕ → Fin S_m → Fin sys.N → Bool)
    (mutDraw : ℕ → Fin S_m → Fin sys.N → ℝ) (hmut : ∀ q j, mutDraw q j ∈ phaseBox sys.N)
    (susOffset : ℕ → ℝ) (cut₁ cut₂ : ℕ → Fin S_p → ℕ)
    (initPop : Fin (S_e - 1 + S_m + S_p + 1) → Fin sys.N → ℝ)
    (hinit : ∀ i, initPop i ∈ phaseBox sys.N) :
    let g : GAParams := ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩
    let out := gaMinRateOutput sys S_e S_m S_p hSe mutMask mutDraw susOffset cut₁ cut₂ initPop
    out ∈ phaseBox sys.N ∧
    (∀ q ≤ gaMaxIter sys.N, ∀ i,
      minRate sys (gaTrace g (minRate sys) mutMask mutDraw susOffset cut₁ cut₂ initPop q i) ≤
        minRate sys out) := by
  dsimp only
  have hs := gaOutput_spec ⟨S_e, S_m, S_p, sys.M, sys.N, hSe⟩ (minRate sys)
    mutMask mutDraw hmut susOffset cut₁ cut₂ initPop hinit
  exact ⟨hs.1, hs.2.2⟩

/-- Per-individual rate-evaluation operation count `M * N^2` for system `sys` (`HWI.tex:314`). -/
def gaPerIndividualCost (sys : SystemParams) : ℕ := sys.M * sys.N ^ 2

/-- Per-generation evaluation cost across the population `Fin (g.popPred + 1)` (`HWI.tex:314`). -/
def gaGenerationCost (sys : SystemParams) (g : GAParams) : ℕ :=
  ∑ _ : Fin (g.popPred + 1), gaPerIndividualCost sys

/-- Cumulative evaluation cost along `q` generations of `gaTrace` (`HWI.tex:313-315`). -/
def gaRunEvalCost (sys : SystemParams) (g : GAParams) : ℕ → ℕ
  | 0 => 0
  | q + 1 => gaRunEvalCost sys g q + gaGenerationCost sys g

/-- Closed-form complexity count `q * S * M * N^2` after `q` generations (`HWI.tex:314-315`). -/
theorem gaRunEvalCost_eq (sys : SystemParams) (g : GAParams) (q : ℕ) :
    gaRunEvalCost sys g q = q * (g.S_e + g.S_m + g.S_p) * sys.M * sys.N ^ 2 := by
  have hgen : gaGenerationCost sys g = (g.S_e + g.S_m + g.S_p) * (sys.M * sys.N ^ 2) := by
    rw [gaGenerationCost, Finset.sum_const, Finset.card_fin, g.popPred_succ, g.popSize_def,
      smul_eq_mul, gaPerIndividualCost]
  induction q with
  | zero => simp [gaRunEvalCost]
  | succ q ih => rw [gaRunEvalCost, ih, hgen]; ring

/-- At Algorithm 1's termination bound `q = gaMaxIter sys.N = 100 * sys.N` (`HWI.tex:322`),
cumulative evaluation complexity equals `100 * S * M * N^3`. -/
theorem gaRunEvalCost_maxIter (sys : SystemParams) (g : GAParams) (hN : g.N = sys.N) :
    gaRunEvalCost sys g (gaMaxIter g.N) =
      100 * (g.S_e + g.S_m + g.S_p) * sys.M * sys.N ^ 3 := by
  rw [gaRunEvalCost_eq, hN, gaMaxIter_def]; ring

/-- Non-vacuity witness for Algorithm 1 on the Section V benchmark configuration
(`M = 50`, `N = 25`, `q = 2500`, `S_e = 2`, `S_m = 2`, `S_p = 2`), verifying phase-box feasibility,
strict sum-rate positivity, positive SUS total fitness, and evaluation complexity
`100 * 6 * 50 * 25^3`. -/
theorem benchmark_gaSumRate_nonvacuous :
    let g : GAParams := ⟨2, 2, 2, benchmarkParams.M, benchmarkParams.N, by decide⟩
    let initPop : Fin (2 - 1 + 2 + 2 + 1) → Fin benchmarkParams.N → ℝ := fun _ _ ↦ 0
    let mask : ℕ → Fin 2 → Fin benchmarkParams.N → Bool := fun _ _ n ↦ n.1 % 2 = 0
    let draw : ℕ → Fin 2 → Fin benchmarkParams.N → ℝ := fun _ _ _ ↦ 1
    let cut₁ : ℕ → Fin 2 → ℕ := fun _ _ ↦ 5
    let cut₂ : ℕ → Fin 2 → ℕ := fun _ _ ↦ 15
    let out := gaSumRateOutput benchmarkParams 2 2 2 (by decide) mask draw (fun _ ↦ 1 / 3)
      cut₁ cut₂ initPop
    out ∈ phaseBox benchmarkParams.N ∧
    0 < sumRate benchmarkParams out ∧
    0 < susTotalFit (susWeights g (sumRate benchmarkParams) initPop) ∧
    gaRunEvalCost benchmarkParams g (gaMaxIter benchmarkParams.N) =
      100 * 6 * 50 * 25 ^ 3 := by
  dsimp only
  have hinit : ∀ i : Fin (2 - 1 + 2 + 2 + 1),
      (fun _ : Fin benchmarkParams.N ↦ (0 : ℝ)) ∈ phaseBox benchmarkParams.N := by
    rw [phaseBox_def]; exact fun _ _ _ ↦ ⟨le_rfl, by positivity⟩
  have hmut : ∀ (q : ℕ) (j : Fin 2),
      (fun _ : Fin benchmarkParams.N ↦ (1 : ℝ)) ∈ phaseBox benchmarkParams.N := by
    rw [phaseBox_def]; exact fun _ _ _ _ ↦ ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
  have hs := gaSumRateOutput_spec benchmarkParams 2 2 2 (by decide)
    (fun _ _ n ↦ n.1 % 2 = 0) (fun _ _ _ ↦ 1) hmut (fun _ ↦ 1 / 3)
    (fun _ _ ↦ 5) (fun _ _ ↦ 15) _ hinit
  have hsus : 0 < susTotalFit (susWeights
      ⟨2, 2, 2, benchmarkParams.M, benchmarkParams.N, by decide⟩
      (sumRate benchmarkParams) (fun _ _ ↦ 0)) := by
    rw [susTotalFit]
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    rw [susWeights_eq_obj_of_nonneg _ (sumRate_nonneg benchmarkParams benchmarkParams_valid)]
    exact benchmarkParams_sumRate_pos _
  refine ⟨hs.1, benchmarkParams_sumRate_pos _, hsus, ?_⟩
  rw [gaRunEvalCost_maxIter benchmarkParams _ rfl, benchmarkParams_def]
  norm_num

end

end Papers.arxiv_2110_06439
