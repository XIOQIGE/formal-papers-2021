module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2110_12533.Convergence
public import Papers.arxiv_2110_12533.UcDualBridge

import Mathlib.Analysis.PSeries

/-!
# Convergence Witnesses, Unit Commitment Dual Convergence, and Schedule Sharpness

Concrete verification of the incremental regularized cutting-plane convergence theorems:

1. **Cyclic evaluation schedule and harmonic step size**: defines the single-component cyclic
   schedule `cyclicSchedule` (proving `EvaluatesAllWithin m (cyclicSchedule m)`) and the
   diminishing harmonic step-size sequence `harmonicStep k = 1 / (k + 1)` (positive, antitone,
   tending to `0`, non-summable, and square-summable).
2. **Unit commitment Lagrangian dual convergence**: evaluates the exact dual optimal value
   `-(181 / 3)` for `ucSampleProblem` and proves both constant-step `liminf` suboptimality and
   harmonic-step iterate convergence with primal-dual weak duality certificate.
3. **Nonsmooth `ℝ²` convergence and schedule sharpness**: establishes convergence for the
   separable nonsmooth objective `|x₀ - 1| + |x₁ - 2|` under `cyclicSchedule 2` and proves that
   dropping `EvaluatesAllWithin` (evaluating only component `0`) traps every trajectory at
   `x_k 1 = 0`, preventing `liminf` convergence to the optimal value `0`.

## Main declarations

All declarations live in `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane`:

- **Cyclic schedule and harmonic step size**:
  `cyclicSchedule`, `cyclicSchedule_def`, `mem_cyclicSchedule_iff`,
  `evaluatesAllWithin_cyclicSchedule`, `harmonicStep`, `harmonicStep_def`, `harmonicStep_pos`,
  `antitone_harmonicStep`, `tendsto_harmonicStep_zero`, `not_summable_harmonicStep`,
  `summable_harmonicStep_sq`.
- **Unit commitment dual convergence (`ucSampleProblem`)**:
  `optimalValue_ucSampleProblem`, `ucSample_const_step_convergence`,
  `ucSample_diminishing_convergence`.
- **Nonsmooth `ℝ²` witness and `EvaluatesAllWithin` sharpness**:
  `absShiftComponents`, `absShiftComponents_def`, `absShiftComponents_zero`,
  `absShiftComponents_one`, `convexOn_absShiftComponents`,
  `absShiftComponents_subdifferential_norm_le`, `absShift_optimalValue`,
  `absShift_optimalSet_nonempty`, `absShift_diminishing_convergence`,
  `subdifferential_absShift0_coord1_eq_zero`, `absShift_badSchedule_coord1_eq_zero`,
  `not_liminf_eq_optimalValue_without_evaluatesAllWithin`.

## Source correspondence

Read against `body.tex` (Section 2,
`\label{assumption_cp_on_convex_algorithm}`,
`\label{prop_grouped_incremental_method_constant_step size}`,
`\label{prop_grouped_incremental_method_diminishing_step size_liminf}`,
`\label{prop_grouped_incremental_method_diminishing_step size_convergence}`, and Section 3,
`\label{sec_numerical_experiments}`) and `appendix.tex`
(Appendix A) of `arXiv:2110.12533v1`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

open Papers.arxiv_2110_12533.UnitCommitment

/-! ### Cyclic incremental evaluation schedule and harmonic step size -/

section CyclicAndHarmonic

/-- Cyclic single-component evaluation schedule `I_k = {k mod m}` over `Fin m`. -/
def cyclicSchedule (m : ℕ) [NeZero m] (k : ℕ) : Finset (Fin m) :=
  {⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩}

/-- Definitional unfolding of `cyclicSchedule`. -/
theorem cyclicSchedule_def (m : ℕ) [NeZero m] (k : ℕ) :
    cyclicSchedule m k = {⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩} := rfl

/-- Membership characterization for `cyclicSchedule`. -/
@[simp, grind =]
theorem mem_cyclicSchedule_iff (m : ℕ) [NeZero m] (k : ℕ) (i : Fin m) :
    i ∈ cyclicSchedule m k ↔ i.val = k % m := by
  simp [cyclicSchedule_def, Fin.ext_iff]

/-- The cyclic schedule evaluates every component `i : Fin m` at least once within any `m`
consecutive iterations. -/
theorem evaluatesAllWithin_cyclicSchedule (m : ℕ) [NeZero m] :
    EvaluatesAllWithin m (cyclicSchedule m) := by
  rw [evaluatesAllWithin_iff]
  intro k i
  refine ⟨(i.val + (m - k % m)) % m, Nat.mod_lt _ (NeZero.pos m), ?_⟩
  have hkm : k % m ≤ m := (Nat.mod_lt k (NeZero.pos m)).le
  have hdiv := Nat.div_add_mod k m
  have hmul : m * (k / m + 1) = m * (k / m) + m := Nat.mul_succ m (k / m)
  rw [mem_cyclicSchedule_iff, Nat.add_mod_mod,
    show k + (i.val + (m - k % m)) = i.val + m * (k / m + 1) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Diminishing harmonic step-size sequence `t_k = 1 / (k + 1)`. -/
def harmonicStep (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Definitional unfolding of `harmonicStep`. -/
theorem harmonicStep_def (k : ℕ) : harmonicStep k = 1 / ((k : ℝ) + 1) := rfl

/-- Positivity of `harmonicStep k` for all `k`. -/
theorem harmonicStep_pos (k : ℕ) : 0 < harmonicStep k := by
  rw [harmonicStep_def]
  positivity

/-- Antitonicity (nonincreasing monotonicity) of `harmonicStep`. -/
theorem antitone_harmonicStep : Antitone harmonicStep := by
  intro a b hab
  rw [harmonicStep_def, harmonicStep_def]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)

/-- Convergence of `harmonicStep` to `0`. -/
theorem tendsto_harmonicStep_zero : Tendsto harmonicStep Filter.atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ (harmonicStep_def k).symm

/-- Divergence of the harmonic series `∑ k, harmonicStep k`. -/
theorem not_summable_harmonicStep : ¬ Summable harmonicStep := by
  rw [show harmonicStep = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) from funext harmonicStep_def]
  exact_mod_cast mt (_root_.summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast

/-- Square-summability of `harmonicStep`: `∑ k, (harmonicStep k) ^ 2 < ∞`. -/
theorem summable_harmonicStep_sq : Summable (fun k ↦ (harmonicStep k) ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    exact_mod_cast (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 (by decide))
  refine hsum.congr fun k ↦ ?_
  rw [harmonicStep_def, div_pow, one_pow]

end CyclicAndHarmonic

/-! ### End-to-end Unit Commitment Lagrangian dual convergence -/

section UnitCommitmentWitness

/-- Exact optimal value `-(181 / 3)` of the negated UC Lagrangian dual problem for
`ucSampleProblem` over `dualOrthant 2`. -/
theorem optimalValue_ucSampleProblem :
    optimalValue (dualOrthant 2) (ucDualComponents ucSampleProblem) = (-(181 / 3 : ℝ) : EReal) := by
  rw [← (mem_optimalSet_iff.1 ucSampleDualOpt_mem_optimalSet).2,
    totalObj_ucDualComponents_ucSampleDualOpt, EReal.coe_neg]

/-- End-to-end constant-step convergence bound for the UC Lagrangian dual problem on
`ucSampleProblem` starting from `0 ∈ dualOrthant 2` under `cyclicSchedule 3` (`W = 3`). -/
theorem ucSample_const_step_convergence {tConst : ℝ} (htConst : 0 < tConst) :
    ∃ (lamSeq : ℕ → EuclideanSpace ℝ (Fin (2 + 2)))
      (gSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin (2 + 2))),
      lamSeq 0 = 0 ∧
      IsIncrementalCuttingPlaneSeq (ucDualComponents ucSampleProblem) (dualOrthant 2) 3
        (fun _ ↦ tConst) (cyclicSchedule 3) lamSeq gSeq ∧
      Filter.liminf
        (fun k ↦ (totalObj (ucDualComponents ucSampleProblem) (lamSeq k) : EReal))
        Filter.atTop ≤
        (-(181 / 3 : ℝ) : EReal) +
          ((2 * 9 * tConst * ucDualSubgradBound ucSampleProblem ^ 2 * 3 +
            (1 / 2 : ℝ) * 9 * tConst * ucDualSubgradBound ucSampleProblem ^ 2 : ℝ) : EReal) := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (2 + 2))) ∈ dualOrthant 2 :=
    mem_dualOrthant_iff.2 fun _ ↦ le_rfl
  obtain ⟨lamSeq, gSeq, h0, hseq, -⟩ := exists_ucDual_cuttingPlane_seq ucSampleProblem
    ucSampleProblem_genFeasibleVec_nonempty h0_mem 3 (fun _ ↦ htConst) (cyclicSchedule 3)
  have hconv := (const_step_convergence_euclidean
    (ucDual_convexOn ucSampleProblem ucSampleProblem_genFeasibleVec_nonempty)
    (isClosed_dualOrthant 2) (convex_dualOrthant 2) (ucDualSubgradBound_pos ucSampleProblem)
    (fun i _ _ g hg ↦ ucDual_subdifferential_norm_le ucSampleProblem
      ucSampleProblem_genFeasibleVec_nonempty i _ g hg)
    (by decide : 1 ≤ 3) (fun _ ↦ rfl) htConst (evaluatesAllWithin_cyclicSchedule 3) hseq).2
    (optimalValue_ucSampleProblem.symm ▸ EReal.bot_lt_coe _)
  rw [optimalValue_ucSampleProblem] at hconv
  refine ⟨lamSeq, gSeq, h0, hseq, hconv.trans_eq ?_⟩
  congr 2
  norm_num

/-- End-to-end diminishing-step (`harmonicStep`) iterate convergence and `liminf` optimality for
`ucSampleProblem` starting from `0 ∈ dualOrthant 2` under `cyclicSchedule 3`, certifying the
exact dual optimal value `181 / 3` as a primal lower bound via weak duality. -/
theorem ucSample_diminishing_convergence :
    ∃ (lamSeq : ℕ → EuclideanSpace ℝ (Fin (2 + 2)))
      (gSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin (2 + 2)))
      (lamStar : EuclideanSpace ℝ (Fin (2 + 2))),
      lamSeq 0 = 0 ∧
      IsIncrementalCuttingPlaneSeq (ucDualComponents ucSampleProblem) (dualOrthant 2) 3
        harmonicStep (cyclicSchedule 3) lamSeq gSeq ∧
      lamStar ∈ optimalSet (dualOrthant 2) (ucDualComponents ucSampleProblem) ∧
      Tendsto lamSeq Filter.atTop (𝓝 lamStar) ∧
      Filter.liminf
        (fun k ↦ (totalObj (ucDualComponents ucSampleProblem) (lamSeq k) : EReal))
        Filter.atTop = (-(181 / 3 : ℝ) : EReal) ∧
      -totalObj (ucDualComponents ucSampleProblem) lamStar = (181 / 3 : ℝ) ∧
      ∀ plan : Fin 2 → UcGenPlan 2, IsUcFeasible ucSampleProblem plan →
        (181 / 3 : ℝ) ≤ ucTotalCost ucSampleProblem plan := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (2 + 2))) ∈ dualOrthant 2 :=
    mem_dualOrthant_iff.2 fun _ ↦ le_rfl
  obtain ⟨lamSeq, gSeq, h0, hseq, -⟩ := exists_ucDual_cuttingPlane_seq ucSampleProblem
    ucSampleProblem_genFeasibleVec_nonempty h0_mem 3 (t := harmonicStep) harmonicStep_pos
    (cyclicSchedule 3)
  have hsum_top :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, harmonicStep k) Filter.atTop Filter.atTop :=
    (tendsto_sum_range_atTop_iff_not_summable fun k ↦ (harmonicStep_pos k).le).2
      not_summable_harmonicStep
  have hliminf : Filter.liminf
      (fun k ↦ (totalObj (ucDualComponents ucSampleProblem) (lamSeq k) : EReal)) Filter.atTop =
      (-(181 / 3 : ℝ) : EReal) := by
    rw [← optimalValue_ucSampleProblem]
    exact liminf_eq_optimalValue_of_diminishing_step_euclidean
      (ucDual_convexOn ucSampleProblem ucSampleProblem_genFeasibleVec_nonempty)
      (isClosed_dualOrthant 2) (convex_dualOrthant 2) (ucDualSubgradBound_pos ucSampleProblem)
      (fun i _ _ g hg ↦ ucDual_subdifferential_norm_le ucSampleProblem
        ucSampleProblem_genFeasibleVec_nonempty i _ g hg)
      (by decide : 1 ≤ 3) harmonicStep_pos antitone_harmonicStep tendsto_harmonicStep_zero
      hsum_top (evaluatesAllWithin_cyclicSchedule 3) hseq
  obtain ⟨lamStar, hopt, hlim⟩ := tendsto_optimalSet_of_sq_summable_euclidean
    (ucDual_convexOn ucSampleProblem ucSampleProblem_genFeasibleVec_nonempty)
    (isClosed_dualOrthant 2) (convex_dualOrthant 2) (ucDualSubgradBound_pos ucSampleProblem)
    (fun i _ _ g hg ↦ ucDual_subdifferential_norm_le ucSampleProblem
      ucSampleProblem_genFeasibleVec_nonempty i _ g hg)
    (by decide : 1 ≤ 3) harmonicStep_pos antitone_harmonicStep hsum_top
    summable_harmonicStep_sq (evaluatesAllWithin_cyclicSchedule 3) hseq
    nonempty_optimalSet_ucSampleProblem
  obtain ⟨hlamStar_mem, hlamStar_val⟩ := mem_optimalSet_iff.1 hopt
  rw [optimalValue_ucSampleProblem, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hlamStar_val
  have hneg_val : -totalObj (ucDualComponents ucSampleProblem) lamStar = (181 / 3 : ℝ) := by
    linarith
  refine ⟨lamSeq, gSeq, lamStar, h0, hseq, hopt, hlim, hliminf, hneg_val, fun plan hfeas ↦ ?_⟩
  rw [← hneg_val]
  exact ucDual_weak_duality_totalObj ucSampleProblem hlamStar_mem hfeas

end UnitCommitmentWitness

/-! ### Nonsmooth Euclidean witness and `EvaluatesAllWithin` sharpness -/

section AbsShiftAndSharpness

/-- Separable nonsmooth convex two-component objective on `ℝ²`:
`f₀(x) = |x 0 - 1|` and `f₁(x) = |x 1 - 2|`. -/
def absShiftComponents : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i x ↦ if i = 0 then |x 0 - 1| else |x 1 - 2|

/-- Definitional unfolding of `absShiftComponents`. -/
theorem absShiftComponents_def :
    absShiftComponents = fun i x ↦ if i = 0 then |x 0 - 1| else |x 1 - 2| := rfl

/-- Evaluation of `absShiftComponents` at index `0`. -/
@[simp, grind =]
theorem absShiftComponents_zero (x : EuclideanSpace ℝ (Fin 2)) :
    absShiftComponents 0 x = |x 0 - 1| := by
  simp [absShiftComponents_def]

/-- Evaluation of `absShiftComponents` at index `1`. -/
@[simp, grind =]
theorem absShiftComponents_one (x : EuclideanSpace ℝ (Fin 2)) :
    absShiftComponents 1 x = |x 1 - 2| := by
  simp [absShiftComponents_def]

private lemma convexOn_abs_coord_sub (j : Fin 2) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x j - c|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : a * x j + b * y j - c = a * (x j - c) + b * (y j - c) := by
    calc a * x j + b * y j - c
        = a * x j + b * y j - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x j - c) + b * (y j - c) := by ring
  rw [hlin]
  calc |a * (x j - c) + b * (y j - c)|
      ≤ |a * (x j - c)| + |b * (y j - c)| := abs_add_le _ _
    _ = a * |x j - c| + b * |y j - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Global convexity of each component of `absShiftComponents`. -/
theorem convexOn_absShiftComponents (i : Fin 2) :
    ConvexOn ℝ Set.univ (absShiftComponents i) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hi with rfl | rfl
  · simpa only [show absShiftComponents 0 = fun x ↦ |x 0 - 1| from
      funext absShiftComponents_zero] using convexOn_abs_coord_sub 0 1
  · simpa only [show absShiftComponents 1 = fun x ↦ |x 1 - 2| from
      funext absShiftComponents_one] using convexOn_abs_coord_sub 1 2

/-- Uniform unit bound `‖g‖ ≤ 1` for every subgradient of `absShiftComponents i`. -/
theorem absShiftComponents_subdifferential_norm_le (i : Fin 2)
    (x g : EuclideanSpace ℝ (Fin 2))
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (absShiftComponents i z : EReal)) x) :
    ‖g‖ ≤ 1 := by
  have hconv := convexOn_absShiftComponents i
  have hcont := (nonempty_subdifferential_euclidean_of_convexOn hconv).1
  refine (lipschitz_iff_forall_mem_subdifferential_norm_le hconv hcont zero_le_one).1
    (fun u v ↦ ?_) x g hg
  rw [one_mul]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hi with rfl | rfl
  · simp only [absShiftComponents_zero]
    calc abs (|u 0 - 1| - |v 0 - 1|) ≤ |(u 0 - 1) - (v 0 - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(u - v) 0| := by simp [PiLp.sub_apply]
      _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
  · simp only [absShiftComponents_one]
    calc abs (|u 1 - 2| - |v 1 - 2|) ≤ |(u 1 - 2) - (v 1 - 2)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(u - v) 1| := by simp [PiLp.sub_apply]
      _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1

/-- Unconstrained optimal value `0` for `absShiftComponents`. -/
theorem absShift_optimalValue :
    optimalValue Set.univ absShiftComponents = (0 : EReal) := by
  let xOpt : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
  refine le_antisymm ?_ (le_optimalValue_iff.2 fun x _ ↦ EReal.coe_le_coe_iff.2 ?_)
  · have hle := optimalValue_le absShiftComponents (Set.mem_univ xOpt)
    have hval : totalObj absShiftComponents xOpt = 0 := by
      rw [totalObj_apply, Fin.sum_univ_two, absShiftComponents_zero, absShiftComponents_one]
      simp [xOpt]
    rwa [hval] at hle
  · rw [totalObj_apply, Fin.sum_univ_two, absShiftComponents_zero, absShiftComponents_one]
    positivity

/-- The optimal set of `absShiftComponents` on `Set.univ` is nonempty, witnessed by `(1, 2)`. -/
theorem absShift_optimalSet_nonempty :
    (optimalSet Set.univ absShiftComponents).Nonempty := by
  let xOpt : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
  refine ⟨xOpt, mem_optimalSet_iff.2 ⟨Set.mem_univ _, ?_⟩⟩
  rw [absShift_optimalValue, totalObj_apply, Fin.sum_univ_two,
    absShiftComponents_zero, absShiftComponents_one]
  simp [xOpt]

/-- Convergence witness on `EuclideanSpace ℝ (Fin 2)` for `absShiftComponents` under
`harmonicStep`, `W = 2`, and `cyclicSchedule 2`, starting from `0`. -/
theorem absShift_diminishing_convergence :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (gSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      xSeq 0 = 0 ∧
      IsIncrementalCuttingPlaneSeq absShiftComponents Set.univ 2
        harmonicStep (cyclicSchedule 2) xSeq gSeq ∧
      xStar ∈ optimalSet Set.univ absShiftComponents ∧
      Tendsto xSeq Filter.atTop (𝓝 xStar) := by
  obtain ⟨xSeq, gSeq, hx0, hseq⟩ := exists_isIncrementalCuttingPlaneSeq_euclidean
    absShiftComponents convexOn_absShiftComponents isClosed_univ convex_univ
    (Set.mem_univ 0) 2 harmonicStep_pos (cyclicSchedule 2)
  have hsum_top :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, harmonicStep k) Filter.atTop Filter.atTop :=
    (tendsto_sum_range_atTop_iff_not_summable fun k ↦ (harmonicStep_pos k).le).2
      not_summable_harmonicStep
  obtain ⟨xStar, hopt, hlim⟩ := tendsto_optimalSet_of_sq_summable_euclidean
    convexOn_absShiftComponents isClosed_univ convex_univ one_pos
    (fun i x _ g hg ↦ absShiftComponents_subdifferential_norm_le i x g hg)
    (by decide : 1 ≤ 2) harmonicStep_pos antitone_harmonicStep hsum_top
    summable_harmonicStep_sq (evaluatesAllWithin_cyclicSchedule 2) hseq
    absShift_optimalSet_nonempty
  exact ⟨xSeq, gSeq, xStar, hx0, hseq, hopt, hlim⟩

/-- Every subgradient `g` of `absShiftComponents 0` (`x ↦ |x 0 - 1|`) has zero coordinate `1`. -/
theorem subdifferential_absShift0_coord1_eq_zero {x g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (absShiftComponents 0 z : EReal)) x) :
    g 1 = 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0)
  have hmem := (TauCeti.mem_subdifferential_coe_iff
    (innerₗ (EuclideanSpace ℝ (Fin 2))) (absShiftComponents 0)).1 hg
  have hpos := hmem (x + e₁)
  have hneg := hmem (x - e₁)
  have hfx_pos : absShiftComponents 0 (x + e₁) = absShiftComponents 0 x := by
    simp [absShiftComponents_zero, e₁]
  have hfx_neg : absShiftComponents 0 (x - e₁) = absShiftComponents 0 x := by
    simp [absShiftComponents_zero, e₁]
  have hinner_pos : innerₗ (EuclideanSpace ℝ (Fin 2)) ((x + e₁) - x) g = g 1 := by
    rw [add_sub_cancel_left, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  have hinner_neg : innerₗ (EuclideanSpace ℝ (Fin 2)) ((x - e₁) - x) g = -g 1 := by
    rw [sub_sub_cancel_left, innerₗ_apply_apply, inner_neg_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  linarith

/-- Under the defective schedule `I_bad _ = {0}` (never evaluating component `1`), any trajectory
for `absShiftComponents` with `xSeq 0 1 = 0` keeps `xSeq k 1 = 0` for all `k`. -/
theorem absShift_badSchedule_coord1_eq_zero {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {gSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)} (hx0 : xSeq 0 1 = 0)
    (hseq : IsIncrementalCuttingPlaneSeq absShiftComponents Set.univ 2
      harmonicStep (fun _ ↦ {0}) xSeq gSeq) (k : ℕ) :
    xSeq k 1 = 0 := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    obtain ⟨α, hproj, -, -, -⟩ := exists_alpha_eq_metricProj_sub isClosed_univ convex_univ
      harmonicStep_pos hseq k
    have hw1 : cutWindow 2 (fun _ ↦ ({0} : Finset (Fin 2))) k 1 = ∅ := by
      ext l
      simp [mem_cutWindow_iff]
    rw [hproj, Optimization.metricProj_eq_self (Set.mem_univ _), PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hw1, Finset.sum_empty, add_zero, ih,
      zero_sub, neg_eq_zero, mul_eq_zero]
    right
    change (∑ l ∈ cutWindow 2 (fun _ ↦ ({0} : Finset (Fin 2))) k 0,
        α 0 l • gSeq (k - l) 0).ofLp 1 = 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have hg0 := (isIncrementalCuttingPlaneSeq_iff.1 hseq).2.1 (k - l) 0
        (Finset.mem_singleton_self 0)
      change (α 0 l • gSeq (k - l) 0) 1 = 0
      rw [PiLp.smul_apply, smul_eq_mul, subdifferential_absShift0_coord1_eq_zero hg0, mul_zero]

/-- Sharpness counterexample for `EvaluatesAllWithin`: dropping `EvaluatesAllWithin` (evaluating
only component `0` at every step) admits a trajectory starting at `0` under `harmonicStep` and
`W = 2` on `absShiftComponents` whose iterates satisfy `xSeq k 1 = 0` and
`2 ≤ totalObj absShiftComponents (xSeq k)` for all `k`, so `liminf` fails to attain
`optimalValue Set.univ absShiftComponents = 0`. -/
theorem not_liminf_eq_optimalValue_without_evaluatesAllWithin :
    ¬ EvaluatesAllWithin 2 (fun _ : ℕ ↦ ({0} : Finset (Fin 2))) ∧
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (gSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      xSeq 0 = 0 ∧
      IsIncrementalCuttingPlaneSeq absShiftComponents Set.univ 2
        harmonicStep (fun _ ↦ {0}) xSeq gSeq ∧
      (∀ k, xSeq k 1 = 0) ∧
      (∀ k, 2 ≤ totalObj absShiftComponents (xSeq k)) ∧
      Filter.liminf (fun k ↦ (totalObj absShiftComponents (xSeq k) : EReal)) Filter.atTop ≠
        optimalValue Set.univ absShiftComponents := by
  have hnotI : ¬ EvaluatesAllWithin 2 (fun _ : ℕ ↦ ({0} : Finset (Fin 2))) := by
    rw [evaluatesAllWithin_iff]
    intro hI
    obtain ⟨_, _, hmem⟩ := hI 0 1
    simp at hmem
  obtain ⟨xSeq, gSeq, hx0, hseq⟩ := exists_isIncrementalCuttingPlaneSeq_euclidean
    absShiftComponents convexOn_absShiftComponents isClosed_univ convex_univ
    (Set.mem_univ 0) 2 harmonicStep_pos (fun _ ↦ {0})
  have hx1 : ∀ k, xSeq k 1 = 0 :=
    absShift_badSchedule_coord1_eq_zero (by simp [hx0]) hseq
  have hge : ∀ k, 2 ≤ totalObj absShiftComponents (xSeq k) := fun k ↦ by
    rw [totalObj_apply, Fin.sum_univ_two, absShiftComponents_zero, absShiftComponents_one, hx1 k]
    norm_num
  have hne : Filter.liminf (fun k ↦ (totalObj absShiftComponents (xSeq k) : EReal)) Filter.atTop ≠
      optimalValue Set.univ absShiftComponents := by
    have hle : ((2 : ℝ) : EReal) ≤
        Filter.liminf (fun k ↦ (totalObj absShiftComponents (xSeq k) : EReal)) Filter.atTop :=
      le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.2 (hge k))
    rw [absShift_optimalValue]
    intro heq
    rw [heq] at hle
    norm_num at hle
  exact ⟨hnotI, xSeq, gSeq, hx0, hseq, hx1, hge, hne⟩

end AbsShiftAndSharpness

end Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

end
