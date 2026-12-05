module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.PenaltyMethod
public import Papers.arxiv_2104_03346.RankOneSDR
public import Papers.arxiv_2104_03346.Theorem1Counterexamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SCA Algorithm, Scalability Complexity, and Intended-Domain Witness (`arXiv:2104.03346v1`)

Formalization of the successive convex approximation (SCA) surrogate `(prob6)` and Algorithm 2
convergence (Section IV-C, `Large_IRS_SWIPT.tex:547-574`, Eqs. (34)–(36)), the TT-framework
LMI-block and complexity scaling independent of physical IRS element count `M` (Section III-A.3
and Remark 2, `Large_IRS_SWIPT.tex:226,575-577`), and a non-degenerate multi-user multi-tile
intended-domain witness:

- **SCA global underestimator & Algorithm 2 convergence**: `sq_ge_linearization`,
  `prob5Obj_le_scaSurrogateObj`, `scaSurrogateObj_eq_prob5Obj_self`,
  `scaSurrogateObj_affine_mix`, `continuous_scaSurrogateObj`, `IsScaSequenceOn`, `IsScaSequence`,
  `exists_isMinOn_scaSurrogate_relaxed`, `exists_scaSequence_relaxed`, `prob5Obj_nonneg`,
  `sca_monotone_descent`, `sca_surrogate_antitone`, `sca_obj_converges`,
  `sca_surrogate_obj_tendsto`, `sca_stopping_criterion_reached`, and
  `alg2_chi_infty_nonconvergence_counterexample`.
- **Remark 2 scalability & LMI-block counts**: `prob6LmiMatrixCount`, `prob6RealVarCount`,
  `ipmWorkBound`, `remark2Complexity`, `LiftedRealIndex`, `liftedAllocationEquivReal`,
  `tileAggregatedChannel`, `tileAggregatedChannel_effective_eq`, `physicsTileSwiptProblem`,
  `prob6LmiMatrixCount_eq_card`, `remark2_exact_vs_paper_bound`,
  `remark2_independent_of_irs_elements`, `remark2_lt_elementwise_cubic`, and
  `remark2_asymptotic_ratio_zero`.
- **Intended-domain witness**: `swipt_intended_domain_witness`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Section IV-C.4: SCA Global Underestimator `(prob6)` & Algorithm 2 Convergence -/

/-- Global affine underestimator of `b^2` at `b₀` (Eq. (34)): `2 * b * b₀ - b₀ ^ 2 ≤ b ^ 2`,
with equality if and only if `b = b₀`. -/
theorem sq_ge_linearization (b b₀ : ℝ) :
    2 * b * b₀ - b₀ ^ 2 ≤ b ^ 2 ∧ (2 * b * b₀ - b₀ ^ 2 = b ^ 2 ↔ b = b₀) := by
  have hid : b ^ 2 - (2 * b * b₀ - b₀ ^ 2) = (b - b₀) ^ 2 := by ring
  exact ⟨by linarith [sq_nonneg (b - b₀)],
    ⟨fun heq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), by rintro rfl; ring⟩⟩

/-- For `χ ≥ 0`, `scaSurrogateObj χ bPrev` globally majorizes `prob5Obj χ`. -/
theorem prob5Obj_le_scaSurrogateObj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    {χ : ℝ} (hχ : 0 ≤ χ) (bPrev : ιS → Option ιT → ℝ)
    (x : LiftedAllocation ιA ιI ιS ιT) :
    prob5Obj χ x ≤ scaSurrogateObj χ bPrev x := by
  rw [prob5Obj_def, binaryPenalty_def, scaSurrogateObj_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hχ) _
  exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦
    by linarith [(sq_ge_linearization (x.b s t) (bPrev s t)).1]

/-- At `bPrev = x.b`, `scaSurrogateObj χ x.b x` equals `prob5Obj χ x`. -/
theorem scaSurrogateObj_eq_prob5Obj_self {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (x : LiftedAllocation ιA ιI ιS ιT) :
    scaSurrogateObj χ x.b x = prob5Obj χ x := by
  rw [scaSurrogateObj_def, prob5Obj_def, binaryPenalty_def]
  congr 2
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Continuity of the `(prob6)` SCA surrogate objective `scaSurrogateObj χ bPrev`. -/
theorem continuous_scaSurrogateObj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (bPrev : ιS → Option ιT → ℝ) :
    Continuous (scaSurrogateObj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT) χ bPrev) := by
  rw [show (scaSurrogateObj (ιA := ιA) (ιI := ιI) (ιS := ιS) (ιT := ιT) χ bPrev) =
      fun x ↦ prob2Obj x + χ * ∑ s : ιS, ∑ t : Option ιT,
        (x.b s t - 2 * x.b s t * bPrev s t + bPrev s t ^ 2)
    from funext fun x ↦ scaSurrogateObj_def χ bPrev x]
  refine continuous_prob2Obj.add (continuous_const.mul
    (continuous_sum Finset.univ _ fun s _ ↦ continuous_sum Finset.univ _ fun t _ ↦ ?_))
  exact ((LiftedAllocation.continuous_b_apply s t).sub
    ((continuous_const.mul (LiftedAllocation.continuous_b_apply s t)).mul continuous_const)).add
    continuous_const

/-- Affinity (hence convexity) of `scaSurrogateObj χ bPrev` on `LiftedAllocation`. -/
theorem scaSurrogateObj_affine_mix {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (bPrev : ιS → Option ιT → ℝ) {a c : ℝ} (hac : a + c = 1)
    (x y : LiftedAllocation ιA ιI ιS ιT) :
    scaSurrogateObj χ bPrev (LiftedAllocation.mix a c x y) =
      a * scaSurrogateObj χ bPrev x + c * scaSurrogateObj χ bPrev y := by
  have hobj := prob2Obj_mix a c x y
  have hpen :
      ∑ s : ιS, ∑ t : Option ιT, ((LiftedAllocation.mix a c x y).b s t -
          2 * (LiftedAllocation.mix a c x y).b s t * bPrev s t + bPrev s t ^ 2) =
      a * (∑ s : ιS, ∑ t : Option ιT, (x.b s t - 2 * x.b s t * bPrev s t + bPrev s t ^ 2)) +
      c * (∑ s : ιS, ∑ t : Option ιT, (y.b s t - 2 * y.b s t * bPrev s t + bPrev s t ^ 2)) := by
    have hterm : ∀ s t, (a * x.b s t + c * y.b s t) -
        2 * (a * x.b s t + c * y.b s t) * bPrev s t + bPrev s t ^ 2 =
        a * (x.b s t - 2 * x.b s t * bPrev s t + bPrev s t ^ 2) +
        c * (y.b s t - 2 * y.b s t * bPrev s t + bPrev s t ^ 2) := fun s t ↦ by
      linear_combination (bPrev s t ^ 2) * (-hac)
    simp_rw [LiftedAllocation.mix_b, hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [scaSurrogateObj_def, scaSurrogateObj_def, scaSurrogateObj_def, hobj, hpen]; ring

section ScaConvergence

variable {ιA ιI ιE ιS ιT : Type*} [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
  [DecidableEq ιA] [DecidableEq ιI]

/-- Generalized Algorithm 2 SCA iterate sequence over `S ⊆ {y | Prob3RelaxedFeasible P y}`. -/
def IsScaSequenceOn (P : SwiptProblem ιA ιI ιE ιS ιT)
    (S : Set (LiftedAllocation ιA ιI ιS ιT)) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) : Prop :=
  S ⊆ {y | Prob3RelaxedFeasible P y} ∧ (∀ m, x m ∈ S) ∧
  (∀ m, IsMinOn (scaSurrogateObj χ (x m).b) S (x (m + 1)))

lemma isScaSequenceOn_def (P : SwiptProblem ιA ιI ιE ιS ιT)
    (S : Set (LiftedAllocation ιA ιI ιS ιT)) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) : IsScaSequenceOn P S χ x =
      (S ⊆ {y | Prob3RelaxedFeasible P y} ∧ (∀ m, x m ∈ S) ∧
        (∀ m, IsMinOn (scaSurrogateObj χ (x m).b) S (x (m + 1)))) := by rfl

lemma isScaSequenceOn_iff (P : SwiptProblem ιA ιI ιE ιS ιT)
    (S : Set (LiftedAllocation ιA ιI ιS ιT)) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) : IsScaSequenceOn P S χ x ↔
      S ⊆ {y | Prob3RelaxedFeasible P y} ∧ (∀ m, x m ∈ S) ∧
      (∀ m, IsMinOn (scaSurrogateObj χ (x m).b) S (x (m + 1))) := by rfl

/-- Algorithm 2 SCA iterate sequence for the rank-relaxed convex subproblem `(prob6)`. -/
def IsScaSequence (P : SwiptProblem ιA ιI ιE ιS ιT) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) : Prop :=
  IsScaSequenceOn P {y | Prob3RelaxedFeasible P y} χ x

lemma isScaSequence_def (P : SwiptProblem ιA ιI ιE ιS ιT) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) :
    IsScaSequence P χ x = IsScaSequenceOn P {y | Prob3RelaxedFeasible P y} χ x := by rfl

lemma isScaSequence_iff (P : SwiptProblem ιA ιI ιE ιS ιT) (χ : ℝ)
    (x : ℕ → LiftedAllocation ιA ιI ιS ιT) : IsScaSequence P χ x ↔
      (∀ m, Prob3RelaxedFeasible P (x m)) ∧
      (∀ m, IsMinOn (scaSurrogateObj χ (x m).b) {y | Prob3RelaxedFeasible P y} (x (m + 1))) := by
  rw [isScaSequence_def, isScaSequenceOn_iff]
  simp only [Set.Subset.rfl, Set.mem_ofPred_eq, true_and]

/-- Existence of a global minimizer for each rank-relaxed `(prob6)` subproblem. -/
theorem exists_isMinOn_scaSurrogate_relaxed {P : SwiptProblem ιA ιI ιE ιS ιT}
    (hne : {y | Prob3RelaxedFeasible P y}.Nonempty) (χ : ℝ) (bPrev : ιS → Option ιT → ℝ) :
    ∃ xNext ∈ {y | Prob3RelaxedFeasible P y},
      IsMinOn (scaSurrogateObj χ bPrev) {y | Prob3RelaxedFeasible P y} xNext :=
  (isCompact_prob3RelaxedFeasible P).exists_isMinOn hne
    (continuous_scaSurrogateObj χ bPrev).continuousOn

/-- Non-vacuity of `IsScaSequence`: starting from any `x₀` in `{y | Prob3RelaxedFeasible P y}`,
an Algorithm 2 SCA sequence exists for every `χ : ℝ`. -/
theorem exists_scaSequence_relaxed {P : SwiptProblem ιA ιI ιE ιS ιT}
    {x₀ : LiftedAllocation ιA ιI ιS ιT} (hx₀ : Prob3RelaxedFeasible P x₀) (χ : ℝ) :
    ∃ x : ℕ → LiftedAllocation ιA ιI ιS ιT, x 0 = x₀ ∧ IsScaSequence P χ x := by
  have step : ∀ y : {z | Prob3RelaxedFeasible P z}, {z : {w | Prob3RelaxedFeasible P w} //
      IsMinOn (scaSurrogateObj χ y.1.b) {w | Prob3RelaxedFeasible P w} z.1} := fun y ↦
    let hex := exists_isMinOn_scaSurrogate_relaxed ⟨x₀, hx₀⟩ χ y.1.b
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2⟩
  let seq : ℕ → {z | Prob3RelaxedFeasible P z} := Nat.rec ⟨x₀, hx₀⟩ fun _ y ↦ (step y).1
  exact ⟨fun m ↦ (seq m).1, rfl, (isScaSequence_iff P χ _).mpr
    ⟨fun m ↦ (seq m).2, fun m ↦ (step (seq m)).2⟩⟩

/-- For `χ ≥ 0` and any `Prob3RelaxedFeasible` point `y`, `prob5Obj χ y ≥ 0`. -/
theorem prob5Obj_nonneg {P : SwiptProblem ιA ιI ιE ιS ιT} {χ : ℝ} (hχ : 0 ≤ χ)
    {y : LiftedAllocation ιA ιI ιS ιT} (hy : Prob3RelaxedFeasible P y) : 0 ≤ prob5Obj χ y := by
  rw [prob5Obj_def]
  exact add_nonneg (prob2Obj_nonneg hy)
    (mul_nonneg hχ (binaryPenalty_nonneg_of_prob3RelaxedFeasible hy))

/-- **Algorithm 2 monotonic descent (Section IV-C, L562)**: for `χ ≥ 0`, every SCA step
satisfies `prob5Obj χ (x (m + 1)) ≤ scaSurrogateObj χ (x m).b (x (m + 1)) ≤ prob5Obj χ (x m)`,
hence `m ↦ prob5Obj χ (x m)` is antitone. -/
theorem sca_monotone_descent {P : SwiptProblem ιA ιI ιE ιS ιT}
    {S : Set (LiftedAllocation ιA ιI ιS ιT)} {χ : ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hSeq : IsScaSequenceOn P S χ x) (hχ : 0 ≤ χ) :
    (∀ m, prob5Obj χ (x (m + 1)) ≤ scaSurrogateObj χ (x m).b (x (m + 1)) ∧
      scaSurrogateObj χ (x m).b (x (m + 1)) ≤ prob5Obj χ (x m)) ∧
    Antitone (fun m ↦ prob5Obj χ (x m)) := by
  obtain ⟨_, hmem, hmin⟩ := (isScaSequenceOn_iff P S χ x).mp hSeq
  have hstep : ∀ m, prob5Obj χ (x (m + 1)) ≤ scaSurrogateObj χ (x m).b (x (m + 1)) ∧
      scaSurrogateObj χ (x m).b (x (m + 1)) ≤ prob5Obj χ (x m) := fun m ↦
    ⟨prob5Obj_le_scaSurrogateObj hχ (x m).b (x (m + 1)),
      (hmin m (hmem m)).trans_eq (scaSurrogateObj_eq_prob5Obj_self χ (x m))⟩
  exact ⟨hstep, antitone_nat_of_succ_le fun m ↦ (hstep m).1.trans (hstep m).2⟩

/-- **Algorithm 2 surrogate monotonicity (L562)**: the `(prob6)` surrogate values
`scaSurrogateObj χ (x m).b (x (m + 1))` decrease monotonically along the SCA sequence. -/
theorem sca_surrogate_antitone {P : SwiptProblem ιA ιI ιE ιS ιT}
    {S : Set (LiftedAllocation ιA ιI ιS ιT)} {χ : ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hSeq : IsScaSequenceOn P S χ x) (hχ : 0 ≤ χ) :
    Antitone (fun m ↦ scaSurrogateObj χ (x m).b (x (m + 1))) :=
  have hstep := (sca_monotone_descent hSeq hχ).1
  antitone_nat_of_succ_le fun m ↦ (hstep (m + 1)).2.trans (hstep m).1

/-- **Algorithm 2 objective convergence**: for `χ ≥ 0`, `prob5Obj χ (x m)` converges
to `L ≥ 0`. -/
theorem sca_obj_converges {P : SwiptProblem ιA ιI ιE ιS ιT}
    {S : Set (LiftedAllocation ιA ιI ιS ιT)} {χ : ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hSeq : IsScaSequenceOn P S χ x) (hχ : 0 ≤ χ) :
    ∃ L ≥ 0, Filter.Tendsto (fun m ↦ prob5Obj χ (x m)) Filter.atTop (nhds L) := by
  obtain ⟨hSub, hmem, _⟩ := (isScaSequenceOn_iff P S χ x).mp hSeq
  have hnn : ∀ m, 0 ≤ prob5Obj χ (x m) := fun m ↦ prob5Obj_nonneg hχ (hSub (hmem m))
  exact ⟨⨅ m, prob5Obj χ (x m), le_ciInf hnn, tendsto_atTop_ciInf
    (sca_monotone_descent hSeq hχ).2 ⟨0, by rintro _ ⟨m, rfl⟩; exact hnn m⟩⟩

/-- The `(prob6)` surrogate sequence converges to the same limit `L` as `prob5Obj χ (x m)`. -/
theorem sca_surrogate_obj_tendsto {P : SwiptProblem ιA ιI ιE ιS ιT}
    {S : Set (LiftedAllocation ιA ιI ιS ιT)} {χ : ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hSeq : IsScaSequenceOn P S χ x) (hχ : 0 ≤ χ) {L : ℝ}
    (hLim : Filter.Tendsto (fun m ↦ prob5Obj χ (x m)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun m ↦ scaSurrogateObj χ (x m).b (x (m + 1))) Filter.atTop (nhds L) :=
  have hstep := (sca_monotone_descent hSeq hχ).1
  tendsto_of_tendsto_of_tendsto_of_le_of_le (hLim.comp (Filter.tendsto_add_atTop_nat 1)) hLim
    (fun m ↦ (hstep m).1) (fun m ↦ (hstep m).2)

/-- **Algorithm 2 finite-iteration stopping criterion (L572)**: if `0 < L` and `0 < ε`, the
relative descent ratio drops to at most `ε` at some finite iteration `m`. -/
theorem sca_stopping_criterion_reached {P : SwiptProblem ιA ιI ιE ιS ιT}
    {S : Set (LiftedAllocation ιA ιI ιS ιT)} {χ : ℝ} {x : ℕ → LiftedAllocation ιA ιI ιS ιT}
    (hSeq : IsScaSequenceOn P S χ x) (hχ : 0 ≤ χ) {L ε : ℝ} (hLPos : 0 < L)
    (hLim : Filter.Tendsto (fun m ↦ prob5Obj χ (x m)) Filter.atTop (nhds L)) (hε : 0 < ε) :
    ∃ m : ℕ, 0 ≤ (prob5Obj χ (x m) - prob5Obj χ (x (m + 1))) / prob5Obj χ (x (m + 1)) ∧
      (prob5Obj χ (x m) - prob5Obj χ (x (m + 1))) / prob5Obj χ (x (m + 1)) ≤ ε := by
  have hAnti := (sca_monotone_descent hSeq hχ).2
  have hShift := hLim.comp (Filter.tendsto_add_atTop_nat 1)
  have hRatio : Filter.Tendsto
      (fun m ↦ (prob5Obj χ (x m) - prob5Obj χ (x (m + 1))) / prob5Obj χ (x (m + 1)))
      Filter.atTop (nhds 0) :=
    (show (L - L) / L = 0 by simp) ▸ (hLim.sub hShift).div hShift hLPos.ne'
  obtain ⟨m, hm⟩ := (hRatio.eventually (gt_mem_nhds hε)).exists
  obtain ⟨hSub, hmem, _⟩ := (isScaSequenceOn_iff P S χ x).mp hSeq
  have hBdd : BddBelow (Set.range (fun n ↦ prob5Obj χ (x n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact prob5Obj_nonneg hχ (hSub (hmem n))⟩
  have hInfEq : L = ⨅ n, prob5Obj χ (x n) :=
    tendsto_nhds_unique hLim (tendsto_atTop_ciInf hAnti hBdd)
  exact ⟨m, div_nonneg (sub_nonneg.mpr (hAnti (Nat.le_succ m)))
    (lt_of_lt_of_le hLPos (hInfEq ▸ ciInf_le hBdd (m + 1))).le, hm.le⟩

end ScaConvergence

/-- Non-convergence counterexample to Algorithm 2's `χ → ∞` local-optimality claim
(`Large_IRS_SWIPT.tex:562`): on the well-posed instance `rankTwoRelaxedProb` (which satisfies
`0 < ehReq` and admits a `Prob2Feasible` solution with objective `4`), starting from
`rankTwoRelaxedAlloc` (`b ≡ 1/2`, `rank(W₀) = 2`), the constant sequence `x m = rankTwoRelaxedAlloc`
is a valid relaxed `(prob6)` SCA sequence (`IsScaSequence`) for every penalty `χ : ℝ` (as well as
for any penalty continuation schedule `χSeq : ℕ → ℝ`) and converges trivially to
`rankTwoRelaxedAlloc`, yet every iterate fails `Prob2Feasible`, binary constraint `C4`, and
rank-1 constraint `C9`. -/
theorem alg2_chi_infty_nonconvergence_counterexample :
    let P := rankTwoRelaxedProb
    let xStar := rankTwoRelaxedAlloc
    let x : ℕ → LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1) := fun _ ↦ xStar
    P.WellPosed ∧ (∀ j, 0 < P.ehReq j) ∧
    (∃ y, Prob2Feasible P y ∧ prob2Obj y = 4) ∧
    (∀ χ : ℝ, IsScaSequence P χ x) ∧
    (∀ χSeq : ℕ → ℝ, ∀ m, IsMinOn (scaSurrogateObj (χSeq m) (x m).b)
      {y | Prob3RelaxedFeasible P y} (x (m + 1))) ∧
    Filter.Tendsto x Filter.atTop (nhds xStar) ∧
    (∀ m, ¬ Prob2Feasible P (x m)) ∧
    ¬ Optimization.IsBinary (xStar.b 0 (some 0)) ∧
    (xStar.W 0).rank = 2 := by
  let P := rankTwoRelaxedProb
  let xStar := rankTwoRelaxedAlloc
  obtain ⟨hWP, hEh, hRel, _, hOpt, _⟩ := rankTwoRelaxedProb_spec
  have hFeas2 : ∃ y, Prob2Feasible P y ∧ prob2Obj y = 4 := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀
    let b : Fin 2 → Option (Fin 1) → ℝ := fun s _ ↦ if s = 0 then 1 else 0
    have heff : effectiveChannel (P.hI 0) b = e₀ := by
      rw [effectiveChannel_def, Fin.sum_univ_two, option_fin1_sum, option_fin1_sum]
      simp [P, rankTwoRelaxedProb_def, b, e₀, extChannel_none, extChannel_some]
    have hEI : P.hE 0 = P.hI 0 := by simp [P, rankTwoRelaxedProb_def]
    have hInn : inner ℂ e₀ e₀ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, dotProduct, Fin.sum_univ_two]
    have h1 : Prob1Feasible P w 0 b := (prob1Feasible_iff P w 0 b).mpr
      ⟨fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [irSinr_def, fin1_erase_sum, zero_add, heff, quadForm_def, Matrix.zero_mulVec,
          dotProduct_zero, Complex.zero_re, zero_add]
        simp only [w, P, rankTwoRelaxedProb_def]; rw [hInn]; norm_num,
       fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hEr : erReceivedPower P w 0 b 0 = 1 := by
          rw [erReceivedPower_def, Fin.sum_univ_one, hEI, heff, quadForm_def, Matrix.zero_mulVec,
            dotProduct_zero, Complex.zero_re, add_zero]
          dsimp only [w]; rw [hInn]; norm_num
        rw [hEr]; simp only [P, rankTwoRelaxedProb_def]
        exact (EhCircuit.harvestedPower_strictMono ⟨2, 1, 0⟩
          (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).le,
       Matrix.PosSemidef.zero, fun _ ↦ Optimization.isSos1_single (0 : Fin 2)⟩
    have h1obj : prob1Obj w 0 = 1 := by
      rw [prob1Obj_def, Fin.sum_univ_one, Matrix.trace_zero, Complex.zero_re, add_zero,
        ← trace_outerProd_re, outerProd_def]
      simp [Matrix.trace, Matrix.diag, w, e₀, Fin.sum_univ_two]
    have hBox := (prob1BoxFeasible_iff P w 0 b).mp
      (prob1BoxFeasible_of_prob1Obj_le h1 (by simp only [P, rankTwoRelaxedProb_def]; linarith))
    obtain ⟨h2, hobj2⟩ := prob1_to_prob2 hWP h1 hBox.2.1 hBox.2.2
    rw [h1obj, Fintype.card_fin] at hobj2; norm_num at hobj2
    exact ⟨liftPolicy w 0 b, h2, hobj2⟩
  have hbPrev : xStar.b = fun _ _ ↦ (1 / 2 : ℝ) := by simp [xStar, rankTwoRelaxedAlloc_def]
  have hShift : ∀ (χ : ℝ) (y : LiftedAllocation (Fin 2) (Fin 1) (Fin 2) (Fin 1)),
      scaSurrogateObj χ xStar.b y = prob2Obj y + χ := by
    intro χ y; rw [scaSurrogateObj_def]
    have hconst : ∑ s : Fin 2, ∑ t : Option (Fin 1),
        (y.b s t - 2 * y.b s t * xStar.b s t + xStar.b s t ^ 2) = 1 := by
      have hterm : ∀ s t,
          y.b s t - 2 * y.b s t * xStar.b s t + xStar.b s t ^ 2 = (1 / 4 : ℝ) := fun s t ↦ by
        rw [hbPrev]; ring
      simp_rw [hterm, Fin.sum_univ_two, option_fin1_sum]; norm_num
    rw [hconst, mul_one]
  have hRank2 : (xStar.W 0).rank = 2 := by
    have hdiag : xStar.W 0 = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [xStar, rankTwoRelaxedAlloc_def]
    have hdet : (xStar.W 0).det ≠ 0 := by rw [hdiag, Matrix.det_diagonal]; simp
    exact (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 2)
  have hMin : ∀ χ : ℝ, IsMinOn (scaSurrogateObj χ xStar.b)
      {y | Prob3RelaxedFeasible P y} xStar := fun χ y hy ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [hShift χ, hShift χ]; linarith [hOpt y hy]
  have hNotBin : ¬ Optimization.IsBinary (xStar.b 0 (some 0)) := by
    simp only [xStar, rankTwoRelaxedAlloc_def, Optimization.isBinary_iff]; norm_num
  have hNot2 : ¬ Prob2Feasible P xStar := fun h2 ↦
    hNotBin (((prob2Feasible_iff P xStar).mp h2).2 0 (some 0))
  exact ⟨hWP, hEh, hFeas2,
    fun χ ↦ (isScaSequence_iff P χ _).mpr ⟨fun _ ↦ hRel, fun _ ↦ hMin χ⟩,
    fun χSeq m ↦ hMin (χSeq m), tendsto_const_nhds, fun _ ↦ hNot2, hNotBin, hRank2⟩

/-! ## Section III-A.3 & Remark 2: LMI-Block and Complexity Scaling Independent of `M` -/

/-- Exact count `(K + 1) * S^2 * (T + 1)^2` of lifted `(s, t, p, q)` `N_T × N_T` Hermitian matrix
blocks `(Ŵ_{k,s,t,p,q}, V̂_{s,t,p,q})` in `(prob6)` with virtual direct-link tile `t = 0`. -/
def prob6LmiMatrixCount (K S T : ℕ) : ℕ :=
  (K + 1) * S ^ 2 * (T + 1) ^ 2

lemma prob6LmiMatrixCount_def (K S T : ℕ) :
    prob6LmiMatrixCount K S T = (K + 1) * S ^ 2 * (T + 1) ^ 2 := by rfl

/-- Exact count of real scalar decision variables in `LiftedAllocation` for `(K, S, T, N_T)`. -/
def prob6RealVarCount (N_T K S T : ℕ) : ℕ :=
  2 * N_T ^ 2 * (K + 1) * (1 + S ^ 2 * (T + 1) ^ 2) + S * (T + 1) + S ^ 2 * (T + 1) ^ 2

lemma prob6RealVarCount_def (N_T K S T : ℕ) :
    prob6RealVarCount N_T K S T =
      2 * N_T ^ 2 * (K + 1) * (1 + S ^ 2 * (T + 1) ^ 2) + S * (T + 1) +
        S ^ 2 * (T + 1) ^ 2 := by rfl

/-- Flat finite real-coordinate index type for `LiftedAllocation (Fin N_T) (Fin K) (Fin S)
(Fin T)`, of cardinality `prob6RealVarCount N_T K S T`. -/
abbrev LiftedRealIndex (N_T K S T : ℕ) : Type :=
  ((Unit ⊕ Fin K) ×
    (Unit ⊕ (Fin S × Option (Fin T) × Fin S × Option (Fin T))) ×
    Fin N_T × Fin N_T × Fin 2) ⊕
  (Fin S × Option (Fin T)) ⊕
  (Fin S × Option (Fin T) × Fin S × Option (Fin T))

lemma card_liftedRealIndex (N_T K S T : ℕ) :
    Fintype.card (LiftedRealIndex N_T K S T) = prob6RealVarCount N_T K S T := by
  simp only [LiftedRealIndex, prob6RealVarCount_def, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_fin, Fintype.card_option]
  ring

/-- Explicit bijection identifying `LiftedAllocation (Fin N_T) (Fin K) (Fin S) (Fin T)` with the
real coordinate space `Fin (prob6RealVarCount N_T K S T) → ℝ`. -/
noncomputable def liftedAllocationEquivReal (N_T K S T : ℕ) :
    LiftedAllocation (Fin N_T) (Fin K) (Fin S) (Fin T) ≃
      (Fin (prob6RealVarCount N_T K S T) → ℝ) :=
  let eIdx :
      LiftedAllocation (Fin N_T) (Fin K) (Fin S) (Fin T) ≃
        (LiftedRealIndex N_T K S T → ℝ) :=
    { toFun := fun x idx ↦ match idx with
        | Sum.inl (Sum.inl (), Sum.inl (), i, j, c) =>
          if c = 0 then (x.V i j).re else (x.V i j).im
        | Sum.inl (Sum.inr k, Sum.inl (), i, j, c) =>
          if c = 0 then (x.W k i j).re else (x.W k i j).im
        | Sum.inl (Sum.inl (), Sum.inr (s, t, p, q), i, j, c) =>
          if c = 0 then (x.V_hat s t p q i j).re else (x.V_hat s t p q i j).im
        | Sum.inl (Sum.inr k, Sum.inr (s, t, p, q), i, j, c) =>
          if c = 0 then (x.W_hat k s t p q i j).re else (x.W_hat k s t p q i j).im
        | Sum.inr (Sum.inl (s, t)) => x.b s t
        | Sum.inr (Sum.inr (s, t, p, q)) => x.beta s t p q
      invFun := fun f ↦
        { W := fun k ↦ Matrix.of fun i j ↦
            ⟨f (Sum.inl (Sum.inr k, Sum.inl (), i, j, 0)),
             f (Sum.inl (Sum.inr k, Sum.inl (), i, j, 1))⟩
          W_hat := fun k s t p q ↦ Matrix.of fun i j ↦
            ⟨f (Sum.inl (Sum.inr k, Sum.inr (s, t, p, q), i, j, 0)),
             f (Sum.inl (Sum.inr k, Sum.inr (s, t, p, q), i, j, 1))⟩
          V := Matrix.of fun i j ↦
            ⟨f (Sum.inl (Sum.inl (), Sum.inl (), i, j, 0)),
             f (Sum.inl (Sum.inl (), Sum.inl (), i, j, 1))⟩
          V_hat := fun s t p q ↦ Matrix.of fun i j ↦
            ⟨f (Sum.inl (Sum.inl (), Sum.inr (s, t, p, q), i, j, 0)),
             f (Sum.inl (Sum.inl (), Sum.inr (s, t, p, q), i, j, 1))⟩
          b := fun s t ↦ f (Sum.inr (Sum.inl (s, t)))
          beta := fun s t p q ↦ f (Sum.inr (Sum.inr (s, t, p, q))) }
      left_inv := fun x ↦ by
        refine LiftedAllocation.ext ?_ ?_ ?_ ?_ rfl rfl
        · funext k; ext i j; exact Complex.ext rfl rfl
        · funext k s t p q; ext i j; exact Complex.ext rfl rfl
        · ext i j; exact Complex.ext rfl rfl
        · funext s t p q; ext i j; exact Complex.ext rfl rfl
      right_inv := fun f ↦ by
        funext idx
        rcases idx with ⟨ku, st, i, j, c⟩ | ⟨s, t⟩ | ⟨s, t, p, q⟩
        · rcases ku with ⟨⟩ | k <;> rcases st with ⟨⟩ | ⟨s, t, p, q⟩ <;>
            (fin_cases c <;> rfl)
        · rfl
        · rfl }
  eIdx.trans (Equiv.arrowCongr (Fintype.equivFinOfCardEq (card_liftedRealIndex N_T K S T))
    (Equiv.refl ℝ))

/-- Extended TT channel realized by partitioning physical IRS elements `ιM` into tiles `ιT` via
`part : ιM → ιT` and summing element-wise contributions per tile (Section III-A.3, L226). -/
noncomputable def tileAggregatedChannel {ιA ιS ιT ιM : Type*} [Fintype ιM] [DecidableEq ιT]
    (part : ιM → ιT) (hDirect : EuclideanSpace ℂ ιA)
    (hElem : ιS → ιM → EuclideanSpace ℂ ιA) :
    ιS → Option ιT → EuclideanSpace ℂ ιA :=
  extChannel hDirect (fun s t ↦ ∑ m : ιM with part m = t, hElem s m)

/-- Effective tile-aggregated TT channel equals the direct link plus the element-wise physical
superposition where every IRS element `m` adopts the mode selection `b_{s, part m}` of its
assigned tile. -/
theorem tileAggregatedChannel_effective_eq {ιA ιS ιT ιM : Type*}
    [Fintype ιS] [Fintype ιT] [Fintype ιM] [DecidableEq ιT]
    (part : ιM → ιT) (hDirect : EuclideanSpace ℂ ιA)
    (hElem : ιS → ιM → EuclideanSpace ℂ ιA)
    {b : ιS → Option ιT → ℝ} (hb0 : ∑ s : ιS, b s none = 1) :
    effectiveChannel (tileAggregatedChannel part hDirect hElem) b =
      hDirect + ∑ m : ιM, ∑ s : ιS, (b s (some (part m)) : ℂ) • hElem s m := by
  rw [tileAggregatedChannel, effectiveChannel_extChannel_eq hDirect _ b hb0]
  congr 1
  rw [Finset.sum_comm]
  have htile : ∀ t : ιT,
      (∑ s : ιS, (b s (some t) : ℂ) • ∑ m : ιM with part m = t, hElem s m) =
        ∑ m : ιM with part m = t, ∑ s : ιS, (b s (some (part m)) : ℂ) • hElem s m := by
    intro t; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  simp_rw [htile]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Physics-based `SwiptProblem` built from an `M`-element IRS partitioned into `T` tiles via
`part : Fin M → Fin T`, direct-link scatterers `ιLD`, and reflected scatterers `ιLT, ιLR` using
`physicsDirectChannel`, `physicsReflectedChannel`, and `tileAggregatedChannel`. -/
noncomputable def physicsTileSwiptProblem {N_T K J S T M : ℕ} {ιLD ιLT ιLR : Type*}
    [Fintype ιLD] [Fintype ιLT] [Fintype ιLR]
    [DecidableEq ιLD] [DecidableEq ιLT] [DecidableEq ιLR]
    (part : Fin M → Fin T)
    (cDI : Fin K → ιLD → ℂ) (D_DI : Fin K → Matrix ιLD (Fin N_T) ℂ)
    (cRI : Fin K → Fin S → Fin M → ιLR → ℂ)
    (R_I : Fin K → Fin S → Fin M → Matrix ιLR ιLT ℂ)
    (cTI : Fin K → Fin S → Fin M → ιLT → ℂ)
    (D_TI : Fin K → Fin S → Fin M → Matrix ιLT (Fin N_T) ℂ)
    (cDE : Fin J → ιLD → ℂ) (D_DE : Fin J → Matrix ιLD (Fin N_T) ℂ)
    (cRE : Fin J → Fin S → Fin M → ιLR → ℂ)
    (R_E : Fin J → Fin S → Fin M → Matrix ιLR ιLT ℂ)
    (cTE : Fin J → Fin S → Fin M → ιLT → ℂ)
    (D_TE : Fin J → Fin S → Fin M → Matrix ιLT (Fin N_T) ℂ)
    (sinrReq noiseVar : Fin K → ℝ) (ehCircuit : Fin J → EhCircuit)
    (ehReq : Fin J → ℝ) (pMax : ℝ) :
    SwiptProblem (Fin N_T) (Fin K) (Fin J) (Fin S) (Fin T) where
  hI k := tileAggregatedChannel part (physicsDirectChannel (cDI k) (D_DI k))
    fun s m ↦ physicsReflectedChannel (cRI k s m) (R_I k s m) (cTI k s m) (D_TI k s m)
  hE j := tileAggregatedChannel part (physicsDirectChannel (cDE j) (D_DE j))
    fun s m ↦ physicsReflectedChannel (cRE j s m) (R_E j s m) (cTE j s m) (D_TE j s m)
  sinrReq := sinrReq
  noiseVar := noiseVar
  ehCircuit := ehCircuit
  ehReq := ehReq
  pMax := pMax

/-- Interior-point per-iteration arithmetic polynomial `n · N_T^3 + n^2 · N_T^2 + n^3` (Remark 2,
`Large_IRS_SWIPT.tex:576`). -/
def ipmWorkBound (nLmi N_T : ℕ) : ℕ :=
  nLmi * N_T ^ 3 + nLmi ^ 2 * N_T ^ 2 + nLmi ^ 3

lemma ipmWorkBound_def (nLmi N_T : ℕ) :
    ipmWorkBound nLmi N_T = nLmi * N_T ^ 3 + nLmi ^ 2 * N_T ^ 2 + nLmi ^ 3 := by rfl

/-- The Remark 2 big-O complexity expression
`(K + 1) S^2 T^2 N_T^3 + ((K + 1) S^2 T^2)^2 N_T^2 + ((K + 1) S^2 T^2)^3`. -/
def remark2Complexity (K S T N_T : ℕ) : ℕ :=
  ipmWorkBound ((K + 1) * S ^ 2 * T ^ 2) N_T

lemma remark2Complexity_def (K S T N_T : ℕ) :
    remark2Complexity K S T N_T =
      (K + 1) * S ^ 2 * T ^ 2 * N_T ^ 3 +
      ((K + 1) * S ^ 2 * T ^ 2) ^ 2 * N_T ^ 2 +
      ((K + 1) * S ^ 2 * T ^ 2) ^ 3 := by rfl

/-- Exact cardinality match between `prob6LmiMatrixCount` and the index type of `(Ŵ, V̂)` in
`LiftedAllocation`. -/
theorem prob6LmiMatrixCount_eq_card (ιI ιS ιT : Type*)
    [Fintype ιI] [Fintype ιS] [Fintype ιT] :
    prob6LmiMatrixCount (Fintype.card ιI) (Fintype.card ιS) (Fintype.card ιT) =
      Fintype.card ((Unit ⊕ ιI) × ιS × Option ιT × ιS × Option ιT) := by
  rw [prob6LmiMatrixCount_def, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_option]
  ring

/-- Polynomial equivalence between exact virtual-tile `(T + 1)` count and Remark 2's `T`
expression (`ipmWorkBound (prob6LmiMatrixCount K S T) N_T = Θ(remark2Complexity K S T N_T)`
for `1 ≤ T`, with explicit constant `64`). -/
theorem remark2_exact_vs_paper_bound (K S T N_T : ℕ) (hT : 1 ≤ T) :
    remark2Complexity K S T N_T ≤ ipmWorkBound (prob6LmiMatrixCount K S T) N_T ∧
    ipmWorkBound (prob6LmiMatrixCount K S T) N_T ≤ 64 * remark2Complexity K S T N_T := by
  rw [remark2Complexity_def, ipmWorkBound_def, prob6LmiMatrixCount_def]
  set A := (K + 1) * S ^ 2 * T ^ 2
  set B := (K + 1) * S ^ 2 * (T + 1) ^ 2
  have hAB_lo : A ≤ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ T) 2)
  have hT2 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
  have hAB_hi : B ≤ 4 * A := by
    calc B = (K + 1) * S ^ 2 * (T + 1) ^ 2 := rfl
      _ ≤ (K + 1) * S ^ 2 * (4 * T ^ 2) := Nat.mul_le_mul_left _ hT2
      _ = 4 * A := by ring
  have h1 : A * N_T ^ 3 ≤ B * N_T ^ 3 := Nat.mul_le_mul_right _ hAB_lo
  have h2 : A ^ 2 * N_T ^ 2 ≤ B ^ 2 * N_T ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAB_lo 2)
  have h3 : A ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hAB_lo 3
  have h1' : B * N_T ^ 3 ≤ 64 * (A * N_T ^ 3) := calc
    B * N_T ^ 3 ≤ 4 * A * N_T ^ 3 := Nat.mul_le_mul_right (N_T ^ 3) hAB_hi
    _ = 4 * (A * N_T ^ 3) := mul_assoc _ _ _
    _ ≤ 64 * (A * N_T ^ 3) := Nat.mul_le_mul_right _ (by decide)
  have h2' : B ^ 2 * N_T ^ 2 ≤ 64 * (A ^ 2 * N_T ^ 2) := by
    have : B ^ 2 ≤ 16 * A ^ 2 := by nlinarith
    nlinarith
  have h3' : B ^ 3 ≤ 64 * A ^ 3 := by
    have : B ^ 3 ≤ (4 * A) ^ 3 := Nat.pow_le_pow_left hAB_hi 3
    nlinarith
  exact ⟨by omega, by omega⟩

/-- For fixed `(K, S, T, N_T)`, once physical IRS element count `M` exceeds the explicit threshold
`ipmWorkBound (prob6LmiMatrixCount K S T) N_T + 1`, the TT `(prob6)` per-iteration complexity bound
is strictly smaller than cubic element-wise complexity `M ^ 3`. -/
theorem remark2_lt_elementwise_cubic (K S T N_T : ℕ) :
    ∀ M ≥ ipmWorkBound (prob6LmiMatrixCount K S T) N_T + 1,
      ipmWorkBound (prob6LmiMatrixCount K S T) N_T < M ^ 3 ∧
      (1 ≤ T → remark2Complexity K S T N_T < M ^ 3) := by
  intro M hM
  have hM1 : 1 ≤ M := by omega
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
  have hlt : ipmWorkBound (prob6LmiMatrixCount K S T) N_T < M ^ 3 := calc
    ipmWorkBound (prob6LmiMatrixCount K S T) N_T < M := by omega
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * M ^ 2 := Nat.mul_le_mul_left M hM2
    _ = M ^ 3 := by ring
  exact ⟨hlt, fun hT ↦ lt_of_le_of_lt (remark2_exact_vs_paper_bound K S T N_T hT).1 hlt⟩

/-- Asymptotic dominance (Remark 2): for fixed `(K, S, T, N_T)`, the ratio of the TT `(prob6)`
per-iteration IPM complexity bound to cubic element-wise complexity `M ^ 3` vanishes as `M → ∞`. -/
theorem remark2_asymptotic_ratio_zero (K S T N_T : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ (ipmWorkBound (prob6LmiMatrixCount K S T) N_T : ℝ) / (M : ℝ) ^ 3)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦ (remark2Complexity K S T N_T : ℝ) / (M : ℝ) ^ 3)
      Filter.atTop (nhds 0) := by
  have hM3 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 3) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact ⟨tendsto_const_nhds.div_atTop hM3, tendsto_const_nhds.div_atTop hM3⟩

/-- Two-stage scalability (Section III-A.3 & Remark 2): given any two physics-based IRS
configurations with `M₁` and `M₂` elements partitioned into `T` tiles (`part₁`, `part₂`) and
distinct scatterer spaces `(ιLD₁, ιLT₁, ιLR₁)` vs `(ιLD₂, ιLT₂, ιLR₂)`, the resulting online TT
problems `P₁, P₂` realize their respective `M₁`- and `M₂`-element physical channel superpositions,
yet both `(prob6)` subproblems minimize identically over subsets of the same
`prob6RealVarCount N_T K S T`-dimensional real coordinate carrier via `liftedAllocationEquivReal`
with `prob6LmiMatrixCount K S T` LMI matrix blocks, exponentially smaller discrete search space
`S ^ T < S ^ M₁` (`2 ≤ S, T < M₁`), and per-iteration complexity strictly below `M₁ ^ 3` once
`M₁ ≥ ipmWorkBound (prob6LmiMatrixCount K S T) N_T + 1`. -/
theorem remark2_independent_of_irs_elements
    {N_T K J S T M₁ M₂ : ℕ} {ιLD₁ ιLT₁ ιLR₁ ιLD₂ ιLT₂ ιLR₂ : Type*}
    [Fintype ιLD₁] [Fintype ιLT₁] [Fintype ιLR₁] [DecidableEq ιLD₁] [DecidableEq ιLT₁]
    [DecidableEq ιLR₁] [Fintype ιLD₂] [Fintype ιLT₂] [Fintype ιLR₂] [DecidableEq ιLD₂]
    [DecidableEq ιLT₂] [DecidableEq ιLR₂]
    (part₁ : Fin M₁ → Fin T)
    (cDI₁ : Fin K → ιLD₁ → ℂ) (D_DI₁ : Fin K → Matrix ιLD₁ (Fin N_T) ℂ)
    (cRI₁ : Fin K → Fin S → Fin M₁ → ιLR₁ → ℂ)
    (R_I₁ : Fin K → Fin S → Fin M₁ → Matrix ιLR₁ ιLT₁ ℂ)
    (cTI₁ : Fin K → Fin S → Fin M₁ → ιLT₁ → ℂ)
    (D_TI₁ : Fin K → Fin S → Fin M₁ → Matrix ιLT₁ (Fin N_T) ℂ)
    (cDE₁ : Fin J → ιLD₁ → ℂ) (D_DE₁ : Fin J → Matrix ιLD₁ (Fin N_T) ℂ)
    (cRE₁ : Fin J → Fin S → Fin M₁ → ιLR₁ → ℂ)
    (R_E₁ : Fin J → Fin S → Fin M₁ → Matrix ιLR₁ ιLT₁ ℂ)
    (cTE₁ : Fin J → Fin S → Fin M₁ → ιLT₁ → ℂ)
    (D_TE₁ : Fin J → Fin S → Fin M₁ → Matrix ιLT₁ (Fin N_T) ℂ)
    (sinrReq₁ noiseVar₁ : Fin K → ℝ) (ehCircuit₁ : Fin J → EhCircuit)
    (ehReq₁ : Fin J → ℝ) (pMax₁ : ℝ)
    (part₂ : Fin M₂ → Fin T)
    (cDI₂ : Fin K → ιLD₂ → ℂ) (D_DI₂ : Fin K → Matrix ιLD₂ (Fin N_T) ℂ)
    (cRI₂ : Fin K → Fin S → Fin M₂ → ιLR₂ → ℂ)
    (R_I₂ : Fin K → Fin S → Fin M₂ → Matrix ιLR₂ ιLT₂ ℂ)
    (cTI₂ : Fin K → Fin S → Fin M₂ → ιLT₂ → ℂ)
    (D_TI₂ : Fin K → Fin S → Fin M₂ → Matrix ιLT₂ (Fin N_T) ℂ)
    (cDE₂ : Fin J → ιLD₂ → ℂ) (D_DE₂ : Fin J → Matrix ιLD₂ (Fin N_T) ℂ)
    (cRE₂ : Fin J → Fin S → Fin M₂ → ιLR₂ → ℂ)
    (R_E₂ : Fin J → Fin S → Fin M₂ → Matrix ιLR₂ ιLT₂ ℂ)
    (cTE₂ : Fin J → Fin S → Fin M₂ → ιLT₂ → ℂ)
    (D_TE₂ : Fin J → Fin S → Fin M₂ → Matrix ιLT₂ (Fin N_T) ℂ)
    (sinrReq₂ noiseVar₂ : Fin K → ℝ) (ehCircuit₂ : Fin J → EhCircuit)
    (ehReq₂ : Fin J → ℝ) (pMax₂ : ℝ) :
    let P₁ := physicsTileSwiptProblem part₁ cDI₁ D_DI₁ cRI₁ R_I₁ cTI₁ D_TI₁ cDE₁ D_DE₁ cRE₁
      R_E₁ cTE₁ D_TE₁ sinrReq₁ noiseVar₁ ehCircuit₁ ehReq₁ pMax₁
    let P₂ := physicsTileSwiptProblem part₂ cDI₂ D_DI₂ cRI₂ R_I₂ cTI₂ D_TI₂ cDE₂ D_DE₂ cRE₂
      R_E₂ cTE₂ D_TE₂ sinrReq₂ noiseVar₂ ehCircuit₂ ehReq₂ pMax₂
    let e := liftedAllocationEquivReal N_T K S T
    (∀ k b, ∑ s : Fin S, b s none = 1 →
      effectiveChannel (P₁.hI k) b = physicsDirectChannel (cDI₁ k) (D_DI₁ k) +
        ∑ m : Fin M₁, ∑ s : Fin S, (b s (some (part₁ m)) : ℂ) •
          physicsReflectedChannel (cRI₁ k s m) (R_I₁ k s m) (cTI₁ k s m) (D_TI₁ k s m)) ∧
    (∀ j b, ∑ s : Fin S, b s none = 1 →
      effectiveChannel (P₁.hE j) b = physicsDirectChannel (cDE₁ j) (D_DE₁ j) +
        ∑ m : Fin M₁, ∑ s : Fin S, (b s (some (part₁ m)) : ℂ) •
          physicsReflectedChannel (cRE₁ j s m) (R_E₁ j s m) (cTE₁ j s m) (D_TE₁ j s m)) ∧
    (∀ k b, ∑ s : Fin S, b s none = 1 →
      effectiveChannel (P₂.hI k) b = physicsDirectChannel (cDI₂ k) (D_DI₂ k) +
        ∑ m : Fin M₂, ∑ s : Fin S, (b s (some (part₂ m)) : ℂ) •
          physicsReflectedChannel (cRI₂ k s m) (R_I₂ k s m) (cTI₂ k s m) (D_TI₂ k s m)) ∧
    (∀ j b, ∑ s : Fin S, b s none = 1 →
      effectiveChannel (P₂.hE j) b = physicsDirectChannel (cDE₂ j) (D_DE₂ j) +
        ∑ m : Fin M₂, ∑ s : Fin S, (b s (some (part₂ m)) : ℂ) •
          physicsReflectedChannel (cRE₂ j s m) (R_E₂ j s m) (cTE₂ j s m) (D_TE₂ j s m)) ∧
    (∀ χ bPrev xStar,
      (IsMinOn (scaSurrogateObj χ bPrev) {y | Prob3RelaxedFeasible P₁ y} xStar ↔
        IsMinOn (scaSurrogateObj χ bPrev ∘ e.symm)
          (e '' {y | Prob3RelaxedFeasible P₁ y}) (e xStar)) ∧
      (IsMinOn (scaSurrogateObj χ bPrev) {y | Prob3RelaxedFeasible P₂ y} xStar ↔
        IsMinOn (scaSurrogateObj χ bPrev ∘ e.symm)
          (e '' {y | Prob3RelaxedFeasible P₂ y}) (e xStar))) ∧
    prob6LmiMatrixCount K S T =
      Fintype.card ((Unit ⊕ Fin K) × Fin S × Option (Fin T) × Fin S × Option (Fin T)) ∧
    (2 ≤ S → T < M₁ → S ^ T < S ^ M₁) ∧
    (ipmWorkBound (prob6LmiMatrixCount K S T) N_T + 1 ≤ M₁ →
      ipmWorkBound (prob6LmiMatrixCount K S T) N_T < M₁ ^ 3) := by
  intro P₁ P₂ e
  refine ⟨fun k b hb0 ↦ ?_, fun j b hb0 ↦ ?_, fun k b hb0 ↦ ?_, fun j b hb0 ↦ ?_,
    fun χ bPrev xStar ↦ ⟨?_, ?_⟩, ?_, fun hS hTM ↦ ?_, fun hM₁ ↦ ?_⟩
  · exact tileAggregatedChannel_effective_eq part₁ _ _ hb0
  · exact tileAggregatedChannel_effective_eq part₁ _ _ hb0
  · exact tileAggregatedChannel_effective_eq part₂ _ _ hb0
  · exact tileAggregatedChannel_effective_eq part₂ _ _ hb0
  · exact ⟨fun h z ⟨y, hy, hEq⟩ ↦ hEq ▸ by simpa using h hy,
      fun h y hy ↦ by simpa using h ⟨y, hy, rfl⟩⟩
  · exact ⟨fun h z ⟨y, hy, hEq⟩ ↦ hEq ▸ by simpa using h hy,
      fun h y hy ↦ by simpa using h ⟨y, hy, rfl⟩⟩
  · simpa only [Fintype.card_fin] using prob6LmiMatrixCount_eq_card (Fin K) (Fin S) (Fin T)
  · exact Nat.pow_lt_pow_right (by omega) hTM
  · exact (remark2_lt_elementwise_cubic K S T N_T M₁ hM₁).1

/-! ## Section IV-C.5: Upgraded Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate 2-antenna, 2-IR, 2-ER, 2-mode, 2-tile intended-domain witness with genuinely
tile-varying `extChannel` realizations, distinct IR and ER effective channels (`hE ≠ hI`),
jointly satisfying `WellPosed`, `Prob1Feasible`, `Prob1BoxFeasible`, `Prob2Feasible`,
`Prob3Feasible`, `Prob3RelaxedFeasible`, and `FixedBinarySDRFeasible`, with positive objectives
scaled by `(T + 1)^2 = 9`. -/
theorem swipt_intended_domain_witness :
    ∃ (P : SwiptProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) (V : Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 2 → Option (Fin 2) → ℝ) (x : LiftedAllocation (Fin 2) (Fin 2) (Fin 2) (Fin 2)),
      P.WellPosed ∧
      P.hI 0 0 none ≠ P.hI 0 0 (some 0) ∧ P.hI 0 0 (some 0) ≠ P.hI 0 0 (some 1) ∧
      effectiveChannel (P.hI 0) b ≠ effectiveChannel (P.hI 1) b ∧
      inner ℂ (effectiveChannel (P.hI 0) b) (effectiveChannel (P.hI 1) b) = 0 ∧
      effectiveChannel (P.hE 0) b ≠ effectiveChannel (P.hI 0) b ∧
      effectiveChannel (P.hE 0) b ≠ 0 ∧ effectiveChannel (P.hE 1) b ≠ 0 ∧
      w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ V ≠ 0 ∧
      Prob1Feasible P w V b ∧ Prob1BoxFeasible P w V b ∧
      Prob2Feasible P x ∧ Prob3Feasible P x ∧ Prob3RelaxedFeasible P x ∧
      FixedBinarySDRFeasible P b (fun k ↦ outerProd (w k)) V ∧
      0 < prob1Obj w V ∧ prob2Obj x = 9 * prob1Obj w V := by
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let basis : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k = 0 then e0 else e1
  let eh : EhCircuit := ⟨20, 1, 2⟩
  let P : SwiptProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    { hI := fun k ↦ extChannel (basis k) fun s t ↦
        (if s = 0 then (if t = 0 then (2 : ℂ) else (1 : ℂ)) else (1 / 2 : ℂ)) • basis k
      hE := fun _ ↦ extChannel (e0 + e1) fun s _ ↦
        (if s = 0 then (1 : ℂ) else (1 / 2 : ℂ)) • (e0 + e1)
      sinrReq := fun _ ↦ 2, noiseVar := fun _ ↦ 1
      ehCircuit := fun _ ↦ eh, ehReq := fun _ ↦ 1, pMax := 10 }
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ (2 : ℂ) • basis k
  let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  let b : Fin 2 → Option (Fin 2) → ℝ := fun s _ ↦ if s = 0 then 1 else 0
  let x := liftPolicy w V b
  have he0_apply : e0.ofLp = ![1, 0] := rfl
  have he1_apply : e1.ofLp = ![0, 1] := rfl
  have he0_ne0 : e0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [he0_apply] at h0
  have he1_ne0 : e1 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1; simp [he1_apply] at h1
  have he0_ne_e1 : e0 ≠ e1 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [he0_apply, he1_apply] at h0
  have hInnerBasis : ∀ k r : Fin 2, inner ℂ (basis k) (basis r) = if k = r then 1 else 0 :=
    fun k r ↦ by
      fin_cases k <;> fin_cases r <;> simp only [basis, Fin.isValue, ↓reduceIte] <;>
        rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
        simp [he0_apply, he1_apply, dotProduct, Fin.sum_univ_two]
  have heffI : ∀ k, effectiveChannel (P.hI k) b = (4 : ℂ) • basis k := fun k ↦ by
    rw [effectiveChannel_def, Fin.sum_univ_two]
    simp only [b, P, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, Fintype.sum_option,
      Fin.sum_univ_two, extChannel_none, extChannel_some]
    module
  have heffE : ∀ j, effectiveChannel (P.hE j) b = (3 : ℂ) • (e0 + e1) := fun j ↦ by
    rw [effectiveChannel_def, Fin.sum_univ_two]
    simp only [b, P, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, Fintype.sum_option,
      Fin.sum_univ_two, extChannel_none, extChannel_some]
    module
  have hWell : P.WellPosed := (SwiptProblem.wellPosed_iff P).mpr
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, by norm_num⟩
  have hThresh : Real.exp (-eh.sensitivity * 90) ≤ eh.thresholdConst 1 := by
    have hΞle : eh.zeroOffset ≤ 1 / 4 := by
      rw [EhCircuit.zeroOffset_def]; dsimp only [eh]
      rw [one_div_le (by positivity) (by norm_num)]; linarith [Real.add_one_le_exp (2 : ℝ)]
    have hy_pos : 0 < 1 * (1 - eh.zeroOffset) + eh.maxPower * eh.zeroOffset := by
      have := eh.zeroOffset_pos; have := eh.zeroOffset_lt_one; dsimp only [eh]; nlinarith
    have hsub : 1 ≤ eh.maxPower /
        (1 * (1 - eh.zeroOffset) + eh.maxPower * eh.zeroOffset) - 1 := by
      have := eh.zeroOffset_pos; dsimp only [eh] at *
      have hdiv : (2 : ℝ) ≤ eh.maxPower /
          (1 * (1 - eh.zeroOffset) + eh.maxPower * eh.zeroOffset) :=
        (le_div_iff₀ hy_pos).mpr (by nlinarith)
      linarith
    have hCge : Real.exp (-2) ≤ eh.thresholdConst 1 := by
      rw [EhCircuit.thresholdConst_def,
        show -eh.sensitivity * eh.shift = -2 by dsimp only [eh]; norm_num]
      simpa using mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg (-2))
    calc Real.exp (-eh.sensitivity * 90) = Real.exp (-90) := by dsimp only [eh]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ eh.thresholdConst 1 := hCge
  have hqDiag : ∀ k : Fin 2, quadForm (basis k) (basis k) V = 1 := fun k ↦ by
    fin_cases k <;>
      simp [quadForm_def, basis, V, he0_apply, he1_apply, dotProduct, Fin.sum_univ_two]
  have hqSelfI : ∀ k : Fin 2, quadForm (effectiveChannel (P.hI k) b)
      (effectiveChannel (P.hI k) b) V = 16 := fun k ↦ by
    rw [heffI k, quadForm_def, WithLp.ofLp_smul, star_smul, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← quadForm_def, hqDiag k]; norm_num
  have hqSelfE : ∀ j : Fin 2, quadForm (effectiveChannel (P.hE j) b)
      (effectiveChannel (P.hE j) b) V = 18 := fun j ↦ by
    rw [heffE j, quadForm_def, WithLp.ofLp_smul, star_smul, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h01 : star (e0 + e1).ofLp ⬝ᵥ V.mulVec (e0 + e1).ofLp = 2 := by
      simp [V, he0_apply, he1_apply, dotProduct, Fin.sum_univ_two]; norm_num
    rw [h01]; norm_num
  have hInnerSelfI : ∀ k, inner ℂ (effectiveChannel (P.hI k) b) (w k) = 8 := fun k ↦ by
    rw [heffI k]; dsimp only [w]
    rw [inner_smul_left, inner_smul_right, hInnerBasis k k,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num [map_ofNat]
  have hInnerCrossI : ∀ k r, r ≠ k → inner ℂ (effectiveChannel (P.hI k) b) (w r) = 0 :=
    fun k r hr ↦ by
      rw [heffI k]; dsimp only [w]
      rw [inner_smul_left, inner_smul_right, hInnerBasis k r,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr]; simp
  have hInnerE : ∀ j k, inner ℂ (effectiveChannel (P.hE j) b) (w k) = 6 := fun j k ↦ by
    rw [heffE j]; dsimp only [w]
    rw [inner_smul_left, inner_smul_right, inner_add_left]
    have hb0 : e0 = basis 0 := rfl
    have hb1 : e1 = basis 1 := rfl
    rw [hb0, hb1, hInnerBasis 0 k, hInnerBasis 1 k]
    fin_cases k <;> norm_num [map_ofNat]
  have hSos : ∀ t, Optimization.IsSos1 (fun s ↦ b s t) := fun _ ↦ Optimization.isSos1_single 0
  have hProb1 : Prob1Feasible P w V b := (prob1Feasible_iff P w V b).mpr
    ⟨fun k ↦ by
      rw [irSinr_def, hInnerSelfI k, hqSelfI k]
      have hsum0 : ∑ r ∈ Finset.univ.erase k,
          ‖inner ℂ (effectiveChannel (P.hI k) b) (w r)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [hInnerCrossI k r (Finset.ne_of_mem_erase hr)]; simp
      rw [hsum0]; dsimp only [P]; norm_num,
     fun j ↦ by
      have hEr : erReceivedPower P w V b j = 90 := by
        rw [erReceivedPower_def, hqSelfE j, Fin.sum_univ_two, hInnerE j 0, hInnerE j 1]
        norm_num
      exact hEr ▸ (eh.harvestedPower_ge_iff_exp_le
        (by norm_num) (by norm_num) (by norm_num) 90).mpr hThresh,
     Matrix.PosSemidef.one, hSos⟩
  have hNormW : ∀ k : Fin 2, ‖w k‖ ^ 2 = 4 := fun k ↦ by
    rw [← trace_outerProd_re, outerProd_def]
    fin_cases k <;> simp [w, basis, he0_apply, he1_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two] <;> norm_num
  have hObj1 : prob1Obj w V = 10 := by
    rw [prob1Obj_def, Fin.sum_univ_two, hNormW 0, hNormW 1]
    have hVtr : (V.trace).re = 2 := by simp [V, Matrix.trace_one, Fintype.card_fin]
    linarith
  have hBox := prob1BoxFeasible_of_prob1Obj_le hProb1 (by dsimp only [P]; linarith)
  have hBox' := (prob1BoxFeasible_iff P w V b).mp hBox
  obtain ⟨hProb2, hObj2⟩ := prob1_to_prob2 hWell hProb1 hBox'.2.1 hBox'.2.2
  have hProb3 : Prob3Feasible P x := ((prob2Feasible_iff P x).mp hProb2).1
  have hProb3Rel : Prob3RelaxedFeasible P x := ((prob3Feasible_iff P x).mp hProb3).1
  have hSDR : FixedBinarySDRFeasible P b (fun k ↦ outerProd (w k)) V :=
    (fixedBinarySDRFeasible_iff P b _ V).mpr
      ⟨hSos, fun k ↦ posSemidef_outerProd (w k), Matrix.PosSemidef.one,
       fun k ↦ by
        simp only [quadForm_outerProd_re, hInnerSelfI k, hqSelfI k]
        have hsum0 : ∑ r ∈ Finset.univ.erase k,
            ‖inner ℂ (effectiveChannel (P.hI k) b) (w r)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by rw [hInnerCrossI k r (Finset.ne_of_mem_erase hr)]; simp
        rw [hsum0]; dsimp only [P]; norm_num,
       fun j ↦ by
        simp only [quadForm_outerProd_re, hInnerE j, hqSelfE j, Fin.sum_univ_two]
        have hTh : Real.exp (-(eh.sensitivity * 90)) ≤ eh.thresholdConst 1 := by
          simpa only [neg_mul] using hThresh
        simpa [P] using (by norm_num : (6 : ℝ) ^ 2 + (6 : ℝ) ^ 2 + 18 = 90) ▸ hTh⟩
  have hw0 : w 0 ≠ 0 := fun h ↦ he0_ne0 (by simpa [w, basis] using congr_arg ((1 / 2 : ℂ) • ·) h)
  have hw1 : w 1 ≠ 0 := fun h ↦ he1_ne0 (by simpa [w, basis] using congr_arg ((1 / 2 : ℂ) • ·) h)
  have hTile01 : P.hI 0 0 none ≠ P.hI 0 0 (some 0) := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [P, basis, he0_apply] at h1
  have hTile12 : P.hI 0 0 (some 0) ≠ P.hI 0 0 (some 1) := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [P, basis, he0_apply] at h1
  have hEI : effectiveChannel (P.hE 0) b ≠ effectiveChannel (P.hI 0) b := fun h ↦ by
    rw [heffE 0, heffI 0] at h
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [basis, he0_apply, he1_apply] at h1
  have hE0ne : effectiveChannel (P.hE 0) b ≠ 0 := fun h ↦ by
    rw [heffE 0] at h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [he0_apply, he1_apply] at h0
  have hE1ne : effectiveChannel (P.hE 1) b ≠ 0 := fun h ↦ by
    rw [heffE 1] at h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [he0_apply, he1_apply] at h0
  refine ⟨P, w, V, b, x, hWell, hTile01, hTile12, ?_, ?_, hEI, hE0ne, hE1ne, hw0, hw1,
    one_ne_zero, hProb1, hBox, hProb2, hProb3, hProb3Rel, hSDR, by linarith, ?_⟩
  · rw [heffI 0, heffI 1]
    exact fun h ↦ he0_ne_e1 (by simpa [basis] using congr_arg ((1 / 4 : ℂ) • ·) h)
  · rw [heffI 0, heffI 1, inner_smul_left, inner_smul_right, hInnerBasis 0 1]; simp
  · rw [hObj2]; norm_num [Fintype.card_fin]

end Papers.arxiv_2104_03346
