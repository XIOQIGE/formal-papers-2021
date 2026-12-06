module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.PhaseSpaceRegions
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reactivity, Delay Times, and Dynamical Concertedness

Reactivity, entry times `t_I` and `t_P`, delay time `Δτ`, concerted/sequential classifications,
ensemble concerted fractions, topological well-definedness, and benchmark witnesses under standard
Lean axioms.

## Main declarations

- `delayCutoffBenchmark`, `integrationHorizonBenchmark`, `IsReactiveTrajectory`,
  `firstProductTime`, `firstIntermediateTime`, `IsPureConcerted`, `delayTime`,
  `IsDynamicallyConcerted`, `IsDynamicallySequential`.
- `firstProductTime_pos_of_continuous`, `inProductRegion_firstProductTime_of_continuous`,
  `firstIntermediateTime_pos_of_continuous`,
  `inIntermediateRegion_firstIntermediateTime_of_continuous`,
  `delayTime_eq_sub_of_continuous_not_isPureConcerted`,
  `delayTime_pos_of_continuous_not_isPureConcerted`.
- `concertedFraction`, `pureConcertedFraction`, `IsReactiveTrajectory.concertedFraction_pos`,
  `pureConcertedWitness`, `dynConcertedWitness`, `dynSequentialWitness`,
  `benchmark_concertedFraction_witness` (explicit piecewise-linear continuous kinematic curves,
  not Hamiltonian integral curves of `vectorField3D`).

## Source correspondence

- `manuscript.tex`, Section 3.1 (`subsect:compdetails`), Section 3.2 (`subsect:fconc`),
  Section 3.3 (`subsect:delaytime`), and Fig. `fig:fraction_conc`.
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-! ### Benchmark Timing Constants -/

/-- Conservative benchmark delay-time cutoff `Δτ_c = 5` (Section 3.3). -/
def delayCutoffBenchmark : ℝ := 5

theorem delayCutoffBenchmark_def : delayCutoffBenchmark = 5 := by unfold delayCutoffBenchmark; rfl

@[simp]
theorem delayCutoffBenchmark_eq : delayCutoffBenchmark = 5 := by unfold delayCutoffBenchmark; rfl

/-- Benchmark forward and backward trajectory integration horizon `t_f = 300` (Section 3.1). -/
def integrationHorizonBenchmark : ℝ := 300

theorem integrationHorizonBenchmark_def : integrationHorizonBenchmark = 300 := by
  unfold integrationHorizonBenchmark; rfl

@[simp]
theorem integrationHorizonBenchmark_eq : integrationHorizonBenchmark = 300 := by
  unfold integrationHorizonBenchmark; rfl

/-! ### Reactivity, Entry Times, Delay Time, and Dynamical Concertedness -/

/-- A trajectory `γ : ℝ → PhasePoint` integrated up to `t_f` is reactive if it enters `P` at some
`t ∈ (0, t_f]` and enters `R` at some `t ∈ [-t_f, 0)`. -/
def IsReactiveTrajectory (p : DptParameters) (tf : ℝ) (γ : ℝ → PhasePoint) : Prop :=
  (∃ t ∈ Set.Ioc 0 tf, InProductRegion p (γ t)) ∧
    (∃ t ∈ Set.Ico (-tf) 0, InReactantRegion p (γ t))

@[simp]
theorem isReactiveTrajectory_iff (p : DptParameters) (tf : ℝ) (γ : ℝ → PhasePoint) :
    IsReactiveTrajectory p tf γ ↔
      (∃ t ∈ Set.Ioc 0 tf, InProductRegion p (γ t)) ∧
        (∃ t ∈ Set.Ico (-tf) 0, InReactantRegion p (γ t)) := by
  cases p; unfold IsReactiveTrajectory; exact Iff.rfl

/-- First forward entry time `t_P = inf { t > 0 | γ(t) ∈ P }` into the product region. -/
def firstProductTime (p : DptParameters) (γ : ℝ → PhasePoint) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ InProductRegion p (γ t) }

theorem firstProductTime_def (p : DptParameters) (γ : ℝ → PhasePoint) :
    firstProductTime p γ = sInf { t : ℝ | 0 < t ∧ InProductRegion p (γ t) } := by
  cases p; unfold firstProductTime; rfl

/-- First forward entry time `t_I = inf { t > 0 | γ(t) ∈ I_1 ∪ I_2 }` into either intermediate
region. -/
def firstIntermediateTime (p : DptParameters) (γ : ℝ → PhasePoint) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ InIntermediateRegion p (γ t) }

theorem firstIntermediateTime_def (p : DptParameters) (γ : ℝ → PhasePoint) :
    firstIntermediateTime p γ = sInf { t : ℝ | 0 < t ∧ InIntermediateRegion p (γ t) } := by
  cases p; unfold firstIntermediateTime; rfl

/-- `firstProductTime` is always nonnegative. -/
theorem firstProductTime_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) :
    0 ≤ firstProductTime p γ :=
  (firstProductTime_def p γ).symm ▸ Real.sInf_nonneg fun _ ht ↦ le_of_lt ht.1

/-- `firstIntermediateTime` is always nonnegative. -/
theorem firstIntermediateTime_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) :
    0 ≤ firstIntermediateTime p γ :=
  (firstIntermediateTime_def p γ).symm ▸ Real.sInf_nonneg fun _ ht ↦ le_of_lt ht.1

/-- Any positive product-region entry time upper-bounds `firstProductTime`. -/
theorem firstProductTime_le {p : DptParameters} {γ : ℝ → PhasePoint} {t : ℝ}
    (ht : 0 < t) (hP : InProductRegion p (γ t)) : firstProductTime p γ ≤ t :=
  (firstProductTime_def p γ).symm ▸ csInf_le ⟨0, fun _ hs ↦ le_of_lt hs.1⟩ ⟨ht, hP⟩

/-- Any positive intermediate-region entry time upper-bounds `firstIntermediateTime`. -/
theorem firstIntermediateTime_le {p : DptParameters} {γ : ℝ → PhasePoint} {t : ℝ}
    (ht : 0 < t) (hI : InIntermediateRegion p (γ t)) : firstIntermediateTime p γ ≤ t :=
  (firstIntermediateTime_def p γ).symm ▸ csInf_le ⟨0, fun _ hs ↦ le_of_lt hs.1⟩ ⟨ht, hI⟩

/-- For a reactive trajectory up to horizon `t_f`, `firstProductTime p γ ≤ t_f`. -/
theorem IsReactiveTrajectory.firstProductTime_le_tf {p : DptParameters} {tf : ℝ}
    {γ : ℝ → PhasePoint} (hr : IsReactiveTrajectory p tf γ) : firstProductTime p γ ≤ tf := by
  rcases hr with ⟨⟨t, ht, hP⟩, _⟩; exact le_trans (firstProductTime_le ht.1 hP) ht.2

/-- A trajectory is pure concerted if it reaches `P` at some `t_P > 0` without visiting
`I_1 ∪ I_2` during `(0, t_P]`. -/
def IsPureConcerted (p : DptParameters) (γ : ℝ → PhasePoint) : Prop :=
  ∃ tP > 0, InProductRegion p (γ tP) ∧ ∀ t ∈ Set.Ioc 0 tP, ¬ InIntermediateRegion p (γ t)

@[simp]
theorem isPureConcerted_iff (p : DptParameters) (γ : ℝ → PhasePoint) :
    IsPureConcerted p γ ↔
      ∃ tP > 0, InProductRegion p (γ tP) ∧
        ∀ t ∈ Set.Ioc 0 tP, ¬ InIntermediateRegion p (γ t) := by
  cases p; unfold IsPureConcerted; exact Iff.rfl

/-- If a pure concerted trajectory visits an intermediate region at some positive time, then
`t_P ≤ t_I`. -/
theorem IsPureConcerted.firstProductTime_le_firstIntermediateTime {p : DptParameters}
    {γ : ℝ → PhasePoint} (hc : IsPureConcerted p γ)
    (hI_nonempty : ∃ tI > 0, InIntermediateRegion p (γ tI)) :
    firstProductTime p γ ≤ firstIntermediateTime p γ := by
  rcases hc with ⟨tP, htP, hP, hnoI⟩
  have htP_le_tI : tP ≤ firstIntermediateTime p γ := by
    rw [firstIntermediateTime_def]
    refine le_csInf hI_nonempty fun t ht ↦ ?_
    by_contra hlt; push Not at hlt; exact hnoI t ⟨ht.1, le_of_lt hlt⟩ ht.2
  exact le_trans (firstProductTime_le htP hP) htP_le_tI

/-- Delay time `Δτ`: `0` for pure concerted pathways, and `max 0 (t_P - t_I)` otherwise. -/
def delayTime (p : DptParameters) (γ : ℝ → PhasePoint) : ℝ :=
  @ite ℝ (IsPureConcerted p γ) (Classical.propDecidable _) 0
    (max 0 (firstProductTime p γ - firstIntermediateTime p γ))

theorem delayTime_def (p : DptParameters) (γ : ℝ → PhasePoint) [Decidable (IsPureConcerted p γ)] :
    delayTime p γ =
      if IsPureConcerted p γ then 0
      else max 0 (firstProductTime p γ - firstIntermediateTime p γ) := by
  change @ite ℝ (IsPureConcerted p γ) (Classical.propDecidable _) 0
      (max 0 (firstProductTime p γ - firstIntermediateTime p γ)) = _
  split_ifs <;> simp

/-- The delay time `Δτ` is always nonnegative. -/
theorem delayTime_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) : 0 ≤ delayTime p γ := by
  cases p; unfold delayTime; split_ifs; exacts [le_rfl, le_max_left 0 _]

/-- A pure concerted trajectory has zero delay time (`Δτ = 0`). -/
theorem IsPureConcerted.delayTime_eq_zero {p : DptParameters} {γ : ℝ → PhasePoint}
    (hc : IsPureConcerted p γ) : delayTime p γ = 0 := by
  unfold delayTime; split_ifs; rfl

/-- For a trajectory that is not pure concerted, `Δτ = max 0 (t_P - t_I)`. -/
theorem delayTime_eq_max_of_not_isPureConcerted {p : DptParameters} {γ : ℝ → PhasePoint}
    (hnc : ¬ IsPureConcerted p γ) :
    delayTime p γ = max 0 (firstProductTime p γ - firstIntermediateTime p γ) := by
  unfold delayTime; split_ifs; rfl

/-- When a non-pure-concerted trajectory has `t_I ≤ t_P`, its delay time is `Δτ = t_P - t_I`. -/
theorem delayTime_eq_sub_of_firstIntermediateTime_le {p : DptParameters} {γ : ℝ → PhasePoint}
    (hnc : ¬ IsPureConcerted p γ) (hle : firstIntermediateTime p γ ≤ firstProductTime p γ) :
    delayTime p γ = firstProductTime p γ - firstIntermediateTime p γ := by
  rw [delayTime_eq_max_of_not_isPureConcerted hnc, max_eq_right (sub_nonneg.mpr hle)]

/-- A trajectory is dynamically concerted at cutoff `Δτ_c` when `Δτ ≤ Δτ_c`. -/
def IsDynamicallyConcerted (p : DptParameters) (τc : ℝ) (γ : ℝ → PhasePoint) : Prop :=
  delayTime p γ ≤ τc

@[simp]
theorem isDynamicallyConcerted_iff (p : DptParameters) (τc : ℝ) (γ : ℝ → PhasePoint) :
    IsDynamicallyConcerted p τc γ ↔ delayTime p γ ≤ τc := by
  cases p; unfold IsDynamicallyConcerted; exact Iff.rfl

/-- A trajectory is dynamically sequential at cutoff `Δτ_c` when `Δτ_c < Δτ`. -/
def IsDynamicallySequential (p : DptParameters) (τc : ℝ) (γ : ℝ → PhasePoint) : Prop :=
  τc < delayTime p γ

@[simp]
theorem isDynamicallySequential_iff (p : DptParameters) (τc : ℝ) (γ : ℝ → PhasePoint) :
    IsDynamicallySequential p τc γ ↔ τc < delayTime p γ := by
  cases p; unfold IsDynamicallySequential; exact Iff.rfl

/-- Every pure concerted trajectory is dynamically concerted for any cutoff `τ_c ≥ 0`. -/
theorem IsPureConcerted.isDynamicallyConcerted {p : DptParameters} {τc : ℝ} {γ : ℝ → PhasePoint}
    (hc : IsPureConcerted p γ) (hτ : 0 ≤ τc) : IsDynamicallyConcerted p τc γ := by
  rw [isDynamicallyConcerted_iff, hc.delayTime_eq_zero]; exact hτ

/-- Dynamical concertedness is monotone in the cutoff `τ_c`. -/
theorem isDynamicallyConcerted_mono {p : DptParameters} {τ1 τ2 : ℝ} {γ : ℝ → PhasePoint}
    (hτ : τ1 ≤ τ2) (hc : IsDynamicallyConcerted p τ1 γ) : IsDynamicallyConcerted p τ2 γ :=
  le_trans hc hτ

/-- Dynamical sequentiality is antitone in the cutoff `τ_c`. -/
theorem isDynamicallySequential_anti {p : DptParameters} {τ1 τ2 : ℝ} {γ : ℝ → PhasePoint}
    (hτ : τ1 ≤ τ2) (hs : IsDynamicallySequential p τ2 γ) : IsDynamicallySequential p τ1 γ :=
  lt_of_le_of_lt hτ hs

/-- Every trajectory is either dynamically concerted or dynamically sequential at cutoff `τ_c`. -/
theorem dynamically_concerted_or_sequential (p : DptParameters) (τc : ℝ) (γ : ℝ → PhasePoint) :
    IsDynamicallyConcerted p τc γ ∨ IsDynamicallySequential p τc γ := by
  rw [isDynamicallyConcerted_iff, isDynamicallySequential_iff]; exact le_or_gt (delayTime p γ) τc

/-- Dynamical sequentiality is the exact logical negation of dynamical concertedness. -/
theorem not_isDynamicallySequential_iff_isDynamicallyConcerted (p : DptParameters) (τc : ℝ)
    (γ : ℝ → PhasePoint) : ¬ IsDynamicallySequential p τc γ ↔ IsDynamicallyConcerted p τc γ := by
  rw [isDynamicallySequential_iff, isDynamicallyConcerted_iff, not_lt]

/-! ### Topological Well-Definedness of Entry Times and Delay Time -/

private theorem sInf_pos_mem_of_isClosed_nonneg {P : ℝ → Prop}
    (hclosed : IsClosed { t : ℝ | 0 ≤ t ∧ P t }) (h0 : ¬ P 0) (hex : ∃ t > 0, P t) :
    0 < sInf { t : ℝ | 0 < t ∧ P t } ∧ P (sInf { t : ℝ | 0 < t ∧ P t }) := by
  have hset : { t : ℝ | 0 < t ∧ P t } = { t : ℝ | 0 ≤ t ∧ P t } := by
    ext t
    refine ⟨fun ht ↦ ⟨le_of_lt ht.1, ht.2⟩, fun ht ↦ ⟨lt_of_le_of_ne ht.1 fun h ↦ ?_, ht.2⟩⟩
    rw [← h] at ht; exact h0 ht.2
  rcases hex with ⟨t, ht, hP⟩
  have hmem := hclosed.csInf_mem ⟨t, le_of_lt ht, hP⟩ ⟨0, fun _ hs ↦ hs.1⟩
  rw [← hset] at hmem; exact hmem

/-- Continuous trajectories from `saddleBox` reaching `P` satisfy `0 < firstProductTime p γ`. -/
theorem firstProductTime_pos_of_continuous {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxs : 0.40 < 0.9 * p.deltaXs) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InProductRegion p (γ t)) : 0 < firstProductTime p γ :=
  (firstProductTime_def p γ).symm ▸ (sInf_pos_mem_of_isClosed_nonneg
    (isClosed_nonneg_inProductRegion p hγ)
    (fun hP ↦ not_inSaddleRegion_of_inProductRegion hxs hP hS) hex).1

/-- Continuous trajectories from `saddleBox` reaching `P` lie in `P` at `firstProductTime p γ`. -/
theorem inProductRegion_firstProductTime_of_continuous {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxs : 0.40 < 0.9 * p.deltaXs) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InProductRegion p (γ t)) : InProductRegion p (γ (firstProductTime p γ)) :=
  (firstProductTime_def p γ).symm ▸ (sInf_pos_mem_of_isClosed_nonneg
    (isClosed_nonneg_inProductRegion p hγ)
    (fun hP ↦ not_inSaddleRegion_of_inProductRegion hxs hP hS) hex).2

/-- Continuous trajectories from `saddleBox` reaching `I_1 ∪ I_2` satisfy
`0 < firstIntermediateTime p γ`. -/
theorem firstIntermediateTime_pos_of_continuous {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxa : 0.15 < 0.67 * p.deltaXa) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InIntermediateRegion p (γ t)) : 0 < firstIntermediateTime p γ :=
  (firstIntermediateTime_def p γ).symm ▸ (sInf_pos_mem_of_isClosed_nonneg
    (isClosed_nonneg_inIntermediateRegion p hγ)
    (fun hI ↦ not_inSaddleRegion_of_inIntermediateRegion hxa hI hS) hex).1

/-- Continuous trajectories from `saddleBox` reaching `I_1 ∪ I_2` lie in `I_1 ∪ I_2` at
`firstIntermediateTime p γ`. -/
theorem inIntermediateRegion_firstIntermediateTime_of_continuous {p : DptParameters}
    {γ : ℝ → PhasePoint} (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxa : 0.15 < 0.67 * p.deltaXa) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InIntermediateRegion p (γ t)) :
    InIntermediateRegion p (γ (firstIntermediateTime p γ)) :=
  (firstIntermediateTime_def p γ).symm ▸ (sInf_pos_mem_of_isClosed_nonneg
    (isClosed_nonneg_inIntermediateRegion p hγ)
    (fun hI ↦ not_inSaddleRegion_of_inIntermediateRegion hxa hI hS) hex).2

/-- Continuous non-pure-concerted trajectories from `saddleBox` reaching `P` visit `I_1 ∪ I_2`
strictly inside `(0, firstProductTime p γ)`. -/
theorem exists_inIntermediateRegion_Ioo_firstProductTime {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) (hxs : 0.40 < 0.9 * p.deltaXs)
    (hS : InSaddleRegion (γ 0)) (hex : ∃ t > 0, InProductRegion p (γ t))
    (hnc : ¬ IsPureConcerted p γ) :
    ∃ tI ∈ Set.Ioo 0 (firstProductTime p γ), InIntermediateRegion p (γ tI) := by
  have htP_pos := firstProductTime_pos_of_continuous hγ hxs hS hex
  have hP_at := inProductRegion_firstProductTime_of_continuous hγ hxs hS hex
  by_contra hnone; push Not at hnone; apply hnc
  refine ⟨firstProductTime p γ, htP_pos, hP_at, fun t ht hI ↦ ?_⟩
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact hnone t ⟨ht.1, hlt⟩ hI
  · rw [heq] at hI; exact not_inIntermediateRegion_of_inProductRegion hxs hP_at hI

/-- Continuous non-pure-concerted trajectories from `saddleBox` under box separation reaching `P`
satisfy `0 < firstIntermediateTime p γ`. -/
theorem firstIntermediateTime_pos_of_not_isPureConcerted {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxs : 0.40 < 0.9 * p.deltaXs) (hxa : 0.15 < 0.67 * p.deltaXa) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InProductRegion p (γ t)) (hnc : ¬ IsPureConcerted p γ) :
    0 < firstIntermediateTime p γ :=
  let ⟨tI, htI, hI⟩ := exists_inIntermediateRegion_Ioo_firstProductTime hγ hxs hS hex hnc
  firstIntermediateTime_pos_of_continuous hγ hxa hS ⟨tI, htI.1, hI⟩

/-- Continuous non-pure-concerted trajectories from `saddleBox` reaching `P` satisfy
`t_I < t_P`. -/
theorem firstIntermediateTime_lt_firstProductTime_of_not_isPureConcerted {p : DptParameters}
    {γ : ℝ → PhasePoint} (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxs : 0.40 < 0.9 * p.deltaXs) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InProductRegion p (γ t)) (hnc : ¬ IsPureConcerted p γ) :
    firstIntermediateTime p γ < firstProductTime p γ :=
  let ⟨_, htI, hI⟩ := exists_inIntermediateRegion_Ioo_firstProductTime hγ hxs hS hex hnc
  lt_of_le_of_lt (firstIntermediateTime_le htI.1 hI) htI.2

/-- Continuous non-pure-concerted trajectories from `saddleBox` reaching `P` satisfy
`delayTime p γ = firstProductTime p γ - firstIntermediateTime p γ`. -/
theorem delayTime_eq_sub_of_continuous_not_isPureConcerted {p : DptParameters}
    {γ : ℝ → PhasePoint} (hγ : Continuous (fun t ↦ phasePointEquiv (γ t)))
    (hxs : 0.40 < 0.9 * p.deltaXs) (hS : InSaddleRegion (γ 0))
    (hex : ∃ t > 0, InProductRegion p (γ t)) (hnc : ¬ IsPureConcerted p γ) :
    delayTime p γ = firstProductTime p γ - firstIntermediateTime p γ :=
  delayTime_eq_sub_of_firstIntermediateTime_le hnc (le_of_lt
    (firstIntermediateTime_lt_firstProductTime_of_not_isPureConcerted hγ hxs hS hex hnc))

/-- Continuous non-pure-concerted trajectories from `saddleBox` reaching `P` satisfy
`0 < delayTime p γ`. -/
theorem delayTime_pos_of_continuous_not_isPureConcerted {p : DptParameters} {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) (hxs : 0.40 < 0.9 * p.deltaXs)
    (hS : InSaddleRegion (γ 0)) (hex : ∃ t > 0, InProductRegion p (γ t))
    (hnc : ¬ IsPureConcerted p γ) : 0 < delayTime p γ :=
  (delayTime_eq_sub_of_continuous_not_isPureConcerted hγ hxs hS hex hnc).symm ▸ sub_pos.mpr
    (firstIntermediateTime_lt_firstProductTime_of_not_isPureConcerted hγ hxs hS hex hnc)

/-! ### Ensemble Concerted Fractions -/

/-- Fraction `f_conc` of reactive trajectories in `ens` dynamically concerted at cutoff `τ_c`. -/
def concertedFraction (p : DptParameters) (τc tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint) : ℝ :=
  (((@Finset.filter ι
        (fun i ↦ IsReactiveTrajectory p tf (traj i) ∧ IsDynamicallyConcerted p τc (traj i))
        (Classical.decPred _) ens).card : ℕ) : ℝ) /
    (((@Finset.filter ι (fun i ↦ IsReactiveTrajectory p tf (traj i))
        (Classical.decPred _) ens).card : ℕ) : ℝ)

theorem concertedFraction_def (p : DptParameters) (τc tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint)
    [DecidablePred fun i ↦
      IsReactiveTrajectory p tf (traj i) ∧ IsDynamicallyConcerted p τc (traj i)]
    [DecidablePred fun i ↦ IsReactiveTrajectory p tf (traj i)] :
    concertedFraction p τc tf ens traj =
      (((ens.filter fun i ↦
            IsReactiveTrajectory p tf (traj i) ∧
              IsDynamicallyConcerted p τc (traj i)).card : ℕ) : ℝ) /
        (((ens.filter fun i ↦ IsReactiveTrajectory p tf (traj i)).card : ℕ) : ℝ) := by
  unfold concertedFraction
  rw [@Finset.filter_congr_decidable ι ens
      (fun i ↦ IsReactiveTrajectory p tf (traj i) ∧ IsDynamicallyConcerted p τc (traj i))
      (Classical.decPred _) _,
    @Finset.filter_congr_decidable ι ens
      (fun i ↦ IsReactiveTrajectory p tf (traj i)) (Classical.decPred _) _]

/-- Fraction of reactive trajectories in `ens` following a pure concerted pathway. -/
def pureConcertedFraction (p : DptParameters) (tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint) : ℝ :=
  (((@Finset.filter ι
        (fun i ↦ IsReactiveTrajectory p tf (traj i) ∧ IsPureConcerted p (traj i))
        (Classical.decPred _) ens).card : ℕ) : ℝ) /
    (((@Finset.filter ι (fun i ↦ IsReactiveTrajectory p tf (traj i))
        (Classical.decPred _) ens).card : ℕ) : ℝ)

theorem pureConcertedFraction_def (p : DptParameters) (tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint)
    [DecidablePred fun i ↦ IsReactiveTrajectory p tf (traj i) ∧ IsPureConcerted p (traj i)]
    [DecidablePred fun i ↦ IsReactiveTrajectory p tf (traj i)] :
    pureConcertedFraction p tf ens traj =
      (((ens.filter fun i ↦
            IsReactiveTrajectory p tf (traj i) ∧ IsPureConcerted p (traj i)).card : ℕ) : ℝ) /
        (((ens.filter fun i ↦ IsReactiveTrajectory p tf (traj i)).card : ℕ) : ℝ) := by
  unfold pureConcertedFraction
  rw [@Finset.filter_congr_decidable ι ens
      (fun i ↦ IsReactiveTrajectory p tf (traj i) ∧ IsPureConcerted p (traj i))
      (Classical.decPred _) _,
    @Finset.filter_congr_decidable ι ens
      (fun i ↦ IsReactiveTrajectory p tf (traj i)) (Classical.decPred _) _]

/-- When there are no reactive trajectories (`N_reac = 0`), `concertedFraction` equals `0`. -/
theorem concertedFraction_eq_zero_of_no_reactive (p : DptParameters) (τc tf : ℝ) {ι : Type*}
    (ens : Finset ι) (traj : ι → ℝ → PhasePoint)
    [DecidablePred fun i ↦ IsReactiveTrajectory p tf (traj i)]
    (h0 : (ens.filter fun i ↦ IsReactiveTrajectory p tf (traj i)).card = 0) :
    concertedFraction p τc tf ens traj = 0 := by
  classical
  rw [concertedFraction_def p τc tf ens traj, @Finset.filter_congr_decidable ι ens _ _ _, h0,
    Nat.cast_zero, div_zero]

/-- The dynamically concerted fraction is always nonnegative. -/
theorem concertedFraction_nonneg (p : DptParameters) (τc tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint) : 0 ≤ concertedFraction p τc tf ens traj := by
  classical
  rw [concertedFraction_def p τc tf ens traj]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The dynamically concerted fraction never exceeds `1`. -/
theorem concertedFraction_le_one (p : DptParameters) (τc tf : ℝ) {ι : Type*} (ens : Finset ι)
    (traj : ι → ℝ → PhasePoint) : concertedFraction p τc tf ens traj ≤ 1 := by
  classical
  rw [concertedFraction_def]
  refine div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩

/-- The dynamically concerted fraction is monotone nondecreasing in the cutoff `τ_c`. -/
theorem concertedFraction_mono (p : DptParameters) {τ1 τ2 : ℝ} (hτ : τ1 ≤ τ2) (tf : ℝ)
    {ι : Type*} (ens : Finset ι) (traj : ι → ℝ → PhasePoint) :
    concertedFraction p τ1 tf ens traj ≤ concertedFraction p τ2 tf ens traj := by
  classical
  rw [concertedFraction_def, concertedFraction_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, isDynamicallyConcerted_mono hτ hi.2.2⟩

/-- If no trajectory in `ens` is reactive, `concertedFraction` is `0`. -/
theorem concertedFraction_eq_zero_of_forall_not_reactive (p : DptParameters) (τc tf : ℝ)
    {ι : Type*} (ens : Finset ι) (traj : ι → ℝ → PhasePoint)
    (hnone : ∀ i ∈ ens, ¬ IsReactiveTrajectory p tf (traj i)) :
    concertedFraction p τc tf ens traj = 0 := by
  classical
  refine concertedFraction_eq_zero_of_no_reactive p τc tf ens traj ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hnone

/-- For any nonnegative cutoff `τ_c ≥ 0`, `pureConcertedFraction ≤ concertedFraction`. -/
theorem pureConcertedFraction_le_concertedFraction (p : DptParameters) {τc : ℝ} (hτ : 0 ≤ τc)
    (tf : ℝ) {ι : Type*} (ens : Finset ι) (traj : ι → ℝ → PhasePoint) :
    pureConcertedFraction p tf ens traj ≤ concertedFraction p τc tf ens traj := by
  classical
  rw [pureConcertedFraction_def, concertedFraction_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hi.2.2.isDynamicallyConcerted hτ⟩

/-- If at least one trajectory in `ens` is reactive up to `t_f` and dynamically concerted at
cutoff `τ_c`, then `0 < concertedFraction p τc tf ens traj`. -/
theorem IsReactiveTrajectory.concertedFraction_pos (p : DptParameters) (τc tf : ℝ) {ι : Type*}
    (ens : Finset ι) (traj : ι → ℝ → PhasePoint)
    (hex : ∃ i ∈ ens, IsReactiveTrajectory p tf (traj i) ∧ IsDynamicallyConcerted p τc (traj i)) :
    0 < concertedFraction p τc tf ens traj := by
  classical
  rcases hex with ⟨i, hi, hr, hc⟩; rw [concertedFraction_def]
  exact div_pos
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hr, hc⟩⟩))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩⟩))

/-! ### Benchmark Non-Vacuity Trajectory Witnesses -/

private theorem benchmark_boxSeparation_xs : 0.40 < 0.9 * benchmarkParameters.deltaXs :=
  (boxSeparation_of_isAdmissible benchmarkParameters_isAdmissible (by simp)).1

private theorem continuous_phasePoint_mk_xs_xa {xs xa : ℝ → ℝ}
    (hxs : Continuous xs) (hxa : Continuous xa) :
    Continuous (fun t ↦ phasePointEquiv ⟨xs t, xa t, 0, Real.sqrt (1 / 5), 0, 0⟩) := by
  rw [continuous_pi_iff]; intro i
  rcases (by fin_cases i <;> simp :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [phasePointEquiv_apply_zero] using hxs
  · simpa only [phasePointEquiv_apply_one] using hxa
  all_goals simp only [phasePointEquiv_apply_two, phasePointEquiv_apply_three,
    phasePointEquiv_apply_four, phasePointEquiv_apply_five]; exact continuous_const

private theorem continuous_plWitness (a b c d e : ℝ) :
    Continuous (fun t ↦ phasePointEquiv
      ⟨(min (t / 10) 0 + min (max ((t - a) / b) 0) 1) * benchmarkParameters.deltaXs,
        max 0 (min (t / c) ((d - t) / e)) * benchmarkParameters.deltaXa,
        0, Real.sqrt (1 / 5), 0, 0⟩) := by
  have hid : Continuous (fun t : ℝ ↦ t) := continuous_id
  exact continuous_phasePoint_mk_xs_xa
    ((((hid.div_const 10).min continuous_const).add
      ((((hid.sub continuous_const).div_const b).max continuous_const).min
        continuous_const)).mul_const _)
    ((continuous_const.max ((hid.div_const c).min
      ((continuous_const.sub hid).div_const e))).mul_const _)

private theorem mem_saddleEnsemble_of_init {z : PhasePoint}
    (hz : z = ⟨0, 0, 0, Real.sqrt (1 / 5), 0, 0⟩) :
    InSaddleEnsemble benchmarkParameters (11 / 10) z := by
  rw [hz, inSaddleEnsemble_iff]
  have hsq : Real.sqrt (1 / 5 : ℝ) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  refine ⟨(inSaddleRegion_iff _).mpr saddleCenter_mem_saddleBox, rfl, rfl,
    Real.sqrt_pos.mpr (by norm_num), ?_⟩
  simp only [ham3D_def, potential3D_origin, hsq]; norm_num

private theorem inProductRegion_of_eq {z : PhasePoint}
    (hxs : z.Xs = benchmarkParameters.deltaXs) (hxa : z.Xa = 0) :
    InProductRegion benchmarkParameters z :=
  (inProductRegion_iff _ _).mpr
    (hxs ▸ hxa ▸ productCenter_mem_productBox benchmarkParameters_isAdmissible)

private theorem inReactantRegion_of_eq {z : PhasePoint}
    (hxs : z.Xs = -benchmarkParameters.deltaXs) (hxa : z.Xa = 0) :
    InReactantRegion benchmarkParameters z :=
  (inReactantRegion_iff _ _).mpr
    (hxs ▸ hxa ▸ reactantCenter_mem_reactantBox benchmarkParameters_isAdmissible)

private theorem inIntermediateRegion_of_eq {z : PhasePoint}
    (hxs : z.Xs = 0) (hxa : z.Xa = benchmarkParameters.deltaXa) :
    InIntermediateRegion benchmarkParameters z :=
  (inIntermediateRegion_iff _ _).mpr (Or.inl (hxs ▸ hxa ▸
    intermediateCenter1_mem_intermediateBox1 benchmarkParameters_isAdmissible))

/-- Continuous linear trajectory passing from `(-ΔX_s, 0)` at `t = -10` through `(0, 0)` at
`t = 0` to `(ΔX_s, 0)` at `t = 10` along `X_a = 0`, witnessing a pure concerted pathway. -/
def pureConcertedWitness (t : ℝ) : PhasePoint :=
  ⟨t / 10 * benchmarkParameters.deltaXs, 0, 0, Real.sqrt (1 / 5), 0, 0⟩

theorem pureConcertedWitness_def (t : ℝ) :
    pureConcertedWitness t =
      ⟨t / 10 * benchmarkParameters.deltaXs, 0, 0, Real.sqrt (1 / 5), 0, 0⟩ := by
  unfold pureConcertedWitness; rfl

theorem continuous_pureConcertedWitness :
    Continuous (fun t ↦ phasePointEquiv (pureConcertedWitness t)) := by
  simp_rw [pureConcertedWitness_def]
  exact continuous_phasePoint_mk_xs_xa
    (((continuous_id : Continuous (fun t : ℝ ↦ t)).div_const 10).mul_const _) continuous_const

theorem pureConcertedWitness_mem_saddleEnsemble :
    InSaddleEnsemble benchmarkParameters (11 / 10) (pureConcertedWitness 0) :=
  mem_saddleEnsemble_of_init (by simp [pureConcertedWitness_def])

theorem pureConcertedWitness_isReactive :
    IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark
      pureConcertedWitness := by
  rw [isReactiveTrajectory_iff, integrationHorizonBenchmark_eq]
  exact ⟨⟨10, by norm_num, inProductRegion_of_eq (by simp [pureConcertedWitness_def])
    (by simp [pureConcertedWitness_def])⟩, ⟨-10, by norm_num, inReactantRegion_of_eq
    (by simp [pureConcertedWitness_def]) (by simp [pureConcertedWitness_def])⟩⟩

theorem pureConcertedWitness_isPureConcerted :
    IsPureConcerted benchmarkParameters pureConcertedWitness := by
  rw [isPureConcerted_iff]
  refine ⟨10, by norm_num, inProductRegion_of_eq (by simp [pureConcertedWitness_def])
    (by simp [pureConcertedWitness_def]), fun t _ ↦ ?_⟩
  have hpos := benchmarkParameters_isAdmissible.deltaXa_pos
  rw [inIntermediateRegion_iff, mem_intermediateBox1_iff, mem_intermediateBox2_iff,
    pureConcertedWitness_def]
  rintro (⟨_, h1, _⟩ | ⟨_, _, h2⟩) <;> linarith

theorem pureConcertedWitness_delayTime : delayTime benchmarkParameters pureConcertedWitness = 0 :=
  pureConcertedWitness_isPureConcerted.delayTime_eq_zero

theorem pureConcertedWitness_isDynamicallyConcerted :
    IsDynamicallyConcerted benchmarkParameters delayCutoffBenchmark pureConcertedWitness := by
  rw [delayCutoffBenchmark_eq]
  exact pureConcertedWitness_isPureConcerted.isDynamicallyConcerted (by norm_num)

/-- Continuous piecewise-linear trajectory starting in the index-2 saddle ensemble at `t = 0`
(visiting `(-ΔX_s, 0)` at `t = -10`), passing through `(0, ΔX_a)` at `t = 3`, and reaching
`(ΔX_s, 0)` at `t = 5`, witnessing a non-pure-concerted yet dynamically concerted pathway. -/
def dynConcertedWitness (t : ℝ) : PhasePoint :=
  ⟨(min (t / 10) 0 + min (max ((t - 3) / 2) 0) 1) * benchmarkParameters.deltaXs,
    max 0 (min (t / 3) ((5 - t) / 2)) * benchmarkParameters.deltaXa,
    0, Real.sqrt (1 / 5), 0, 0⟩

theorem dynConcertedWitness_def (t : ℝ) :
    dynConcertedWitness t =
      ⟨(min (t / 10) 0 + min (max ((t - 3) / 2) 0) 1) * benchmarkParameters.deltaXs,
        max 0 (min (t / 3) ((5 - t) / 2)) * benchmarkParameters.deltaXa,
        0, Real.sqrt (1 / 5), 0, 0⟩ := by unfold dynConcertedWitness; rfl

theorem continuous_dynConcertedWitness :
    Continuous (fun t ↦ phasePointEquiv (dynConcertedWitness t)) := by
  simp_rw [dynConcertedWitness_def]; exact continuous_plWitness 3 2 3 5 2

theorem dynConcertedWitness_mem_saddleEnsemble :
    InSaddleEnsemble benchmarkParameters (11 / 10) (dynConcertedWitness 0) :=
  mem_saddleEnsemble_of_init (by simp only [dynConcertedWitness_def]; ext <;> norm_num)

private theorem dynConcertedWitness_inProduct_five :
    InProductRegion benchmarkParameters (dynConcertedWitness 5) :=
  inProductRegion_of_eq (by simp only [dynConcertedWitness_def]; norm_num)
    (by simp only [dynConcertedWitness_def]; norm_num)

theorem dynConcertedWitness_isReactive :
    IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark dynConcertedWitness := by
  rw [isReactiveTrajectory_iff, integrationHorizonBenchmark_eq]
  exact ⟨⟨5, by norm_num, dynConcertedWitness_inProduct_five⟩, ⟨-10, by norm_num,
    inReactantRegion_of_eq (by simp only [dynConcertedWitness_def]; norm_num)
      (by simp only [dynConcertedWitness_def]; norm_num)⟩⟩

theorem dynConcertedWitness_not_isPureConcerted :
    ¬ IsPureConcerted benchmarkParameters dynConcertedWitness := by
  rw [isPureConcerted_iff]; rintro ⟨tP, _, hP, hnoI⟩
  have h3_lt : 3 < tP := by
    by_contra hle; push Not at hle
    have h3 : min (max ((tP - 3) / 2) 0) 1 = 0 := by rw [max_eq_right (by linarith)]; norm_num
    have hxs_le : (dynConcertedWitness tP).Xs ≤ 0 := by
      rw [dynConcertedWitness_def]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (tP / 10) 0])
        (le_of_lt benchmarkParameters_isAdmissible.deltaXs_pos)
    rw [inProductRegion_iff, mem_productBox_iff] at hP
    have hxs_pos := benchmarkParameters_isAdmissible.deltaXs_pos; linarith [hP.1.1]
  exact hnoI 3 ⟨by norm_num, le_of_lt h3_lt⟩ (inIntermediateRegion_of_eq
    (by simp only [dynConcertedWitness_def]; norm_num)
    (by simp only [dynConcertedWitness_def]; norm_num))

theorem dynConcertedWitness_delayTime_pos :
    0 < delayTime benchmarkParameters dynConcertedWitness :=
  delayTime_pos_of_continuous_not_isPureConcerted continuous_dynConcertedWitness
    benchmark_boxSeparation_xs
    ((inSaddleEnsemble_iff _ _ _).mp dynConcertedWitness_mem_saddleEnsemble).1
    ⟨5, by norm_num, dynConcertedWitness_inProduct_five⟩ dynConcertedWitness_not_isPureConcerted

theorem dynConcertedWitness_isDynamicallyConcerted :
    IsDynamicallyConcerted benchmarkParameters delayCutoffBenchmark dynConcertedWitness := by
  rw [isDynamicallyConcerted_iff, delayCutoffBenchmark_eq,
    delayTime_eq_sub_of_continuous_not_isPureConcerted continuous_dynConcertedWitness
      benchmark_boxSeparation_xs
      ((inSaddleEnsemble_iff _ _ _).mp dynConcertedWitness_mem_saddleEnsemble).1
      ⟨5, by norm_num, dynConcertedWitness_inProduct_five⟩
      dynConcertedWitness_not_isPureConcerted]
  have htP_le := firstProductTime_le (by norm_num) dynConcertedWitness_inProduct_five
  linarith [firstIntermediateTime_nonneg benchmarkParameters dynConcertedWitness]

/-- Continuous piecewise-linear trajectory starting in the index-2 saddle ensemble at `t = 0`
(visiting `(-ΔX_s, 0)` at `t = -10`), passing through `(0, ΔX_a)` at `t = 1`, and reaching
`(ΔX_s, 0)` at `t = 13`, witnessing a dynamically sequential pathway (`5 < Δτ`). -/
def dynSequentialWitness (t : ℝ) : PhasePoint :=
  ⟨(min (t / 10) 0 + min (max ((t - 1) / 12) 0) 1) * benchmarkParameters.deltaXs,
    max 0 (min (t / 1) ((13 - t) / 12)) * benchmarkParameters.deltaXa,
    0, Real.sqrt (1 / 5), 0, 0⟩

theorem dynSequentialWitness_def (t : ℝ) :
    dynSequentialWitness t =
      ⟨(min (t / 10) 0 + min (max ((t - 1) / 12) 0) 1) * benchmarkParameters.deltaXs,
        max 0 (min (t / 1) ((13 - t) / 12)) * benchmarkParameters.deltaXa,
        0, Real.sqrt (1 / 5), 0, 0⟩ := by unfold dynSequentialWitness; rfl

theorem continuous_dynSequentialWitness :
    Continuous (fun t ↦ phasePointEquiv (dynSequentialWitness t)) := by
  simp_rw [dynSequentialWitness_def]; exact continuous_plWitness 1 12 1 13 12

theorem dynSequentialWitness_mem_saddleEnsemble :
    InSaddleEnsemble benchmarkParameters (11 / 10) (dynSequentialWitness 0) :=
  mem_saddleEnsemble_of_init (by simp only [dynSequentialWitness_def]; ext <;> norm_num)

private theorem dynSequentialWitness_inProduct_thirteen :
    InProductRegion benchmarkParameters (dynSequentialWitness 13) :=
  inProductRegion_of_eq (by simp only [dynSequentialWitness_def]; norm_num)
    (by simp only [dynSequentialWitness_def]; norm_num)

private theorem dynSequentialWitness_not_inProduct_of_le_eleven {t : ℝ} (ht : t ≤ 11) :
    ¬ InProductRegion benchmarkParameters (dynSequentialWitness t) := by
  rw [inProductRegion_iff, mem_productBox_iff, dynSequentialWitness_def]; intro hP
  have h2 : min (max ((t - 1) / 12) 0) 1 ≤ 5 / 6 :=
    le_trans (min_le_left _ _) (max_le (by linarith) (by norm_num))
  have hxs_pos := benchmarkParameters_isAdmissible.deltaXs_pos
  nlinarith [hP.1.1, min_le_right (t / 10) 0]

theorem dynSequentialWitness_isReactive :
    IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark
      dynSequentialWitness := by
  rw [isReactiveTrajectory_iff, integrationHorizonBenchmark_eq]
  exact ⟨⟨13, by norm_num, dynSequentialWitness_inProduct_thirteen⟩, ⟨-10, by norm_num,
    inReactantRegion_of_eq (by simp only [dynSequentialWitness_def]; norm_num)
      (by simp only [dynSequentialWitness_def]; norm_num)⟩⟩

theorem dynSequentialWitness_not_isPureConcerted :
    ¬ IsPureConcerted benchmarkParameters dynSequentialWitness := by
  rw [isPureConcerted_iff]; rintro ⟨tP, _, hP, hnoI⟩
  have h11_lt : 11 < tP := by
    by_contra hle; push Not at hle
    exact dynSequentialWitness_not_inProduct_of_le_eleven hle hP
  exact hnoI 1 ⟨by norm_num, by linarith⟩ (inIntermediateRegion_of_eq
    (by simp only [dynSequentialWitness_def]; norm_num)
    (by simp only [dynSequentialWitness_def]; norm_num))

theorem dynSequentialWitness_isDynamicallySequential :
    IsDynamicallySequential benchmarkParameters delayCutoffBenchmark dynSequentialWitness := by
  have hI1 : InIntermediateRegion benchmarkParameters (dynSequentialWitness 1) :=
    inIntermediateRegion_of_eq (by simp only [dynSequentialWitness_def]; norm_num)
      (by simp only [dynSequentialWitness_def]; norm_num)
  rw [isDynamicallySequential_iff, delayCutoffBenchmark_eq,
    delayTime_eq_sub_of_continuous_not_isPureConcerted continuous_dynSequentialWitness
      benchmark_boxSeparation_xs
      ((inSaddleEnsemble_iff _ _ _).mp dynSequentialWitness_mem_saddleEnsemble).1
      ⟨13, by norm_num, dynSequentialWitness_inProduct_thirteen⟩
      dynSequentialWitness_not_isPureConcerted]
  have htP_ge : 11 ≤ firstProductTime benchmarkParameters dynSequentialWitness := by
    rw [firstProductTime_def]
    refine le_csInf ⟨13, by norm_num, dynSequentialWitness_inProduct_thirteen⟩ fun t ht ↦ ?_
    by_contra hlt; push Not at hlt
    exact dynSequentialWitness_not_inProduct_of_le_eleven (le_of_lt hlt) ht.2
  have htI_le := firstIntermediateTime_le (by norm_num) hI1; linarith

/-- Non-vacuity benchmark witness over three piecewise-linear continuous kinematic trajectories
starting in `InSaddleEnsemble benchmarkParameters (11 / 10)` (`pureConcertedWitness`,
`dynConcertedWitness`, and `dynSequentialWitness`, not ODE solutions of `vectorField3D`): all
three are reactive up to `t_f = 300`, yielding `pureConcertedFraction = 1 / 3` and
`concertedFraction = 2 / 3` at cutoff `τ_c = 5`. -/
theorem benchmark_concertedFraction_witness :
    let traj : Fin 3 → ℝ → PhasePoint :=
      ![pureConcertedWitness, dynConcertedWitness, dynSequentialWitness]
    (∀ i : Fin 3, Continuous (fun t ↦ phasePointEquiv (traj i t)) ∧
        InSaddleEnsemble benchmarkParameters (11 / 10) (traj i 0)) ∧
      pureConcertedFraction benchmarkParameters integrationHorizonBenchmark Finset.univ traj =
        1 / 3 ∧
      concertedFraction benchmarkParameters delayCutoffBenchmark integrationHorizonBenchmark
          Finset.univ traj = 2 / 3 := by
  classical
  intro traj
  have hreac_filter : (Finset.univ.filter fun i : Fin 3 ↦
      IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark (traj i)) =
      Finset.univ := Finset.filter_true_of_mem fun i _ ↦ by
    fin_cases i <;> [exact pureConcertedWitness_isReactive;
      exact dynConcertedWitness_isReactive; exact dynSequentialWitness_isReactive]
  have hpure_filter : (Finset.univ.filter fun i : Fin 3 ↦
      IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark (traj i) ∧
        IsPureConcerted benchmarkParameters (traj i)) = {0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true ⟨pureConcertedWitness_isReactive,
        pureConcertedWitness_isPureConcerted⟩ rfl
    · exact iff_of_false (fun h ↦ dynConcertedWitness_not_isPureConcerted h.2) (by decide)
    · exact iff_of_false (fun h ↦ dynSequentialWitness_not_isPureConcerted h.2) (by decide)
  have hseq_not_conc : ¬ IsDynamicallyConcerted benchmarkParameters delayCutoffBenchmark
      dynSequentialWitness := fun h ↦
    (not_isDynamicallySequential_iff_isDynamicallyConcerted _ _ _).mpr h
      dynSequentialWitness_isDynamicallySequential
  have hdconc_filter : (Finset.univ.filter fun i : Fin 3 ↦
      IsReactiveTrajectory benchmarkParameters integrationHorizonBenchmark (traj i) ∧
        IsDynamicallyConcerted benchmarkParameters delayCutoffBenchmark (traj i)) = {0, 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true ⟨pureConcertedWitness_isReactive,
        pureConcertedWitness_isDynamicallyConcerted⟩ (by decide)
    · exact iff_of_true ⟨dynConcertedWitness_isReactive,
        dynConcertedWitness_isDynamicallyConcerted⟩ (by decide)
    · exact iff_of_false (fun h ↦ hseq_not_conc h.2) (by decide)
  refine ⟨fun i ↦ by fin_cases i <;> [
    exact ⟨continuous_pureConcertedWitness, pureConcertedWitness_mem_saddleEnsemble⟩;
    exact ⟨continuous_dynConcertedWitness, dynConcertedWitness_mem_saddleEnsemble⟩;
    exact ⟨continuous_dynSequentialWitness, dynSequentialWitness_mem_saddleEnsemble⟩], ?_, ?_⟩
  · rw [pureConcertedFraction_def, hreac_filter, hpure_filter]; norm_num
  · rw [concertedFraction_def, hreac_filter, hdconc_filter]
    rw [show ({0, 1} : Finset (Fin 3)).card = 2 by decide]; norm_num

end
end
end Papers.arxiv_2108_02398
