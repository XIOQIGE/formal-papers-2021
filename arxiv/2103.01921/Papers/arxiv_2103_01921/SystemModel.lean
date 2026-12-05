module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cohen, Guillaume Thiran, Homa
   Esfahanizadeh, Muriel Médard, "Stream Distributed Coded Computing", arXiv:2103.01921 (v1),
   https://arxiv.org/abs/2103.01921. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Papers.arxiv_2103_01921.OptimalSplit
public import Papers.arxiv_2103_01921.PolyDot
public import TauCeti.Probability.PointProcess.Poisson.Count

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Stream Distributed Coded Computing: System Model and Queueing–Optimization Bridge

Formalization of Section 3, the Section 4 preamble, and the queueing/optimization bridge of
Cohen, Thiran, Esfahanizadeh, and Médard, *Stream Distributed Coded Computing*
(`arXiv:2103.01921v1`), under standard Lean axioms.

## Main declarations

- **Poisson arrival process**: `arrivalCount`, `totalJobs`, `arrivalCount_zero`,
  `measurable_arrivalCount`, `hasLaw_arrivalCount`, `arrivalCount_prob_eq`,
  `arrivalCount_hasIndepIncrements`, `integral_arrivalCount`, `integral_totalJobs`,
  `exists_poissonArrivalProcess`.
- **Worker nodes, job specifications, and scaled service laws**: `WorkerNode`, `JobSpec`,
  `WorkerNode.meanServiceTime`, `WorkerNode.secondMomentServiceTime`, `WorkerNode.serviceRate`,
  `WorkerNode.scaledCompRate`, `WorkerNode.scaledCommRate`, `WorkerNode.secondMomentCoeff`,
  `WorkerNode.workload`, `WorkerNode.workload_eq_div_scaledCompRate`, `WorkerNode.incomingRate`,
  `WorkerNode.outgoingRate`, `JobSpec.encRate`, `JobSpec.decRate`, `WorkerNode.scaledServiceLaw`,
  `isProbabilityMeasure_scaledServiceLaw`, `scaledServiceLaw_Iio_zero`,
  `integral_scaledServiceLaw`, `integral_sq_scaledServiceLaw`, `memLp_two_scaledServiceLaw`,
  `mg1TrafficIntensity_scaledServiceLaw`, `secondMomentServiceTime_pos`, `secondMomentCoeff_pos`,
  `avgJobCompTime`, `avgJobCompTime_le_avgScaledServiceTime`, `avgJobCompTime_le_inv_rate`,
  `polyDotJobSpec`.
- **Task generation, admissibility, and stability**: `JobSpec.taskGenRate`,
  `JobSpec.supportiveTasks`, `taskGenRate_sub_criticalTasks`, `IsAdmissibleWorker`,
  `isAdmissibleWorker_iff_min`, `NoBottleneck`, `IsSystemStable`, `IsWorkerStable`,
  `isSystemStable_of_isWorkerStable`, `strict_systemStable_of_strict_workerStable`.
- **Pollaczek–Khinchin and optimization bridge**:
  `mg1MeanResponseTime_scaledArrival_eq_workerCompDelayTerm`,
  `integral_id_add_mg1StationaryWait_worker`,
  `mg1MeanResponseTime_scaledServiceLaw_eq_mul_delayTerm`,
  `integral_id_add_mg1StationaryWait_scaledServiceLaw`, `clusterAvgCompDelay`,
  `clusterAvgCompDelay_eq_splitObjNoComm_div`, `clusterAvgCompDelay_eq_avgMG1ResponseTime`,
  `clusterAvgCompDelay_eq_integral_mg1StationaryWait`, `clusterAvgCommDelay`,
  `clusterAvgCommDelay_eq_incoming_add_outgoing`, `clusterAvgExecDelay`, `printedAvgExecDelay`,
  `clusterAvgExecDelay_eq_avgExecDelay`, `isMinOn_clusterAvgExecDelay_iff_splitObj`,
  `isMinOn_clusterAvgExecDelay_of_sum_eq_one`, `existsUnique_min_clusterAvgExecDelay`,
  `tendsto_clusterOptSplit_noComm`, `exists_clusterOptSplit_tendsto_noComm`.
- **Exponential ($M/M/1$) specializations and witnesses**: `mm1Worker`,
  `mm1Worker_isProbabilityMeasure`, `mm1Worker_meanServiceTime`,
  `mm1Worker_secondMomentServiceTime`, `mm1Worker_serviceRate`, `mm1Worker_scaledCompRate`,
  `mm1Worker_secondMomentCoeff`, `mm1Worker_secondMomentCoeff_eq_inv_scaledCompRate`,
  `mm1Worker_compDelayTerm`, `integral_id_add_mg1StationaryWait_mm1Worker`,
  `integral_id_add_mg1StationaryWait_scaled_mm1Worker`, `optSplitCoord_mm1Worker`,
  `optSplitNoComm_mm1Worker_repaired_const`, `twoWorker_mm1_optimalSplit_witness`,
  `printedAvgExecDelay_ne_clusterAvgExecDelay_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2103.01921v1`, lines 295–492):
- **Section 3 (``, Table ``, lines 298–353)**:
  Poisson job arrival process (`arrivalCount`, `totalJobs`, `arrivalCount_prob_eq`,
  `integral_arrivalCount`, `exists_poissonArrivalProcess`), heterogeneous workers (`WorkerNode`,
  `JobSpec`, `scaledCompRate`, `scaledCommRate`), scaled moments and job computation time
  inequality (`scaledServiceLaw`, `avgJobCompTime_le_avgScaledServiceTime`), and PolyDot
  specialization (`polyDotJobSpec`, Example ``).
- **Section 4 preamble (lines 356–397)**:
  Definition `` (`JobSpec.taskGenRate`, `JobSpec.supportiveTasks`),
  Assumption `` and Definition ``
  (`IsAdmissibleWorker`, `isAdmissibleWorker_iff_min`, `NoBottleneck`), Assumption
  `` (`IsSystemStable`), Assumption ``
  (`IsWorkerStable`), and stability implication (`isSystemStable_of_isWorkerStable`).
- **Section 4.1 bridge (lines 399–491)**:
  Pollaczek–Khinchin formula (`mg1MeanResponseTime_scaledArrival_eq_workerCompDelayTerm`,
  `integral_id_add_mg1StationaryWait_worker`), scaled-service formulation (`clusterAvgCompDelay`,
  `mg1MeanResponseTime_scaledServiceLaw_eq_mul_delayTerm`), communication delay decomposition
  (`clusterAvgCommDelay_eq_incoming_add_outgoing`), execution delay (`clusterAvgExecDelay`),
  instantiations of Theorem ``
  (`existsUnique_min_clusterAvgExecDelay`), Example (`optSplitCoord_mm1Worker`), Corollary
  `` (`tendsto_clusterOptSplit_noComm`), and repaired Theorem
  `` (`optSplitNoComm_mm1Worker_repaired_const`).

## Formalization Notes

- In `arXiv:2103.01921v1`, Section 4.1 (`\eqref{equ:Dexe}`, line 427) prints
  $D_{\mathrm{exe}} = D_{\mathrm{comp}} + D_{\mathrm{comm}} + E[T_{\mathrm{enc}}] +
  E[T_{\mathrm{enc}}]$, repeating $E[T_{\mathrm{enc}}]$ instead of adding $E[T_{\mathrm{dec}}]$
  as stated in line 423 (`clusterAvgExecDelay`). The witness
  `printedAvgExecDelay_ne_clusterAvgExecDelay_witness` separates the printed line-427 expression
  (`printedAvgExecDelay`) from `clusterAvgExecDelay` on admissible `mm1Worker` nodes and a
  PolyDot `JobSpec`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_01921

/-! ### Poisson Job Arrival Process -/

section PoissonArrivals

open scoped Nat

/-- Number of job arrivals on `(0, l]` counted by the Poisson random measure `N`. -/
noncomputable def arrivalCount {Ω : Type*} (N : Ω → Measure ℝ≥0) (l : ℝ≥0) (ω : Ω) : ℕ :=
  ⌊(N ω (Set.Ioc 0 l)).toNNReal⌋₊

lemma arrivalCount_def {Ω : Type*} (N : Ω → Measure ℝ≥0) (l : ℝ≥0) (ω : Ω) :
    arrivalCount N l ω = ⌊(N ω (Set.Ioc 0 l)).toNNReal⌋₊ := rfl

/-- Total number of jobs `J = N(L)` arriving over horizon `L`. -/
noncomputable def totalJobs {Ω : Type*} (N : Ω → Measure ℝ≥0) (L : ℝ≥0) (ω : Ω) : ℕ :=
  arrivalCount N L ω

lemma totalJobs_def {Ω : Type*} (N : Ω → Measure ℝ≥0) (L : ℝ≥0) (ω : Ω) :
    totalJobs N L ω = arrivalCount N L ω := rfl

@[simp]
lemma arrivalCount_zero {Ω : Type*} (N : Ω → Measure ℝ≥0) (ω : Ω) :
    arrivalCount N 0 ω = 0 := by
  simp [arrivalCount_def]

/-- Cumulative arrival counts are measurable when `N` is measurable. -/
@[fun_prop]
theorem measurable_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure ℝ≥0}
    (hN : Measurable N) (l : ℝ≥0) : Measurable (arrivalCount N l) :=
  Measurable.nat_floor ((Measure.measurable_coe measurableSet_Ioc).comp hN).ennreal_toNNReal

/-- Cumulative job counts up to time `l` follow `Poisson(lam * l)`. -/
theorem hasLaw_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ≥0}
    (hPRM : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • nnvolume)) (l : ℝ≥0) :
    HasLaw (arrivalCount N l) (poissonMeasure (lam * l)) P := by
  have h := hPRM.hasLaw_nat_count_Ioc_smul_nnvolume 0 l
  rw [tsub_zero] at h
  exact h

/-- Closed-form Poisson PMF `P(N(l) = n) = exp(-lam * l) * (lam * l)^n / n!` for job counts. -/
theorem arrivalCount_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ≥0}
    (hPRM : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • nnvolume)) (l : ℝ≥0) (n : ℕ) :
    (P {ω | arrivalCount N l ω = n}).toReal =
      Real.exp (-((lam : ℝ) * l)) * ((lam : ℝ) * l) ^ n / n ! := by
  have hLaw := hasLaw_arrivalCount hPRM l
  have hpre : {ω | arrivalCount N l ω = n} = arrivalCount N l ⁻¹' {n} := rfl
  have hmap : P (arrivalCount N l ⁻¹' {n}) = poissonMeasure (lam * l) {n} := by
    rw [← Measure.map_apply (measurable_arrivalCount hPRM.measurable l) (MeasurableSet.singleton n),
      hLaw.map_eq]
  rw [hpre, hmap, ← measureReal_def, poissonMeasure_real_singleton, NNReal.coe_mul]

/-- Cumulative arrival counts of a homogeneous Poisson random measure have independent increments.
-/
theorem arrivalCount_hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ≥0}
    (hPRM : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • nnvolume)) :
    HasIndepIncrements (arrivalCount N) P := by
  have hLoc : IsLocallyFiniteMeasure ((lam : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  exact hPRM.hasIndepIncrements_nat_count

/-- The expected number of job arrivals up to time `l` equals `lam * l`. -/
theorem integral_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ≥0}
    (hPRM : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • nnvolume)) (l : ℝ≥0) :
    ∫ ω, (arrivalCount N l ω : ℝ) ∂P = (lam : ℝ) * l := by
  have hLaw := hasLaw_arrivalCount hPRM l
  rw [← integral_map (measurable_arrivalCount hPRM.measurable l).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hLaw.map_eq, integral_natCast_poissonMeasure,
    NNReal.coe_mul]

/-- The expected total number of jobs `J = N(L)` over horizon `L` equals `lam * L`. -/
theorem integral_totalJobs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ≥0}
    (hPRM : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • nnvolume)) (L : ℝ≥0) :
    ∫ ω, (totalJobs N L ω : ℝ) ∂P = (lam : ℝ) * L := by
  simpa only [totalJobs_def] using integral_arrivalCount hPRM L

/-- Unconditional existence of a homogeneous Poisson arrival process of rate `lam : ℝ≥0` on the
canonical point-process space `Measure ℝ≥0`. -/
theorem exists_poissonArrivalProcess (lam : ℝ≥0) :
    ∃ P : Measure (Measure ℝ≥0),
      IsProbabilityMeasure P ∧ IsPoissonRandomMeasure P id ((lam : ℝ≥0∞) • nnvolume) := by
  have hLoc : IsLocallyFiniteMeasure ((lam : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  refine ⟨Measure.poissonLaw ((lam : ℝ≥0∞) • nnvolume), inferInstance, ?_⟩
  exact isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf =>
    Measure.laplaceFunctional_poissonLaw _ hf

end PoissonArrivals

/-! ### Worker Nodes, Job Specifications, and Scaled Service Laws -/

section WorkerAndJobSpec

/-- Heterogeneous worker node characterized by its symbol transmission rate `c_p` and full-job
service time probability distribution `T_p`. -/
@[ext]
structure WorkerNode where
  /-- Communication transmission rate `c_p` (symbols per time step). -/
  commRate : ℝ
  /-- Full-job service time distribution `T_p` on `ℝ`. -/
  serviceLaw : Measure ℝ

/-- Computational job and coding specification `(I_in, I_out, C, K, Ω, E[T_enc], E[T_dec])`. -/
@[ext]
structure JobSpec where
  /-- Input symbol size `I_in` per job. -/
  inputSize : ℝ
  /-- Output symbol size `I_out` per job. -/
  outputSize : ℝ
  /-- Computational complexity `C` (operations per job). -/
  complexity : ℝ
  /-- Minimum number `K` of successful tasks required to decode one job. -/
  criticalTasks : ℕ
  /-- Redundancy ratio `Ω ≥ 1` (`K * Ω` tasks generated per job). -/
  redundancyRatio : ℝ
  /-- Average encoding time `E[T_enc]` at the master node. -/
  encTime : ℝ
  /-- Average decoding time `E[T_dec]` at the fusion node. -/
  decTime : ℝ

/-- Mean full-job service time `E[T_p]` of worker `w`. -/
noncomputable def WorkerNode.meanServiceTime (w : WorkerNode) : ℝ :=
  ∫ t, t ∂w.serviceLaw

lemma WorkerNode.meanServiceTime_def (w : WorkerNode) :
    w.meanServiceTime = ∫ t, t ∂w.serviceLaw := rfl

/-- Second moment `E[T_p^2]` of the full-job service time of worker `w`. -/
noncomputable def WorkerNode.secondMomentServiceTime (w : WorkerNode) : ℝ :=
  ∫ t, t ^ 2 ∂w.serviceLaw

lemma WorkerNode.secondMomentServiceTime_def (w : WorkerNode) :
    w.secondMomentServiceTime = ∫ t, t ^ 2 ∂w.serviceLaw := rfl

/-- Full-job service rate `1 / E[T_p]` of worker `w`. -/
noncomputable def WorkerNode.serviceRate (w : WorkerNode) : ℝ :=
  1 / w.meanServiceTime

lemma WorkerNode.serviceRate_def (w : WorkerNode) :
    w.serviceRate = 1 / w.meanServiceTime := rfl

/-- Scaled computation service rate `r_p^comp = 1 / (E[T_p] * lam)` of worker `w`. -/
noncomputable def WorkerNode.scaledCompRate (w : WorkerNode) (lam : ℝ) : ℝ :=
  1 / (w.meanServiceTime * lam)

lemma WorkerNode.scaledCompRate_def (w : WorkerNode) (lam : ℝ) :
    w.scaledCompRate lam = 1 / (w.meanServiceTime * lam) := rfl

/-- Scaled communication rate `r_p^comm = c_p / ((I_in + I_out) * lam)` of worker `w`. -/
noncomputable def WorkerNode.scaledCommRate (w : WorkerNode) (j : JobSpec) (lam : ℝ) : ℝ :=
  w.commRate / ((j.inputSize + j.outputSize) * lam)

lemma WorkerNode.scaledCommRate_def (w : WorkerNode) (j : JobSpec) (lam : ℝ) :
    w.scaledCommRate j lam = w.commRate / ((j.inputSize + j.outputSize) * lam) := rfl

/-- Second-moment delay coefficient `a_p = 0.5 * lam * E[T_p^2] / E[T_p]` of worker `w`. -/
noncomputable def WorkerNode.secondMomentCoeff (w : WorkerNode) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lam * w.secondMomentServiceTime / w.meanServiceTime

lemma WorkerNode.secondMomentCoeff_def (w : WorkerNode) (lam : ℝ) :
    w.secondMomentCoeff lam = (1 / 2 : ℝ) * lam * w.secondMomentServiceTime / w.meanServiceTime :=
  rfl

/-- Queue workload `ρ_p = lam * φ_p * E[T_p]` at worker `w` under load fraction `φ`. -/
noncomputable def WorkerNode.workload (w : WorkerNode) (lam φ : ℝ) : ℝ :=
  lam * φ * w.meanServiceTime

lemma WorkerNode.workload_def (w : WorkerNode) (lam φ : ℝ) :
    w.workload lam φ = lam * φ * w.meanServiceTime := rfl

/-- Identity `ρ_p = φ_p / r_p^comp` relating workload to the scaled computation rate. -/
theorem WorkerNode.workload_eq_div_scaledCompRate (w : WorkerNode) (lam φ : ℝ) :
    w.workload lam φ = φ / w.scaledCompRate lam := by
  rw [WorkerNode.workload_def, WorkerNode.scaledCompRate_def, one_div, div_inv_eq_mul]
  ring

/-- Incoming transmission rate `c_p / I_in` for worker `w` on job specification `j`. -/
noncomputable def WorkerNode.incomingRate (w : WorkerNode) (j : JobSpec) : ℝ :=
  w.commRate / j.inputSize

lemma WorkerNode.incomingRate_def (w : WorkerNode) (j : JobSpec) :
    w.incomingRate j = w.commRate / j.inputSize := rfl

/-- Outgoing transmission rate `c_p / I_out` for worker `w` on job specification `j`. -/
noncomputable def WorkerNode.outgoingRate (w : WorkerNode) (j : JobSpec) : ℝ :=
  w.commRate / j.outputSize

lemma WorkerNode.outgoingRate_def (w : WorkerNode) (j : JobSpec) :
    w.outgoingRate j = w.commRate / j.outputSize := rfl

/-- Master-node encoding rate `1 / E[T_enc]`. -/
noncomputable def JobSpec.encRate (j : JobSpec) : ℝ :=
  1 / j.encTime

lemma JobSpec.encRate_def (j : JobSpec) :
    j.encRate = 1 / j.encTime := rfl

/-- Fusion-node decoding rate `1 / E[T_dec]`. -/
noncomputable def JobSpec.decRate (j : JobSpec) : ℝ :=
  1 / j.decTime

lemma JobSpec.decRate_def (j : JobSpec) :
    j.decRate = 1 / j.decTime := rfl

/-- Scaled service-time distribution `law(φ * T_p)` when worker `w` executes fraction `φ` of each
job. -/
noncomputable def WorkerNode.scaledServiceLaw (w : WorkerNode) (φ : ℝ) : Measure ℝ :=
  w.serviceLaw.map (φ * ·)

lemma WorkerNode.scaledServiceLaw_def (w : WorkerNode) (φ : ℝ) :
    w.scaledServiceLaw φ = w.serviceLaw.map (φ * ·) := rfl

@[simp, grind =]
lemma WorkerNode.scaledServiceLaw_apply (w : WorkerNode) (φ : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    w.scaledServiceLaw φ s = w.serviceLaw ((φ * ·) ⁻¹' s) := by
  rw [WorkerNode.scaledServiceLaw_def, Measure.map_apply (by fun_prop) hs]

theorem isProbabilityMeasure_scaledServiceLaw (w : WorkerNode)
    [IsProbabilityMeasure w.serviceLaw] (φ : ℝ) :
    IsProbabilityMeasure (w.scaledServiceLaw φ) := by
  rw [WorkerNode.scaledServiceLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (φ * ·)).aemeasurable).2 inferInstance

theorem scaledServiceLaw_Iio_zero {w : WorkerNode} (hsupp : w.serviceLaw (Set.Iio 0) = 0)
    {φ : ℝ} (hφ : 0 ≤ φ) : w.scaledServiceLaw φ (Set.Iio 0) = 0 := by
  rw [WorkerNode.scaledServiceLaw_apply w φ measurableSet_Iio]
  refine measure_mono_null (fun t ht => ?_) hsupp
  simp only [Set.mem_preimage, Set.mem_Iio] at ht ⊢
  by_contra hnot
  linarith [mul_nonneg hφ (not_lt.mp hnot)]

theorem integral_scaledServiceLaw (w : WorkerNode) (φ : ℝ) :
    ∫ x, x ∂(w.scaledServiceLaw φ) = φ * w.meanServiceTime := by
  rw [WorkerNode.scaledServiceLaw_def, WorkerNode.meanServiceTime_def,
    integral_map (by fun_prop : Measurable (φ * ·)).aemeasurable
      (by fun_prop : Measurable fun x : ℝ => x).aestronglyMeasurable, integral_const_mul]

theorem integral_sq_scaledServiceLaw (w : WorkerNode) (φ : ℝ) :
    ∫ x, x ^ 2 ∂(w.scaledServiceLaw φ) = φ ^ 2 * w.secondMomentServiceTime := by
  rw [WorkerNode.scaledServiceLaw_def, WorkerNode.secondMomentServiceTime_def,
    integral_map (by fun_prop : Measurable (φ * ·)).aemeasurable
      (by fun_prop : Measurable fun x : ℝ => x ^ 2).aestronglyMeasurable]
  simp_rw [mul_pow, integral_const_mul]

theorem memLp_two_scaledServiceLaw {w : WorkerNode} (hS2 : MemLp id 2 w.serviceLaw) (φ : ℝ) :
    MemLp id 2 (w.scaledServiceLaw φ) := by
  rw [WorkerNode.scaledServiceLaw_def, memLp_map_measure_iff aestronglyMeasurable_id
    (by fun_prop : Measurable (φ * ·)).aemeasurable]
  simpa [Function.comp_def, smul_eq_mul] using hS2.const_mul φ

theorem mg1TrafficIntensity_scaledServiceLaw (w : WorkerNode) (lam φ : ℝ) :
    mg1TrafficIntensity lam (w.scaledServiceLaw φ) = w.workload lam φ := by
  rw [mg1TrafficIntensity_def, integral_scaledServiceLaw, WorkerNode.workload_def]
  ring

/-- Jensen / variance bound: for a square-integrable probability service law with positive mean,
the second moment `E[T_p^2]` is strictly positive (`E[T_p]^2 ≤ E[T_p^2]`). -/
theorem secondMomentServiceTime_pos {w : WorkerNode} [IsProbabilityMeasure w.serviceLaw]
    (hS2 : MemLp id 2 w.serviceLaw) (hm : 0 < w.meanServiceTime) :
    0 < w.secondMomentServiceTime := by
  have h1' : Integrable (fun t : ℝ => t) w.serviceLaw :=
    memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have h2 : Integrable (fun t : ℝ => t ^ 2) w.serviceLaw :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hS2
  let m : ℝ := w.meanServiceTime
  have hint_sq : 0 ≤ ∫ t, (t - m) ^ 2 ∂w.serviceLaw :=
    integral_nonneg fun t => sq_nonneg (t - m)
  have hexp : ∫ t, (t - m) ^ 2 ∂w.serviceLaw =
      w.secondMomentServiceTime - m ^ 2 := by
    have hrew : (fun t : ℝ => (t - m) ^ 2) =
        fun t : ℝ => t ^ 2 - 2 * m * t + m ^ 2 := by
      ext t; ring
    have hi12 : Integrable (fun t : ℝ => t ^ 2 - 2 * m * t) w.serviceLaw :=
      h2.sub (h1'.const_mul (2 * m))
    rw [hrew, integral_add hi12 (integrable_const (m ^ 2)),
      integral_sub h2 (h1'.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change w.secondMomentServiceTime - 2 * m * m + m ^ 2 = w.secondMomentServiceTime - m ^ 2
    ring
  have hle : m ^ 2 ≤ w.secondMomentServiceTime := by linarith
  exact lt_of_lt_of_le (sq_pos_of_pos hm) hle

theorem secondMomentCoeff_pos_of_moments {w : WorkerNode} {lam : ℝ}
    (hlam : 0 < lam) (hm : 0 < w.meanServiceTime) (hm2 : 0 < w.secondMomentServiceTime) :
    0 < w.secondMomentCoeff lam := by
  rw [WorkerNode.secondMomentCoeff_def]
  positivity

theorem secondMomentCoeff_pos {w : WorkerNode} [IsProbabilityMeasure w.serviceLaw]
    (hS2 : MemLp id 2 w.serviceLaw) {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < w.meanServiceTime) : 0 < w.secondMomentCoeff lam :=
  secondMomentCoeff_pos_of_moments hlam hm (secondMomentServiceTime_pos hS2 hm)

/-- System-averaged job computation time `(1 / P) * ∑_{p ∈ s} φ_p * E[T_p]`. -/
noncomputable def avgJobCompTime {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (φ : ι → ℝ) : ℝ :=
  (∑ p ∈ s, φ p * (w p).meanServiceTime) / s.card

lemma avgJobCompTime_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (φ : ι → ℝ) :
    avgJobCompTime s w φ = (∑ p ∈ s, φ p * (w p).meanServiceTime) / s.card := rfl

/-- Average job computation time is bounded by the scaled-rate service time average when each
worker satisfies `φ_p ≤ r_p^comp` and `0 ≤ E[T_p]`. -/
theorem avgJobCompTime_le_avgScaledServiceTime {ι : Type*} {s : Finset ι} (w : ι → WorkerNode)
    {lam : ℝ} {φ : ι → ℝ} (hm : ∀ p ∈ s, 0 ≤ (w p).meanServiceTime)
    (hstab : ∀ p ∈ s, φ p ≤ (w p).scaledCompRate lam) :
    avgJobCompTime s w φ ≤
      (∑ p ∈ s, (w p).scaledCompRate lam * (w p).meanServiceTime) / s.card := by
  rw [avgJobCompTime_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hstab p hp) (hm p hp))
    (Nat.cast_nonneg s.card)

/-- For nonempty `s`, nonzero `lam`, and nonzero mean service times, the right-hand side
`(1 / P) * ∑ r_p^comp * E[T_p]` collapses to `1 / lam`. -/
theorem avgScaledServiceTime_eq_inv_rate {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) {lam : ℝ} (hlam : lam ≠ 0)
    (hm : ∀ p ∈ s, (w p).meanServiceTime ≠ 0) :
    (∑ p ∈ s, (w p).scaledCompRate lam * (w p).meanServiceTime) / s.card = 1 / lam := by
  have hterm : ∀ p ∈ s, (w p).scaledCompRate lam * (w p).meanServiceTime = 1 / lam := by
    intro p hp
    rw [WorkerNode.scaledCompRate_def]
    field_simp [hlam, hm p hp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  field_simp [hcard, hlam]

/-- Combined system-stability computation bound `(1 / P) * ∑ φ_p * E[T_p] ≤ 1 / lam`. -/
theorem avgJobCompTime_le_inv_rate {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) {lam : ℝ} (hlam : 0 < lam) {φ : ι → ℝ}
    (hm : ∀ p ∈ s, 0 < (w p).meanServiceTime)
    (hstab : ∀ p ∈ s, φ p ≤ (w p).scaledCompRate lam) :
    avgJobCompTime s w φ ≤ 1 / lam :=
  (avgJobCompTime_le_avgScaledServiceTime w (fun p hp => (hm p hp).le) hstab).trans_eq
    (avgScaledServiceTime_eq_inv_rate hs w hlam.ne' fun p hp => (hm p hp).ne')

/-- Job specification induced by the PolyDot matrix-multiplication code with hyperparameters
`(s, t)`, matrix dimension `N`, redundancy ratio `Ω`, and encoding/decoding rates
`(μEnc, μDec)`. -/
noncomputable def polyDotJobSpec (s t N : ℕ) (Ω μEnc μDec : ℝ) : JobSpec where
  inputSize := polyDotInputSize s t N Ω
  outputSize := polyDotOutputSize s t N Ω
  complexity := polyDotComplexity s t N Ω
  criticalTasks := polyDotCriticalTasks s t
  redundancyRatio := Ω
  encTime := polyDotEncTime s t N Ω μEnc
  decTime := polyDotDecTime s t N μDec

lemma polyDotJobSpec_def (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    polyDotJobSpec s t N Ω μEnc μDec =
      ⟨polyDotInputSize s t N Ω, polyDotOutputSize s t N Ω, polyDotComplexity s t N Ω,
        polyDotCriticalTasks s t, Ω, polyDotEncTime s t N Ω μEnc,
        polyDotDecTime s t N μDec⟩ := rfl

@[simp]
lemma polyDotJobSpec_inputSize (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).inputSize = polyDotInputSize s t N Ω := rfl

@[simp]
lemma polyDotJobSpec_outputSize (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).outputSize = polyDotOutputSize s t N Ω := rfl

@[simp]
lemma polyDotJobSpec_complexity (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).complexity = polyDotComplexity s t N Ω := rfl

@[simp]
lemma polyDotJobSpec_criticalTasks (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).criticalTasks = polyDotCriticalTasks s t := rfl

@[simp]
lemma polyDotJobSpec_redundancyRatio (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).redundancyRatio = Ω := rfl

@[simp]
lemma polyDotJobSpec_encTime (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).encTime = polyDotEncTime s t N Ω μEnc := rfl

@[simp]
lemma polyDotJobSpec_decTime (s t N : ℕ) (Ω μEnc μDec : ℝ) :
    (polyDotJobSpec s t N Ω μEnc μDec).decTime = polyDotDecTime s t N μDec := rfl

end WorkerAndJobSpec

/-! ### Task Generation, Bottleneck Admissibility, and Stability Conditions -/

section Assumptions

/-- Task generation rate `K * Ω` (number of tasks generated per job). -/
noncomputable def JobSpec.taskGenRate (j : JobSpec) : ℝ :=
  (j.criticalTasks : ℝ) * j.redundancyRatio

lemma JobSpec.taskGenRate_def (j : JobSpec) :
    j.taskGenRate = (j.criticalTasks : ℝ) * j.redundancyRatio := rfl

/-- Number of supportive (redundant) tasks `(Ω - 1) * K` generated per job. -/
noncomputable def JobSpec.supportiveTasks (j : JobSpec) : ℝ :=
  (j.redundancyRatio - 1) * j.criticalTasks

lemma JobSpec.supportiveTasks_def (j : JobSpec) :
    j.supportiveTasks = (j.redundancyRatio - 1) * j.criticalTasks := rfl

theorem taskGenRate_sub_criticalTasks (j : JobSpec) :
    j.taskGenRate - j.criticalTasks = j.supportiveTasks := by
  rw [JobSpec.taskGenRate_def, JobSpec.supportiveTasks_def]
  ring

/-- Worker admissibility (no communication or encoding/decoding bottleneck):
`1 / E[T_p] ≤ 1 / E[T_enc], c_p / I_in, c_p / I_out, 1 / E[T_dec]`. -/
def IsAdmissibleWorker (w : WorkerNode) (j : JobSpec) : Prop :=
  w.serviceRate ≤ j.encRate ∧ w.serviceRate ≤ w.incomingRate j ∧
    w.serviceRate ≤ w.outgoingRate j ∧ w.serviceRate ≤ j.decRate

lemma isAdmissibleWorker_def (w : WorkerNode) (j : JobSpec) :
    IsAdmissibleWorker w j ↔
      w.serviceRate ≤ j.encRate ∧ w.serviceRate ≤ w.incomingRate j ∧
        w.serviceRate ≤ w.outgoingRate j ∧ w.serviceRate ≤ j.decRate := Iff.rfl

/-- Minimum-rate equivalence for worker admissibility. -/
theorem isAdmissibleWorker_iff_min (w : WorkerNode) (j : JobSpec) :
    IsAdmissibleWorker w j ↔
      w.serviceRate ≤
        min j.encRate (min (w.incomingRate j) (min (w.outgoingRate j) j.decRate)) := by
  rw [isAdmissibleWorker_def]
  simp only [le_min_iff]

/-- No-bottleneck assumption across all selected workers `p ∈ s`. -/
def NoBottleneck {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (j : JobSpec) : Prop :=
  ∀ p ∈ s, IsAdmissibleWorker (w p) j

lemma noBottleneck_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (j : JobSpec) :
    NoBottleneck s w j ↔ ∀ p ∈ s, IsAdmissibleWorker (w p) j := Iff.rfl

/-- Cluster-wide stability condition `lam ≤ ∑_{p ∈ s} 1 / E[T_p]`. -/
def IsSystemStable {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (lam : ℝ) : Prop :=
  lam ≤ ∑ p ∈ s, (w p).serviceRate

lemma isSystemStable_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (lam : ℝ) :
    IsSystemStable s w lam ↔ lam ≤ ∑ p ∈ s, (w p).serviceRate := Iff.rfl

/-- Per-worker stability condition `φ_p ≤ r_p^comp` for all `p ∈ s`. -/
def IsWorkerStable {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (lam : ℝ)
    (φ : ι → ℝ) : Prop :=
  ∀ p ∈ s, φ p ≤ (w p).scaledCompRate lam

lemma isWorkerStable_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode) (lam : ℝ)
    (φ : ι → ℝ) : IsWorkerStable s w lam φ ↔ ∀ p ∈ s, φ p ≤ (w p).scaledCompRate lam := Iff.rfl

private lemma scaledCompRate_eq_serviceRate_div (w : WorkerNode) (lam : ℝ) :
    w.scaledCompRate lam = w.serviceRate / lam := by
  rw [WorkerNode.scaledCompRate_def, WorkerNode.serviceRate_def]
  ring

/-- Per-worker stability together with `∑_{p ∈ s} φ_p = 1` implies cluster-wide stability. -/
theorem isSystemStable_of_isWorkerStable {ι : Type*} {s : Finset ι} (w : ι → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) {φ : ι → ℝ} (hsum : ∑ p ∈ s, φ p = 1)
    (hstab : IsWorkerStable s w lam φ) : IsSystemStable s w lam := by
  rw [isSystemStable_def]
  have hle : 1 ≤ ∑ p ∈ s, (w p).scaledCompRate lam :=
    hsum ▸ Finset.sum_le_sum fun p hp => (isWorkerStable_def s w lam φ).mp hstab p hp
  have hdiv : (∑ p ∈ s, (w p).scaledCompRate lam) = (∑ p ∈ s, (w p).serviceRate) / lam := by
    simp_rw [scaledCompRate_eq_serviceRate_div, ← Finset.sum_div]
  rw [hdiv, le_div_iff₀ hlam, one_mul] at hle
  exact hle

/-- Strict per-worker stability on a nonempty cluster implies strict cluster-wide stability
`lam < ∑_{p ∈ s} 1 / E[T_p]`. -/
theorem strict_systemStable_of_strict_workerStable {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) {lam : ℝ} (hlam : 0 < lam) {φ : ι → ℝ} (hsum : ∑ p ∈ s, φ p = 1)
    (hstab : ∀ p ∈ s, φ p < (w p).scaledCompRate lam) :
    lam < ∑ p ∈ s, (w p).serviceRate := by
  have hlt : 1 < ∑ p ∈ s, (w p).scaledCompRate lam :=
    hsum ▸ Finset.sum_lt_sum_of_nonempty hs fun p hp => hstab p hp
  have hdiv : (∑ p ∈ s, (w p).scaledCompRate lam) = (∑ p ∈ s, (w p).serviceRate) / lam := by
    simp_rw [scaledCompRate_eq_serviceRate_div, ← Finset.sum_div]
  rw [hdiv, lt_div_iff₀ hlam, one_mul] at hlt
  exact hlt

/-- Equivalence between `1 < ∑_{p ∈ s} r_p^comp` and strict cluster stability
`lam < ∑_{p ∈ s} 1 / E[T_p]` for positive arrival rate `lam`. -/
theorem one_lt_sum_scaledCompRate_iff {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) :
    1 < ∑ p ∈ s, (w p).scaledCompRate lam ↔ lam < ∑ p ∈ s, (w p).serviceRate := by
  have hdiv : (∑ p ∈ s, (w p).scaledCompRate lam) = (∑ p ∈ s, (w p).serviceRate) / lam := by
    simp_rw [scaledCompRate_eq_serviceRate_div, ← Finset.sum_div]
  rw [hdiv, lt_div_iff₀ hlam, one_mul]

end Assumptions

/-! ### Pollaczek–Khinchin Bridge and Cluster Delay Optimization -/

section QueueingOptimizationBridge

/-- Exact algebraic equivalence between the Pollaczek–Khinchin mean response time at thinned
arrival rate `lam * φ` and `workerCompDelayTerm`, together with subcritical traffic intensity
`ρ_p < 1`. -/
theorem mg1MeanResponseTime_scaledArrival_eq_workerCompDelayTerm (w : WorkerNode) {lam φ : ℝ}
    (hlam : 0 < lam) (hm : 0 < w.meanServiceTime) (hstab : φ < w.scaledCompRate lam) :
    mg1MeanResponseTime (lam * φ) w.serviceLaw =
      workerCompDelayTerm (w.scaledCompRate lam) (w.secondMomentCoeff lam) φ lam ∧
      mg1TrafficIntensity (lam * φ) w.serviceLaw < 1 := by
  have hml : 0 < w.meanServiceTime * lam := mul_pos hm hlam
  have hrcomp_sub : w.scaledCompRate lam - φ ≠ 0 := (sub_pos.mpr hstab).ne'
  have hrho_lt : lam * φ * w.meanServiceTime < 1 := by
    have h1 := (lt_div_iff₀ hml).mp (by simpa only [WorkerNode.scaledCompRate_def] using hstab)
    linarith
  have hrho : mg1TrafficIntensity (lam * φ) w.serviceLaw < 1 := by
    rw [mg1TrafficIntensity_def, ← WorkerNode.meanServiceTime_def]
    exact hrho_lt
  refine ⟨?_, hrho⟩
  rw [mg1MeanResponseTime_def, mg1MeanWaitFormula_def, mg1TrafficIntensity_def,
    workerCompDelayTerm_def, WorkerNode.scaledCompRate_def, WorkerNode.secondMomentCoeff_def,
    ← WorkerNode.meanServiceTime_def, ← WorkerNode.secondMomentServiceTime_def]
  have hsub1 : 1 - lam * φ * w.meanServiceTime ≠ 0 := (sub_pos.mpr hrho_lt).ne'
  have hsub2 : 1 / (w.meanServiceTime * lam) - φ ≠ 0 := by
    simpa only [WorkerNode.scaledCompRate_def] using hrcomp_sub
  field_simp [hlam.ne', hm.ne', hsub1, hsub2]

/-- True Pollaczek–Khinchin stationary waiting-time integral plus mean full-job service time
under arrival rate `lam * φ` equals `workerCompDelayTerm`. -/
theorem integral_id_add_mg1StationaryWait_worker {w : WorkerNode}
    [IsProbabilityMeasure w.serviceLaw] (hsupp : w.serviceLaw (Set.Iio 0) = 0)
    (hS2 : MemLp id 2 w.serviceLaw) {lam φ : ℝ} (hlam : 0 < lam) (hφ : 0 < φ)
    (hm : 0 < w.meanServiceTime) (hstab : φ < w.scaledCompRate lam) :
    (∫ x, x ∂(mg1StationaryWait (lam * φ) w.serviceLaw)) + w.meanServiceTime =
      workerCompDelayTerm (w.scaledCompRate lam) (w.secondMomentCoeff lam) φ lam := by
  have hbridge := mg1MeanResponseTime_scaledArrival_eq_workerCompDelayTerm w hlam hm hstab
  rw [WorkerNode.meanServiceTime_def,
    integral_id_add_mg1StationaryWait hsupp (mul_pos hlam hφ) hS2 hbridge.2]
  exact hbridge.1

/-- Pollaczek–Khinchin mean response time for the scaled service law `law(φ * T_p)` at arrival
rate `lam` equals `φ * workerCompDelayTerm`. -/
theorem mg1MeanResponseTime_scaledServiceLaw_eq_mul_delayTerm (w : WorkerNode) {lam φ : ℝ}
    (hlam : 0 < lam) (hm : 0 < w.meanServiceTime) (hstab : φ < w.scaledCompRate lam) :
    mg1MeanResponseTime lam (w.scaledServiceLaw φ) =
      φ * workerCompDelayTerm (w.scaledCompRate lam) (w.secondMomentCoeff lam) φ lam := by
  have hml : 0 < w.meanServiceTime * lam := mul_pos hm hlam
  have hrho_lt : lam * φ * w.meanServiceTime < 1 := by
    have h1 := (lt_div_iff₀ hml).mp (by simpa only [WorkerNode.scaledCompRate_def] using hstab)
    linarith
  have hsub1 : 1 - lam * φ * w.meanServiceTime ≠ 0 := (sub_pos.mpr hrho_lt).ne'
  have hsub2 : 1 / (w.meanServiceTime * lam) - φ ≠ 0 := by
    rw [← WorkerNode.scaledCompRate_def]
    exact (sub_pos.mpr hstab).ne'
  rw [mg1MeanResponseTime_def, mg1MeanWaitFormula_def, mg1TrafficIntensity_scaledServiceLaw,
    WorkerNode.workload_def, integral_scaledServiceLaw, integral_sq_scaledServiceLaw,
    workerCompDelayTerm_def, WorkerNode.scaledCompRate_def, WorkerNode.secondMomentCoeff_def]
  field_simp [hlam.ne', hm.ne', hsub1, hsub2]

/-- True Pollaczek–Khinchin stationary waiting-time plus expected scaled service time for
`law(φ * T_p)` under arrival rate `lam` equals `φ * workerCompDelayTerm`. -/
theorem integral_id_add_mg1StationaryWait_scaledServiceLaw {w : WorkerNode}
    [IsProbabilityMeasure w.serviceLaw] (hsupp : w.serviceLaw (Set.Iio 0) = 0)
    (hS2 : MemLp id 2 w.serviceLaw) {lam φ : ℝ} (hlam : 0 < lam) (hφ : 0 ≤ φ)
    (hm : 0 < w.meanServiceTime) (hstab : φ < w.scaledCompRate lam) :
    (∫ x, x ∂(mg1StationaryWait lam (w.scaledServiceLaw φ))) + φ * w.meanServiceTime =
      φ * workerCompDelayTerm (w.scaledCompRate lam) (w.secondMomentCoeff lam) φ lam := by
  have hProb : IsProbabilityMeasure (w.scaledServiceLaw φ) :=
    isProbabilityMeasure_scaledServiceLaw w φ
  have hsupp' : w.scaledServiceLaw φ (Set.Iio 0) = 0 := scaledServiceLaw_Iio_zero hsupp hφ
  have hS2' : MemLp id 2 (w.scaledServiceLaw φ) := memLp_two_scaledServiceLaw hS2 φ
  have hml : 0 < w.meanServiceTime * lam := mul_pos hm hlam
  have hrho : mg1TrafficIntensity lam (w.scaledServiceLaw φ) < 1 := by
    rw [mg1TrafficIntensity_scaledServiceLaw, WorkerNode.workload_def]
    have h1 := (lt_div_iff₀ hml).mp (by simpa only [WorkerNode.scaledCompRate_def] using hstab)
    linarith
  calc (∫ x, x ∂(mg1StationaryWait lam (w.scaledServiceLaw φ))) + φ * w.meanServiceTime
      = (∫ x, x ∂(mg1StationaryWait lam (w.scaledServiceLaw φ))) +
          (∫ x, x ∂(w.scaledServiceLaw φ)) := by rw [integral_scaledServiceLaw]
    _ = mg1MeanResponseTime lam (w.scaledServiceLaw φ) :=
        integral_id_add_mg1StationaryWait hsupp' hlam hS2' hrho
    _ = φ * workerCompDelayTerm (w.scaledCompRate lam) (w.secondMomentCoeff lam) φ lam :=
        mg1MeanResponseTime_scaledServiceLaw_eq_mul_delayTerm w hlam hm hstab

/-- Cluster average job computation delay `D_comp` expressed directly on workers `w`. -/
noncomputable def clusterAvgCompDelay {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  avgCompDelay s (fun p => (w p).scaledCompRate lam) (fun p => (w p).secondMomentCoeff lam)
    lam φ

lemma clusterAvgCompDelay_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (lam : ℝ) (φ : ι → ℝ) :
    clusterAvgCompDelay s w lam φ =
      avgCompDelay s (fun p => (w p).scaledCompRate lam) (fun p => (w p).secondMomentCoeff lam)
        lam φ := rfl

/-- Identification of `clusterAvgCompDelay` with `splitObjNoComm / (lam * |s|)`. -/
theorem clusterAvgCompDelay_eq_splitObjNoComm_div {ι : Type*} (s : Finset ι)
    (w : ι → WorkerNode) (lam : ℝ) (φ : ι → ℝ) :
    clusterAvgCompDelay s w lam φ =
      splitObjNoComm s (fun p => (w p).scaledCompRate lam)
        (fun p => (w p).secondMomentCoeff lam) φ / (lam * s.card) := by
  rw [clusterAvgCompDelay_def, avgCompDelay_def, splitObjNoComm_def]
  have hsum : (∑ p ∈ s, φ p * workerCompDelayTerm ((w p).scaledCompRate lam)
      ((w p).secondMomentCoeff lam) (φ p) lam) =
      (∑ p ∈ s, termObj ((w p).secondMomentCoeff lam) (1 / (w p).scaledCompRate lam)
        ((w p).scaledCompRate lam) (φ p)) / lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [workerCompDelayTerm_def, termObj_def]
    ring
  rw [hsum, div_div]

/-- `clusterAvgCompDelay` equals the cluster-averaged Pollaczek–Khinchin mean response time of
the scaled M/G/1 worker queues `law(φ_p * T_p)`. -/
theorem clusterAvgCompDelay_eq_avgMG1ResponseTime {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) {φ : ι → ℝ} (hm : ∀ p ∈ s, 0 < (w p).meanServiceTime)
    (hstab : ∀ p ∈ s, φ p < (w p).scaledCompRate lam) :
    clusterAvgCompDelay s w lam φ =
      (∑ p ∈ s, mg1MeanResponseTime lam ((w p).scaledServiceLaw (φ p))) / s.card := by
  rw [clusterAvgCompDelay_def, avgCompDelay_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  exact (mg1MeanResponseTime_scaledServiceLaw_eq_mul_delayTerm (w p) hlam (hm p hp)
    (hstab p hp)).symm

/-- `clusterAvgCompDelay` equals the cluster-averaged stationary waiting-time integral plus
expected scaled service time of the scaled M/G/1 worker queues. -/
theorem clusterAvgCompDelay_eq_integral_mg1StationaryWait {ι : Type*} (s : Finset ι)
    (w : ι → WorkerNode) {lam : ℝ} (hlam : 0 < lam) {φ : ι → ℝ}
    (hProb : ∀ p ∈ s, IsProbabilityMeasure (w p).serviceLaw)
    (hsupp : ∀ p ∈ s, (w p).serviceLaw (Set.Iio 0) = 0)
    (hS2 : ∀ p ∈ s, MemLp id 2 (w p).serviceLaw)
    (hm : ∀ p ∈ s, 0 < (w p).meanServiceTime) (hφ : ∀ p ∈ s, 0 ≤ φ p)
    (hstab : ∀ p ∈ s, φ p < (w p).scaledCompRate lam) :
    clusterAvgCompDelay s w lam φ =
      (∑ p ∈ s, ((∫ x, x ∂(mg1StationaryWait lam ((w p).scaledServiceLaw (φ p)))) +
        φ p * (w p).meanServiceTime)) / s.card := by
  rw [clusterAvgCompDelay_def, avgCompDelay_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hP := hProb p hp
  exact (integral_id_add_mg1StationaryWait_scaledServiceLaw (hsupp p hp) (hS2 p hp) hlam
    (hφ p hp) (hm p hp) (hstab p hp)).symm

/-- Cluster average job communication delay `D_comm` expressed directly on workers `w` and job
specification `j`. -/
noncomputable def clusterAvgCommDelay {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  avgCommDelay s (fun p => (w p).scaledCommRate j lam) lam φ

lemma clusterAvgCommDelay_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) :
    clusterAvgCommDelay s w j lam φ =
      avgCommDelay s (fun p => (w p).scaledCommRate j lam) lam φ := rfl

private lemma comm_term_eq_incoming_add_outgoing (c a b lam φ : ℝ) (hlam : lam ≠ 0) :
    φ / (lam * (c / ((a + b) * lam))) = φ * (a / c) + φ * (b / c) := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hab : a + b = 0
    · have hb : b = -a := by linarith
      simp [hb, neg_div]
    · field_simp [hlam, hc, hab]

/-- Decomposition of `clusterAvgCommDelay` into incoming (master-to-worker) and outgoing
(worker-to-fusion) communication delays. -/
theorem clusterAvgCommDelay_eq_incoming_add_outgoing {ι : Type*} (s : Finset ι)
    (w : ι → WorkerNode) (j : JobSpec) {lam : ℝ} (hlam : lam ≠ 0) (φ : ι → ℝ) :
    clusterAvgCommDelay s w j lam φ =
      (∑ p ∈ s, φ p * (j.inputSize / (w p).commRate)) / s.card +
        (∑ p ∈ s, φ p * (j.outputSize / (w p).commRate)) / s.card := by
  rw [clusterAvgCommDelay_def, avgCommDelay_def]
  have hsum : ∑ p ∈ s, φ p / (lam * (w p).scaledCommRate j lam) =
      ∑ p ∈ s, (φ p * (j.inputSize / (w p).commRate) +
        φ p * (j.outputSize / (w p).commRate)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [WorkerNode.scaledCommRate_def]
    exact comm_term_eq_incoming_add_outgoing (w p).commRate j.inputSize j.outputSize lam (φ p)
      hlam
  rw [hsum, Finset.sum_add_distrib, add_div]

/-- Average job execution delay `D_exe = D_comp + D_comm + E[T_enc] + E[T_dec]`. -/
noncomputable def clusterAvgExecDelay {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  clusterAvgCompDelay s w lam φ + clusterAvgCommDelay s w j lam φ + j.encTime + j.decTime

lemma clusterAvgExecDelay_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) :
    clusterAvgExecDelay s w j lam φ =
      clusterAvgCompDelay s w lam φ + clusterAvgCommDelay s w j lam φ +
        j.encTime + j.decTime := rfl

/-- Literally printed average job execution delay `D_comp + D_comm + E[T_enc] + E[T_enc]` in
the source formula. -/
noncomputable def printedAvgExecDelay {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) : ℝ :=
  clusterAvgCompDelay s w lam φ + clusterAvgCommDelay s w j lam φ + j.encTime + j.encTime

lemma printedAvgExecDelay_def {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) :
    printedAvgExecDelay s w j lam φ =
      clusterAvgCompDelay s w lam φ + clusterAvgCommDelay s w j lam φ +
        j.encTime + j.encTime := rfl

/-- Identification of `clusterAvgExecDelay` with `OptimalSplit.avgExecDelay`. -/
theorem clusterAvgExecDelay_eq_avgExecDelay {ι : Type*} (s : Finset ι) (w : ι → WorkerNode)
    (j : JobSpec) (lam : ℝ) (φ : ι → ℝ) :
    clusterAvgExecDelay s w j lam φ =
      avgExecDelay s (fun p => (w p).scaledCompRate lam) (fun p => (w p).scaledCommRate j lam)
        (fun p => (w p).secondMomentCoeff lam) lam j.encTime j.decTime φ := by
  rw [clusterAvgExecDelay_def, clusterAvgCompDelay_def, clusterAvgCommDelay_def,
    avgExecDelay_def]

/-- Minimizing `clusterAvgExecDelay` over any feasible set `F` is equivalent to minimizing
`OptimalSplit.splitObj` when `0 < lam` and `s` is nonempty. -/
theorem isMinOn_clusterAvgExecDelay_iff_splitObj {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (F : Set (ι → ℝ)) (φ : ι → ℝ) :
    IsMinOn (clusterAvgExecDelay s w j lam) F φ ↔
      IsMinOn (splitObj s (fun p => (w p).scaledCompRate lam)
        (fun p => (w p).scaledCommRate j lam) (fun p => (w p).secondMomentCoeff lam)) F φ := by
  have hfun : clusterAvgExecDelay s w j lam =
      avgExecDelay s (fun p => (w p).scaledCompRate lam) (fun p => (w p).scaledCommRate j lam)
        (fun p => (w p).secondMomentCoeff lam) lam j.encTime j.decTime :=
    funext fun ψ => clusterAvgExecDelay_eq_avgExecDelay s w j lam ψ
  rw [hfun]
  exact isMinOn_avgExecDelay_iff_splitObj hs hlam F φ

/-- KKT multiplier sufficiency for `clusterAvgExecDelay`: any `η` with unit coordinate sum
yields a feasible global minimizer of `clusterAvgExecDelay`. -/
theorem isMinOn_clusterAvgExecDelay_of_sum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (hProb : ∀ p ∈ s, IsProbabilityMeasure (w p).serviceLaw)
    (hS2 : ∀ p ∈ s, MemLp id 2 (w p).serviceLaw) (hm : ∀ p ∈ s, 0 < (w p).meanServiceTime)
    {φLo : ι → ℝ} (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < (w p).scaledCompRate lam) {η : ℝ}
    (hsum : optSplitSum s (fun p => (w p).scaledCompRate lam)
      (fun p => (w p).scaledCommRate j lam) (fun p => (w p).secondMomentCoeff lam) φLo η = 1) :
    let φStar := fun p => optSplitCoord ((w p).scaledCompRate lam)
      ((w p).scaledCommRate j lam) ((w p).secondMomentCoeff lam) (φLo p) η
    IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo φStar ∧
      IsMinOn (clusterAvgExecDelay s w j lam)
        {φ | IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo φ} φStar := by
  have ha : ∀ p ∈ s, 0 < (w p).secondMomentCoeff lam := fun p hp =>
    @secondMomentCoeff_pos (w p) (hProb p hp) (hS2 p hp) lam hlam (hm p hp)
  obtain ⟨hfeas, hmin⟩ := isMinOn_optSplitCoord_of_sum_eq_one s ha hLo hsum
  exact ⟨hfeas, (isMinOn_clusterAvgExecDelay_iff_splitObj hs w j hlam _ _).mpr hmin⟩

/-- Existence and uniqueness (up to agreement on `s`) of the optimal load split minimizing
`clusterAvgExecDelay` over `IsSplitFeasible`. -/
theorem existsUnique_min_clusterAvgExecDelay {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w : ι → WorkerNode) (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (hProb : ∀ p ∈ s, IsProbabilityMeasure (w p).serviceLaw)
    (hS2 : ∀ p ∈ s, MemLp id 2 (w p).serviceLaw) (hm : ∀ p ∈ s, 0 < (w p).meanServiceTime)
    {φLo : ι → ℝ} (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < (w p).scaledCompRate lam)
    (hsumLo : ∑ p ∈ s, φLo p ≤ 1) (hstab : lam < ∑ p ∈ s, (w p).serviceRate) :
    ∃ φStar : ι → ℝ,
      IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo φStar ∧
      IsMinOn (clusterAvgExecDelay s w j lam)
        {φ | IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo φ} φStar ∧
      ∀ φ, IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo φ →
        IsMinOn (clusterAvgExecDelay s w j lam)
          {ψ | IsSplitFeasible s (fun p => (w p).scaledCompRate lam) φLo ψ} φ →
        Set.EqOn φ φStar s := by
  have ha : ∀ p ∈ s, 0 < (w p).secondMomentCoeff lam := fun p hp =>
    @secondMomentCoeff_pos (w p) (hProb p hp) (hS2 p hp) lam hlam (hm p hp)
  have hsumR : 1 < ∑ p ∈ s, (w p).scaledCompRate lam :=
    (one_lt_sum_scaledCompRate_iff s w hlam).mpr hstab
  obtain ⟨φStar, hfeas, hmin, huniq⟩ := existsUnique_min_splitObj hs ha hLo hsumLo hsumR
  refine ⟨φStar, hfeas, (isMinOn_clusterAvgExecDelay_iff_splitObj hs w j hlam _ _).mpr hmin, ?_⟩
  exact fun φ hφ hφmin =>
    huniq φ hφ ((isMinOn_clusterAvgExecDelay_iff_splitObj hs w j hlam _ _).mp hφmin)

/-- Convergence of the optimal water-filling split on heterogeneous workers to the
zero-communication optimal split as transmission capacities `c_p → ∞`. -/
theorem tendsto_clusterOptSplit_noComm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (wBase : ι → WorkerNode) (cFam : ℝ → ι → ℝ) (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (hIO : 0 < j.inputSize + j.outputSize)
    (hProb : ∀ p ∈ s, IsProbabilityMeasure (wBase p).serviceLaw)
    (hS2 : ∀ p ∈ s, MemLp id 2 (wBase p).serviceLaw)
    (hm : ∀ p ∈ s, 0 < (wBase p).meanServiceTime)
    {φLo : ι → ℝ} (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < (wBase p).scaledCompRate lam)
    (hsumLo : ∑ p ∈ s, φLo p < 1) {η₀ : ℝ}
    (hη₀ : optSplitNoCommSum s (fun p => (wBase p).scaledCompRate lam)
      (fun p => (wBase p).secondMomentCoeff lam) φLo η₀ = 1)
    (hc : ∀ᶠ c in atTop, ∀ p ∈ s, c ≤ cFam c p)
    {η : ℝ → ℝ}
    (hη : ∀ᶠ c in atTop, optSplitSum s (fun p => (wBase p).scaledCompRate lam)
      (fun p => (⟨cFam c p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
      (fun p => (wBase p).secondMomentCoeff lam) φLo (η c) = 1) :
    ∀ p ∈ s, Tendsto (fun c : ℝ => optSplitCoord ((wBase p).scaledCompRate lam)
      ((⟨cFam c p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
      ((wBase p).secondMomentCoeff lam) (φLo p) (η c)) atTop
      (𝓝 (optSplitNoCommCoord ((wBase p).scaledCompRate lam)
        ((wBase p).secondMomentCoeff lam) (φLo p) η₀)) := by
  have ha : ∀ p ∈ s, 0 < (wBase p).secondMomentCoeff lam := fun p hp =>
    @secondMomentCoeff_pos (wBase p) (hProb p hp) (hS2 p hp) lam hlam (hm p hp)
  let κ : ℝ := (j.inputSize + j.outputSize) * lam
  have hκ : 0 < κ := mul_pos hIO hlam
  have hmul_tendsto : Tendsto (fun u : ℝ => κ * u) atTop atTop :=
    Tendsto.const_mul_atTop hκ tendsto_id
  have hrComm : ∀ᶠ u in atTop, ∀ p ∈ s,
      u ≤ (⟨cFam (κ * u) p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam := by
    filter_upwards [hmul_tendsto.eventually hc] with u hu p hp
    rw [WorkerNode.scaledCommRate_def]
    exact (le_div_iff₀ hκ).mpr (by simpa only [mul_comm κ u] using hu p hp)
  have hη' : ∀ᶠ u in atTop, optSplitSum s (fun p => (wBase p).scaledCompRate lam)
      (fun p => (⟨cFam (κ * u) p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
      (fun p => (wBase p).secondMomentCoeff lam) φLo (η (κ * u)) = 1 :=
    hmul_tendsto.eventually hη
  have ht := tendsto_optSplit_noComm hs ha hLo hsumLo hη₀ hrComm hη'
  have hdiv_tendsto : Tendsto (fun c : ℝ => c / κ) atTop atTop :=
    Tendsto.atTop_div_const hκ tendsto_id
  intro p hp
  refine ((ht p hp).comp hdiv_tendsto).congr fun c => ?_
  dsimp only [Function.comp_apply]
  rw [mul_div_cancel₀ c hκ.ne']

/-- Existential zero-communication convergence corollary on heterogeneous workers: under strict
system stability `lam < ∑ 1 / E[T_p]` and `∑ φLo < 1`, the optimal splits for `cFam c` exist
and converge coordinatewise to the zero-communication optimal split as `c_p → ∞`. -/
theorem exists_clusterOptSplit_tendsto_noComm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (wBase : ι → WorkerNode) (cFam : ℝ → ι → ℝ) (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (hIO : 0 < j.inputSize + j.outputSize)
    (hProb : ∀ p ∈ s, IsProbabilityMeasure (wBase p).serviceLaw)
    (hS2 : ∀ p ∈ s, MemLp id 2 (wBase p).serviceLaw)
    (hm : ∀ p ∈ s, 0 < (wBase p).meanServiceTime)
    {φLo : ι → ℝ} (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < (wBase p).scaledCompRate lam)
    (hsumLo : ∑ p ∈ s, φLo p < 1) (hstab : lam < ∑ p ∈ s, (wBase p).serviceRate)
    (hc : ∀ᶠ c in atTop, ∀ p ∈ s, c ≤ cFam c p) :
    ∃ (φ₀ : ι → ℝ) (φ : ℝ → ι → ℝ),
      IsSplitFeasible s (fun p => (wBase p).scaledCompRate lam) φLo φ₀ ∧
      IsMinOn (clusterAvgCompDelay s wBase lam)
        {ψ | IsSplitFeasible s (fun p => (wBase p).scaledCompRate lam) φLo ψ} φ₀ ∧
      (∀ c : ℝ,
        IsSplitFeasible s (fun p => (wBase p).scaledCompRate lam) φLo (φ c) ∧
        IsMinOn (clusterAvgExecDelay s (fun p => ⟨cFam c p, (wBase p).serviceLaw⟩) j lam)
          {ψ | IsSplitFeasible s (fun p => (wBase p).scaledCompRate lam) φLo ψ} (φ c)) ∧
      ∀ p ∈ s, Tendsto (fun c : ℝ => φ c p) atTop (𝓝 (φ₀ p)) := by
  have ha : ∀ p ∈ s, 0 < (wBase p).secondMomentCoeff lam := fun p hp =>
    @secondMomentCoeff_pos (wBase p) (hProb p hp) (hS2 p hp) lam hlam (hm p hp)
  have hsumR : 1 < ∑ p ∈ s, (wBase p).scaledCompRate lam :=
    (one_lt_sum_scaledCompRate_iff s wBase hlam).mpr hstab
  obtain ⟨η₀, hη₀⟩ := exists_optSplitNoCommSum_eq_one hs ha hLo hsumLo.le hsumR
  obtain ⟨hfeas₀, hmin₀⟩ := isMinOn_optSplitNoCommCoord_of_sum_eq_one s ha hLo hη₀
  have hmin₀' : IsMinOn (clusterAvgCompDelay s wBase lam)
      {ψ | IsSplitFeasible s (fun p => (wBase p).scaledCompRate lam) φLo ψ}
      (fun p => optSplitNoCommCoord ((wBase p).scaledCompRate lam)
        ((wBase p).secondMomentCoeff lam) (φLo p) η₀) := fun ψ hψ => by
    have hden : 0 < lam * s.card := mul_pos hlam (Nat.cast_pos.mpr hs.card_pos)
    change clusterAvgCompDelay s wBase lam _ ≤ clusterAvgCompDelay s wBase lam ψ
    rw [clusterAvgCompDelay_eq_splitObjNoComm_div, clusterAvgCompDelay_eq_splitObjNoComm_div]
    exact div_le_div_of_nonneg_right (hmin₀ hψ) hden.le
  have hex : ∀ c : ℝ, ∃ ηc : ℝ, optSplitSum s (fun p => (wBase p).scaledCompRate lam)
      (fun p => (⟨cFam c p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
      (fun p => (wBase p).secondMomentCoeff lam) φLo ηc = 1 :=
    fun c => exists_optSplitSum_eq_one hs ha hLo hsumLo.le hsumR
  let η : ℝ → ℝ := fun c => Classical.choose (hex c)
  have hη : ∀ c : ℝ, optSplitSum s (fun p => (wBase p).scaledCompRate lam)
      (fun p => (⟨cFam c p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
      (fun p => (wBase p).secondMomentCoeff lam) φLo (η c) = 1 :=
    fun c => Classical.choose_spec (hex c)
  let φ : ℝ → ι → ℝ := fun c p => optSplitCoord ((wBase p).scaledCompRate lam)
    ((⟨cFam c p, (wBase p).serviceLaw⟩ : WorkerNode).scaledCommRate j lam)
    ((wBase p).secondMomentCoeff lam) (φLo p) (η c)
  refine ⟨_, φ, hfeas₀, hmin₀', fun c => ?_, ?_⟩
  · exact isMinOn_clusterAvgExecDelay_of_sum_eq_one hs
      (fun p => ⟨cFam c p, (wBase p).serviceLaw⟩) j hlam hProb hS2 hm hLo (hη c)
  · exact tendsto_clusterOptSplit_noComm hs wBase cFam j hlam hIO hProb hS2 hm hLo hsumLo hη₀
      hc (Eventually.of_forall hη)

end QueueingOptimizationBridge

/-! ### Exponential ($M/M/1$) Workers, Prefix Instantiation, and Concrete Witnesses -/

section MM1AndWitnesses

/-- Exponential-service ($M/M/1$) worker node with service rate `μ` and transmission rate `c`. -/
noncomputable def mm1Worker (μ c : ℝ) : WorkerNode := ⟨c, expMeasure μ⟩

lemma mm1Worker_def (μ c : ℝ) : mm1Worker μ c = ⟨c, expMeasure μ⟩ := rfl

@[simp, grind =]
lemma mm1Worker_commRate (μ c : ℝ) : (mm1Worker μ c).commRate = c := rfl

@[simp, grind =]
lemma mm1Worker_serviceLaw (μ c : ℝ) : (mm1Worker μ c).serviceLaw = expMeasure μ := rfl

theorem mm1Worker_isProbabilityMeasure {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    IsProbabilityMeasure (mm1Worker μ c).serviceLaw := isProbabilityMeasure_expMeasure hμ

theorem mm1Worker_meanServiceTime {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    (mm1Worker μ c).meanServiceTime = μ⁻¹ := by
  rw [WorkerNode.meanServiceTime_def, mm1Worker_serviceLaw, integral_id_expMeasure hμ]

theorem mm1Worker_secondMomentServiceTime {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    (mm1Worker μ c).secondMomentServiceTime = 2 / μ ^ 2 := by
  rw [WorkerNode.secondMomentServiceTime_def, mm1Worker_serviceLaw, integral_sq_expMeasure hμ]

theorem mm1Worker_serviceRate {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    (mm1Worker μ c).serviceRate = μ := by
  rw [WorkerNode.serviceRate_def, mm1Worker_meanServiceTime hμ c, one_div, inv_inv]

theorem mm1Worker_scaledCompRate {μ : ℝ} (hμ : 0 < μ) (c lam : ℝ) :
    (mm1Worker μ c).scaledCompRate lam = μ / lam := by
  rw [WorkerNode.scaledCompRate_def, mm1Worker_meanServiceTime hμ c]
  by_cases hlam : lam = 0
  · simp [hlam]
  · field_simp [hμ.ne', hlam]

theorem mm1Worker_secondMomentCoeff {μ : ℝ} (hμ : 0 < μ) (c lam : ℝ) :
    (mm1Worker μ c).secondMomentCoeff lam = lam / μ := by
  rw [WorkerNode.secondMomentCoeff_def, mm1Worker_secondMomentServiceTime hμ c,
    mm1Worker_meanServiceTime hμ c]
  field_simp [hμ.ne']

theorem mm1Worker_secondMomentCoeff_eq_inv_scaledCompRate {μ : ℝ} (hμ : 0 < μ) (c lam : ℝ) :
    (mm1Worker μ c).secondMomentCoeff lam = 1 / (mm1Worker μ c).scaledCompRate lam := by
  rw [mm1Worker_secondMomentCoeff hμ c lam, mm1Worker_scaledCompRate hμ c lam, one_div_div]

theorem mm1Worker_compDelayTerm {μ c lam φ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hstab : φ < (mm1Worker μ c).scaledCompRate lam) :
    workerCompDelayTerm ((mm1Worker μ c).scaledCompRate lam)
      ((mm1Worker μ c).secondMomentCoeff lam) φ lam = (μ - lam * φ)⁻¹ := by
  rw [mm1Worker_scaledCompRate hμ c lam] at hstab
  have hsub : μ - lam * φ ≠ 0 := by have := (lt_div_iff₀ hlam).mp hstab; linarith
  have hsub' : μ / lam - φ ≠ 0 := (sub_pos.mpr hstab).ne'
  rw [workerCompDelayTerm_def, mm1Worker_scaledCompRate hμ c lam,
    mm1Worker_secondMomentCoeff hμ c lam]
  field_simp [hμ.ne', hlam.ne', hsub, hsub']; ring

theorem integral_id_add_mg1StationaryWait_mm1Worker {μ c lam φ : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (hφ : 0 < φ) (hstab : φ < (mm1Worker μ c).scaledCompRate lam) :
    (∫ x, x ∂(mg1StationaryWait (lam * φ) (mm1Worker μ c).serviceLaw)) +
      (mm1Worker μ c).meanServiceTime = (μ - lam * φ)⁻¹ := by
  rw [mm1Worker_scaledCompRate hμ c lam] at hstab
  have hlt : lam * φ < μ := by have := (lt_div_iff₀ hlam).mp hstab; linarith
  rw [mm1Worker_serviceLaw, WorkerNode.meanServiceTime_def, mm1Worker_serviceLaw,
    integral_id_add_mg1StationaryWait_expMeasure (mul_pos hlam hφ) hlt]

theorem integral_id_add_mg1StationaryWait_scaled_mm1Worker {μ c lam φ : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (hφ : 0 < φ) (hstab : φ < (mm1Worker μ c).scaledCompRate lam) :
    (∫ x, x ∂(mg1StationaryWait lam ((mm1Worker μ c).scaledServiceLaw φ))) +
      φ * (mm1Worker μ c).meanServiceTime = φ * (μ - lam * φ)⁻¹ := by
  have hProb : IsProbabilityMeasure (mm1Worker μ c).serviceLaw :=
    mm1Worker_isProbabilityMeasure hμ c
  have hsupp : (mm1Worker μ c).serviceLaw (Set.Iio 0) = 0 := by
    rw [mm1Worker_serviceLaw]
    exact measure_mono_null (fun x hx => not_lt.mpr (le_of_lt hx))
      (ae_iff.mp (ae_pos_expMeasure μ))
  have hS2 : MemLp id 2 (mm1Worker μ c).serviceLaw := by
    rw [mm1Worker_serviceLaw]; exact memLp_id_expMeasure hμ
  have hm : 0 < (mm1Worker μ c).meanServiceTime := by
    rw [mm1Worker_meanServiceTime hμ c]; exact inv_pos.mpr hμ
  rw [integral_id_add_mg1StationaryWait_scaledServiceLaw hsupp hS2 hlam hφ.le hm hstab,
    mm1Worker_compDelayTerm hμ hlam hstab]

/-- Specialization of the water-filling optimal split coordinate `optSplitCoord` to an $M/M/1$
worker node `mm1Worker μ c`. -/
theorem optSplitCoord_mm1Worker {μ : ℝ} (hμ : 0 < μ) (c : ℝ) (j : JobSpec) (lam φLo η : ℝ) :
    let w := mm1Worker μ c
    optSplitCoord (w.scaledCompRate lam) (w.scaledCommRate j lam) (w.secondMomentCoeff lam)
      φLo η =
      if 1 / w.scaledCommRate j lam < η then
        max (w.scaledCompRate lam *
          (1 - Real.sqrt ((1 / w.scaledCompRate lam) / (η - 1 / w.scaledCommRate j lam)))) φLo
      else φLo := by
  intro w
  rw [mm1Worker_secondMomentCoeff_eq_inv_scaledCompRate hμ c lam]
  exact optSplitCoord_mm1 (w.scaledCompRate lam) (w.scaledCommRate j lam) φLo η

/-- Instantiation of the repaired zero-communication $M/M/1$ prefix theorem on a finite
cluster `w : Fin P → WorkerNode` built from `mm1Worker` nodes. -/
theorem optSplitNoComm_mm1Worker_repaired_const {P : ℕ} (hP : 0 < P)
    (μ c : Fin P → ℝ) (hμ : ∀ p : Fin P, 0 < μ p) {lam φLo : ℝ} (hlam : 0 < lam)
    (hφLo : 0 ≤ φLo) (hr_gt : ∀ p : Fin P, φLo < (mm1Worker (μ p) (c p)).scaledCompRate lam)
    (hr_sort : ∀ i j : Fin P, i ≤ j → μ j ≤ μ i) (hsumLo : (P : ℝ) * φLo < 1)
    (hstab : lam < ∑ p : Fin P, (mm1Worker (μ p) (c p)).serviceRate) :
    let w : Fin P → WorkerNode := fun p => mm1Worker (μ p) (c p)
    let r : ℕ → ℝ := fun n => if hn : n < P then (w ⟨n, hn⟩).scaledCompRate lam else 0
    ∃! pStar : ℕ, (1 ≤ pStar ∧ pStar ≤ P) ∧
      (1 < ∑ n ∈ Finset.range pStar, r n + ((P - pStar : ℕ) : ℝ) * φLo) ∧
      mm1Threshold (r (pStar - 1)) φLo < etaPrefix P r (fun _ => φLo) pStar ∧
      (pStar = P ∨ etaPrefix P r (fun _ => φLo) pStar ≤ mm1Threshold (r pStar) φLo) ∧
      let η := etaPrefix P r (fun _ => φLo) pStar
      let φStar : Fin P → ℝ := fun p =>
        if p.1 < pStar then r p.1 * (1 - Real.sqrt (1 / (η * r p.1))) else φLo
      IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) φStar ∧
      IsMinOn (clusterAvgCompDelay Finset.univ w lam)
        {φ | IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) φ}
        φStar ∧
      ∀ φ, IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) φ →
        IsMinOn (clusterAvgCompDelay Finset.univ w lam)
          {ψ | IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) ψ}
          φ → φ = φStar := by
  intro w r
  have hr_gt' : ∀ n < P, φLo < r n := fun n hn => by
    simp only [r, dite_eq_left hn]; exact hr_gt ⟨n, hn⟩
  have hr_sort' : ∀ i j, i ≤ j → j < P → r j ≤ r i := fun i j hij hj => by
    have hi : i < P := lt_of_le_of_lt hij hj
    simp only [r, dite_eq_left hi, dite_eq_left hj, w, mm1Worker_scaledCompRate (hμ ⟨i, hi⟩),
      mm1Worker_scaledCompRate (hμ ⟨j, hj⟩)]
    exact div_le_div_of_nonneg_right (hr_sort ⟨i, hi⟩ ⟨j, hj⟩ hij) hlam.le
  have hsumR : 1 < ∑ n ∈ Finset.range P, r n := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => r n) P]
    simpa [r] using (one_lt_sum_scaledCompRate_iff Finset.univ w hlam).mpr hstab
  obtain ⟨pStar, hpProp, hpUniq⟩ :=
    optSplitNoComm_mm1_repaired_const hP r hφLo hr_gt' hr_sort' hsumLo hsumR
  obtain ⟨hp_bnds, hden, hlb, hub, hfeas_r, hmin_r, huniq_r⟩ := hpProp
  let η := etaPrefix P r (fun _ => φLo) pStar
  let φNat : ℕ → ℝ := fun n => if n < pStar then r n * (1 - Real.sqrt (1 / (η * r n))) else φLo
  let φStar : Fin P → ℝ := fun p => φNat p.1
  have hcoeff_fin : ∀ p : Fin P, (w p).secondMomentCoeff lam = 1 / (w p).scaledCompRate lam :=
    fun p => mm1Worker_secondMomentCoeff_eq_inv_scaledCompRate (hμ p) (c p) lam
  have hext_obj : ∀ ψ : Fin P → ℝ, splitObjNoComm (Finset.range P) r (fun n => 1 / r n)
        (fun n => if hn : n < P then ψ ⟨n, hn⟩ else φLo) =
        splitObjNoComm Finset.univ (fun p => (w p).scaledCompRate lam)
          (fun p => (w p).secondMomentCoeff lam) ψ := fun ψ => by
    rw [splitObjNoComm_def, splitObjNoComm_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ => by simp [r, dite_eq_left p.isLt, hcoeff_fin p]
  have hext_feas : ∀ ψ : Fin P → ℝ,
      IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) ψ ↔
        IsSplitFeasible (Finset.range P) r (fun _ => φLo)
          (fun n => if hn : n < P then ψ ⟨n, hn⟩ else φLo) := fun ψ => by
    rw [isSplitFeasible_def, isSplitFeasible_def]; constructor
    · rintro ⟨h1, h2⟩; refine ⟨fun n hn => ?_, ?_⟩
      · have hn' := Finset.mem_range.mp hn
        simpa [r, dite_eq_left hn'] using h1 ⟨n, hn'⟩ (Finset.mem_univ _)
      · rw [← Fin.sum_univ_eq_sum_range]; simpa using h2
    · rintro ⟨h1, h2⟩; refine ⟨fun p _ => ?_, ?_⟩
      · simpa [r, dite_eq_left p.isLt] using h1 p.1 (Finset.mem_range.mpr p.isLt)
      · rw [← Fin.sum_univ_eq_sum_range] at h2; simpa using h2
  have hden_pos : 0 < lam * P := mul_pos hlam (Nat.cast_pos.mpr hP)
  have hfeas_fin : IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo)
      φStar := by
    rw [hext_feas]
    refine ⟨fun n hn => ?_, ?_⟩
    · have hn' := Finset.mem_range.mp hn
      simpa [φStar, φNat, dite_eq_left hn'] using hfeas_r.1 n hn
    · rw [← Fin.sum_univ_eq_sum_range]
      calc ∑ p : Fin P, (if p.1 < P then φStar ⟨p.1, p.isLt⟩ else φLo)
          = ∑ p : Fin P, φNat p.1 := Finset.sum_congr rfl fun p _ => by simp [φStar]
        _ = ∑ n ∈ Finset.range P, φNat n := Fin.sum_univ_eq_sum_range φNat P
        _ = 1 := hfeas_r.2
  have hmin_fin : IsMinOn (clusterAvgCompDelay Finset.univ w lam)
      {φ | IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam) (fun _ => φLo) φ}
      φStar := fun ψ hψ => by
    have hle_nat := hmin_r ((hext_feas ψ).mp hψ)
    have heq_star : splitObjNoComm Finset.univ (fun p => (w p).scaledCompRate lam)
        (fun p => (w p).secondMomentCoeff lam) φStar =
        splitObjNoComm (Finset.range P) r (fun n => 1 / r n) φNat := by
      rw [splitObjNoComm_def, splitObjNoComm_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun p _ => by simp [φStar, r, dite_eq_left p.isLt, hcoeff_fin p]
    change clusterAvgCompDelay Finset.univ w lam φStar ≤ clusterAvgCompDelay Finset.univ w lam ψ
    rw [clusterAvgCompDelay_eq_splitObjNoComm_div, clusterAvgCompDelay_eq_splitObjNoComm_div,
      Finset.card_univ, Fintype.card_fin, heq_star, ← hext_obj ψ]
    exact div_le_div_of_nonneg_right hle_nat hden_pos.le
  refine ⟨pStar, ⟨hp_bnds, hden, hlb, hub, hfeas_fin, hmin_fin, fun ψ hψ hψmin => ?_⟩, ?_⟩
  · let ψNat : ℕ → ℝ := fun n => if hn : n < P then ψ ⟨n, hn⟩ else φLo
    have hmin_nat : IsMinOn (splitObjNoComm (Finset.range P) r (fun n => 1 / r n))
        {ξ | IsSplitFeasible (Finset.range P) r (fun _ => φLo) ξ} ψNat := fun ξ hξ => by
      let ξFin : Fin P → ℝ := fun p => ξ p.1
      have hξ_fin : IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate lam)
          (fun _ => φLo) ξFin := by
        rw [isSplitFeasible_def]
        refine ⟨fun p _ => ?_, ?_⟩
        · have hmem := hξ.1 p.1 (Finset.mem_range.mpr p.isLt)
          dsimp only [r] at hmem
          rw [dite_eq_left p.isLt] at hmem
          exact hmem
        · rw [Fin.sum_univ_eq_sum_range (fun n => ξ n) P]
          exact hξ.2
      have hle : clusterAvgCompDelay Finset.univ w lam ψ ≤
          clusterAvgCompDelay Finset.univ w lam ξFin := hψmin hξ_fin
      change splitObjNoComm (Finset.range P) r (fun n => 1 / r n) ψNat ≤
        splitObjNoComm (Finset.range P) r (fun n => 1 / r n) ξ
      rw [clusterAvgCompDelay_eq_splitObjNoComm_div, clusterAvgCompDelay_eq_splitObjNoComm_div,
        Finset.card_univ, Fintype.card_fin, div_le_div_iff_of_pos_right hden_pos] at hle
      have hobj_ξ : splitObjNoComm Finset.univ (fun p => (w p).scaledCompRate lam)
          (fun p => (w p).secondMomentCoeff lam) ξFin =
          splitObjNoComm (Finset.range P) r (fun n => 1 / r n) ξ := by
        rw [splitObjNoComm_def, splitObjNoComm_def, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun p _ => by simp [ξFin, r, dite_eq_left p.isLt, hcoeff_fin p]
      rwa [← hext_obj ψ, hobj_ξ] at hle
    have heq_on := huniq_r ψNat ((hext_feas ψ).mp hψ) hmin_nat
    ext p
    simpa [ψNat, dite_eq_left p.isLt, φStar] using heq_on (Finset.mem_range.mpr p.isLt)
  · rintro p' ⟨hp'_bnds, hden', hlb', hub', _, _, _⟩
    have hden'' : 1 < ∑ n ∈ Finset.range p', r n + ∑ _n ∈ Finset.Ico p' P, φLo := by
      simpa [Nat.card_Ico, nsmul_eq_mul] using hden'
    exact hpUniq p' ⟨hp'_bnds, hden', hlb', hub', by
      have hm := isMinOn_of_mm1_cutoff r (fun _ => φLo) (fun n hn => ⟨hφLo, hr_gt' n hn⟩)
        (fun i j hij hj => (strictAntiOn_mm1Threshold hφLo).antitoneOn (hr_gt' j hj)
          (hr_gt' i (lt_of_le_of_lt hij hj)) (hr_sort' i j hij hj))
        hp'_bnds.1 hp'_bnds.2 hden'' hlb' hub'
      have hs : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP⟩
      have ha_r : ∀ n ∈ Finset.range P, 0 < 1 / r n := fun n hn =>
        one_div_pos.mpr (lt_of_le_of_lt hφLo (hr_gt' n (Finset.mem_range.mp hn)))
      have hLo_r : ∀ n ∈ Finset.range P, 0 ≤ φLo ∧ φLo < r n := fun n hn =>
        ⟨hφLo, hr_gt' n (Finset.mem_range.mp hn)⟩
      have hsumLo_r : ∑ _n ∈ Finset.range P, φLo ≤ 1 := by
        simpa [nsmul_eq_mul] using hsumLo.le
      obtain ⟨φ0, _, _, huniq0⟩ :=
        existsUnique_min_splitObjNoComm hs ha_r hLo_r hsumLo_r hsumR
      refine ⟨hm.1, hm.2, fun ξ hξ hξmin => ?_⟩
      exact (huniq0 ξ hξ hξmin).trans (huniq0 _ hm.1 hm.2).symm⟩

/-- Concrete 2-worker heterogeneous `mm1Worker` witness (`expMeasure 2`, `expMeasure 1`) at
`lam = 1`, `φLo = 0`: verifies stability, exact optimal zero-communication split
`φ* = (2√2 - 2, 3 - 2√2)`, Pollaczek–Khinchin stationary waiting-time integral identities, and
strict delay reduction over the uniform split `(1/2, 1/2)`. -/
theorem twoWorker_mm1_optimalSplit_witness :
    let w : Fin 2 → WorkerNode := fun p => if p = 0 then mm1Worker 2 10 else mm1Worker 1 10
    let φStar : Fin 2 → ℝ := fun p => if p = 0 then 2 * Real.sqrt 2 - 2 else 3 - 2 * Real.sqrt 2
    let φUnif : Fin 2 → ℝ := fun _ => 1 / 2
    IsSystemStable Finset.univ w 1 ∧
    IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate 1) (fun _ => 0) φStar ∧
    IsMinOn (clusterAvgCompDelay Finset.univ w 1)
      {φ | IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate 1) (fun _ => 0) φ} φStar ∧
    clusterAvgCompDelay Finset.univ w 1 φStar < clusterAvgCompDelay Finset.univ w 1 φUnif ∧
    ((∫ x, x ∂(mg1StationaryWait (1 * φStar 0) (w 0).serviceLaw)) + (w 0).meanServiceTime =
      (4 - 2 * Real.sqrt 2)⁻¹) ∧
    ((∫ x, x ∂(mg1StationaryWait (1 * φStar 1) (w 1).serviceLaw)) + (w 1).meanServiceTime =
      (2 * Real.sqrt 2 - 2)⁻¹) := by
  intro w φStar φUnif
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lo : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr0 : (w 0).scaledCompRate 1 = 2 := by
    simp [w, mm1Worker_scaledCompRate (by norm_num : (0 : ℝ) < 2)]
  have hr1 : (w 1).scaledCompRate 1 = 1 := by
    simp [w, mm1Worker_scaledCompRate (by norm_num : (0 : ℝ) < 1)]
  have ha0 : (w 0).secondMomentCoeff 1 = 1 / 2 := by
    simp [w, mm1Worker_secondMomentCoeff (by norm_num : (0 : ℝ) < 2)]
  have ha1 : (w 1).secondMomentCoeff 1 = 1 := by
    simp [w, mm1Worker_secondMomentCoeff (by norm_num : (0 : ℝ) < 1)]
  have hstab : IsSystemStable Finset.univ w 1 := by
    rw [isSystemStable_def, Fin.sum_univ_two]
    simp [w, mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 2),
      mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 1)]
  have hφ0_pos : 0 < φStar 0 := by dsimp [φStar]; linarith
  have hφ1_pos : 0 < φStar 1 := by dsimp [φStar]; nlinarith
  have hφ0_lt : φStar 0 < (w 0).scaledCompRate 1 := by rw [hr0]; dsimp [φStar]; linarith
  have hφ1_lt : φStar 1 < (w 1).scaledCompRate 1 := by rw [hr1]; dsimp [φStar]; linarith
  have hfeas : IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate 1) (fun _ => 0)
      φStar := by
    rw [isSplitFeasible_def]
    refine ⟨fun p _ => ?_, by rw [Fin.sum_univ_two]; simp [φStar]; norm_num⟩
    fin_cases p <;> dsimp
    · exact ⟨hφ0_pos.le, hφ0_lt⟩
    · exact ⟨hφ1_pos.le, hφ1_lt⟩
  let η : ℝ := (Real.sqrt 2 + 1) ^ 2 / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hmatch : ∀ p ∈ (Finset.univ : Finset (Fin 2)),
      φStar p = optSplitNoCommCoord ((w p).scaledCompRate 1) ((w p).secondMomentCoeff 1) 0 η := by
    intro p _
    fin_cases p <;> dsimp
    · rw [hr0, ha0, optSplitNoCommCoord_def, ite_eq_left (by linarith)]
      have harg : (1 / 2 : ℝ) / (1 / 2 + η - 1 / 2) = (2 - Real.sqrt 2) ^ 2 := by
        rw [show (1 / 2 : ℝ) + η - 1 / 2 = η by ring]
        dsimp [η]; have hne : (Real.sqrt 2 + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hne]; nlinarith [hsqrt_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
      have hval : 2 * (1 - (2 - Real.sqrt 2)) = 2 * Real.sqrt 2 - 2 := by ring
      dsimp [φStar]; rw [hval, max_eq_left (by linarith)]
    · rw [hr1, ha1, optSplitNoCommCoord_def, ite_eq_left (by linarith)]
      have harg : (1 : ℝ) / (1 + η - 1 / 1) = (2 * Real.sqrt 2 - 2) ^ 2 := by
        rw [show (1 : ℝ) + η - 1 / 1 = η by ring]
        dsimp [η]; have hne : (Real.sqrt 2 + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hne]; nlinarith [hsqrt_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
      have hval : 1 * (1 - (2 * Real.sqrt 2 - 2)) = 3 - 2 * Real.sqrt 2 := by ring
      dsimp [φStar]; rw [hval, max_eq_left (by nlinarith)]
  have hsum_η : optSplitNoCommSum Finset.univ (fun p => (w p).scaledCompRate 1)
      (fun p => (w p).secondMomentCoeff 1) (fun _ => 0) η = 1 := by
    rw [optSplitNoCommSum_def, ← Finset.sum_congr rfl hmatch, Fin.sum_univ_two]
    simp; norm_num
  have ha_pos : ∀ p ∈ (Finset.univ : Finset (Fin 2)), 0 < (w p).secondMomentCoeff 1 := by
    intro p _; fin_cases p <;> dsimp
    · rw [ha0]; norm_num
    · rw [ha1]; norm_num
  have hLo : ∀ p ∈ (Finset.univ : Finset (Fin 2)),
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < (w p).scaledCompRate 1 := by
    intro p _; fin_cases p <;> dsimp
    · rw [hr0]; norm_num
    · rw [hr1]; norm_num
  obtain ⟨_, hmin_obj⟩ := isMinOn_optSplitNoCommCoord_of_sum_eq_one Finset.univ ha_pos hLo hsum_η
  have hmin : IsMinOn (clusterAvgCompDelay Finset.univ w 1)
      {φ | IsSplitFeasible Finset.univ (fun p => (w p).scaledCompRate 1) (fun _ => 0) φ}
      φStar := fun ψ hψ => by
    have hmatch_obj : splitObjNoComm Finset.univ (fun p => (w p).scaledCompRate 1)
        (fun p => (w p).secondMomentCoeff 1) φStar =
        splitObjNoComm Finset.univ (fun p => (w p).scaledCompRate 1)
          (fun p => (w p).secondMomentCoeff 1)
          (fun p => optSplitNoCommCoord ((w p).scaledCompRate 1)
            ((w p).secondMomentCoeff 1) 0 η) := by
      rw [splitObjNoComm_def, splitObjNoComm_def]
      exact Finset.sum_congr rfl fun p hp => by rw [hmatch p hp]
    change clusterAvgCompDelay Finset.univ w 1 φStar ≤ clusterAvgCompDelay Finset.univ w 1 ψ
    rw [clusterAvgCompDelay_eq_splitObjNoComm_div, clusterAvgCompDelay_eq_splitObjNoComm_div,
      Finset.card_univ, Fintype.card_fin, hmatch_obj]
    exact div_le_div_of_nonneg_right (hmin_obj hψ) (by norm_num)
  have hlt_unif : clusterAvgCompDelay Finset.univ w 1 φStar <
      clusterAvgCompDelay Finset.univ w 1 φUnif := by
    rw [clusterAvgCompDelay_def, clusterAvgCompDelay_def, avgCompDelay_def, avgCompDelay_def,
      Fin.sum_univ_two, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      workerCompDelayTerm_def, workerCompDelayTerm_def, workerCompDelayTerm_def,
      workerCompDelayTerm_def, hr0, hr1, ha0, ha1]
    have hstar0 : φStar 0 * (((1 / 2) * φStar 0 / (2 - φStar 0) + 1 / 2) / 1) =
        Real.sqrt 2 / 2 := by
      have h0 : (2 : ℝ) - φStar 0 = 4 - 2 * Real.sqrt 2 := by dsimp [φStar]; ring
      have h0_ne : (4 : ℝ) - 2 * Real.sqrt 2 ≠ 0 := by linarith
      rw [h0]; dsimp [φStar]; field_simp [h0_ne]; nlinarith [hsqrt_sq]
    have hstar1 : φStar 1 * ((1 * φStar 1 / (1 - φStar 1) + 1 / 1) / 1) =
        (Real.sqrt 2 - 1) / 2 := by
      have h1 : (1 : ℝ) - φStar 1 = 2 * Real.sqrt 2 - 2 := by dsimp [φStar]; ring
      have h1_ne : 2 * Real.sqrt 2 - 2 ≠ 0 := by linarith
      rw [h1]; dsimp [φStar]; field_simp [h1_ne]; nlinarith [hsqrt_sq]
    have hunif_val : (φUnif 0 * (((1 / 2) * φUnif 0 / (2 - φUnif 0) + 1 / 2) / 1) +
        φUnif 1 * ((1 * φUnif 1 / (1 - φUnif 1) + 1 / 1) / 1)) / (2 : ℕ) = 2 / 3 := by
      norm_num [φUnif]
    rw [hstar0, hstar1, hunif_val]; norm_num; nlinarith [hsqrt_sq]
  have hw0_int : (∫ x, x ∂(mg1StationaryWait (1 * φStar 0) (w 0).serviceLaw)) +
      (w 0).meanServiceTime = (4 - 2 * Real.sqrt 2)⁻¹ := by
    have h0 : w 0 = mm1Worker 2 10 := by simp [w]
    rw [h0]
    have heq := integral_id_add_mg1StationaryWait_mm1Worker (μ := 2) (c := 10) (lam := 1)
      (φ := φStar 0) (by norm_num) one_pos hφ0_pos (by simpa [h0] using hφ0_lt)
    simpa [φStar, mm1Worker_meanServiceTime (by norm_num : (0 : ℝ) < 2)] using
      heq.trans (congrArg Inv.inv (by dsimp [φStar]; simp; ring))
  have hw1_int : (∫ x, x ∂(mg1StationaryWait (1 * φStar 1) (w 1).serviceLaw)) +
      (w 1).meanServiceTime = (2 * Real.sqrt 2 - 2)⁻¹ := by
    have h1 : w 1 = mm1Worker 1 10 := by simp [w]
    rw [h1]
    have heq := integral_id_add_mg1StationaryWait_mm1Worker (μ := 1) (c := 10) (lam := 1)
      (φ := φStar 1) one_pos one_pos hφ1_pos (by simpa [h1] using hφ1_lt)
    simpa [φStar, mm1Worker_meanServiceTime (by norm_num : (0 : ℝ) < 1)] using
      heq.trans (congrArg Inv.inv (by dsimp [φStar]; simp; ring))
  exact ⟨hstab, hfeas, hmin, hlt_unif, hw0_int, hw1_int⟩

/-- Concrete witness separating the printed execution-delay formula `printedAvgExecDelay` (which
repeats `E[T_enc]`) from `clusterAvgExecDelay` on genuine admissible `mm1Worker` nodes and a
PolyDot `JobSpec` satisfying `NoBottleneck`, `IsSystemStable`, and `IsWorkerStable`. -/
theorem printedAvgExecDelay_ne_clusterAvgExecDelay_witness :
    let j := polyDotJobSpec 1 1 1 1 100 400
    let w : Fin 2 → WorkerNode := fun p => if p = 0 then mm1Worker 2 400 else mm1Worker 1 400
    let φ : Fin 2 → ℝ := fun _ => 1 / 2
    (1, 1) ∈ polyDotCodePairs 1 ∧ NoBottleneck Finset.univ w j ∧
    IsSystemStable Finset.univ w 1 ∧ IsWorkerStable Finset.univ w 1 φ ∧
    ∑ p : Fin 2, φ p = 1 ∧
    printedAvgExecDelay Finset.univ w j 1 φ - clusterAvgExecDelay Finset.univ w j 1 φ =
      1 / 200 ∧
    printedAvgExecDelay Finset.univ w j 1 φ ≠ clusterAvgExecDelay Finset.univ w j 1 φ := by
  intro j w φ
  have hj_in : j.inputSize = 2 := by simp [j, polyDotInputSize_def, polyDotCriticalTasks_def]
  have hj_out : j.outputSize = 1 := by simp [j, polyDotOutputSize_def, polyDotCriticalTasks_def]
  have hj_enc : j.encTime = 1 / 100 := by
    simp only [j, polyDotJobSpec_encTime, polyDotEncTime_def, polyDotCriticalTasks_def]; norm_num
  have hj_dec : j.decTime = 1 / 200 := by
    simp only [j, polyDotJobSpec_decTime, polyDotDecTime_def, polyDotCriticalTasks_def]; norm_num
  have hj_encRate : j.encRate = 100 := by rw [JobSpec.encRate_def, hj_enc]; norm_num
  have hj_decRate : j.decRate = 200 := by rw [JobSpec.decRate_def, hj_dec]; norm_num
  have hno : NoBottleneck Finset.univ w j := fun p _ => by
    fin_cases p <;> dsimp <;> rw [isAdmissibleWorker_def]
    · have hs0 : (w 0).serviceRate = 2 := by
        simp [w, mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 2)]
      have hin0 : (w 0).incomingRate j = 200 := by
        rw [WorkerNode.incomingRate_def, hj_in]; norm_num [w]
      have hout0 : (w 0).outgoingRate j = 400 := by
        rw [WorkerNode.outgoingRate_def, hj_out]; norm_num [w]
      rw [hs0, hj_encRate, hin0, hout0, hj_decRate]; norm_num
    · have hs1 : (w 1).serviceRate = 1 := by
        simp [w, mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 1)]
      have hin1 : (w 1).incomingRate j = 200 := by
        rw [WorkerNode.incomingRate_def, hj_in]; norm_num [w]
      have hout1 : (w 1).outgoingRate j = 400 := by
        rw [WorkerNode.outgoingRate_def, hj_out]; norm_num [w]
      rw [hs1, hj_encRate, hin1, hout1, hj_decRate]; norm_num
  have hsys : IsSystemStable Finset.univ w 1 := by
    rw [isSystemStable_def, Fin.sum_univ_two]
    simp [w, mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 2),
      mm1Worker_serviceRate (by norm_num : (0 : ℝ) < 1)]
  have hwrk : IsWorkerStable Finset.univ w 1 φ := fun p _ => by
    fin_cases p
    · dsimp [w, φ]
      rw [mm1Worker_scaledCompRate (by norm_num : (0 : ℝ) < 2)]
      norm_num
    · dsimp [w, φ]
      rw [mm1Worker_scaledCompRate (by norm_num : (0 : ℝ) < 1)]
      norm_num
  have hsum : ∑ p : Fin 2, φ p = 1 := by rw [Fin.sum_univ_two]; norm_num [φ]
  have hdiff : printedAvgExecDelay Finset.univ w j 1 φ -
      clusterAvgExecDelay Finset.univ w j 1 φ = 1 / 200 := by
    rw [printedAvgExecDelay_def, clusterAvgExecDelay_def, hj_enc, hj_dec]; ring
  have hne : printedAvgExecDelay Finset.univ w j 1 φ ≠
      clusterAvgExecDelay Finset.univ w j 1 φ := fun heq => by
    rw [heq, sub_self] at hdiff; norm_num at hdiff
  exact ⟨mem_polyDotCodePairs_of_mul le_rfl le_rfl (mul_one 1), hno, hsys, hwrk, hsum, hdiff, hne⟩

end MM1AndWitnesses

end Papers.arxiv_2103_01921
