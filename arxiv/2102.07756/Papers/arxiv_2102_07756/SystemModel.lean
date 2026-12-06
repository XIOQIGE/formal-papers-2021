module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# HARQ System Model and Service-Time Distribution (`arXiv:2102.07756v1`)

This module formalizes the HARQ blocklength parameterization, ACK/NACK event probability
decompositions, and discrete service-time distribution from Section II (`\label{sec_sys_mod}`)
and Section III (`\label{sec_sdo}`) of Ahmed Arafa and Richard D. Wesel, *"Timely Transmissions
Using Optimized Variable Length Coding"* (`arXiv:2102.07756v1`):

1. **Cumulative blocklengths, incremental redundancy (IR) lengths, and schedule feasibility**:
   Bijection between IR lengths $\ell = (\ell_0, \dots, \ell_m)$ and cumulative blocklengths
   $N_f = \sum_{i \le f} \ell_i$, real and integer schedule feasibility predicates
   `IsFeasibleSchedule` and `IsIntFeasibleSchedule`, the finite catalog `allIntSchedules` over
   variable attempt counts $m$, and simultaneous rounding `roundSchedule`.
2. **Probability decomposition of HARQ ACK/NACK events**:
   Single-step identity $\mathbb{P}(A_1^c \cap A_2) = \mathbb{P}(A_2) - \mathbb{P}(A_1) +
   \mathbb{P}(A_1 \cap A_2^c)$ and multi-attempt reductions under both monotone inclusion and
   almost-everywhere monotonicity.
3. **HARQ service-time distribution $\tau$ and moments**:
   Stage durations $N_f + (f + 1)\beta$, effective cumulative ACK probabilities (closed to $1$ at
   the terminal stage), stage probabilities, the discrete `PMF` `harqStagePMF`, and exact moment
   formulas $\mathbb{E}[\tau]$, $\mathbb{E}[\tau^2]$, three-part decompositions, and bounds.

## Main declarations

* `Papers.«arxiv-2102.07756».cumBlocklength`, `Papers.«arxiv-2102.07756».irLength`:
  cumulative blocklengths and incremental redundancy lengths.
* `Papers.«arxiv-2102.07756».IsFeasibleSchedule`,
  `Papers.«arxiv-2102.07756».IsIntFeasibleSchedule`, `Papers.«arxiv-2102.07756».allIntSchedules`,
  `Papers.«arxiv-2102.07756».roundSchedule`: feasibility predicates, finite variable-$m$ catalog,
  and simultaneous rounding.
* `Papers.«arxiv-2102.07756».measureReal_compl_inter_eq_sub_add`,
  `Papers.«arxiv-2102.07756».measureReal_iInter_compl_inter_eq_sub_of_monotone`,
  `Papers.«arxiv-2102.07756».measureReal_iInter_compl_inter_eq_sub_of_ae`:
  single-step and multi-attempt HARQ ACK/NACK event probability decompositions.
* `Papers.«arxiv-2102.07756».harqStageTime`, `Papers.«arxiv-2102.07756».harqCumAck`,
  `Papers.«arxiv-2102.07756».harqStageProb`, `Papers.«arxiv-2102.07756».harqStagePMF`:
  stage durations, cumulative ACK closure, stage probabilities, and discrete PMF.
* `Papers.«arxiv-2102.07756».harqMeanService`,
  `Papers.«arxiv-2102.07756».harqSecondMomentService`: first and second moments of $\tau$.

## Source correspondence

* Section II (`\label{sec_sys_mod}`), eq. (1): `cumBlocklength`, `irLength`,
  `cumBlocklength_irLength`, `irLength_cumBlocklength`.
* Section II, eq. (2) (`\label{eq_tau}`): `harqStageTime`, `harqCumAck`, `harqStageProb`,
  `sum_harqStageProb`, `harqStagePMF`.
* Section II, eq. (3): `measureReal_compl_inter_eq_sub_add`,
  `measureReal_compl_inter_eq_sub_of_subset`, `measureReal_compl_inter_eq_sub_of_ae_zero`,
  `measureReal_iInter_compl_inter_eq_sub_of_monotone`,
  `measureReal_iInter_compl_inter_eq_sub_add_of_ae`,
  `measureReal_iInter_compl_inter_eq_sub_of_ae`.
* Section II, eq. (11) (`\label{opt_main_wait}`): `IsFeasibleSchedule`, `IsIntFeasibleSchedule`,
  `intSchedulesOfStages`, `allIntSchedules`.
* Section III (`\label{sec_sdo}`), simultaneous rounding & eqs. (15), (18): `roundSchedule`,
  `isIntFeasibleSchedule_roundSchedule`, `harqMeanService`, `harqSecondMomentService`,
  `harqMeanService_eq_three_part`, `harqSecondMomentService_eq_three_part`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Cumulative blocklengths, IR lengths, feasibility, and rounding -/

/-- Cumulative blocklength $N_f = \sum_{i \le f} \ell_i$ up to 0-indexed attempt `f : Fin m`. -/
def cumBlocklength {m : ℕ} (ℓ : Fin m → ℝ) (f : Fin m) : ℝ :=
  ∑ i ∈ Finset.Iic f, ℓ i

/-- Definitional expansion of `cumBlocklength`. -/
theorem cumBlocklength_def {m : ℕ} (ℓ : Fin m → ℝ) (f : Fin m) :
    cumBlocklength ℓ f = ∑ i ∈ Finset.Iic f, ℓ i := by rfl

/-- At the initial attempt ($f = 0$), cumulative blocklength equals $\ell_0$. -/
@[simp, grind =]
theorem cumBlocklength_zero {m : ℕ} (ℓ : Fin (m + 1) → ℝ) :
    cumBlocklength ℓ 0 = ℓ 0 := by
  have h0 : (Finset.Iic (0 : Fin (m + 1))) = {0} := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
  rw [cumBlocklength_def, h0, Finset.sum_singleton]

/-- One-step recursion for cumulative blocklengths: $N_{i+1} = N_i + \ell_{i+1}$. -/
@[simp, grind =]
theorem cumBlocklength_succ {m : ℕ} (ℓ : Fin (m + 1) → ℝ) (i : Fin m) :
    cumBlocklength ℓ i.succ = cumBlocklength ℓ i.castSucc + ℓ i.succ := by
  have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hmem : i.succ ∉ Finset.Iic i.castSucc := by simp [Fin.le_iff_val_le_val]
  rw [cumBlocklength_def, cumBlocklength_def, hIic, Finset.sum_insert hmem, add_comm]

/-- Successive difference of cumulative blocklengths recovers the IR length $\ell_{i+1}$. -/
theorem cumBlocklength_succ_sub_castSucc {m : ℕ} (ℓ : Fin (m + 1) → ℝ) (i : Fin m) :
    cumBlocklength ℓ i.succ - cumBlocklength ℓ i.castSucc = ℓ i.succ := by
  rw [cumBlocklength_succ, add_sub_cancel_left]

/-- Incremental redundancy (IR) length $\ell_f$ recovered from cumulative blocklengths $N$. -/
def irLength {m : ℕ} (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) : ℝ :=
  Fin.cases (N 0) (fun i ↦ N i.succ - N i.castSucc) f

/-- Definitional expansion of `irLength`. -/
theorem irLength_def {m : ℕ} (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) :
    irLength N f = Fin.cases (N 0) (fun i ↦ N i.succ - N i.castSucc) f := by rfl

@[simp, grind =]
theorem irLength_zero {m : ℕ} (N : Fin (m + 1) → ℝ) : irLength N 0 = N 0 := by rfl

@[simp, grind =]
theorem irLength_succ {m : ℕ} (N : Fin (m + 1) → ℝ) (i : Fin m) :
    irLength N i.succ = N i.succ - N i.castSucc := by rfl

/-- Cumulative sums of incremental redundancy lengths recover cumulative blocklengths. -/
@[simp, grind =]
theorem cumBlocklength_irLength {m : ℕ} (N : Fin (m + 1) → ℝ) :
    cumBlocklength (irLength N) = N := by
  ext f
  induction f using Fin.induction with
  | zero => simp
  | succ i hi => rw [cumBlocklength_succ, hi, irLength_succ, add_sub_cancel]

/-- Incremental differences of cumulative blocklengths recover IR lengths. -/
@[simp, grind =]
theorem irLength_cumBlocklength {m : ℕ} (ℓ : Fin (m + 1) → ℝ) :
    irLength (cumBlocklength ℓ) = ℓ := by
  ext f
  refine Fin.cases (by simp) (fun i ↦ by simp) f

/-- `cumBlocklength ℓ` is strictly increasing iff every subsequent IR length $\ell_{i+1} > 0$. -/
theorem strictMono_cumBlocklength_iff {m : ℕ} (ℓ : Fin (m + 1) → ℝ) :
    StrictMono (cumBlocklength ℓ) ↔ ∀ i : Fin m, 0 < ℓ i.succ := by
  rw [Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i ↦ ?_
  rw [cumBlocklength_succ, lt_add_iff_pos_right]

/-- A cumulative schedule $N$ is strictly increasing iff all subsequent IR lengths are positive. -/
theorem strictMono_iff_irLength_pos {m : ℕ} (N : Fin (m + 1) → ℝ) :
    StrictMono N ↔ ∀ i : Fin m, 0 < irLength N i.succ := by
  conv_lhs => rw [← cumBlocklength_irLength N]
  exact strictMono_cumBlocklength_iff (irLength N)

/-- Real-relaxed feasibility predicate for an $(m + 1)$-stage HARQ schedule $N$:
$k < N_0$, strictly increasing blocklengths $N_0 < N_1 < \dots < N_m$, and $N_m = N_{\max}$. -/
def IsFeasibleSchedule {m : ℕ} (k N_max : ℝ) (N : Fin (m + 1) → ℝ) : Prop :=
  k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max

/-- Definitional expansion of `IsFeasibleSchedule`. -/
theorem isFeasibleSchedule_def {m : ℕ} (k N_max : ℝ) (N : Fin (m + 1) → ℝ) :
    IsFeasibleSchedule k N_max N = (k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max) := by rfl

@[simp, grind =]
theorem isFeasibleSchedule_iff {m : ℕ} {k N_max : ℝ} {N : Fin (m + 1) → ℝ} :
    IsFeasibleSchedule k N_max N ↔ k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max :=
  Iff.rfl

/-- Every stage of a feasible HARQ schedule strictly exceeds the measurement length $k$. -/
theorem IsFeasibleSchedule.lt_apply {m : ℕ} {k N_max : ℝ} {N : Fin (m + 1) → ℝ}
    (hN : IsFeasibleSchedule k N_max N) (f : Fin (m + 1)) : k < N f :=
  lt_of_lt_of_le hN.1 (hN.2.1.monotone (Fin.zero_le f))

/-- Integer feasibility predicate for an $(m + 1)$-stage HARQ blocklength schedule
$N : \mathrm{Fin}(m + 1) \to \mathbb{N}$ with $k < N_0$, strict monotonicity, and
$N_m = N_{\max}$. -/
def IsIntFeasibleSchedule {m : ℕ} (k N_max : ℕ) (N : Fin (m + 1) → ℕ) : Prop :=
  k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max

/-- Definitional expansion of `IsIntFeasibleSchedule`. -/
theorem isIntFeasibleSchedule_def {m : ℕ} (k N_max : ℕ) (N : Fin (m + 1) → ℕ) :
    IsIntFeasibleSchedule k N_max N = (k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max) := by rfl

@[simp, grind =]
theorem isIntFeasibleSchedule_iff {m : ℕ} {k N_max : ℕ} {N : Fin (m + 1) → ℕ} :
    IsIntFeasibleSchedule k N_max N ↔ k < N 0 ∧ StrictMono N ∧ N (Fin.last m) = N_max :=
  Iff.rfl

/-- Casting an integer schedule $N : \mathrm{Fin}(m + 1) \to \mathbb{N}$ to $\mathbb{R}$
preserves the feasibility predicate. -/
theorem isFeasibleSchedule_natCast_iff {m : ℕ} (k N_max : ℕ) (N : Fin (m + 1) → ℕ) :
    IsFeasibleSchedule (k : ℝ) (N_max : ℝ) (fun f ↦ (N f : ℝ)) ↔
      IsIntFeasibleSchedule k N_max N := by
  simp only [isFeasibleSchedule_iff, isIntFeasibleSchedule_iff, Nat.cast_lt, Nat.cast_inj,
    StrictMono]

/-- At stage $f$, any integer-feasible schedule satisfies $k + 1 + f \le N_f$. -/
theorem IsIntFeasibleSchedule.add_add_one_le {m k N_max : ℕ} {N : Fin (m + 1) → ℕ}
    (hN : IsIntFeasibleSchedule k N_max N) (f : Fin (m + 1)) :
    k + 1 + (f : ℕ) ≤ N f := by
  induction f using Fin.induction with
  | zero => exact hN.1
  | succ i hi =>
    have hlt : N i.castSucc < N i.succ := hN.2.1 (Fin.castSucc_lt_succ (i := i))
    simp only [Fin.val_castSucc, Fin.val_succ] at hi ⊢
    omega

/-- Any integer-feasible $(m + 1)$-stage schedule for $(k, N_{\max})$ satisfies
$m + 1 \le N_{\max} - k$ (in particular, $m$ is bounded when $N_{\max}$ is fixed). -/
theorem IsIntFeasibleSchedule.stages_le_sub {m k N_max : ℕ} {N : Fin (m + 1) → ℕ}
    (hN : IsIntFeasibleSchedule k N_max N) : m + 1 ≤ N_max - k := by
  have hlast := hN.add_add_one_le (Fin.last m)
  rw [hN.2.2, Fin.val_last] at hlast
  omega

/-- Finite set of all integer-feasible $(m + 1)$-stage HARQ schedules for fixed $(k, N_{\max})$. -/
def intSchedulesOfStages (k N_max m : ℕ) : Finset (Fin (m + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Ioc k N_max).filter
    (fun N ↦ IsIntFeasibleSchedule k N_max N)

/-- Definitional expansion of `intSchedulesOfStages`. -/
theorem intSchedulesOfStages_def (k N_max m : ℕ) :
    intSchedulesOfStages k N_max m =
      @Finset.filter (Fin (m + 1) → ℕ) (fun N ↦ IsIntFeasibleSchedule k N_max N)
        (Classical.decPred _)
        (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Ioc k N_max) := by
  rfl

/-- Membership characterization for `intSchedulesOfStages`. -/
@[simp, grind =]
theorem mem_intSchedulesOfStages {k N_max m : ℕ} {N : Fin (m + 1) → ℕ} :
    N ∈ intSchedulesOfStages k N_max m ↔ IsIntFeasibleSchedule k N_max N := by
  classical
  rw [intSchedulesOfStages_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hN ↦ ⟨fun f ↦ Finset.mem_Ioc.mpr ?_, hN⟩⟩
  refine ⟨lt_of_lt_of_le hN.1 (hN.2.1.monotone (Fin.zero_le f)), ?_⟩
  rw [← hN.2.2]
  exact hN.2.1.monotone (Fin.le_last f)

/-- Complete finite catalog of all variable-$m$ integer-feasible HARQ schedules for fixed
measurement length $k$ and terminal blocklength $N_{\max}$. -/
def allIntSchedules (k N_max : ℕ) : Finset (Σ m : ℕ, Fin (m + 1) → ℕ) :=
  (Finset.range (N_max - k)).biUnion fun m ↦
    (intSchedulesOfStages k N_max m).map
      ⟨fun N ↦ ⟨m, N⟩, fun _ _ h ↦ by cases h; rfl⟩

/-- Definitional expansion of `allIntSchedules`. -/
theorem allIntSchedules_def (k N_max : ℕ) :
    allIntSchedules k N_max =
      (Finset.range (N_max - k)).biUnion fun m ↦
        (intSchedulesOfStages k N_max m).map
          ⟨fun N ↦ ⟨m, N⟩, fun _ _ h ↦ by cases h; rfl⟩ := by
  rfl

/-- Membership in `allIntSchedules k N_max` is equivalent to integer feasibility of `s.2`. -/
@[simp, grind =]
theorem mem_allIntSchedules {k N_max : ℕ} {s : Σ m : ℕ, Fin (m + 1) → ℕ} :
    s ∈ allIntSchedules k N_max ↔ IsIntFeasibleSchedule k N_max s.2 := by
  rcases s with ⟨m, N⟩
  rw [allIntSchedules_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨m', _, hm'⟩
    rw [Finset.mem_map] at hm'
    rcases hm' with ⟨N', hN', hEq⟩
    cases hEq
    exact mem_intSchedulesOfStages.mp hN'
  · intro hN
    dsimp only at hN
    have hm : m + 1 ≤ N_max - k := hN.stages_le_sub
    refine ⟨m, Finset.mem_range.mpr (by omega),
      Finset.mem_map.mpr ⟨N, mem_intSchedulesOfStages.mpr hN, rfl⟩⟩

/-- Whenever $k < N_{\max}$, `allIntSchedules k N_max` is nonempty (witnessed by `![N_max]`). -/
theorem allIntSchedules_nonempty {k N_max : ℕ} (hk : k < N_max) :
    (allIntSchedules k N_max).Nonempty := by
  have h0 : IsIntFeasibleSchedule k N_max ![N_max] :=
    ⟨hk, fun a b hab ↦ absurd (Fin.ext (by omega) : a = b) hab.ne, rfl⟩
  exact ⟨⟨0, ![N_max]⟩, mem_allIntSchedules.mpr h0⟩

/-- Simultaneous rounding of a real-valued HARQ cumulative schedule $N : \mathrm{Fin}(m + 1) \to
\mathbb{R}$ to natural numbers via `round (N f)`. -/
def roundSchedule {m : ℕ} (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) : ℕ :=
  (round (N f)).toNat

/-- Definitional expansion of `roundSchedule`. -/
theorem roundSchedule_def {m : ℕ} (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) :
    roundSchedule N f = (round (N f)).toNat := by rfl

/-- Simultaneous rounding changes each nonnegative stage blocklength by at most $1/2$. -/
theorem abs_roundSchedule_sub_le_half {m : ℕ} {N : Fin (m + 1) → ℝ} (f : Fin (m + 1))
    (hN : 0 ≤ N f) : |(roundSchedule N f : ℝ) - N f| ≤ 1 / 2 := by
  have hround_nonneg : (0 : ℤ) ≤ round (N f) := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  rw [roundSchedule_def, ← Int.cast_natCast, Int.toNat_of_nonneg hround_nonneg, abs_sub_comm]
  exact abs_sub_round (N f)

/-- Simultaneous rounding preserves an integer terminal blocklength $N_m = N_{\max}$. -/
theorem roundSchedule_last {m N_max : ℕ} {N : Fin (m + 1) → ℝ}
    (hlast : N (Fin.last m) = (N_max : ℝ)) :
    roundSchedule N (Fin.last m) = N_max := by
  rw [roundSchedule_def, hlast, round_natCast, Int.toNat_natCast]

/-- If $(k : \mathbb{R}) + 1/2 \le N_0$, adjacent real steps satisfy $1 \le N_{i+1} - N_i$,
and $N_m = N_{\max}$, then `roundSchedule N` is an integer-feasible HARQ schedule. -/
theorem isIntFeasibleSchedule_roundSchedule {m k N_max : ℕ} {N : Fin (m + 1) → ℝ}
    (h0 : (k : ℝ) + 1 / 2 ≤ N 0) (hstep : ∀ i : Fin m, 1 ≤ N i.succ - N i.castSucc)
    (hlast : N (Fin.last m) = (N_max : ℝ)) :
    IsIntFeasibleSchedule k N_max (roundSchedule N) := by
  have hmonoN : StrictMono N := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by linarith [hstep i]
  refine ⟨?_, ?_, roundSchedule_last hlast⟩
  · have hk : (k : ℤ) + 1 ≤ round (N 0) := by
      rw [round_eq]
      exact Int.le_floor.mpr (by push_cast; linarith)
    rw [roundSchedule_def]
    omega
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h0le : N 0 ≤ N i.castSucc := hmonoN.monotone (Fin.zero_le _)
    have hnonneg : (0 : ℤ) ≤ round (N i.castSucc) := by
      rw [round_eq]
      exact Int.floor_nonneg.mpr (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    have hlt_round : round (N i.castSucc) + 1 ≤ round (N i.succ) := by
      rw [round_eq, round_eq, ← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hstep i])
    rw [roundSchedule_def, roundSchedule_def]
    omega

/-! ### 2. Probability decomposition of HARQ ACK events -/

/-- For a monotone family of ACK events $A_0 \subseteq A_1 \subseteq \dots$, experiencing NACKs
on attempts $0, \dots, f$ followed by an ACK on attempt $f + 1$ equals $A_{f+1} \setminus A_f$. -/
theorem inter_iInter_compl_eq_diff_of_monotone {Ω : Type*} {A : ℕ → Set Ω}
    (hmono : Monotone A) (f : ℕ) :
    (⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1) = A (f + 1) \ A f := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun ⟨hNack, hAck⟩ ↦ ⟨hAck, hNack f le_rfl⟩,
    fun ⟨hAck, hNotAf⟩ ↦ ⟨fun i hi hAi ↦ hNotAf (hmono hi hAi), hAck⟩⟩

section ProbabilityDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Intermediate decomposition of a NACK at attempt 1 followed by an ACK at attempt 2:
$\mathbb{P}(A_1^c \cap A_2) = \mathbb{P}(A_2) - \mathbb{P}(A_1 \cap A_2)$. -/
theorem measureReal_compl_inter_eq_sub_inter [IsFiniteMeasure μ] (A₁ A₂ : Set Ω)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    μ.real (A₁ᶜ ∩ A₂) = μ.real A₂ - μ.real (A₁ ∩ A₂) := by
  have hunion : (A₂ ∩ A₁) ∪ (A₂ ∩ A₁ᶜ) = A₂ := Set.inter_union_compl A₂ A₁
  have hdisj : Disjoint (A₂ ∩ A₁) (A₂ ∩ A₁ᶜ) :=
    Disjoint.inter_left' A₂ (Disjoint.inter_right' A₂ disjoint_compl_right)
  have hsum := measureReal_union (μ := μ) hdisj (hA₂.inter hA₁.compl)
  rw [hunion, Set.inter_comm A₂ A₁, Set.inter_comm A₂ A₁ᶜ] at hsum
  linarith

/-- Probability decomposition for two consecutive HARQ decoding attempts:
$\mathbb{P}(A_1^c \cap A_2) = \mathbb{P}(A_2) - \mathbb{P}(A_1) + \mathbb{P}(A_1 \cap A_2^c)$. -/
theorem measureReal_compl_inter_eq_sub_add [IsFiniteMeasure μ] (A₁ A₂ : Set Ω)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    μ.real (A₁ᶜ ∩ A₂) = μ.real A₂ - μ.real A₁ + μ.real (A₁ ∩ A₂ᶜ) := by
  have h1 := measureReal_compl_inter_eq_sub_inter μ A₁ A₂ hA₁ hA₂
  have h2 := measureReal_compl_inter_eq_sub_inter μ A₂ A₁ hA₂ hA₁
  rw [Set.inter_comm A₂ᶜ A₁, Set.inter_comm A₂ A₁] at h2
  linarith

/-- When $A_1 \subseteq A_2$, $\mathbb{P}(A_1^c \cap A_2) = \mathbb{P}(A_2) - \mathbb{P}(A_1)$. -/
theorem measureReal_compl_inter_eq_sub_of_subset [IsFiniteMeasure μ] {A₁ A₂ : Set Ω}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hsub : A₁ ⊆ A₂) :
    μ.real (A₁ᶜ ∩ A₂) = μ.real A₂ - μ.real A₁ := by
  rw [measureReal_compl_inter_eq_sub_add μ A₁ A₂ hA₁ hA₂]
  have hempty : A₁ ∩ A₂ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun hω ↦ hsub hω
  simp [hempty]

/-- When $\mu(A_1 \cap A_2^c) = 0$,
$\mathbb{P}(A_1^c \cap A_2) = \mathbb{P}(A_2) - \mathbb{P}(A_1)$. -/
theorem measureReal_compl_inter_eq_sub_of_ae_zero [IsFiniteMeasure μ] {A₁ A₂ : Set Ω}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hzero : μ (A₁ ∩ A₂ᶜ) = 0) :
    μ.real (A₁ᶜ ∩ A₂) = μ.real A₂ - μ.real A₁ := by
  rw [measureReal_compl_inter_eq_sub_add μ A₁ A₂ hA₁ hA₂]
  simp [Measure.real, hzero]

/-- Multi-attempt HARQ stage probability identity for a monotone family of ACK events. -/
theorem measureReal_iInter_compl_inter_eq_sub_of_monotone [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hmono : Monotone A) (f : ℕ) :
    μ.real ((⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1)) = μ.real (A (f + 1)) - μ.real (A f) := by
  have hset : (⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1) = (A f)ᶜ ∩ A (f + 1) := by
    rw [inter_iInter_compl_eq_diff_of_monotone hmono f]
    ext ω
    simp [and_comm]
  rw [hset]
  exact measureReal_compl_inter_eq_sub_of_subset μ (hA f) (hA (f + 1)) (hmono (Nat.le_succ f))

private theorem measure_inter_compl_eq_zero_of_step {A : ℕ → Set Ω} (f : ℕ)
    (hae : ∀ i < f, μ (A i ∩ (A (i + 1))ᶜ) = 0) :
    ∀ i ≤ f, μ (A i ∩ (A f)ᶜ) = 0 := by
  intro i hi
  induction f with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  | succ f ih =>
    rcases hi.eq_or_lt with rfl | hlt
    · simp
    · have hle : i ≤ f := Nat.lt_succ_iff.mp hlt
      have ih' := ih (fun j hj ↦ hae j (Nat.lt_succ_of_lt hj)) hle
      have hsub : A i ∩ (A (f + 1))ᶜ ⊆ (A i ∩ (A f)ᶜ) ∪ (A f ∩ (A (f + 1))ᶜ) := by
        intro ω ⟨hAi, hNA⟩
        by_cases hAf : ω ∈ A f
        · exact Or.inr ⟨hAf, hNA⟩
        · exact Or.inl ⟨hAi, hAf⟩
      exact measure_mono_null hsub (measure_union_null ih' (hae f (Nat.lt_succ_self f)))

/-- Exact multi-attempt decomposition under almost-everywhere step monotonicity up to $f$:
if $\mu(A_i \cap A_{i+1}^c) = 0$ for all $i < f$, then
$\mathbb{P}((\bigcap_{i \le f} A_i^c) \cap A_{f+1}) =
\mathbb{P}(A_{f+1}) - \mathbb{P}(A_f) + \mathbb{P}(A_f \cap A_{f+1}^c)$. -/
theorem measureReal_iInter_compl_inter_eq_sub_add_of_ae [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (f : ℕ)
    (hae : ∀ i < f, μ (A i ∩ (A (i + 1))ᶜ) = 0) :
    μ.real ((⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1)) =
      μ.real (A (f + 1)) - μ.real (A f) + μ.real (A f ∩ (A (f + 1))ᶜ) := by
  have hstep := measure_inter_compl_eq_zero_of_step μ f hae
  let E : Set Ω := (⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1)
  let F : Set Ω := (A f)ᶜ ∩ A (f + 1)
  have hsub : E ⊆ F := fun ω hω ↦ ⟨Set.mem_iInter₂.mp hω.1 f le_rfl, hω.2⟩
  have hdiff_sub : F \ E ⊆ ⋃ i ∈ Finset.range f, (A i ∩ (A f)ᶜ) := by
    intro ω ⟨⟨hNAf, hAck⟩, hNE⟩
    have hnot : ¬ ∀ i ≤ f, ω ∉ A i := fun h ↦
      hNE ⟨Set.mem_iInter₂.mpr fun i hi ↦ h i hi, hAck⟩
    push Not at hnot
    rcases hnot with ⟨i, hi, hAi⟩
    have hif : i < f := lt_of_le_of_ne hi fun heq ↦ hNAf (heq ▸ hAi)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hif, hAi, hNAf⟩
  have hnull : μ (F \ E) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    simp only [measure_iUnion_null_iff]
    intro i hi
    exact hstep i (le_of_lt (Finset.mem_range.mp hi))
  have hE : MeasurableSet E :=
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hA i).compl).inter (hA (f + 1))
  have hmeas_eq : μ.real E = μ.real F := by
    have hfunion : E ∪ (F \ E) = F := Set.union_sdiff_cancel hsub
    have hdisj : Disjoint E (F \ E) := disjoint_sdiff_self_right
    have hsum := measureReal_union (μ := μ) hdisj ((hA f).compl.inter (hA (f + 1)) |>.diff hE)
    rw [hfunion] at hsum
    have hnull_real : μ.real (F \ E) = 0 := by simp [Measure.real, hnull]
    linarith
  rw [hmeas_eq]
  exact measureReal_compl_inter_eq_sub_add μ (A f) (A (f + 1)) (hA f) (hA (f + 1))

/-- Almost-everywhere monotone multi-attempt HARQ stage probability identity:
if $\mu(A_i \cap A_{i+1}^c) = 0$ for all $i \le f$, then
$\mathbb{P}((\bigcap_{i \le f} A_i^c) \cap A_{f+1}) = \mathbb{P}(A_{f+1}) - \mathbb{P}(A_f)$. -/
theorem measureReal_iInter_compl_inter_eq_sub_of_ae [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (f : ℕ)
    (hae : ∀ i ≤ f, μ (A i ∩ (A (i + 1))ᶜ) = 0) :
    μ.real ((⋂ i ≤ f, (A i)ᶜ) ∩ A (f + 1)) = μ.real (A (f + 1)) - μ.real (A f) := by
  rw [measureReal_iInter_compl_inter_eq_sub_add_of_ae μ hA f
    (fun i hi ↦ hae i (le_of_lt hi))]
  simp [Measure.real, hae f le_rfl]

end ProbabilityDecomposition

/-! ### 3. HARQ service-time distribution $\tau$, measure law, and moments -/

/-- Elapsed service time $N_f + (f + 1)\beta$ if a message is decoded at 0-indexed attempt
`f : Fin (m + 1)`. -/
def harqStageTime {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ) (f : Fin (m + 1)) : ℝ :=
  N f + ((f : ℕ) + 1 : ℝ) * β

/-- Definitional expansion of `harqStageTime`. -/
theorem harqStageTime_def {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ) (f : Fin (m + 1)) :
    harqStageTime N β f = N f + ((f : ℕ) + 1 : ℝ) * β := by rfl

@[simp, grind =]
theorem harqStageTime_zero {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqStageTime N β 0 = N 0 + β := by simp [harqStageTime_def]

@[simp, grind =]
theorem harqStageTime_succ {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ) (i : Fin m) :
    harqStageTime N β i.succ = N i.succ + ((i : ℕ) + 2 : ℝ) * β := by
  rw [harqStageTime_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- If $N$ is strictly increasing and $\beta \ge 0$, `harqStageTime N β` is strictly increasing. -/
theorem strictMono_harqStageTime {m : ℕ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β) : StrictMono (harqStageTime N β) := by
  intro f₁ f₂ hf
  rw [harqStageTime_def, harqStageTime_def]
  have h1 : N f₁ < N f₂ := hN hf
  have hle : ((f₁ : ℕ) : ℝ) ≤ ((f₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hf)
  have h2 : (((f₁ : ℕ) : ℝ) + 1) * β ≤ (((f₂ : ℕ) : ℝ) + 1) * β :=
    mul_le_mul_of_nonneg_right (by linarith) hβ
  linarith

/-- If every $N_f > 0$ and $\beta \ge 0$, every HARQ stage service time is strictly positive. -/
theorem harqStageTime_pos {m : ℕ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : ∀ f, 0 < N f) (hβ : 0 ≤ β) (f : Fin (m + 1)) :
    0 < harqStageTime N β f := by
  rw [harqStageTime_def]
  have h1 : 0 < N f := hN f
  have h2 : 0 ≤ ((f : ℕ) + 1 : ℝ) * β := by positivity
  linarith

/-- Effective cumulative ACK probability at stage $f \in \{0, \dots, m\}$: equals $P(N_f)$ for
$f < m$ and $1$ at $f = m$ (closing the service-time distribution). -/
def harqCumAck {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) : ℝ :=
  if f = Fin.last m then 1 else P (N f)

/-- Definitional expansion of `harqCumAck`. -/
theorem harqCumAck_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) :
    harqCumAck P N f = if f = Fin.last m then 1 else P (N f) := by rfl

@[simp, grind =]
theorem harqCumAck_last {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) :
    harqCumAck P N (Fin.last m) = 1 := by simp [harqCumAck_def]

/-- At any non-terminal stage $f \ne \mathrm{last}\,m$, `harqCumAck P N f = P (N f)`. -/
theorem harqCumAck_of_ne_last {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ)
    {f : Fin (m + 1)} (hf : f ≠ Fin.last m) :
    harqCumAck P N f = P (N f) := by simp [harqCumAck_def, hf]

@[simp, grind =]
theorem harqCumAck_castSucc {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    harqCumAck P N i.castSucc = P (N i.castSucc) :=
  harqCumAck_of_ne_last P N (Fin.castSucc_ne_last i)

/-- Probability mass of decoding at stage $f \in \{0, \dots, m\}$ in the HARQ service-time
distribution. -/
def harqStageProb {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) : ℝ :=
  Fin.cases (harqCumAck P N 0) (fun i ↦ harqCumAck P N i.succ - harqCumAck P N i.castSucc) f

/-- Definitional expansion of `harqStageProb`. -/
theorem harqStageProb_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (f : Fin (m + 1)) :
    harqStageProb P N f =
      Fin.cases (harqCumAck P N 0)
        (fun i ↦ harqCumAck P N i.succ - harqCumAck P N i.castSucc) f := by rfl

/-- `harqStageProb P N` coincides with `irLength (harqCumAck P N)`. -/
theorem harqStageProb_eq_irLength {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) :
    harqStageProb P N = irLength (harqCumAck P N) := by rfl

@[simp, grind =]
theorem harqStageProb_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) :
    harqStageProb P N 0 = P (N 0) := by
  change harqCumAck P N (Fin.castSucc 0) = P (N 0)
  rw [harqCumAck_castSucc]
  rfl

@[simp, grind =]
theorem harqStageProb_succ_castSucc {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) (i : Fin m) :
    harqStageProb P N i.castSucc.succ = P (N i.castSucc.succ) - P (N i.castSucc.castSucc) := by
  rw [harqStageProb_def, Fin.cases_succ, ← Fin.castSucc_succ, harqCumAck_castSucc,
    harqCumAck_castSucc]

@[simp, grind =]
theorem harqStageProb_last {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) :
    harqStageProb P N (Fin.last (m + 1)) = 1 - P (N (Fin.castSucc (Fin.last m))) := by
  change harqStageProb P N (Fin.last m).succ = 1 - P (N (Fin.castSucc (Fin.last m)))
  rw [harqStageProb_def, Fin.cases_succ, Fin.succ_last, harqCumAck_last, harqCumAck_castSucc]

/-- The HARQ stage probabilities telescope to $1$. -/
@[simp, grind =]
theorem sum_harqStageProb {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) :
    ∑ f : Fin (m + 1), harqStageProb P N f = 1 := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
    ext f
    simp [Fin.le_last]
  rw [huniv, ← cumBlocklength_def, harqStageProb_eq_irLength, cumBlocklength_irLength,
    harqCumAck_last]

/-- Under valid stage ACK probabilities ($0 \le P(N_0)$, monotone $P \circ N$, $P \le 1$),
every HARQ stage probability is nonnegative. -/
theorem harqStageProb_nonneg {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (f : Fin (m + 1)) : 0 ≤ harqStageProb P N f := by
  refine Fin.cases ?_ ?_ f
  · rw [harqStageProb_def, Fin.cases_zero, harqCumAck_def]
    split_ifs
    · norm_num
    · exact hP0
  · intro i
    rw [harqStageProb_def, Fin.cases_succ, sub_nonneg,
      harqCumAck_of_ne_last P N (Fin.castSucc_ne_last i), harqCumAck_def]
    split_ifs with hlast
    · exact hP1 i.castSucc
    · exact hPmono (Fin.castSucc_le_succ i)

/-- The HARQ stage probability distribution bundled as a `PMF (Fin (m + 1))`. -/
def harqStagePMF {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun f ↦ ENNReal.ofReal (harqStageProb P N f)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ ↦ harqStageProb_nonneg hP0 hPmono hP1 f),
      sum_harqStageProb, ENNReal.ofReal_one])

/-- Converting `harqStagePMF` at stage $f$ to $\mathbb{R}$ recovers `harqStageProb P N f`. -/
@[simp, grind =]
theorem harqStagePMF_apply_toReal {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    (f : Fin (m + 1)) :
    (harqStagePMF P N hP0 hPmono hP1 f).toReal = harqStageProb P N f := by
  change (ENNReal.ofReal (harqStageProb P N f)).toReal = harqStageProb P N f
  exact ENNReal.toReal_ofReal (harqStageProb_nonneg hP0 hPmono hP1 f)

/-- First moment (expected service time) $\mathbb{E}[\tau]$ of the HARQ transmission scheme. -/
def harqMeanService {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) : ℝ :=
  ∑ f : Fin (m + 1), harqStageTime N β f * harqStageProb P N f

/-- Definitional expansion of `harqMeanService`. -/
theorem harqMeanService_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqMeanService P N β = ∑ f : Fin (m + 1), harqStageTime N β f * harqStageProb P N f := by rfl

/-- Second moment $\mathbb{E}[\tau^2]$ of the HARQ service time. -/
def harqSecondMomentService {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) : ℝ :=
  ∑ f : Fin (m + 1), (harqStageTime N β f) ^ 2 * harqStageProb P N f

/-- Definitional expansion of `harqSecondMomentService`. -/
theorem harqSecondMomentService_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqSecondMomentService P N β =
      ∑ f : Fin (m + 1), (harqStageTime N β f) ^ 2 * harqStageProb P N f := by rfl

/-- Three-part decomposition of the first moment $\mathbb{E}[\tau]$ (eq. (15)). -/
theorem harqMeanService_eq_three_part {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) (β : ℝ) :
    harqMeanService P N β =
      (N 0 + β) * P (N 0) +
      (∑ i : Fin m,
        harqStageTime N β i.castSucc.succ * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc))) +
      harqStageTime N β (Fin.last (m + 1)) * (1 - P (N (Fin.castSucc (Fin.last m)))) := by
  rw [harqMeanService_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [harqStageTime_zero, harqStageProb_zero, harqStageProb_succ_castSucc, Fin.succ_last,
    harqStageProb_last, add_assoc]

/-- Three-part decomposition of the second moment $\mathbb{E}[\tau^2]$ (eq. (18)). -/
theorem harqSecondMomentService_eq_three_part {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) (β : ℝ) :
    harqSecondMomentService P N β =
      (N 0 + β) ^ 2 * P (N 0) +
      (∑ i : Fin m,
        (harqStageTime N β i.castSucc.succ) ^ 2 *
          (P (N i.castSucc.succ) - P (N i.castSucc.castSucc))) +
      (harqStageTime N β (Fin.last (m + 1))) ^ 2 * (1 - P (N (Fin.castSucc (Fin.last m)))) := by
  rw [harqSecondMomentService_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [harqStageTime_zero, harqStageProb_zero, harqStageProb_succ_castSucc, Fin.succ_last,
    harqStageProb_last, add_assoc]

/-- Closed-form expression for $\mathbb{E}[\tau]$ of a two-transmission HARQ schedule. -/
theorem harqMeanService_fin_two (P : ℝ → ℝ) (N : Fin 2 → ℝ) (β : ℝ) :
    harqMeanService P N β = (N 0 + β) * P (N 0) + (N 1 + 2 * β) * (1 - P (N 0)) := by
  rw [harqMeanService_eq_three_part]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (N 0 + β) * P (N 0) + harqStageTime N β 1 * (1 - P (N 0)) = _
  rw [harqStageTime_def]
  norm_num

/-- Closed-form expression for $\mathbb{E}[\tau^2]$ of a two-transmission HARQ schedule. -/
theorem harqSecondMomentService_fin_two (P : ℝ → ℝ) (N : Fin 2 → ℝ) (β : ℝ) :
    harqSecondMomentService P N β =
      (N 0 + β) ^ 2 * P (N 0) + (N 1 + 2 * β) ^ 2 * (1 - P (N 0)) := by
  rw [harqSecondMomentService_eq_three_part]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (N 0 + β) ^ 2 * P (N 0) + (harqStageTime N β 1) ^ 2 * (1 - P (N 0)) = _
  rw [harqStageTime_def]
  norm_num

/-- Lower bound $\mathbb{E}[\tau] \ge N_0 + \beta$. -/
theorem harqStageTime_zero_le_harqMeanService {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqStageTime N β 0 ≤ harqMeanService P N β := by
  have hmono := (strictMono_harqStageTime hN hβ).monotone
  calc
    harqStageTime N β 0 = ∑ f : Fin (m + 1), harqStageTime N β 0 * harqStageProb P N f := by
      rw [← Finset.mul_sum, sum_harqStageProb, mul_one]
    _ ≤ ∑ f : Fin (m + 1), harqStageTime N β f * harqStageProb P N f :=
      Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right (hmono (Fin.zero_le f))
        (harqStageProb_nonneg hP0 hPmono hP1 f)

/-- Upper bound $\mathbb{E}[\tau] \le N_m + (m + 1)\beta$. -/
theorem harqMeanService_le_harqStageTime_last {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqMeanService P N β ≤ harqStageTime N β (Fin.last m) := by
  have hmono := (strictMono_harqStageTime hN hβ).monotone
  calc
    ∑ f : Fin (m + 1), harqStageTime N β f * harqStageProb P N f
      ≤ ∑ f : Fin (m + 1), harqStageTime N β (Fin.last m) * harqStageProb P N f :=
      Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right (hmono (Fin.le_last f))
        (harqStageProb_nonneg hP0 hPmono hP1 f)
    _ = harqStageTime N β (Fin.last m) := by rw [← Finset.mul_sum, sum_harqStageProb, mul_one]

/-- Lower bound $\mathbb{E}[\tau^2] \ge (N_0 + \beta)^2$. -/
theorem harqStageTime_zero_sq_le_harqSecondMomentService {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 ≤ N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    (harqStageTime N β 0) ^ 2 ≤ harqSecondMomentService P N β := by
  have hmono := (strictMono_harqStageTime hN hβ).monotone
  have h0 : 0 ≤ harqStageTime N β 0 := by rw [harqStageTime_zero]; linarith
  calc
    (harqStageTime N β 0) ^ 2
      = ∑ f : Fin (m + 1), (harqStageTime N β 0) ^ 2 * harqStageProb P N f := by
      rw [← Finset.mul_sum, sum_harqStageProb, mul_one]
    _ ≤ ∑ f : Fin (m + 1), (harqStageTime N β f) ^ 2 * harqStageProb P N f := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hle : harqStageTime N β 0 ≤ harqStageTime N β f := hmono (Fin.zero_le f)
      have hsq : (harqStageTime N β 0) ^ 2 ≤ (harqStageTime N β f) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]; exact hle)
      exact mul_le_mul_of_nonneg_right hsq (harqStageProb_nonneg hP0 hPmono hP1 f)

/-- Upper bound $\mathbb{E}[\tau^2] \le (N_m + (m + 1)\beta)^2$. -/
theorem harqSecondMomentService_le_harqStageTime_last_sq {m : ℕ} {P : ℝ → ℝ}
    {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 ≤ N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqSecondMomentService P N β ≤ (harqStageTime N β (Fin.last m)) ^ 2 := by
  have hmono := (strictMono_harqStageTime hN hβ).monotone
  have h0 : 0 ≤ harqStageTime N β 0 := by rw [harqStageTime_zero]; linarith
  calc
    ∑ f : Fin (m + 1), (harqStageTime N β f) ^ 2 * harqStageProb P N f
      ≤ ∑ f : Fin (m + 1), (harqStageTime N β (Fin.last m)) ^ 2 * harqStageProb P N f := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hf : 0 ≤ harqStageTime N β f := h0.trans (hmono (Fin.zero_le f))
      have hle : harqStageTime N β f ≤ harqStageTime N β (Fin.last m) := hmono (Fin.le_last f)
      have hsq : (harqStageTime N β f) ^ 2 ≤ (harqStageTime N β (Fin.last m)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hf, abs_of_nonneg (hf.trans hle)]; exact hle)
      exact mul_le_mul_of_nonneg_right hsq (harqStageProb_nonneg hP0 hPmono hP1 f)
    _ = (harqStageTime N β (Fin.last m)) ^ 2 := by rw [← Finset.mul_sum, sum_harqStageProb, mul_one]

/-- Under $N_0 > 0$, strictly increasing $N$, $\beta \ge 0$, and valid stage probabilities,
$\mathbb{E}[\tau] > 0$. -/
theorem harqMeanService_pos {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    0 < harqMeanService P N β :=
  lt_of_lt_of_le (by rw [harqStageTime_zero]; linarith)
    (harqStageTime_zero_le_harqMeanService hN hβ hP0 hPmono hP1)

/-- Under $N_0 > 0$, strictly increasing $N$, $\beta \ge 0$, and valid stage probabilities,
$\mathbb{E}[\tau^2] > 0$. -/
theorem harqSecondMomentService_pos {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    0 < harqSecondMomentService P N β := by
  have h0 : 0 < (harqStageTime N β 0) ^ 2 := by
    rw [harqStageTime_zero]; have : 0 < N 0 + β := by linarith
    positivity
  exact lt_of_lt_of_le h0
    (harqStageTime_zero_sq_le_harqSecondMomentService (le_of_lt hN0) hN hβ hP0 hPmono hP1)

end Papers.arxiv_2102_07756

end

end
