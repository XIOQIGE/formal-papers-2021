module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_07756.SDO

/-!
# Counterexamples to Section III, Lemma 1 (`arXiv:2102.07756v1`)

This module formalizes concrete HARQ counterexamples refuting the unamended claim of Section III,
Lemma 1 (`\label{thm_lmda}`, `AoI_harq_sdo_arXiv.tex:193-217`) of Ahmed Arafa and Richard D.
Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"* (`arXiv:2102.07756v1`),
showing that both conclusions fail even under all standing assumptions on $k$, $N_{\max}$,
$\beta$, and $P_{\mathrm{ACK}}$ — both for fixed $m = 2$ and across the complete variable-$m$
integer-feasible catalog `allIntSchedules 1 4`.

## Main declarations

* `Papers.«arxiv-2102.07756».sdoCounterexampleAckProb`: clamped piecewise-linear ACK probability
  function $P_{p_3} : \mathbb{R} \to [0, 1]$, monotone on $\mathbb{R}$ and strictly increasing on
  $[0, 4]$ whenever $1/2 < p_3 < 1$.
* `Papers.«arxiv-2102.07756».isIntFeasibleSchedule_one_four_iff`,
  `Papers.«arxiv-2102.07756».isIntFeasibleSchedule_one_four_varM_iff`,
  `Papers.«arxiv-2102.07756».sdoVarMSched0`, `Papers.«arxiv-2102.07756».sdoVarMSched3`,
  `Papers.«arxiv-2102.07756».allRealIntSchedules`: exact characterizations of all fixed-$m = 2$
  and all variable-$m$ integer-feasible HARQ schedules for $k = 1$, $N_{\max} = 4$.
* `Papers.«arxiv-2102.07756».harqAuxValueOn_sdoCounterexample_unique_fixed_point_suboptimal`,
  `Papers.«arxiv-2102.07756».harqAuxValueOn_sdoCounterexample_no_fixed_point`: fixed-$m = 2$
  refutations of Lemma 1 (unique suboptimal fixed point at $p_3 = 13/20$, empty fixed-point set
  at $p_3 = 38/59$).
* `Papers.«arxiv-2102.07756».harqAuxValueOn_varM_sdoCounterexample_unique_fixed_point_suboptimal`,
  `Papers.«arxiv-2102.07756».harqAuxValueOn_varM_sdoCounterexample_no_fixed_point`: variable-$m$
  refutations over all four schedules in `allIntSchedules 1 4`.
* `Papers.«arxiv-2102.07756».sdoCounterexample_standing_hypotheses_nonvacuous`: joint
  non-vacuity witness verifying every standing hypothesis of Section II–III on the counterexample
  parameters.

## Source correspondence

* Section III, Lemma 1 (`\label{thm_lmda}`, `AoI_harq_sdo_arXiv.tex:193-217`):
  `sdoCounterexampleAckProb`, `isIntFeasibleSchedule_one_four_iff`,
  `isIntFeasibleSchedule_one_four_varM_iff`,
  `harqAuxValueOn_sdoCounterexample_unique_fixed_point_suboptimal`,
  `harqAuxValueOn_sdoCounterexample_no_fixed_point`,
  `harqAuxValueOn_varM_sdoCounterexample_unique_fixed_point_suboptimal`,
  `harqAuxValueOn_varM_sdoCounterexample_no_fixed_point`,
  `sdoCounterexample_standing_hypotheses_nonvacuous`.

## Formalization notes

See `README.md#formalization-notes`, Section 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators

/-! ### 1. Clamped piecewise-linear ACK probability and schedule catalogs for $k = 1$,
$N_{\max} = 4$ -/

/-- Clamped piecewise-linear ACK probability $P_{p_3} : \mathbb{R} \to [0, 1]$ satisfying
$P(x) = 0$ for $x \le 0$, $P(2) = 1/2$, $P(3) = p_3$, $P(4) = 1$, and $P(x) = 1$ for
$x \ge 4$. -/
def sdoCounterexampleAckProb (p₃ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 2 then (1 / 4) * x
  else if x ≤ 3 then 1 / 2 + (p₃ - 1 / 2) * (x - 2)
  else if x ≤ 4 then p₃ + (1 - p₃) * (x - 3)
  else 1

/-- Definitional expansion of `sdoCounterexampleAckProb`. -/
theorem sdoCounterexampleAckProb_def (p₃ x : ℝ) :
    sdoCounterexampleAckProb p₃ x =
      if x ≤ 0 then 0
      else if x ≤ 2 then (1 / 4) * x
      else if x ≤ 3 then 1 / 2 + (p₃ - 1 / 2) * (x - 2)
      else if x ≤ 4 then p₃ + (1 - p₃) * (x - 3)
      else 1 := by rfl

@[simp, grind =]
theorem sdoCounterexampleAckProb_zero (p₃ : ℝ) : sdoCounterexampleAckProb p₃ 0 = 0 := by
  rw [sdoCounterexampleAckProb_def]
  norm_num

@[simp, grind =]
theorem sdoCounterexampleAckProb_two (p₃ : ℝ) : sdoCounterexampleAckProb p₃ 2 = 1 / 2 := by
  rw [sdoCounterexampleAckProb_def]
  norm_num

@[simp, grind =]
theorem sdoCounterexampleAckProb_three (p₃ : ℝ) : sdoCounterexampleAckProb p₃ 3 = p₃ := by
  rw [sdoCounterexampleAckProb_def]
  norm_num

@[simp, grind =]
theorem sdoCounterexampleAckProb_four (p₃ : ℝ) : sdoCounterexampleAckProb p₃ 4 = 1 := by
  rw [sdoCounterexampleAckProb_def]
  norm_num

/-- For $1/2 \le p_3 \le 1$, `sdoCounterexampleAckProb p₃ x ∈ [0, 1]` for all $x \in \mathbb{R}$. -/
theorem sdoCounterexampleAckProb_mem_Icc {p₃ : ℝ} (hp1 : 1 / 2 ≤ p₃) (hp2 : p₃ ≤ 1) (x : ℝ) :
    sdoCounterexampleAckProb p₃ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sdoCounterexampleAckProb_def, Set.mem_Icc]
  split_ifs <;> constructor <;> nlinarith

/-- For $1/2 \le p_3 \le 1$, `sdoCounterexampleAckProb p₃` is monotone on all $\mathbb{R}$. -/
theorem monotone_sdoCounterexampleAckProb {p₃ : ℝ} (hp1 : 1 / 2 ≤ p₃) (hp2 : p₃ ≤ 1) :
    Monotone (sdoCounterexampleAckProb p₃) := by
  intro a b hab
  rw [sdoCounterexampleAckProb_def, sdoCounterexampleAckProb_def]
  split_ifs <;> nlinarith

/-- For $1/2 < p_3 < 1$, `sdoCounterexampleAckProb p₃` is strictly increasing on $[0, 4]$. -/
theorem strictMonoOn_sdoCounterexampleAckProb {p₃ : ℝ} (hp1 : 1 / 2 < p₃) (hp2 : p₃ < 1) :
    StrictMonoOn (sdoCounterexampleAckProb p₃) (Set.Icc 0 4) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have ha4 : a ≤ 4 := ha.2
  have hb0 : 0 ≤ b := hb.1
  have hb4 : b ≤ 4 := hb.2
  rw [sdoCounterexampleAckProb_def, sdoCounterexampleAckProb_def]
  split_ifs <;> nlinarith

/-- Integer-feasible 2-attempt schedules for $k = 1, N_{\max} = 4$ are $(2, 4)$ and $(3, 4)$. -/
theorem isIntFeasibleSchedule_one_four_iff (N : Fin 2 → ℕ) :
    IsIntFeasibleSchedule 1 4 N ↔ N = ![2, 4] ∨ N = ![3, 4] := by
  rw [isIntFeasibleSchedule_iff, Fin.strictMono_iff_lt_succ]
  constructor
  · rintro ⟨hk, hlt, hlast⟩
    have h01 : N 0 < N 1 := hlt 0
    have h1 : N 1 = 4 := hlast
    rcases (by omega : N 0 = 2 ∨ N 0 = 3) with h0 | h0
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
    · right
      ext i
      fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl) <;> refine ⟨by decide, fun i ↦ ?_, rfl⟩ <;> fin_cases i <;> decide

/-- Integer-feasible 3-attempt schedule for $k = 1, N_{\max} = 4$ is uniquely $(2, 3, 4)$. -/
theorem isIntFeasibleSchedule_one_four_three_iff (N : Fin 3 → ℕ) :
    IsIntFeasibleSchedule 1 4 N ↔ N = ![2, 3, 4] := by
  rw [isIntFeasibleSchedule_iff, Fin.strictMono_iff_lt_succ]
  constructor
  · rintro ⟨hk, hlt, hlast⟩
    have h01 : N 0 < N 1 := hlt 0
    have h12 : N 1 < N 2 := hlt 1
    have h2 : N 2 = 4 := hlast
    have h0 : N 0 = 2 := by omega
    have h1 : N 1 = 3 := by omega
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl
    refine ⟨by decide, fun i ↦ ?_, rfl⟩
    fin_cases i <;> decide

/-- Complete classification of ALL variable-$m$ integer-feasible schedules for $k = 1,
N_{\max} = 4$: precisely `⟨0, ![4]⟩`, `⟨1, ![2, 4]⟩`, `⟨1, ![3, 4]⟩`, and `⟨2, ![2, 3, 4]⟩`. -/
theorem isIntFeasibleSchedule_one_four_varM_iff (s : Σ m : ℕ, Fin (m + 1) → ℕ) :
    s ∈ allIntSchedules 1 4 ↔
      s = ⟨0, ![4]⟩ ∨ s = ⟨1, ![2, 4]⟩ ∨ s = ⟨1, ![3, 4]⟩ ∨ s = ⟨2, ![2, 3, 4]⟩ := by
  rw [mem_allIntSchedules]
  rcases s with ⟨m, N⟩
  constructor
  · intro hN
    have hm : m + 1 ≤ 4 - 1 := hN.stages_le_sub
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · left
      have hlast : N (Fin.last 0) = 4 := (isIntFeasibleSchedule_iff.mp hN).2.2
      congr 1
      ext i
      fin_cases i
      exact hlast
    · right
      rcases (isIntFeasibleSchedule_one_four_iff N).mp hN with rfl | rfl
      · left; rfl
      · right; left; rfl
    · right; right; right
      rw [(isIntFeasibleSchedule_one_four_three_iff N).mp hN]
  · rintro (h | h | h | h) <;> cases h
    · rw [isIntFeasibleSchedule_iff]
      exact ⟨by decide, fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab, rfl⟩
    · exact (isIntFeasibleSchedule_one_four_iff ![2, 4]).mpr (Or.inl rfl)
    · exact (isIntFeasibleSchedule_one_four_iff ![3, 4]).mpr (Or.inr rfl)
    · exact (isIntFeasibleSchedule_one_four_three_iff ![2, 3, 4]).mpr rfl

/-- First feasible 2-attempt schedule $N^{(1)} = (2, 4)$ for $k = 1, N_{\max} = 4$. -/
def sdoCounterexampleSched1 : Fin 2 → ℝ := ![2, 4]

/-- Definitional expansion of `sdoCounterexampleSched1`. -/
theorem sdoCounterexampleSched1_def : sdoCounterexampleSched1 = ![2, 4] := by rfl

/-- Second feasible 2-attempt schedule $N^{(2)} = (3, 4)$ for $k = 1, N_{\max} = 4$. -/
def sdoCounterexampleSched2 : Fin 2 → ℝ := ![3, 4]

/-- Definitional expansion of `sdoCounterexampleSched2`. -/
theorem sdoCounterexampleSched2_def : sdoCounterexampleSched2 = ![3, 4] := by rfl

/-- Single-attempt feasible schedule $N^{(0)} = (4)$ for $k = 1, N_{\max} = 4$. -/
def sdoVarMSched0 : Fin 1 → ℝ := ![4]

/-- Definitional expansion of `sdoVarMSched0`. -/
theorem sdoVarMSched0_def : sdoVarMSched0 = ![4] := by rfl

/-- Three-attempt feasible schedule $N^{(3)} = (2, 3, 4)$ for $k = 1, N_{\max} = 4$. -/
def sdoVarMSched3 : Fin 3 → ℝ := ![2, 3, 4]

/-- Definitional expansion of `sdoVarMSched3`. -/
theorem sdoVarMSched3_def : sdoVarMSched3 = ![2, 3, 4] := by rfl

/-- All four variable-$m$ counterexample schedules satisfy `IsFeasibleSchedule 1 4`. -/
theorem isFeasibleSchedule_sdoCounterexampleSched :
    IsFeasibleSchedule 1 4 sdoVarMSched0 ∧
      IsFeasibleSchedule 1 4 sdoCounterexampleSched1 ∧
      IsFeasibleSchedule 1 4 sdoCounterexampleSched2 ∧
      IsFeasibleSchedule 1 4 sdoVarMSched3 := by
  simp only [isFeasibleSchedule_iff, sdoVarMSched0_def, sdoCounterexampleSched1_def,
    sdoCounterexampleSched2_def, sdoVarMSched3_def, Fin.strictMono_iff_lt_succ]
  refine ⟨⟨by norm_num, fun i ↦ Fin.elim0 i, by norm_num⟩,
    ⟨by norm_num, fun i ↦ ?_, by norm_num⟩,
    ⟨by norm_num, fun i ↦ ?_, by norm_num⟩,
    ⟨by norm_num, fun i ↦ ?_, by norm_num⟩⟩ <;>
    fin_cases i <;> norm_num

/-- Finite set of all integer-feasible 2-attempt HARQ schedules for $k = 1, N_{\max} = 4$. -/
def sdoCounterexampleSchedules : Finset (Fin 2 → ℝ) :=
  {sdoCounterexampleSched1, sdoCounterexampleSched2}

/-- Definitional expansion of `sdoCounterexampleSchedules`. -/
theorem sdoCounterexampleSchedules_def :
    sdoCounterexampleSchedules = {sdoCounterexampleSched1, sdoCounterexampleSched2} := by rfl

/-- Nonemptiness of `sdoCounterexampleSchedules`. -/
theorem sdoCounterexampleSchedules_nonempty : sdoCounterexampleSchedules.Nonempty := by
  rw [sdoCounterexampleSchedules_def]
  exact Finset.insert_nonempty _ _

private theorem inf'_sdoCounterexampleSchedules (f : (Fin 2 → ℝ) → ℝ) :
    sdoCounterexampleSchedules.inf' sdoCounterexampleSchedules_nonempty f =
      min (f sdoCounterexampleSched1) (f sdoCounterexampleSched2) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (by simp [sdoCounterexampleSchedules_def]))
      (Finset.inf'_le _ (by simp [sdoCounterexampleSchedules_def]))
  · rw [Finset.le_inf'_iff]
    intro N hN
    rw [sdoCounterexampleSchedules_def, Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl <;> [exact min_le_left _ _; exact min_le_right _ _]

/-! ### 2. Moment formulas and fixed-$m = 2$ counterexamples -/

/-- Moments, zero-wait AoI ($\rho_0 = 7$), and auxiliary objective for $N^{(1)} = (2, 4)$. -/
theorem harqMoments_sdoCounterexampleSched1 (p₃ lmda : ℝ) :
    harqMeanService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 = 9 / 2 ∧
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 = 45 / 2 ∧
      harqZeroWaitAoI (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 = 7 ∧
      harqAuxObjective (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 lmda =
        63 / 4 - (9 / 2) * lmda := by
  have hm1 : harqMeanService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 = 9 / 2 := by
    rw [harqMeanService_fin_two, sdoCounterexampleSched1_def]
    simp [sdoCounterexampleAckProb_two]
    norm_num
  have hm2 :
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched1 1 = 45 / 2 := by
    rw [harqSecondMomentService_fin_two, sdoCounterexampleSched1_def]
    simp [sdoCounterexampleAckProb_two]
    norm_num
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def, hm1, hm2]
    norm_num
  · rw [harqAuxObjective_def, auxObjectiveFromMoments_def, hm1, hm2]
    ring

/-- Moments and auxiliary objective for $N^{(2)} = (3, 4)$ at $\beta = 1$ in terms of $p_3$. -/
theorem harqMoments_sdoCounterexampleSched2 (p₃ lmda : ℝ) :
    harqMeanService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched2 1 = 6 - 2 * p₃ ∧
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched2 1 =
        36 - 20 * p₃ ∧
      harqAuxObjective (sdoCounterexampleAckProb p₃) sdoCounterexampleSched2 1 lmda =
        (1 - lmda) * (6 - 2 * p₃) + (18 - 10 * p₃) := by
  have hm1 :
      harqMeanService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched2 1 = 6 - 2 * p₃ := by
    rw [harqMeanService_fin_two, sdoCounterexampleSched2_def]
    simp [sdoCounterexampleAckProb_three]
    ring
  have hm2 :
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoCounterexampleSched2 1 =
        36 - 20 * p₃ := by
    rw [harqSecondMomentService_fin_two, sdoCounterexampleSched2_def]
    simp [sdoCounterexampleAckProb_three]
    ring
  refine ⟨hm1, hm2, ?_⟩
  rw [harqAuxObjective_def, auxObjectiveFromMoments_def, hm1, hm2]
  ring

/-- Moments, zero-wait AoI ($\rho_0 = 15/2$), and auxiliary objective for $N^{(0)} = (4)$. -/
theorem harqMoments_sdoVarMSched0 (p₃ lmda : ℝ) :
    harqMeanService (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 = 5 ∧
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 = 25 ∧
      harqZeroWaitAoI (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 = 15 / 2 ∧
      harqAuxObjective (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 lmda = 35 / 2 - 5 * lmda := by
  have hm1 : harqMeanService (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 = 5 := by
    rw [harqMeanService_def, Fin.sum_univ_one, harqStageTime_def, harqStageProb_def,
      Fin.cases_zero, sdoVarMSched0_def, show (0 : Fin 1) = Fin.last 0 from rfl, harqCumAck_last]
    norm_num
  have hm2 : harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoVarMSched0 1 = 25 := by
    rw [harqSecondMomentService_def, Fin.sum_univ_one, harqStageTime_def, harqStageProb_def,
      Fin.cases_zero, sdoVarMSched0_def, show (0 : Fin 1) = Fin.last 0 from rfl, harqCumAck_last]
    norm_num
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def, hm1, hm2]
    norm_num
  · rw [harqAuxObjective_def, auxObjectiveFromMoments_def, hm1, hm2]
    ring

/-- Moments and auxiliary objective for $N^{(3)} = (2, 3, 4)$ at $\beta = 1$:
identical $\mathbb{E}[\tau] = 6 - 2p_3$ to $(3, 4)$ and strictly larger second moment
$\mathbb{E}[\tau^2] = 41 - 24p_3$. -/
theorem harqMoments_sdoVarMSched3 (p₃ lmda : ℝ) :
    harqMeanService (sdoCounterexampleAckProb p₃) sdoVarMSched3 1 = 6 - 2 * p₃ ∧
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoVarMSched3 1 = 41 - 24 * p₃ ∧
      harqAuxObjective (sdoCounterexampleAckProb p₃) sdoVarMSched3 1 lmda =
        (1 - lmda) * (6 - 2 * p₃) + (41 - 24 * p₃) / 2 := by
  have hm1 : harqMeanService (sdoCounterexampleAckProb p₃) sdoVarMSched3 1 = 6 - 2 * p₃ := by
    rw [harqMeanService_eq_three_part, Fin.sum_univ_one, sdoVarMSched3_def, harqStageTime_def,
      harqStageTime_def]
    simp [sdoCounterexampleAckProb_two, sdoCounterexampleAckProb_three]
    ring
  have hm2 :
      harqSecondMomentService (sdoCounterexampleAckProb p₃) sdoVarMSched3 1 = 41 - 24 * p₃ := by
    rw [harqSecondMomentService_eq_three_part, Fin.sum_univ_one, sdoVarMSched3_def,
      harqStageTime_def, harqStageTime_def]
    simp [sdoCounterexampleAckProb_two, sdoCounterexampleAckProb_three]
    ring
  refine ⟨hm1, hm2, ?_⟩
  rw [harqAuxObjective_def, auxObjectiveFromMoments_def, hm1, hm2]
  ring

/-- At $p_3 = 13/20$, $\rho_0(N^{(2)}) = 3359/470 > 7 = \rho_0(N^{(1)})$, so $\rho_0^* = 7$. -/
theorem harqOptZeroWaitAoIOn_sdoCounterexample_eq_seven :
    harqMeanService (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 = 47 / 10 ∧
      harqSecondMomentService (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 = 23 ∧
      harqZeroWaitAoI (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 = 3359 / 470 ∧
      harqOptZeroWaitAoIOn (sdoCounterexampleAckProb (13 / 20)) 1
        sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty = 7 := by
  obtain ⟨_, _, hrho_1, _⟩ := harqMoments_sdoCounterexampleSched1 (13 / 20) 0
  obtain ⟨hm1_2, hm2_2, _⟩ := harqMoments_sdoCounterexampleSched2 (13 / 20) 0
  have hm1_2' :
      harqMeanService (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 = 47 / 10 := by
    linarith
  have hm2_2' :
      harqSecondMomentService (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 =
        23 := by linarith
  have hrho_2 : harqZeroWaitAoI (sdoCounterexampleAckProb (13 / 20)) sdoCounterexampleSched2 1 =
        3359 / 470 := by
    rw [harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def, hm1_2', hm2_2']
    norm_num
  refine ⟨hm1_2', hm2_2', hrho_2, ?_⟩
  rw [harqOptZeroWaitAoIOn_def, optZeroWaitAoIOn_def, inf'_sdoCounterexampleSchedules,
    ← harqZeroWaitAoI_def, ← harqZeroWaitAoI_def, hrho_1, hrho_2]
  norm_num

/-- Fixed-$m = 2$ Counterexample 1 ($p_3 = 13/20$): unique fixed point $\lambda^* = 115/47$
is strictly suboptimal ($p(\lambda^*) + \lambda^* = 3359/470 > 7 = \rho_0^*$). -/
theorem harqAuxValueOn_sdoCounterexample_unique_fixed_point_suboptimal :
    (∀ lmda : ℝ,
      (∃ N ∈ sdoCounterexampleSchedules, harqAuxValueOn (sdoCounterexampleAckProb (13 / 20)) 1
          sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty lmda =
            harqAuxObjective (sdoCounterexampleAckProb (13 / 20)) N 1 lmda ∧
        harqAuxValueOn (sdoCounterexampleAckProb (13 / 20)) 1
          sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty lmda =
            harqMeanService (sdoCounterexampleAckProb (13 / 20)) N 1) ↔
        lmda = 115 / 47) ∧
      harqOptZeroWaitAoIOn (sdoCounterexampleAckProb (13 / 20)) 1
        sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty <
      harqAuxValueOn (sdoCounterexampleAckProb (13 / 20)) 1
        sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty (115 / 47) + 115 / 47 := by
  let P := sdoCounterexampleAckProb (13 / 20)
  have h1 := harqMoments_sdoCounterexampleSched1 (13 / 20)
  have h2 := harqMoments_sdoCounterexampleSched2 (13 / 20)
  have hopt := harqOptZeroWaitAoIOn_sdoCounterexample_eq_seven
  have hmem2 : sdoCounterexampleSched2 ∈ sdoCounterexampleSchedules := by
    simp [sdoCounterexampleSchedules_def]
  have hval_at_star :
      harqAuxValueOn P 1 sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty (115 / 47) =
        47 / 10 := by
    rw [harqAuxValueOn_def, auxValueOn_def, inf'_sdoCounterexampleSchedules,
      ← harqAuxObjective_def, ← harqAuxObjective_def, (h1 (115 / 47)).2.2.2, (h2 (115 / 47)).2.2]
    norm_num
  refine ⟨fun lmda ↦ ⟨?_, ?_⟩, by rw [hopt.2.2.2, hval_at_star]; norm_num⟩
  · rintro ⟨N, hN, hmin, hfp⟩
    rw [sdoCounterexampleSchedules_def, Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl
    · have hle2 : harqAuxValueOn P 1 sdoCounterexampleSchedules
          sdoCounterexampleSchedules_nonempty lmda ≤
          harqAuxObjective P sdoCounterexampleSched2 1 lmda := by
        rw [harqAuxValueOn_def, harqAuxObjective_def]
        exact auxValueOn_le sdoCounterexampleSchedules_nonempty
          (fun N ↦ harqMeanService P N 1) (fun N ↦ harqSecondMomentService P N 1) lmda hmem2
      linarith [(h1 lmda).1, (h1 lmda).2.2.2, (h2 lmda).2.2]
    · linarith [(h2 lmda).1, (h2 lmda).2.2]
  · rintro rfl
    exact ⟨sdoCounterexampleSched2, hmem2,
      by rw [hval_at_star, (h2 (115 / 47)).2.2]; norm_num, by rw [hval_at_star, hopt.1]⟩

/-- Fixed-$m = 2$ Counterexample 2 ($p_3 = 38/59$): no $\lambda \in \mathbb{R}$ admits a
fixed-point schedule in $S$. -/
theorem harqAuxValueOn_sdoCounterexample_no_fixed_point (lmda : ℝ) :
    ¬ ∃ N ∈ sdoCounterexampleSchedules, harqAuxValueOn (sdoCounterexampleAckProb (38 / 59)) 1
        sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty lmda =
          harqAuxObjective (sdoCounterexampleAckProb (38 / 59)) N 1 lmda ∧
      harqAuxValueOn (sdoCounterexampleAckProb (38 / 59)) 1
        sdoCounterexampleSchedules sdoCounterexampleSchedules_nonempty lmda =
          harqMeanService (sdoCounterexampleAckProb (38 / 59)) N 1 := by
  let P := sdoCounterexampleAckProb (38 / 59)
  rintro ⟨N, hN, hmin, hfp⟩
  have h1 := harqMoments_sdoCounterexampleSched1 (38 / 59) lmda
  have h2 := harqMoments_sdoCounterexampleSched2 (38 / 59) lmda
  have hmem1 : sdoCounterexampleSched1 ∈ sdoCounterexampleSchedules := by
    simp [sdoCounterexampleSchedules_def]
  have hmem2 : sdoCounterexampleSched2 ∈ sdoCounterexampleSchedules := by
    simp [sdoCounterexampleSchedules_def]
  rw [sdoCounterexampleSchedules_def, Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl
  · have hle2 : harqAuxValueOn P 1 sdoCounterexampleSchedules
        sdoCounterexampleSchedules_nonempty lmda ≤
        harqAuxObjective P sdoCounterexampleSched2 1 lmda := by
      rw [harqAuxValueOn_def, harqAuxObjective_def]
      exact auxValueOn_le sdoCounterexampleSchedules_nonempty
        (fun N ↦ harqMeanService P N 1) (fun N ↦ harqSecondMomentService P N 1) lmda hmem2
    linarith [h1.1, h1.2.2.2, h2.2.2]
  · have hle1 : harqAuxValueOn P 1 sdoCounterexampleSchedules
        sdoCounterexampleSchedules_nonempty lmda ≤
        harqAuxObjective P sdoCounterexampleSched1 1 lmda := by
      rw [harqAuxValueOn_def, harqAuxObjective_def]
      exact auxValueOn_le sdoCounterexampleSchedules_nonempty
        (fun N ↦ harqMeanService P N 1) (fun N ↦ harqSecondMomentService P N 1) lmda hmem1
    linarith [h1.2.2.2, h2.1, h2.2.2]

/-! ### 3. Complete variable-$m$ counterexamples over `allIntSchedules 1 4` and
non-vacuity -/

/-- Real-cast image of all variable-$m$ integer-feasible HARQ schedules
`allIntSchedules k N_max`. -/
def allRealIntSchedules (k N_max : ℕ) : Finset (Σ m : ℕ, Fin (m + 1) → ℝ) :=
  (allIntSchedules k N_max).map
    ⟨fun s ↦ ⟨s.1, fun f ↦ (s.2 f : ℝ)⟩, by
      rintro ⟨m₁, N₁⟩ ⟨m₂, N₂⟩ h
      have hm : m₁ = m₂ := congrArg Sigma.fst h
      subst hm
      congr 1
      funext i
      exact Nat.cast_injective (congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) i)⟩

/-- Definitional expansion of `allRealIntSchedules`. -/
theorem allRealIntSchedules_def (k N_max : ℕ) :
    allRealIntSchedules k N_max =
      (allIntSchedules k N_max).map
        ⟨fun s ↦ ⟨s.1, fun f ↦ (s.2 f : ℝ)⟩, by
          rintro ⟨m₁, N₁⟩ ⟨m₂, N₂⟩ h
          have hm : m₁ = m₂ := congrArg Sigma.fst h
          subst hm
          congr 1
          funext i
          exact Nat.cast_injective (congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) i)⟩ := by rfl

/-- Nonemptiness of `allRealIntSchedules k N_max` whenever $k < N_{\max}$. -/
theorem allRealIntSchedules_nonempty {k N_max : ℕ} (hk : k < N_max) :
    (allRealIntSchedules k N_max).Nonempty := by
  rw [allRealIntSchedules_def]
  exact (allIntSchedules_nonempty hk).map

/-- Mean service time $\mathbb{E}[\tau]$ of a variable-$m$ schedule package. -/
def varMMeanService (P : ℝ → ℝ) (β : ℝ) (s : Σ m : ℕ, Fin (m + 1) → ℝ) : ℝ :=
  harqMeanService P s.2 β

/-- Definitional expansion of `varMMeanService`. -/
theorem varMMeanService_def (P : ℝ → ℝ) (β : ℝ) (s : Σ m : ℕ, Fin (m + 1) → ℝ) :
    varMMeanService P β s = harqMeanService P s.2 β := by rfl

/-- Second moment $\mathbb{E}[\tau^2]$ of a variable-$m$ schedule package. -/
def varMSecondMomentService (P : ℝ → ℝ) (β : ℝ) (s : Σ m : ℕ, Fin (m + 1) → ℝ) : ℝ :=
  harqSecondMomentService P s.2 β

/-- Definitional expansion of `varMSecondMomentService`. -/
theorem varMSecondMomentService_def (P : ℝ → ℝ) (β : ℝ) (s : Σ m : ℕ, Fin (m + 1) → ℝ) :
    varMSecondMomentService P β s = harqSecondMomentService P s.2 β := by rfl

private lemma mem_allRealIntSchedules_one_four_cases {s : Σ m : ℕ, Fin (m + 1) → ℝ} :
    s ∈ allRealIntSchedules 1 4 →
      s = ⟨0, sdoVarMSched0⟩ ∨ s = ⟨1, sdoCounterexampleSched1⟩ ∨
        s = ⟨1, sdoCounterexampleSched2⟩ ∨ s = ⟨2, sdoVarMSched3⟩ := by
  rw [allRealIntSchedules_def, Finset.mem_map]
  rintro ⟨s₀, hs₀, rfl⟩
  simp only [Function.Embedding.coeFn_mk]
  rcases (isIntFeasibleSchedule_one_four_varM_iff s₀).mp hs₀ with h | h | h | h <;> cases h
  · left
    congr 1; funext i; fin_cases i; norm_num [sdoVarMSched0_def]
  · right; left
    congr 1; funext i; fin_cases i <;> norm_num [sdoCounterexampleSched1_def]
  · right; right; left
    congr 1; funext i; fin_cases i <;> norm_num [sdoCounterexampleSched2_def]
  · right; right; right
    congr 1; funext i; fin_cases i <;> norm_num [sdoVarMSched3_def]

private lemma varM_mem_allRealIntSchedules_one_four :
    (⟨0, sdoVarMSched0⟩ : Σ m : ℕ, Fin (m + 1) → ℝ) ∈ allRealIntSchedules 1 4 ∧
      (⟨1, sdoCounterexampleSched1⟩ : Σ m : ℕ, Fin (m + 1) → ℝ) ∈ allRealIntSchedules 1 4 ∧
      (⟨1, sdoCounterexampleSched2⟩ : Σ m : ℕ, Fin (m + 1) → ℝ) ∈ allRealIntSchedules 1 4 ∧
      (⟨2, sdoVarMSched3⟩ : Σ m : ℕ, Fin (m + 1) → ℝ) ∈ allRealIntSchedules 1 4 := by
  rw [allRealIntSchedules_def]
  refine ⟨Finset.mem_map.mpr ⟨⟨0, ![4]⟩,
      (isIntFeasibleSchedule_one_four_varM_iff _).mpr (Or.inl rfl),
      by simp only [Function.Embedding.coeFn_mk]; congr 1; funext i; fin_cases i
         norm_num [sdoVarMSched0_def]⟩,
    Finset.mem_map.mpr ⟨⟨1, ![2, 4]⟩,
      (isIntFeasibleSchedule_one_four_varM_iff _).mpr (Or.inr (Or.inl rfl)),
      by simp only [Function.Embedding.coeFn_mk]; congr 1; funext i; fin_cases i <;>
           norm_num [sdoCounterexampleSched1_def]⟩,
    Finset.mem_map.mpr ⟨⟨1, ![3, 4]⟩,
      (isIntFeasibleSchedule_one_four_varM_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      by simp only [Function.Embedding.coeFn_mk]; congr 1; funext i; fin_cases i <;>
           norm_num [sdoCounterexampleSched2_def]⟩,
    Finset.mem_map.mpr ⟨⟨2, ![2, 3, 4]⟩,
      (isIntFeasibleSchedule_one_four_varM_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))),
      by simp only [Function.Embedding.coeFn_mk]; congr 1; funext i; fin_cases i <;>
           norm_num [sdoVarMSched3_def]⟩⟩

/-- Variable-$m$ optimal zero-wait AoI across `allRealIntSchedules 1 4` at $p_3 = 13/20$ equals $7$
(attained at $(2, 4)$). -/
theorem harqOptZeroWaitAoIOn_varM_sdoCounterexample_eq_seven :
    optZeroWaitAoIOn (allRealIntSchedules 1 4) (allRealIntSchedules_nonempty (by decide))
      (varMMeanService (sdoCounterexampleAckProb (13 / 20)) 1)
      (varMSecondMomentService (sdoCounterexampleAckProb (13 / 20)) 1) = 7 := by
  let P := sdoCounterexampleAckProb (13 / 20)
  have hmem := varM_mem_allRealIntSchedules_one_four
  have h0 := harqMoments_sdoVarMSched0 (13 / 20) 0
  have h1 := harqMoments_sdoCounterexampleSched1 (13 / 20) 0
  have h3 := harqMoments_sdoVarMSched3 (13 / 20) 0
  have hrho0 : zeroWaitAoIFromMoments (varMMeanService P 1 ⟨0, sdoVarMSched0⟩)
      (varMSecondMomentService P 1 ⟨0, sdoVarMSched0⟩) = 15 / 2 := by
    rw [varMMeanService_def, varMSecondMomentService_def, ← harqZeroWaitAoI_def]
    exact h0.2.2.1
  have hrho1 : zeroWaitAoIFromMoments (varMMeanService P 1 ⟨1, sdoCounterexampleSched1⟩)
      (varMSecondMomentService P 1 ⟨1, sdoCounterexampleSched1⟩) = 7 := by
    rw [varMMeanService_def, varMSecondMomentService_def, ← harqZeroWaitAoI_def]
    exact h1.2.2.1
  have hrho2 : zeroWaitAoIFromMoments (varMMeanService P 1 ⟨1, sdoCounterexampleSched2⟩)
      (varMSecondMomentService P 1 ⟨1, sdoCounterexampleSched2⟩) = 3359 / 470 := by
    rw [varMMeanService_def, varMSecondMomentService_def, ← harqZeroWaitAoI_def]
    exact harqOptZeroWaitAoIOn_sdoCounterexample_eq_seven.2.2.1
  have hrho3 : zeroWaitAoIFromMoments (varMMeanService P 1 ⟨2, sdoVarMSched3⟩)
      (varMSecondMomentService P 1 ⟨2, sdoVarMSched3⟩) = 3479 / 470 := by
    rw [zeroWaitAoIFromMoments_def, varMMeanService_def, varMSecondMomentService_def]
    dsimp only
    rw [h3.1, h3.2.1]
    norm_num
  apply le_antisymm
  · rw [optZeroWaitAoIOn_def, ← hrho1]
    exact Finset.inf'_le _ hmem.2.1
  · rw [optZeroWaitAoIOn_def, Finset.le_inf'_iff]
    intro s hs
    rcases mem_allRealIntSchedules_one_four_cases hs with rfl | rfl | rfl | rfl <;> linarith

/-- Variable-$m$ Counterexample 1 ($p_3 = 13/20$): across ALL variable-$m$ integer-feasible
schedules `allRealIntSchedules 1 4`, the unique fixed point is still $\lambda^* = 115/47$
(attained by $(3, 4)$), yielding $p(\lambda^*) + \lambda^* = 3359/470 > 7 = \rho_0^*$. -/
theorem harqAuxValueOn_varM_sdoCounterexample_unique_fixed_point_suboptimal :
    let S := allRealIntSchedules 1 4
    let hS := allRealIntSchedules_nonempty (k := 1) (N_max := 4) (by decide)
    let P := sdoCounterexampleAckProb (13 / 20)
    (∀ lmda : ℝ,
      (∃ s ∈ S, auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda =
          auxObjectiveFromMoments (varMMeanService P 1 s) (varMSecondMomentService P 1 s) lmda ∧
        auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda =
          varMMeanService P 1 s) ↔ lmda = 115 / 47) ∧
      optZeroWaitAoIOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) <
      auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) (115 / 47) +
        115 / 47 := by
  intro S hS P
  have hmem := varM_mem_allRealIntSchedules_one_four
  have h0 := harqMoments_sdoVarMSched0 (13 / 20)
  have h1 := harqMoments_sdoCounterexampleSched1 (13 / 20)
  have h2 := harqMoments_sdoCounterexampleSched2 (13 / 20)
  have h3 := harqMoments_sdoVarMSched3 (13 / 20)
  have hval_star :
      auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) (115 / 47) = 47 / 10 := by
    apply le_antisymm
    · calc auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) (115 / 47)
          ≤ auxObjectiveFromMoments (varMMeanService P 1 ⟨1, sdoCounterexampleSched2⟩)
              (varMSecondMomentService P 1 ⟨1, sdoCounterexampleSched2⟩) (115 / 47) :=
            auxValueOn_le hS _ _ _ hmem.2.2.1
        _ = 47 / 10 := by
            rw [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def,
              (h2 (115 / 47)).2.2]
            norm_num
    · rw [auxValueOn_def, Finset.le_inf'_iff]
      intro s hs
      rw [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
      rcases mem_allRealIntSchedules_one_four_cases hs with rfl | rfl | rfl | rfl
      · rw [(h0 (115 / 47)).2.2.2]; norm_num
      · rw [(h1 (115 / 47)).2.2.2]; norm_num
      · rw [(h2 (115 / 47)).2.2]; norm_num
      · rw [(h3 (115 / 47)).2.2]; norm_num
  refine ⟨fun lmda ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨s, hs, hmin, hfp⟩
    rcases mem_allRealIntSchedules_one_four_cases hs with rfl | rfl | rfl | rfl
    · have hle1 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda
        hmem.2.1
      simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
        at hmin hfp hle1
      linarith [(h0 lmda).1, (h0 lmda).2.2.2, (h1 lmda).2.2.2]
    · have hle2 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda
        hmem.2.2.1
      simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
        at hmin hfp hle2
      linarith [(h1 lmda).1, (h1 lmda).2.2.2, (h2 lmda).2.2]
    · simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
        at hmin hfp
      linarith [(h2 lmda).1, (h2 lmda).2.2]
    · have hle2 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda
        hmem.2.2.1
      simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
        at hmin hfp hle2
      linarith [(h2 lmda).2.2, (h3 lmda).2.2]
  · rintro rfl
    refine ⟨⟨1, sdoCounterexampleSched2⟩, hmem.2.2.1, ?_, ?_⟩
    · rw [hval_star, varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def,
        (h2 (115 / 47)).2.2]
      norm_num
    · rw [hval_star, varMMeanService_def, (h2 (115 / 47)).1]
      norm_num
  · rw [harqOptZeroWaitAoIOn_varM_sdoCounterexample_eq_seven, hval_star]
    norm_num

/-- Variable-$m$ Counterexample 2 ($p_3 = 38/59$): across ALL variable-$m$ integer-feasible
schedules `allRealIntSchedules 1 4`, no $\lambda \in \mathbb{R}$ admits a fixed point. -/
theorem harqAuxValueOn_varM_sdoCounterexample_no_fixed_point (lmda : ℝ) :
    let S := allRealIntSchedules 1 4
    let hS := allRealIntSchedules_nonempty (k := 1) (N_max := 4) (by decide)
    let P := sdoCounterexampleAckProb (38 / 59)
    ¬ ∃ s ∈ S, auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda =
        auxObjectiveFromMoments (varMMeanService P 1 s) (varMSecondMomentService P 1 s) lmda ∧
      auxValueOn S hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda =
        varMMeanService P 1 s := by
  intro S hS P
  rintro ⟨s, hs, hmin, hfp⟩
  have hmem := varM_mem_allRealIntSchedules_one_four
  have h0 := harqMoments_sdoVarMSched0 (38 / 59) lmda
  have h1 := harqMoments_sdoCounterexampleSched1 (38 / 59) lmda
  have h2 := harqMoments_sdoCounterexampleSched2 (38 / 59) lmda
  have h3 := harqMoments_sdoVarMSched3 (38 / 59) lmda
  rcases mem_allRealIntSchedules_one_four_cases hs with rfl | rfl | rfl | rfl
  · have hle1 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda hmem.2.1
    simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
      at hmin hfp hle1
    linarith [h0.1, h0.2.2.2, h1.2.2.2]
  · have hle2 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda
      hmem.2.2.1
    simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
      at hmin hfp hle2
    linarith [h1.1, h1.2.2.2, h2.2.2]
  · have hle1 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda hmem.2.1
    simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
      at hmin hfp hle1
    linarith [h1.2.2.2, h2.1, h2.2.2]
  · have hle2 := auxValueOn_le hS (varMMeanService P 1) (varMSecondMomentService P 1) lmda
      hmem.2.2.1
    simp only [varMMeanService_def, varMSecondMomentService_def, ← harqAuxObjective_def]
      at hmin hfp hle2
    linarith [h2.2.2, h3.2.2]

/-- Standing-hypothesis non-vacuity witness: all standing assumptions of Sections II–III ($0 < k$,
$k < N_{\max}$, $\beta \ge 0$, $P : \mathbb{R} \to [0, 1]$ monotone on $\mathbb{R}$ and strictly
increasing on $[0, 4]$, nonempty feasible catalog `allRealIntSchedules 1 4`, and positive mean
service times across every feasible schedule) hold jointly on both counterexample instances
$p_3 \in \{13/20, 38/59\}$. -/
theorem sdoCounterexample_standing_hypotheses_nonvacuous :
    (0 : ℕ) < 1 ∧ (1 : ℕ) < 4 ∧ (0 : ℝ) ≤ 1 ∧
      (∀ p₃ ∈ ({13 / 20, 38 / 59} : Set ℝ),
        (∀ x : ℝ, sdoCounterexampleAckProb p₃ x ∈ Set.Icc (0 : ℝ) 1) ∧
        Monotone (sdoCounterexampleAckProb p₃) ∧
        StrictMonoOn (sdoCounterexampleAckProb p₃) (Set.Icc 0 4) ∧
        (allRealIntSchedules 1 4).Nonempty ∧
        (∀ s ∈ allRealIntSchedules 1 4,
          IsFeasibleSchedule 1 4 s.2 ∧
          0 < varMMeanService (sdoCounterexampleAckProb p₃) 1 s)) := by
  refine ⟨by decide, by decide, zero_le_one, fun p₃ hp₃ ↦ ?_⟩
  have hp_bounds : 1 / 2 < p₃ ∧ p₃ < 1 := by
    rcases hp₃ with rfl | rfl <;> constructor <;> norm_num
  refine ⟨sdoCounterexampleAckProb_mem_Icc hp_bounds.1.le hp_bounds.2.le,
    monotone_sdoCounterexampleAckProb hp_bounds.1.le hp_bounds.2.le,
    strictMonoOn_sdoCounterexampleAckProb hp_bounds.1 hp_bounds.2,
    allRealIntSchedules_nonempty (by decide), fun s hs ↦ ?_⟩
  have hfeas := isFeasibleSchedule_sdoCounterexampleSched
  have hpos : ∀ {m : ℕ} (N : Fin (m + 1) → ℝ), IsFeasibleSchedule 1 4 N →
      0 < harqMeanService (sdoCounterexampleAckProb p₃) N 1 := fun N hN ↦ by
    have hN' := isFeasibleSchedule_iff.mp hN
    refine harqMeanService_pos (by linarith [hN'.1]) hN'.2.1 zero_le_one
      (sdoCounterexampleAckProb_mem_Icc hp_bounds.1.le hp_bounds.2.le _).1
      ((monotone_sdoCounterexampleAckProb hp_bounds.1.le hp_bounds.2.le).comp hN'.2.1.monotone)
      (fun f ↦ (sdoCounterexampleAckProb_mem_Icc hp_bounds.1.le hp_bounds.2.le _).2)
  rcases mem_allRealIntSchedules_one_four_cases hs with rfl | rfl | rfl | rfl
  · exact ⟨hfeas.1, hpos _ hfeas.1⟩
  · exact ⟨hfeas.2.1, hpos _ hfeas.2.1⟩
  · exact ⟨hfeas.2.2.1, hpos _ hfeas.2.2.1⟩
  · exact ⟨hfeas.2.2.2, hpos _ hfeas.2.2.2⟩

end Papers.arxiv_2102_07756

end

end
