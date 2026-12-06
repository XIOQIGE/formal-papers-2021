module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2102_07756.SDO
public import Papers.arxiv_2102_07756.WaitingPolicy
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Convolutional Code Case Study and Baseline Comparisons (`arXiv:2102.07756v1`)

This module formalizes Section V ("Case Study: Convolutional Codes" and "Comparison to Baseline
Schemes: IIR and FR", `\label{sec_conv}`, `\label{sec_conv_fix_m}`, eq. (32)) of Ahmed Arafa
and Richard D. Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"*
(`arXiv:2102.07756v1`), reusing canonical Gaussian tail (`ProbabilityTheory.gaussianQ`) and
geometric distribution (`ProbabilityTheory.geometricMeasure`, `TauCeti.Probability`) APIs:

1. **Convolutional code ACK model and case study (Section V-A & V-B, eq. (32))**:
   `convCodeAckProb k N` defined via `ProbabilityTheory.gaussianQ`, proved strictly positive,
   strictly less than $1$, strictly increasing on $(0, \infty)$ for $k > 0$, and smooth with
   positive derivative; case-study constants $k = 64$, $N_m = 192$; fixed-$N_1$ and fixed-$m$
   optimization; and joint instantiation of Sections II–IV on a concrete multi-stage convolutional
   code schedule (`convCodeSampleSchedule = ![119, 130, 148, 192]`, $\beta = 10$).
2. **Baseline 1 — Infinite Incremental Redundancy (IIR) and HARQ dominance (Section V-C)**:
   `iirSchedule` ($N_{f+1} = N_f + 1$) and `iirIntSchedule`, proved feasible as a special case of
   variable-$m$ HARQ and hence dominated by optimal variable-$m$ HARQ
   (`harqVarMOptZeroWaitAoI_le_iirIntSchedule`).
3. **Baseline 2 — Fixed Redundancy (FR) without and with replacement (Section V-C)**:
   Attempt law bridged to `ProbabilityTheory.geometricMeasure p`, first/second moments and $L^2$
   regularity proved via `TauCeti.Probability` and `PaperLib.Probability.MonteCarlo`, exact
   closed-form AoI $(N_1 + \beta)(2/p - 1/2)$ (without replacement, zero wait) and
   $(N_1 + \beta)(1/p + 1/2)$ (with replacement), zero-wait optimality for FR with replacement over
   all nonnegative waits, and strict AoI dominance of FR with replacement over FR without
   replacement under both zero wait and **every** nonnegative $L^2$ waiting policy (including all
   thresholds $\gamma \in \mathbb{R}$).

## Main declarations

* `Papers.«arxiv-2102.07756».convCodeAckProb`,
  `Papers.«arxiv-2102.07756».hasDerivAt_convCodeAckProb`,
  `Papers.«arxiv-2102.07756».strictMonoOn_convCodeAckProb`,
  `Papers.«arxiv-2102.07756».convCodeCaseStudyK`,
  `Papers.«arxiv-2102.07756».convCodeCaseStudyNMax`,
  `Papers.«arxiv-2102.07756».optimalHarqZeroWaitAoI`,
  `Papers.«arxiv-2102.07756».convCode_case_study_joint_witness`: convolutional code ACK model,
  partition optimization, and concrete joint instantiation of Sections II–IV.
* `Papers.«arxiv-2102.07756».iirSchedule`, `Papers.«arxiv-2102.07756».iirIntSchedule`,
  `Papers.«arxiv-2102.07756».harqVarMOptZeroWaitAoI_le_iirIntSchedule`: IIR baseline and formal
  HARQ $\le$ IIR dominance.
* `Papers.«arxiv-2102.07756».geomAttemptProb`,
  `Papers.«arxiv-2102.07756».integral_frServiceTime_geometricMeasure`,
  `Papers.«arxiv-2102.07756».integral_sq_frServiceTime_geometricMeasure`,
  `Papers.«arxiv-2102.07756».frNoReplacementZeroWaitAoI`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_sub_mul_of_indep_wait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_le_of_indep_nonneg_wait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_lt_of_indep_pos_wait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_le_of_nonneg_wait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_le_thresholdWait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_lt_frNoReplacementZeroWaitAoI`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_lt_frNoReplacement_of_nonneg_wait`,
  `Papers.«arxiv-2102.07756».frWithReplacementAoI_lt_frNoReplacement_thresholdWait`: Fixed
  Redundancy baselines via `geometricMeasure`, zero-wait optimality with replacement, and strict
  dominance over FR without replacement for arbitrary waiting policies.

## Source correspondence

* Section V (`\label{sec_conv}`), eq. (32) (`\label{eq_p-ack_convl}`): `convCodeAckProb`,
  `convCodeAckProb_pos`, `convCodeAckProb_lt_one`, `strictMonoOn_convCodeAckProb`,
  `monotoneOn_convCodeAckProb`, `hasDerivAt_convCodeAckProb`, `convCodeCaseStudyK`,
  `convCodeCaseStudyNMax`, `convCodeSampleSchedule`, `convCodeSampleSchedule_ackProb_mono`,
  `convCode_case_study_joint_witness`.
* Section V-A & V-B (`\label{sec_conv_fix_m}`): `optimalHarqZeroWaitAoI`,
  `optimalHarqZeroWaitAoI_le`, `exists_mem_eq_optimalHarqZeroWaitAoI`,
  `optimalHarqZeroWaitAoI_mono`, `optimalHarqZeroWaitAoI_biUnion`.
* Section V-C (`IIR`): `iirSchedule`, `iirIntSchedule`, `isFeasibleSchedule_iirSchedule_iff`,
  `mem_allIntSchedules_iirIntSchedule`, `harqVarMOptZeroWaitAoI_le_iirIntSchedule`.
* Section V-C (`FR`): `geomAttemptProb`, `geometricMeasure_real_singleton_eq_geomAttemptProb`,
  `integral_frServiceTime_geometricMeasure`, `integral_sq_frServiceTime_geometricMeasure`,
  `frNoReplacementZeroWaitAoI_eq`, `frWithReplacementExpectedEpochArea_div_length`,
  `frWithReplacementAoI_sub_mul_of_indep_wait`, `frWithReplacementAoI_le_of_indep_nonneg_wait`,
  `frWithReplacementAoI_lt_of_indep_pos_wait`, `frWithReplacementAoI_le_of_nonneg_wait`,
  `frWithReplacementAoI_le_thresholdWait`, `frWithReplacementAoI_lt_frNoReplacementZeroWaitAoI`,
  `frWithReplacementAoI_lt_frNoReplacement_of_nonneg_wait`,
  `frWithReplacementAoI_lt_frNoReplacement_thresholdWait`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Convolutional code ACK probability model and case study (Section V-A & V-B) -/

/-- Gaussian approximation of the cumulative ACK probability
$P_{\mathrm{ACK}}^{(N)} = Q\!\left(\frac{k/N - 0.5666}{0.0573}\right)$ for a tail-biting
convolutional code encoding $k$-bit messages at blocklength $N$ over a $2\,\mathrm{dB}$ AWGN
channel (eq. (32)), using canonical `ProbabilityTheory.gaussianQ`. -/
def convCodeAckProb (k N : ℝ) : ℝ := gaussianQ ((k / N - 0.5666) / 0.0573)

/-- Definitional expansion of `convCodeAckProb`. -/
theorem convCodeAckProb_def (k N : ℝ) :
    convCodeAckProb k N = gaussianQ ((k / N - 0.5666) / 0.0573) := by rfl

/-- `convCodeAckProb k N` is strictly positive everywhere. -/
theorem convCodeAckProb_pos (k N : ℝ) : 0 < convCodeAckProb k N :=
  gaussianQ_pos _

/-- `convCodeAckProb k N` is nonnegative everywhere. -/
theorem convCodeAckProb_nonneg (k N : ℝ) : 0 ≤ convCodeAckProb k N :=
  gaussianQ_nonneg _

/-- `convCodeAckProb k N` is strictly less than $1$ everywhere. -/
theorem convCodeAckProb_lt_one (k N : ℝ) : convCodeAckProb k N < 1 :=
  gaussianQ_lt_one _

/-- For $k > 0$, $N \mapsto P_{\mathrm{ACK}}^{(N)}$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_convCodeAckProb {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (convCodeAckProb k) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  rw [convCodeAckProb_def, convCodeAckProb_def]
  refine strictAnti_gaussianQ ?_
  have hdiv : k / N₂ < k / N₁ := div_lt_div_of_pos_left hk hN₁ hlt
  exact div_lt_div_of_pos_right (sub_lt_sub_right hdiv _) (by norm_num)

/-- For $k \ge 0$, $N \mapsto P_{\mathrm{ACK}}^{(N)}$ is monotone nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_convCodeAckProb {k : ℝ} (hk : 0 ≤ k) :
    MonotoneOn (convCodeAckProb k) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ _ hle
  rw [convCodeAckProb_def, convCodeAckProb_def]
  refine antitone_gaussianQ ?_
  have hdiv : k / N₂ ≤ k / N₁ := div_le_div_of_nonneg_left hk hN₁ hle
  exact div_le_div_of_nonneg_right (sub_le_sub_right hdiv _) (by norm_num)

/-- Analytic derivative of `convCodeAckProb k` at $N \ne 0$:
$$P_{\mathrm{ACK}}^{\prime(N)} = \phi\!\left(\frac{k/N - 0.5666}{0.0573}\right)
  \frac{k}{0.0573 N^2}.$$ -/
def convCodeAckProbDeriv (k N : ℝ) : ℝ :=
  gaussianPDFReal 0 1 ((k / N - 0.5666) / 0.0573) * k / (0.0573 * N ^ 2)

/-- For $k > 0$ and $N \ne 0$, `convCodeAckProbDeriv k N` is strictly positive. -/
theorem convCodeAckProbDeriv_pos {k N : ℝ} (hk : 0 < k) (hN : N ≠ 0) :
    0 < convCodeAckProbDeriv k N := by
  rw [convCodeAckProbDeriv]
  have hφ : 0 < gaussianPDFReal 0 1 ((k / N - 0.5666) / 0.0573) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  positivity

/-- `convCodeAckProb k` has derivative `convCodeAckProbDeriv k N` at every $N \ne 0$. -/
theorem hasDerivAt_convCodeAckProb (k : ℝ) {N : ℝ} (hN : N ≠ 0) :
    HasDerivAt (convCodeAckProb k) (convCodeAckProbDeriv k N) N := by
  have hinv : HasDerivAt (fun x : ℝ ↦ k / x) (-k / N ^ 2) N := by
    have hi := (hasDerivAt_inv hN).const_mul k
    convert hi using 1
    · ext x
      exact div_eq_mul_inv k x
    · ring
  have harg : HasDerivAt (fun x : ℝ ↦ (k / x - 0.5666) / 0.0573) ((-k / N ^ 2) / 0.0573) N :=
    ((hinv.sub_const 0.5666).div_const 0.0573)
  have hcomp := (hasDerivAt_gaussianQ ((k / N - 0.5666) / 0.0573)).comp N harg
  refine hcomp.congr_deriv ?_
  rw [convCodeAckProbDeriv]
  ring

/-- Measurement length $k = 64$ bits used in the tail-biting convolutional code case study. -/
def convCodeCaseStudyK : ℕ := 64

/-- Definitional value of `convCodeCaseStudyK`. -/
theorem convCodeCaseStudyK_def : convCodeCaseStudyK = 64 := by rfl

/-- Maximum cumulative blocklength $N_m = 192$ bits used in the convolutional code case study. -/
def convCodeCaseStudyNMax : ℕ := 192

/-- Definitional value of `convCodeCaseStudyNMax`. -/
theorem convCodeCaseStudyNMax_def : convCodeCaseStudyNMax = 192 := by rfl

/-- Optimal zero-wait AoI $\rho_0^*(S)$ over a nonempty finite set $S$ of $(m + 1)$-stage HARQ
schedules (used for fixed-$N_1$ and fixed-$m$ partition optimization in Section V-A & V-B). -/
def optimalHarqZeroWaitAoI {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS (fun N ↦ harqZeroWaitAoI P N β)

/-- Definitional expansion of `optimalHarqZeroWaitAoI`. -/
theorem optimalHarqZeroWaitAoI_def {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) :
    optimalHarqZeroWaitAoI P β S hS = S.inf' hS (fun N ↦ harqZeroWaitAoI P N β) := by rfl

/-- Every schedule $N \in S$ has zero-wait AoI at least `optimalHarqZeroWaitAoI P β S hS`. -/
theorem optimalHarqZeroWaitAoI_le {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) {N : Fin (m + 1) → ℝ} (hN : N ∈ S) :
    optimalHarqZeroWaitAoI P β S hS ≤ harqZeroWaitAoI P N β :=
  Finset.inf'_le (fun N ↦ harqZeroWaitAoI P N β) hN

/-- Some schedule $N^* \in S$ attains `optimalHarqZeroWaitAoI P β S hS`. -/
theorem exists_mem_eq_optimalHarqZeroWaitAoI {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) :
    ∃ N ∈ S, harqZeroWaitAoI P N β = optimalHarqZeroWaitAoI P β S hS := by
  obtain ⟨N, hN, heq⟩ := Finset.exists_mem_eq_inf' hS (fun N ↦ harqZeroWaitAoI P N β)
  exact ⟨N, hN, heq.symm⟩

/-- Restricting the feasible schedule set ($S_1 \subseteq S_2$, e.g. fixing $m$) cannot decrease
the optimal zero-wait AoI. -/
theorem optimalHarqZeroWaitAoI_mono {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    {S₁ S₂ : Finset (Fin (m + 1) → ℝ)} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) :
    optimalHarqZeroWaitAoI P β S₂ hS₂ ≤ optimalHarqZeroWaitAoI P β S₁ hS₁ :=
  Finset.inf'_mono (fun N ↦ harqZeroWaitAoI P N β) hsub hS₁

/-- Two-stage optimization: minimizing $\rho_0^*(N_1)$ over $N_1 \in I$ recovers the global
minimum over $\bigcup_{N_1 \in I} S(N_1)$. -/
theorem optimalHarqZeroWaitAoI_biUnion {m : ℕ} (P : ℝ → ℝ) (β : ℝ) (I : Finset ℝ) (hI : I.Nonempty)
    (S : ℝ → Finset (Fin (m + 1) → ℝ)) (hS : ∀ N₁, (S N₁).Nonempty) :
    optimalHarqZeroWaitAoI P β (I.biUnion S) (hI.biUnion fun N₁ _ ↦ hS N₁) =
      I.inf' hI (fun N₁ ↦ optimalHarqZeroWaitAoI P β (S N₁) (hS N₁)) := by
  simp only [optimalHarqZeroWaitAoI_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hI _ fun N₁ hN₁ ↦ Finset.le_inf' (hS N₁) _ fun N hN ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_biUnion.mpr ⟨N₁, hN₁, hN⟩)
  · refine Finset.le_inf' _ _ fun N hN ↦ ?_
    obtain ⟨N₁, hN₁, hNS⟩ := Finset.mem_biUnion.mp hN
    exact (Finset.inf'_le _ hN₁).trans (Finset.inf'_le _ hNS)

/-- Concrete 4-stage schedule `(119, 130, 148, 192)` for the Section V convolutional code case
study ($k = 64$, $N_m = 192$, $\beta = 10$). -/
def convCodeSampleSchedule : Fin 4 → ℝ := ![119, 130, 148, 192]

/-- Definitional expansion of `convCodeSampleSchedule`. -/
theorem convCodeSampleSchedule_def : convCodeSampleSchedule = ![119, 130, 148, 192] := by rfl

/-- Monotonicity of `convCodeAckProb 64 ∘ convCodeSampleSchedule`. -/
theorem convCodeSampleSchedule_ackProb_mono :
    Monotone (convCodeAckProb (convCodeCaseStudyK : ℝ) ∘ convCodeSampleSchedule) := by
  intro a b hab
  have ha : convCodeSampleSchedule a ∈ Set.Ioi (0 : ℝ) := by
    fin_cases a <;> norm_num [convCodeSampleSchedule_def]
  have hb : convCodeSampleSchedule b ∈ Set.Ioi (0 : ℝ) := by
    fin_cases b <;> norm_num [convCodeSampleSchedule_def]
  have hle : convCodeSampleSchedule a ≤ convCodeSampleSchedule b := by
    fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [convCodeSampleSchedule_def]
  exact monotoneOn_convCodeAckProb (Nat.cast_nonneg _) ha hb hle

/-- Joint non-vacuity witness on the actual Section V convolutional code case study
($k = 64$, $N_m = 192$, $\beta = 10$): `convCodeSampleSchedule` is feasible, satisfies all HARQ
service-measure, CDF, Section III `HasDerivAt`, and Section IV waiting-threshold optimality
hypotheses jointly, yielding $\gamma^* > 0$. -/
theorem convCode_case_study_joint_witness :
    let P := convCodeAckProb (convCodeCaseStudyK : ℝ)
    let N := convCodeSampleSchedule
    let β : ℝ := 10
    IsFeasibleSchedule (convCodeCaseStudyK : ℝ) (convCodeCaseStudyNMax : ℝ) N ∧
      0 ≤ P (N 0) ∧ Monotone (P ∘ N) ∧ (∀ f, P (N f) ≤ 1) ∧
      IsProbabilityMeasure (harqServiceMeasure P N β
        (convCodeAckProb_nonneg _ _)
        convCodeSampleSchedule_ackProb_mono
        (fun _ ↦ (convCodeAckProb_lt_one _ _).le)) ∧
      (∃ lmda : ℝ, HasDerivAt (fun x ↦ harqAuxObjective P (Function.update N 0 x) β lmda)
        ((1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) *
            convCodeAckProbDeriv (convCodeCaseStudyK : ℝ) (N 0)) +
          (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
            ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) *
            convCodeAckProbDeriv (convCodeCaseStudyK : ℝ) (N 0))) (N 0)) ∧
      IsMinOn (harqThresholdAoI P N β) (Set.Ici 0)
        (harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β)) ∧
      0 < harqOptimalWaitThreshold P N β (harqOptimalWaitAoI P N β) := by
  intro P N β
  have hN_eq : N = ![119, 130, 148, 192] := convCodeSampleSchedule_def
  have hfeas : IsFeasibleSchedule (convCodeCaseStudyK : ℝ) (convCodeCaseStudyNMax : ℝ) N := by
    rw [isFeasibleSchedule_iff, convCodeCaseStudyK_def, convCodeCaseStudyNMax_def,
      hN_eq, Fin.strictMono_iff_lt_succ]
    refine ⟨by norm_num, fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> norm_num
  have hN' := isFeasibleSchedule_iff.mp hfeas
  have hP0 : 0 ≤ P (N 0) := convCodeAckProb_nonneg _ _
  have hPmono : Monotone (P ∘ N) := convCodeSampleSchedule_ackProb_mono
  have hP1 : ∀ f, P (N f) ≤ 1 := fun f ↦ (convCodeAckProb_lt_one _ _).le
  have hN0_ne : N 0 ≠ 0 := by norm_num [hN_eq]
  have hN0_pos : 0 < N 0 := by norm_num [hN_eq]
  have hwait := isMinOn_harqThresholdAoI_Ici hN0_pos hN'.2.1 (by norm_num : (0 : ℝ) ≤ β)
    hP0 hPmono hP1
  refine ⟨hfeas, hP0, hPmono, hP1,
    isProbabilityMeasure_harqServiceMeasure P N β _ _ _,
    ⟨0, hasDerivAt_harqAuxObjective_zero N β 0 (hasDerivAt_convCodeAckProb _ hN0_ne)⟩,
    hwait.1, hwait.2.2⟩

/-! ### 2. Baseline 1: Infinite Incremental Redundancy (IIR) and HARQ dominance -/

/-- Cumulative blocklength schedule $N_f = N_1 + f$ for the Infinite Incremental Redundancy (IIR)
baseline scheme ($N_{f+1} = N_f + 1$). -/
def iirSchedule (m : ℕ) (N₁ : ℝ) (f : Fin (m + 1)) : ℝ := N₁ + (f : ℕ)

/-- Definitional expansion of `iirSchedule`. -/
theorem iirSchedule_def (m : ℕ) (N₁ : ℝ) (f : Fin (m + 1)) :
    iirSchedule m N₁ f = N₁ + (f : ℕ) := by rfl

@[simp, grind =]
theorem iirSchedule_zero (m : ℕ) (N₁ : ℝ) : iirSchedule m N₁ 0 = N₁ := by simp [iirSchedule_def]

@[simp, grind =]
theorem iirSchedule_succ (m : ℕ) (N₁ : ℝ) (i : Fin m) :
    iirSchedule m N₁ i.succ = iirSchedule m N₁ i.castSucc + 1 := by
  rw [iirSchedule_def, iirSchedule_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    add_assoc]

@[simp, grind =]
theorem iirSchedule_last (m : ℕ) (N₁ : ℝ) :
    iirSchedule m N₁ (Fin.last m) = N₁ + m := by simp [iirSchedule_def]

/-- Initial IR blocklength of an IIR schedule is $N_1$. -/
theorem irLength_iirSchedule_zero (m : ℕ) (N₁ : ℝ) : irLength (iirSchedule m N₁) 0 = N₁ := by simp

/-- Each incremental IR step of an IIR schedule has length $1$. -/
theorem irLength_iirSchedule_succ (m : ℕ) (N₁ : ℝ) (i : Fin m) :
    irLength (iirSchedule m N₁) i.succ = 1 := by simp

/-- The IIR cumulative blocklength schedule is strictly increasing. -/
theorem strictMono_iirSchedule (m : ℕ) (N₁ : ℝ) : StrictMono (iirSchedule m N₁) := by
  rw [strictMono_iff_irLength_pos]
  intro i
  simp

/-- Feasibility characterization of `iirSchedule m N₁`: $k < N_1$ and $N_1 + m = N_{\max}$. -/
theorem isFeasibleSchedule_iirSchedule_iff (m : ℕ) (k N_max N₁ : ℝ) :
    IsFeasibleSchedule k N_max (iirSchedule m N₁) ↔ k < N₁ ∧ N₁ + m = N_max := by
  simp [isFeasibleSchedule_iff, strictMono_iirSchedule]

/-- Integer IIR schedule $N_f = N_1 + f$ on $\mathrm{Fin}(m + 1) \to \mathbb{N}$. -/
def iirIntSchedule (m N₁ : ℕ) (f : Fin (m + 1)) : ℕ := N₁ + (f : ℕ)

/-- Whenever $k < N_1$ and $N_1 \le N_{\max}$, the integer IIR schedule of $N_{\max} - N_1$
additional stages is integer-feasible and lies in `allIntSchedules k N_max`. -/
theorem mem_allIntSchedules_iirIntSchedule {k N_max N₁ : ℕ} (hk : k < N₁) (hN : N₁ ≤ N_max) :
    (⟨N_max - N₁, iirIntSchedule (N_max - N₁) N₁⟩ : Σ m : ℕ, Fin (m + 1) → ℕ) ∈
      allIntSchedules k N_max := by
  rw [mem_allIntSchedules, isIntFeasibleSchedule_iff]
  refine ⟨hk, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    simp [iirIntSchedule]
  · simp only [iirIntSchedule, Fin.val_last]
    omega

/-- Optimal variable-$m$ HARQ over all integer-feasible schedules `allIntSchedules k N_max`
achieves zero-wait AoI at most that of the IIR schedule (since IIR is a special case of HARQ). -/
theorem harqVarMOptZeroWaitAoI_le_iirIntSchedule (P : ℝ → ℝ) (β : ℝ) {k N_max N₁ : ℕ}
    (hk : k < N₁) (hN : N₁ ≤ N_max) :
    (allIntSchedules k N_max).inf' (allIntSchedules_nonempty (lt_of_lt_of_le hk hN))
        (fun s ↦ harqZeroWaitAoI P (fun f ↦ (s.2 f : ℝ)) β) ≤
      harqZeroWaitAoI P (iirSchedule (N_max - N₁) (N₁ : ℝ)) β := by
  have hmem := mem_allIntSchedules_iirIntSchedule hk hN
  have heq : (fun f : Fin (N_max - N₁ + 1) ↦ (iirIntSchedule (N_max - N₁) N₁ f : ℝ)) =
      iirSchedule (N_max - N₁) (N₁ : ℝ) := by
    ext f
    rw [iirIntSchedule, iirSchedule_def, Nat.cast_add]
  have hle := Finset.inf'_le (fun s : Σ m : ℕ, Fin (m + 1) → ℕ ↦
    harqZeroWaitAoI P (fun f ↦ (s.2 f : ℝ)) β) hmem
  dsimp only at hle
  rwa [heq] at hle

/-! ### 3. Baseline 2: Fixed Redundancy (FR) via `geometricMeasure` & arbitrary wait -/

/-- Probability mass $(1 - p)^n p$ of $n$ failures followed by success on attempt $M = n + 1$. -/
def geomAttemptProb (p : ℝ) (n : ℕ) : ℝ := (1 - p) ^ n * p

/-- Definitional expansion of `geomAttemptProb`. -/
theorem geomAttemptProb_def (p : ℝ) (n : ℕ) : geomAttemptProb p n = (1 - p) ^ n * p := by rfl

/-- Bridge to Mathlib's `ProbabilityTheory.geometricMeasure`: for $p \in (0, 1]$, the singleton
mass of `geometricMeasure p` at $n$ coincides with `geomAttemptProb (p : ℝ) n`. -/
theorem geometricMeasure_real_singleton_eq_geomAttemptProb {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real {n} = geomAttemptProb (p : ℝ) n := by
  rw [geometricMeasure_real_singleton hp n, geomAttemptProb_def]

/-- Service time $(N_1 + \beta)(n + 1)$ on attempt $n + 1$ in Fixed Redundancy (FR). -/
def frServiceTime (N₁ β : ℝ) (n : ℕ) : ℝ := (N₁ + β) * ((n : ℝ) + 1)

/-- Definitional expansion of `frServiceTime`. -/
theorem frServiceTime_def (N₁ β : ℝ) (n : ℕ) : frServiceTime N₁ β n = (N₁ + β) * ((n : ℝ) + 1) := by
  rfl

/-- Expected service time $\mathbb{E}[\tau] = (N_1 + \beta) / p$ for FR without replacement. -/
def frNoReplacementMeanService (N₁ β p : ℝ) : ℝ := (N₁ + β) / p

/-- Definitional expansion of `frNoReplacementMeanService`. -/
theorem frNoReplacementMeanService_def (N₁ β p : ℝ) :
    frNoReplacementMeanService N₁ β p = (N₁ + β) / p := by rfl

/-- Second moment $\mathbb{E}[\tau^2] = (N_1 + \beta)^2 (2 - p) / p^2$ for FR without
replacement. -/
def frNoReplacementSecondMomentService (N₁ β p : ℝ) : ℝ := (N₁ + β) ^ 2 * (2 - p) / p ^ 2

/-- Definitional expansion of `frNoReplacementSecondMomentService`. -/
theorem frNoReplacementSecondMomentService_def (N₁ β p : ℝ) :
    frNoReplacementSecondMomentService N₁ β p = (N₁ + β) ^ 2 * (2 - p) / p ^ 2 := by rfl

/-- Zero-wait AoI $\rho_0^{\mathrm{FR\text{-}no\text{-}rep}}$ for FR without replacement. -/
def frNoReplacementZeroWaitAoI (N₁ β p : ℝ) : ℝ :=
  zeroWaitAoIFromMoments (frNoReplacementMeanService N₁ β p)
    (frNoReplacementSecondMomentService N₁ β p)

/-- Definitional expansion of `frNoReplacementZeroWaitAoI`. -/
theorem frNoReplacementZeroWaitAoI_def (N₁ β p : ℝ) :
    frNoReplacementZeroWaitAoI N₁ β p =
      zeroWaitAoIFromMoments (frNoReplacementMeanService N₁ β p)
        (frNoReplacementSecondMomentService N₁ β p) := by rfl

/-- $L^q$ regularity of `frServiceTime N₁ β` under `ProbabilityTheory.geometricMeasure p` for any
$p \in (0, 1]$ and $q \in [0, \infty)$, via
`TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure`. -/
theorem memLp_frServiceTime_geometricMeasure (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0) (q : ℝ≥0) :
    MemLp (frServiceTime N₁ β) q (geometricMeasure p) := by
  have hnb := TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure
    (r := 1) (p := (p : ℝ)) q
  rw [← TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp] at hnb
  have hcast : MemLp (Nat.cast : ℕ → ℝ) q (geometricMeasure p) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).mp hnb
  have hadd1 : MemLp (fun n : ℕ ↦ (n : ℝ) + 1) q (geometricMeasure p) :=
    hcast.add (memLp_const 1)
  have hfun : frServiceTime N₁ β = fun n : ℕ ↦ (N₁ + β) * ((n : ℝ) + 1) := by
    ext n
    exact frServiceTime_def N₁ β n
  rw [hfun]
  exact hadd1.const_mul (N₁ + β)

/-- Bochner expectation of `frServiceTime N₁ β` under `ProbabilityTheory.geometricMeasure p`
equals `frNoReplacementMeanService N₁ β (p : ℝ)` (via `PaperLib.Probability.MonteCarlo`). -/
theorem integral_frServiceTime_geometricMeasure (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0) :
    (∫ n : ℕ, frServiceTime N₁ β n ∂(geometricMeasure p)) =
      frNoReplacementMeanService N₁ β (p : ℝ) := by
  have hfun : frServiceTime N₁ β = fun n : ℕ ↦ (N₁ + β) * ((n : ℝ) + 1) := rfl
  rw [hfun, integral_const_mul, integral_add_one_geometricMeasure hp,
    frNoReplacementMeanService_def, mul_one_div]

/-- Bochner second moment of `frServiceTime N₁ β` under `ProbabilityTheory.geometricMeasure p`
equals `frNoReplacementSecondMomentService N₁ β (p : ℝ)` (via `TauCeti.Probability`). -/
theorem integral_sq_frServiceTime_geometricMeasure (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0) :
    (∫ n : ℕ, (frServiceTime N₁ β n) ^ 2 ∂(geometricMeasure p)) =
      frNoReplacementSecondMomentService N₁ β (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hnb_sq := TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure
    (r := 1) (p := (p : ℝ)) zero_le_one hp_pos p.2.2
  rw [← TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp] at hnb_sq
  have hsq_map : (∫ n : ℕ, (n : ℝ) ^ 2 ∂(geometricMeasure p)) =
      ∫ x : ℝ, x ^ 2 ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) :=
    (integral_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  have hcast_sq : (∫ n : ℕ, (n : ℝ) ^ 2 ∂(geometricMeasure p)) =
      1 * (1 - (p : ℝ)) * (1 + 1 * (1 - (p : ℝ))) / (p : ℝ) ^ 2 := hsq_map.trans hnb_sq
  have hcast1 : (∫ n : ℕ, (n : ℝ) ∂(geometricMeasure p)) = (1 - (p : ℝ)) / (p : ℝ) := by
    have hmap : (∫ n : ℕ, (n : ℝ) ∂(geometricMeasure p)) =
        ∫ x : ℝ, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) :=
      (integral_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
        aestronglyMeasurable_id).symm
    exact hmap.trans TauCeti.Probability.integral_id_map_cast_geometricMeasure
  have hL2 : MemLp (Nat.cast : ℕ → ℝ) 2 (geometricMeasure p) := by
    have hnb := TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure
      (r := 1) (p := (p : ℝ)) 2
    rw [← TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp] at hnb
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).mp hnb
  have hint_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geometricMeasure p) := hL2.integrable_sq
  have hint_2 : Integrable (fun n : ℕ ↦ 2 * (n : ℝ)) (geometricMeasure p) :=
    TauCeti.Probability.integrable_cast_geometricMeasure.const_mul 2
  have hint_1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (geometricMeasure p) := integrable_const 1
  have hint_12 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2 + 2 * (n : ℝ)) (geometricMeasure p) :=
    hint_sq.add hint_2
  have hadd1_sq : (∫ n : ℕ, ((n : ℝ) + 1) ^ 2 ∂(geometricMeasure p)) =
      (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hfun : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) = fun n : ℕ ↦ ((n : ℝ) ^ 2 + 2 * (n : ℝ)) + 1 := by
      ext n
      ring
    rw [hfun, integral_add hint_12 hint_1, integral_add hint_sq hint_2,
      integral_const_mul, integral_const, probReal_univ, one_smul, hcast_sq, hcast1]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
    ring
  have hfun : (fun n : ℕ ↦ (frServiceTime N₁ β n) ^ 2) =
      fun n : ℕ ↦ (N₁ + β) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    ext n
    rw [frServiceTime_def]
    ring
  rw [hfun, integral_const_mul, hadd1_sq, frNoReplacementSecondMomentService_def, mul_div_assoc]

/-- Closed-form zero-wait AoI for FR without replacement: $(N_1 + \beta)(2/p - 1/2)$. -/
theorem frNoReplacementZeroWaitAoI_eq {N₁ β p : ℝ} (hNβ : N₁ + β ≠ 0) (hp : p ≠ 0) :
    frNoReplacementZeroWaitAoI N₁ β p = (N₁ + β) * (2 / p - 1 / 2) := by
  rw [frNoReplacementZeroWaitAoI_def, zeroWaitAoIFromMoments_def,
    frNoReplacementMeanService_def, frNoReplacementSecondMomentService_def]
  field_simp [hNβ, hp]
  ring

/-- Expected epoch length $(N_1 + \beta) / p$ for FR with replacement under zero wait. -/
def frWithReplacementExpectedEpochLength (N₁ β p : ℝ) : ℝ := (N₁ + β) / p

/-- Definitional expansion of `frWithReplacementExpectedEpochLength`. -/
theorem frWithReplacementExpectedEpochLength_def (N₁ β p : ℝ) :
    frWithReplacementExpectedEpochLength N₁ β p = (N₁ + β) / p := by rfl

/-- Expected epoch AoI area $(N_1 + \beta)\mathbb{E}[L] + \frac{1}{2}\mathbb{E}[L^2]$ for FR
with replacement under zero wait. -/
def frWithReplacementExpectedEpochArea (N₁ β p : ℝ) : ℝ :=
  (N₁ + β) * frNoReplacementMeanService N₁ β p + (1 / 2) * frNoReplacementSecondMomentService N₁ β p

/-- Definitional expansion of `frWithReplacementExpectedEpochArea`. -/
theorem frWithReplacementExpectedEpochArea_def (N₁ β p : ℝ) :
    frWithReplacementExpectedEpochArea N₁ β p = (N₁ + β) * frNoReplacementMeanService N₁ β p +
      (1 / 2) * frNoReplacementSecondMomentService N₁ β p := by rfl

/-- Long-term average AoI $\rho^{\mathrm{FR\text{-}rep}} = (N_1 + \beta)(1/p + 1/2)$ for FR with
replacement. -/
def frWithReplacementAoI (N₁ β p : ℝ) : ℝ := (N₁ + β) * (1 / p + 1 / 2)

/-- Definitional expansion of `frWithReplacementAoI`. -/
theorem frWithReplacementAoI_def (N₁ β p : ℝ) :
    frWithReplacementAoI N₁ β p = (N₁ + β) * (1 / p + 1 / 2) := by rfl

/-- Measure-theoretic expected epoch AoI area under FR with replacement equals
`frWithReplacementExpectedEpochArea`. -/
theorem integral_frWithReplacementEpochArea_geometricMeasure (N₁ β : ℝ) {p : unitInterval}
    (hp : p ≠ 0) :
    (∫ n : ℕ, epochArea (N₁ + β) (frServiceTime N₁ β n) ∂(geometricMeasure p)) =
      frWithReplacementExpectedEpochArea N₁ β (p : ℝ) := by
  have hL2 := memLp_frServiceTime_geometricMeasure N₁ β hp 2
  have h1 : Integrable (fun n : ℕ ↦ (N₁ + β) * frServiceTime N₁ β n) (geometricMeasure p) :=
    (hL2.integrable one_le_two).const_mul (N₁ + β)
  have h2 : Integrable (fun n : ℕ ↦ (1 / 2 : ℝ) * (frServiceTime N₁ β n) ^ 2)
      (geometricMeasure p) := hL2.integrable_sq.const_mul (1 / 2)
  have hfun : (fun n : ℕ ↦ epochArea (N₁ + β) (frServiceTime N₁ β n)) =
      fun n : ℕ ↦ (N₁ + β) * frServiceTime N₁ β n + (1 / 2 : ℝ) * (frServiceTime N₁ β n) ^ 2 := by
    ext n
    rw [epochArea_def]
    ring
  rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_frServiceTime_geometricMeasure N₁ β hp,
    integral_sq_frServiceTime_geometricMeasure N₁ β hp, frWithReplacementExpectedEpochArea_def]

/-- Stationary ratio $\mathbb{E}[Q] / \mathbb{E}[L]$ for FR with replacement under zero wait
reduces to $(N_1 + \beta)(1/p + 1/2)$ (`frWithReplacementAoI`). -/
theorem frWithReplacementExpectedEpochArea_div_length {N₁ β p : ℝ} (hNβ : N₁ + β ≠ 0) (hp : p ≠ 0) :
    frWithReplacementExpectedEpochArea N₁ β p /
      frWithReplacementExpectedEpochLength N₁ β p = frWithReplacementAoI N₁ β p := by
  rw [frWithReplacementExpectedEpochArea_def, frWithReplacementExpectedEpochLength_def,
    frNoReplacementMeanService_def, frNoReplacementSecondMomentService_def,
    frWithReplacementAoI_def]
  field_simp [hNβ, hp]
  ring

private lemma integral_frServiceTime_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0) {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_law : μ.map M = geometricMeasure p) :
    (∫ ω : Ω, frServiceTime N₁ β (M ω) ∂μ) = (N₁ + β) / (p : ℝ) := by
  have hmap : (∫ ω : Ω, frServiceTime N₁ β (M ω) ∂μ) =
      ∫ n : ℕ, frServiceTime N₁ β n ∂(μ.map M) :=
    (integral_map hM_meas.aemeasurable
      (measurable_from_top : Measurable (frServiceTime N₁ β)).aestronglyMeasurable).symm
  rw [hmap, hM_law, integral_frServiceTime_geometricMeasure N₁ β hp, frNoReplacementMeanService_def]

private lemma integral_epochLength_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0) {M : Ω → ℕ}
    (hM_meas : Measurable M) (hM_law : μ.map M = geometricMeasure p)
    {W : Ω → ℝ} (hW2 : MemLp W 2 μ) :
    (∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ) =
      (∫ ω, W ω ∂μ) + (N₁ + β) / (p : ℝ) := by
  have hmp : MeasurePreserving M μ (geometricMeasure p) := ⟨hM_meas, hM_law⟩
  have hT_int : Integrable (fun ω : Ω ↦ frServiceTime N₁ β (M ω)) μ :=
    ((memLp_frServiceTime_geometricMeasure N₁ β hp 2).comp_measurePreserving hmp).integrable
      one_le_two
  simp_rw [epochLength_def]
  rw [integral_add (hW2.integrable one_le_two) hT_int,
    integral_frServiceTime_of_map_eq N₁ β hp hM_meas hM_law]

/-- Exact AoI-gap identity for FR with replacement under any causal $L^2$ wait $W \ge 0$
independent of the epoch geometric attempt count $M \sim \mathrm{Geom}(p)$:
$\mathbb{E}[Q] - \rho^{\mathrm{FR\text{-}rep}}\mathbb{E}[L] =
\frac{1}{2}(N_1 + \beta)\mathbb{E}[W] + \frac{1}{2}\mathbb{E}[W^2]$. -/
theorem frWithReplacementAoI_sub_mul_of_indep_wait {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (N₁ β : ℝ) {p : unitInterval} (hp : p ≠ 0)
    {M : Ω → ℕ} (hM_meas : Measurable M) (hM_law : μ.map M = geometricMeasure p)
    {W : Ω → ℝ} (hW2 : MemLp W 2 μ) (hIndep : IndepFun W M μ) :
    (∫ ω : Ω, epochArea (N₁ + β) (epochLength (W ω) (frServiceTime N₁ β (M ω))) ∂μ) -
      frWithReplacementAoI N₁ β (p : ℝ) *
        (∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ) =
      (1 / 2) * (N₁ + β) * (∫ ω : Ω, W ω ∂μ) + (1 / 2) * (∫ ω : Ω, W ω ^ 2 ∂μ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hmp : MeasurePreserving M μ (geometricMeasure p) := ⟨hM_meas, hM_law⟩
  have hT2 : MemLp (fun ω : Ω ↦ frServiceTime N₁ β (M ω)) 2 μ :=
    (memLp_frServiceTime_geometricMeasure N₁ β hp 2).comp_measurePreserving hmp
  have hW_int : Integrable W μ := hW2.integrable one_le_two
  have hT_int : Integrable (fun ω : Ω ↦ frServiceTime N₁ β (M ω)) μ := hT2.integrable one_le_two
  have hET := integral_frServiceTime_of_map_eq N₁ β hp hM_meas hM_law
  have hET2 : (∫ ω : Ω, (frServiceTime N₁ β (M ω)) ^ 2 ∂μ) =
      (N₁ + β) ^ 2 * (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hmeas_sq : Measurable (fun n : ℕ ↦ (frServiceTime N₁ β n) ^ 2) := measurable_from_top
    have hmap : (∫ ω : Ω, (frServiceTime N₁ β (M ω)) ^ 2 ∂μ) =
        ∫ n : ℕ, (frServiceTime N₁ β n) ^ 2 ∂(μ.map M) :=
      (integral_map hM_meas.aemeasurable hmeas_sq.aestronglyMeasurable).symm
    rw [hmap, hM_law, integral_sq_frServiceTime_geometricMeasure N₁ β hp,
      frNoReplacementSecondMomentService_def]
  have hEL := integral_epochLength_of_map_eq N₁ β hp hM_meas hM_law hW2
  have hIndepT : IndepFun W (fun ω ↦ frServiceTime N₁ β (M ω)) μ :=
    hIndep.comp measurable_id (measurable_from_top : Measurable (frServiceTime N₁ β))
  have hEWT : (∫ ω : Ω, W ω * frServiceTime N₁ β (M ω) ∂μ) =
      (∫ ω, W ω ∂μ) * ((N₁ + β) / (p : ℝ)) := by
    rw [hIndepT.integral_fun_mul_eq_mul_integral hW2.aestronglyMeasurable
      hT2.aestronglyMeasurable, hET]
  have hEQ : (∫ ω : Ω, epochArea (N₁ + β) (epochLength (W ω) (frServiceTime N₁ β (M ω))) ∂μ) =
      (N₁ + β) * (∫ ω, W ω ∂μ) + (N₁ + β) * ((N₁ + β) / (p : ℝ)) +
        (1 / 2) * (∫ ω, W ω ^ 2 ∂μ) + (∫ ω, W ω ∂μ) * ((N₁ + β) / (p : ℝ)) +
        (1 / 2) * ((N₁ + β) ^ 2 * (2 - (p : ℝ)) / (p : ℝ) ^ 2) := by
    have h1 : Integrable (fun ω ↦ (N₁ + β) * W ω) μ := hW_int.const_mul (N₁ + β)
    have h2 : Integrable (fun ω ↦ (N₁ + β) * frServiceTime N₁ β (M ω)) μ :=
      hT_int.const_mul (N₁ + β)
    have h3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * W ω ^ 2) μ := hW2.integrable_sq.const_mul (1 / 2)
    have h4 : Integrable (fun ω ↦ W ω * frServiceTime N₁ β (M ω)) μ := hW2.integrable_mul hT2
    have h5 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (frServiceTime N₁ β (M ω)) ^ 2) μ :=
      hT2.integrable_sq.const_mul (1 / 2)
    have h12 : Integrable (fun ω ↦ (N₁ + β) * W ω + (N₁ + β) * frServiceTime N₁ β (M ω)) μ :=
      h1.add h2
    have h123 : Integrable (fun ω ↦
        ((N₁ + β) * W ω + (N₁ + β) * frServiceTime N₁ β (M ω)) + (1 / 2 : ℝ) * W ω ^ 2) μ :=
      h12.add h3
    have h1234 : Integrable (fun ω ↦
        (((N₁ + β) * W ω + (N₁ + β) * frServiceTime N₁ β (M ω)) + (1 / 2 : ℝ) * W ω ^ 2) +
          W ω * frServiceTime N₁ β (M ω)) μ :=
      h123.add h4
    have hfun : (fun ω ↦ epochArea (N₁ + β) (epochLength (W ω) (frServiceTime N₁ β (M ω)))) =
        fun ω ↦ ((((N₁ + β) * W ω + (N₁ + β) * frServiceTime N₁ β (M ω)) +
          (1 / 2 : ℝ) * W ω ^ 2) + W ω * frServiceTime N₁ β (M ω)) +
          (1 / 2 : ℝ) * (frServiceTime N₁ β (M ω)) ^ 2 := by
      ext ω
      rw [epochArea_def, epochLength_def]
      ring
    rw [hfun, integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hET, hET2, hEWT]
  rw [hEQ, hEL, frWithReplacementAoI_def]
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  field_simp [hp_ne]
  ring

/-- Zero-wait optimality for FR with replacement (\cite[Theorem 2]{arafa-aoi-estimate-ou}):
for any causal nonnegative $L^2$ wait $W \ge 0$ independent of the current epoch's geometric attempt
count $M \sim \mathrm{Geom}(p)$, zero wait minimizes the stationary long-term average AoI
(with strict suboptimality whenever $\mathbb{E}[W] > 0$). -/
theorem frWithReplacementAoI_le_of_indep_nonneg_wait {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N₁ β : ℝ} {p : unitInterval} (hp : p ≠ 0)
    (hNβ : 0 < N₁ + β) {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_law : μ.map M = geometricMeasure p) {W : Ω → ℝ} (hW_nn : ∀ ω, 0 ≤ W ω)
    (hW2 : MemLp W 2 μ) (hIndep : IndepFun W M μ) :
    frWithReplacementAoI N₁ β (p : ℝ) ≤
      (∫ ω : Ω, epochArea (N₁ + β) (epochLength (W ω) (frServiceTime N₁ β (M ω))) ∂μ) /
        (∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hEL := integral_epochLength_of_map_eq N₁ β hp hM_meas hM_law hW2
  have hEL_pos : 0 < ∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ := by
    rw [hEL]
    exact add_pos_of_nonneg_of_pos (integral_nonneg hW_nn) (div_pos hNβ hp_pos)
  have hgap := frWithReplacementAoI_sub_mul_of_indep_wait N₁ β hp hM_meas hM_law hW2 hIndep
  have hEW_nn : 0 ≤ ∫ ω, W ω ∂μ := integral_nonneg hW_nn
  have hWsq_nn : 0 ≤ ∫ ω : Ω, W ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (W ω)
  have hgap_nn : 0 ≤ (1 / 2 : ℝ) * (N₁ + β) * (∫ ω, W ω ∂μ) + (1 / 2 : ℝ) * (∫ ω, W ω ^ 2 ∂μ) :=
    by positivity
  rw [le_div_iff₀ hEL_pos]
  linarith

/-- Strict suboptimality of any positive-mean causal wait ($\mathbb{E}[W] > 0$) for FR with
replacement. -/
theorem frWithReplacementAoI_lt_of_indep_pos_wait {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N₁ β : ℝ} {p : unitInterval} (hp : p ≠ 0)
    (hNβ : 0 < N₁ + β) {M : Ω → ℕ} (hM_meas : Measurable M)
    (hM_law : μ.map M = geometricMeasure p) {W : Ω → ℝ} (hW_pos : 0 < ∫ ω, W ω ∂μ)
    (hW2 : MemLp W 2 μ) (hIndep : IndepFun W M μ) :
    frWithReplacementAoI N₁ β (p : ℝ) <
      (∫ ω : Ω, epochArea (N₁ + β) (epochLength (W ω) (frServiceTime N₁ β (M ω))) ∂μ) /
        (∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hEL := integral_epochLength_of_map_eq N₁ β hp hM_meas hM_law hW2
  have hEL_pos : 0 < ∫ ω : Ω, epochLength (W ω) (frServiceTime N₁ β (M ω)) ∂μ := by
    rw [hEL]
    exact add_pos hW_pos (div_pos hNβ hp_pos)
  have hgap := frWithReplacementAoI_sub_mul_of_indep_wait N₁ β hp hM_meas hM_law hW2 hIndep
  have hWsq_nn : 0 ≤ ∫ ω : Ω, W ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (W ω)
  have hgap_pos : 0 < (1 / 2 : ℝ) * (N₁ + β) * (∫ ω, W ω ∂μ) + (1 / 2 : ℝ) * (∫ ω, W ω ^ 2 ∂μ) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  rw [lt_div_iff₀ hEL_pos]
  linarith

/-- Specialization of zero-wait optimality for FR with replacement to any deterministic
wait $w \ge 0$ under `geometricMeasure p`. -/
theorem frWithReplacementAoI_le_of_nonneg_wait {N₁ β : ℝ} {p : unitInterval} (hp : p ≠ 0)
    (hNβ : 0 < N₁ + β) {w : ℝ} (hw : 0 ≤ w) :
    frWithReplacementAoI N₁ β (p : ℝ) ≤
      (∫ n : ℕ, epochArea (N₁ + β) (epochLength w (frServiceTime N₁ β n))
          ∂(geometricMeasure p)) /
        (∫ n : ℕ, epochLength w (frServiceTime N₁ β n) ∂(geometricMeasure p)) :=
  frWithReplacementAoI_le_of_indep_nonneg_wait hp hNβ measurable_id Measure.map_id
    (fun _ ↦ hw) (memLp_const w) (indepFun_const_left w id)

/-- Threshold waiting specialization for FR with replacement: since the starting age is fixed at
$\overline{\tau} = N_1 + \beta$, every threshold $\gamma \in \mathbb{R}$ induces deterministic wait
$w = [\gamma - (N_1 + \beta)]^+ \ge 0$ and achieves AoI at least `frWithReplacementAoI`. -/
theorem frWithReplacementAoI_le_thresholdWait {N₁ β : ℝ} {p : unitInterval} (hp : p ≠ 0)
    (hNβ : 0 < N₁ + β) (γ : ℝ) :
    frWithReplacementAoI N₁ β (p : ℝ) ≤
      (∫ n : ℕ, epochArea (N₁ + β) (epochLength (thresholdWait γ (N₁ + β)) (frServiceTime N₁ β n))
          ∂(geometricMeasure p)) /
        (∫ n : ℕ, epochLength (thresholdWait γ (N₁ + β)) (frServiceTime N₁ β n)
          ∂(geometricMeasure p)) :=
  frWithReplacementAoI_le_of_nonneg_wait hp hNβ (thresholdWait_nonneg γ _)

/-- Exact zero-wait AoI gap:
$\rho_0^{\mathrm{FR\text{-}no\text{-}rep}} - \rho^{\mathrm{FR\text{-}rep}} =
(N_1 + \beta)(1 - p) / p$. -/
theorem frNoReplacementZeroWaitAoI_sub_frWithReplacementAoI {N₁ β p : ℝ}
    (hNβ : N₁ + β ≠ 0) (hp : p ≠ 0) :
    frNoReplacementZeroWaitAoI N₁ β p - frWithReplacementAoI N₁ β p = (N₁ + β) * (1 - p) / p := by
  rw [frNoReplacementZeroWaitAoI_eq hNβ hp, frWithReplacementAoI_def]
  field_simp [hp]
  ring

/-- For $N_1 + \beta > 0$ and $0 < p < 1$, FR with replacement strictly beats zero-wait FR without
replacement. -/
theorem frWithReplacementAoI_lt_frNoReplacementZeroWaitAoI {N₁ β p : ℝ}
    (hNβ : 0 < N₁ + β) (hp0 : 0 < p) (hp1 : p < 1) :
    frWithReplacementAoI N₁ β p < frNoReplacementZeroWaitAoI N₁ β p := by
  rw [← sub_pos, frNoReplacementZeroWaitAoI_sub_frWithReplacementAoI (ne_of_gt hNβ) (ne_of_gt hp0)]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- For $N_1 + \beta > 0$ and $0 < p < 1$, FR with replacement strictly beats FR without
replacement under **every** nonnegative $L^2$ waiting policy $W(\overline{\tau}) \ge 0$ on the
i.i.d. geometric product measure `(geometricMeasure p).prod (geometricMeasure p)`. -/
theorem frWithReplacementAoI_lt_frNoReplacement_of_nonneg_wait {N₁ β : ℝ} {p : unitInterval}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hNβ : 0 < N₁ + β) {W : ℝ → ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hW_meas : Measurable W)
    (hW2 : MemLp (fun n : ℕ ↦ W (frServiceTime N₁ β n)) 2 (geometricMeasure p)) :
    let μ := geometricMeasure p
    let μProd := μ.prod μ
    let τbar : ℕ × ℕ → ℝ := fun ω ↦ frServiceTime N₁ β ω.1
    let τ : ℕ × ℕ → ℝ := fun ω ↦ frServiceTime N₁ β ω.2
    frWithReplacementAoI N₁ β (p : ℝ) <
      (∫ ω : ℕ × ℕ, epochArea (τbar ω) (epochLength (W (τbar ω)) (τ ω)) ∂μProd) /
        (∫ ω : ℕ × ℕ, epochLength (W (τbar ω)) (τ ω) ∂μProd) := by
  intro μ μProd τbar τ
  have hp_pos : (0 : ℝ) < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp1)
  have hT2 : MemLp (frServiceTime N₁ β) 2 μ := memLp_frServiceTime_geometricMeasure N₁ β hp0 2
  have hT_meas : Measurable (frServiceTime N₁ β) := measurable_from_top
  have hτbar_meas : Measurable τbar := hT_meas.comp measurable_fst
  have hτ_meas : Measurable τ := hT_meas.comp measurable_snd
  have hτbar_L2 : MemLp τbar 2 μProd := hT2.comp_measurePreserving measurePreserving_fst
  have hτ_L2 : MemLp τ 2 μProd := hT2.comp_measurePreserving measurePreserving_snd
  have hW_L2 : MemLp (fun ω ↦ W (τbar ω)) 2 μProd :=
    hW2.comp_measurePreserving measurePreserving_fst
  have hindep_τ : IndepFun τbar τ μProd := indepFun_prod hT_meas hT_meas
  have hindep_Wτ : IndepFun (fun ω ↦ W (τbar ω)) τ μProd :=
    hindep_τ.comp hW_meas measurable_id
  have hident : IdentDistrib τbar τ μProd μProd := by
    refine ⟨hτbar_meas.aemeasurable, hτ_meas.aemeasurable, ?_⟩
    rw [show τbar = frServiceTime N₁ β ∘ Prod.fst from rfl,
      show τ = frServiceTime N₁ β ∘ Prod.snd from rfl,
      ← Measure.map_map hT_meas measurable_fst, ← Measure.map_map hT_meas measurable_snd,
      (measurePreserving_fst : MeasurePreserving Prod.fst μProd μ).map_eq,
      (measurePreserving_snd : MeasurePreserving Prod.snd μProd μ).map_eq]
  have hEL : (∫ ω, epochLength (W (τbar ω)) (τ ω) ∂μProd) =
      (∫ ω, W (τbar ω) ∂μProd) + frNoReplacementMeanService N₁ β (p : ℝ) := by
    simp_rw [epochLength_def]
    rw [integral_add (hW_L2.integrable one_le_two) (hτ_L2.integrable one_le_two)]
    congr 1
    rw [integral_prod _ (hτ_L2.integrable one_le_two)]
    simp only [τ, integral_const, probReal_univ, one_smul]
    exact integral_frServiceTime_geometricMeasure N₁ β hp0
  have hEL_pos : 0 < ∫ ω, epochLength (W (τbar ω)) (τ ω) ∂μProd := by
    rw [hEL]
    have h1 : 0 ≤ ∫ ω, W (τbar ω) ∂μProd := integral_nonneg fun ω ↦ hW_nn _
    have h2 : 0 < frNoReplacementMeanService N₁ β (p : ℝ) := by
      rw [frNoReplacementMeanService_def]
      exact div_pos hNβ hp_pos
    linarith
  have hEτ : (∫ ω, τ ω ∂μProd) = frNoReplacementMeanService N₁ β (p : ℝ) := by
    rw [integral_prod _ (hτ_L2.integrable one_le_two)]
    simp only [τ, integral_const, probReal_univ, one_smul]
    exact integral_frServiceTime_geometricMeasure N₁ β hp0
  have hEτ2 : (∫ ω, τ ω ^ 2 ∂μProd) = frNoReplacementSecondMomentService N₁ β (p : ℝ) := by
    rw [integral_prod _ hτ_L2.integrable_sq]
    simp only [τ, integral_const, probReal_univ, one_smul]
    exact integral_sq_frServiceTime_geometricMeasure N₁ β hp0
  have hEQ : (∫ ω, epochArea (τbar ω) (epochLength (W (τbar ω)) (τ ω)) ∂μProd) =
      (∫ ω, τbar ω * W (τbar ω) ∂μProd) + (∫ ω, τ ω ∂μProd) ^ 2 +
        (1 / 2) * (∫ ω, W (τbar ω) ^ 2 ∂μProd) +
        (∫ ω, W (τbar ω) ∂μProd) * (∫ ω, τ ω ∂μProd) +
        (1 / 2) * (∫ ω, τ ω ^ 2 ∂μProd) := by
    have ha : Integrable (fun ω ↦ τbar ω * W (τbar ω)) μProd := hτbar_L2.integrable_mul hW_L2
    have hb : Integrable (fun ω ↦ τbar ω * τ ω) μProd := hτbar_L2.integrable_mul hτ_L2
    have hc : Integrable (fun ω ↦ (1 / 2 : ℝ) * W (τbar ω) ^ 2) μProd :=
      hW_L2.integrable_sq.const_mul (1 / 2)
    have hd : Integrable (fun ω ↦ W (τbar ω) * τ ω) μProd := hW_L2.integrable_mul hτ_L2
    have he : Integrable (fun ω ↦ (1 / 2 : ℝ) * τ ω ^ 2) μProd :=
      hτ_L2.integrable_sq.const_mul (1 / 2)
    have hab : Integrable (fun ω ↦ τbar ω * W (τbar ω) + τbar ω * τ ω) μProd := ha.add hb
    have habc : Integrable
        (fun ω ↦ (τbar ω * W (τbar ω) + τbar ω * τ ω) + (1 / 2 : ℝ) * W (τbar ω) ^ 2) μProd :=
      hab.add hc
    have habcd : Integrable (fun ω ↦
        ((τbar ω * W (τbar ω) + τbar ω * τ ω) + (1 / 2 : ℝ) * W (τbar ω) ^ 2) +
          W (τbar ω) * τ ω) μProd :=
      habc.add hd
    have hfun : (fun ω ↦ epochArea (τbar ω) (epochLength (W (τbar ω)) (τ ω))) =
        fun ω ↦ (((τbar ω * W (τbar ω) + τbar ω * τ ω) + (1 / 2 : ℝ) * W (τbar ω) ^ 2) +
          W (τbar ω) * τ ω) + (1 / 2 : ℝ) * τ ω ^ 2 := by
      ext ω
      rw [epochArea_def, epochLength_def]
      ring
    rw [hfun, integral_add habcd he, integral_add habc hd, integral_add hab hc, integral_add ha hb]
    rw [hindep_τ.integral_fun_mul_eq_mul_integral hτbar_meas.aestronglyMeasurable
        hτ_meas.aestronglyMeasurable, hident.integral_eq, sq,
      hindep_Wτ.integral_fun_mul_eq_mul_integral (hW_meas.comp hτbar_meas).aestronglyMeasurable
        hτ_meas.aestronglyMeasurable, integral_const_mul, integral_const_mul]
  have hdiff : (∫ ω, epochArea (τbar ω) (epochLength (W (τbar ω)) (τ ω)) ∂μProd) -
      frWithReplacementAoI N₁ β (p : ℝ) * (∫ ω, epochLength (W (τbar ω)) (τ ω) ∂μProd) =
      (∫ ω, (τbar ω - (N₁ + β) / 2) * W (τbar ω) ∂μProd) +
        (1 / 2) * (∫ ω, W (τbar ω) ^ 2 ∂μProd) +
        (N₁ + β) ^ 2 * (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hlin : (∫ ω, (τbar ω - (N₁ + β) / 2) * W (τbar ω) ∂μProd) =
        (∫ ω, τbar ω * W (τbar ω) ∂μProd) - ((N₁ + β) / 2) * (∫ ω, W (τbar ω) ∂μProd) := by
      have ha : Integrable (fun ω ↦ τbar ω * W (τbar ω)) μProd := hτbar_L2.integrable_mul hW_L2
      have hb : Integrable (fun ω ↦ ((N₁ + β) / 2) * W (τbar ω)) μProd :=
        (hW_L2.integrable one_le_two).const_mul _
      have hsub : (fun ω ↦ (τbar ω - (N₁ + β) / 2) * W (τbar ω)) =
          fun ω ↦ τbar ω * W (τbar ω) - ((N₁ + β) / 2) * W (τbar ω) := by
        ext ω; ring
      rw [hsub, integral_sub ha hb, integral_const_mul]
    rw [hEQ, hEL, hEτ, hEτ2, hlin, frWithReplacementAoI_def, frNoReplacementMeanService_def,
      frNoReplacementSecondMomentService_def]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
    ring
  have hterm1 : 0 ≤ ∫ ω, (τbar ω - (N₁ + β) / 2) * W (τbar ω) ∂μProd := by
    refine integral_nonneg fun ω ↦ mul_nonneg ?_ (hW_nn _)
    rw [show τbar ω = (N₁ + β) * ((ω.1 : ℝ) + 1) from rfl]
    have h1 : (1 : ℝ) ≤ (ω.1 : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (ω.1 : ℝ) from Nat.cast_nonneg _]
    nlinarith
  have hterm2 : 0 ≤ (1 / 2 : ℝ) * ∫ ω, W (τbar ω) ^ 2 ∂μProd :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hterm3 : 0 < (N₁ + β) ^ 2 * (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    positivity
  rw [lt_div_iff₀ hEL_pos]
  linarith

/-- Specialization to threshold waiting policies: for $N_1 + \beta > 0$ and $0 < p < 1$, FR with
replacement strictly beats FR without replacement for every threshold $\gamma \in \mathbb{R}$. -/
theorem frWithReplacementAoI_lt_frNoReplacement_thresholdWait {N₁ β : ℝ} {p : unitInterval}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hNβ : 0 < N₁ + β) (γ : ℝ) :
    let μ := geometricMeasure p
    let μProd := μ.prod μ
    let τbar : ℕ × ℕ → ℝ := fun ω ↦ frServiceTime N₁ β ω.1
    let τ : ℕ × ℕ → ℝ := fun ω ↦ frServiceTime N₁ β ω.2
    frWithReplacementAoI N₁ β (p : ℝ) <
      (∫ ω : ℕ × ℕ, epochArea (τbar ω) (epochLength (thresholdWait γ (τbar ω)) (τ ω)) ∂μProd) /
        (∫ ω : ℕ × ℕ, epochLength (thresholdWait γ (τbar ω)) (τ ω) ∂μProd) := by
  have hT2 := memLp_frServiceTime_geometricMeasure N₁ β hp0 2
  have hcont : Continuous (PosPart.posPart : ℝ → ℝ) := continuous_id.max continuous_const
  have hmeas : Measurable (thresholdWait γ) := by
    have hfun : thresholdWait γ = fun x : ℝ ↦ (γ - x)⁺ := by ext x; exact thresholdWait_def γ x
    rw [hfun]
    exact (hcont.comp (continuous_const.sub continuous_id)).measurable
  have hW2 : MemLp (fun n : ℕ ↦ thresholdWait γ (frServiceTime N₁ β n)) 2 (geometricMeasure p) := by
    have hfun : (fun n : ℕ ↦ thresholdWait γ (frServiceTime N₁ β n)) =
        fun n ↦ (γ - frServiceTime N₁ β n)⁺ := by
      ext n
      exact thresholdWait_def γ _
    have hsub : MemLp (fun n : ℕ ↦ γ - frServiceTime N₁ β n) 2 (geometricMeasure p) :=
      (memLp_const γ).sub hT2
    rw [hfun]
    refine MemLp.mono' hsub.norm (hcont.comp_aestronglyMeasurable hsub.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (posPart_nonneg _), Real.norm_eq_abs, posPart_def]
    exact sup_le (le_abs_self _) (abs_nonneg _)
  exact frWithReplacementAoI_lt_frNoReplacement_of_nonneg_wait hp0 hp1 hNβ
    (thresholdWait_nonneg γ) hmeas hW2

end Papers.arxiv_2102_07756

end

end
